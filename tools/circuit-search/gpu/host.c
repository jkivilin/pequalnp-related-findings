/* SPDX-License-Identifier: Apache-2.0 */
/*
 * Host for cgp.comp: runs one kernel variant on a chosen Vulkan device and checks
 * every walker against a CPU evaluation. Without -o it measures throughput with GPU
 * timestamps; with -o it searches until the first circuit or the time limit.
 *
 * Usage: host [-d NAME] [-w 32|64] [-g GROUPS] [-s SECONDS] [-o OUT.json] [-r SEED] [-v]
 *             -t TARGET -l LAYOUT FILE.spv [SEED.json...]
 *   -t  thr:N:T       true when at least T of the N inputs are true
 *       tt:N:HEX      truth table of N inputs, row x is bit x of the hex number
 *       a-b,c-d,...   edge function of a graph: OR over edges of x_a AND x_b
 *       rep:N:M:MASK  bipartite graph on N + M one-hot inputs: only the N * M rows with
 *                     input u and input N + v on, true when bit M * u + v of MASK is set
 *       N (N + M for rep) is the input count the host was built for; thr, tt and edge
 *       lists take at most 7 inputs
 *   -s  GPU seconds to measure, or with -o wall clock seconds to search (default 3)
 *   -o  write the first circuit found here (layouts 1-3); exit status 1 if none
 *   -r  seed for the walkers (default 1; with -o the default is the clock)
 *   -d  device name substring (default: the first discrete GPU, else any GPU)
 *   -w  wave size (default 64)      -g  workgroups of 64 walkers (default 256)
 *   -v  print the driver's shader statistics
 *   -l  must match the LAYOUT the shader was compiled with
 * With seed circuits (layouts 1 and 2), walkers start and restart from them, cut or
 * padded with unused gates to K gates; otherwise starts are random.
 * NV, K, ALLOW_NOT and NEED_NOT are fixed when this file is compiled, and must
 * match the SPIR-V file (see build.sh).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <vulkan/vulkan.h>

#if !defined(NV) || !defined(K)
#error "define NV and K (see build.sh)"
#endif
#ifndef NEED_NOT
#define NEED_NOT 0
#endif
#ifndef ALLOW_NOT
#define ALLOW_NOT NEED_NOT
#endif
#ifndef MAX_NOT
#define MAX_NOT K
#endif
#ifndef EXCESS_PENALTY
#define EXCESS_PENALTY 2
#endif
#ifdef SIZE_TARGET
#define SCALE 64
#else
#define SCALE 1
#endif
#ifndef NOT_PENALTY
#define NOT_PENALTY 4
#endif
#if NV > 16
#error "at most 16 inputs"
#endif
#ifndef ROWBITS
#define ROWBITS 128         /* rows the kernel scores */
#endif

/* std430 layout of the kernel's Walker; uvec4 rng forces 16 byte alignment */
#define W_RNG ((2 * K + 3) / 4 * 4)
#define W_URNG (W_RNG + 4)
#define W_SCORE (W_RNG + 5)
#define W_FOUND (W_RNG + 6)
#define WALKER_WORDS (W_RNG + 12)
#define TARGET_MS 30.0      /* per submit, short enough to keep the desktop alive */
#define MAX_ITERS (1u << 20)
#define MAXSEED 256
#define MAXSEEDK 64
#define NSTARTS 4096        /* differently cut or padded copies of the seeds */

enum { FIXED, PRIVATE, SHARED, UNIFORM };
enum { OP_AND, OP_OR, OP_NOT };
static const char *const opname[] = { "and", "or", "not" };

struct circ { int k; uint32_t g[MAXSEEDK]; };

#define GENE(op, a, b) ((uint32_t)(a) | (uint32_t)(b) << 8 | (uint32_t)(op) << 16)
#define GENE_A(e) ((e) & 255)
#define GENE_B(e) (((e) >> 8) & 255)
#define GENE_OP(e) ((e) >> 16)

#define CHECK(call) do { \
	VkResult r_ = (call); \
	if (r_ != VK_SUCCESS) { \
		fprintf(stderr, "host: %s:%d: %s failed (%d)\n", __FILE__, __LINE__, #call, r_); \
		exit(1); \
	} \
} while (0)

static void die(const char *what)
{
	fprintf(stderr, "host: %s\n", what);
	exit(1);
}

/* The kernel scores 128 rows: the inputs and wanted output of each; fewer rows repeat. */
static uint32_t assign[128];
static uint8_t truth[128];

static void parse_target(const char *spec)
{
	int n, m, t, used = 0;
	unsigned long long mask;

	if (sscanf(spec, "rep:%d:%d:%llu%n", &n, &m, &mask, &used) == 3 && !spec[used]) {
		if (n < 1 || m < 1 || n + m != NV || n * m > 64 || n * m > ROWBITS)
			die("rep needs N + M equal to the build and at most min(64, ROWBITS) pairs");
		for (unsigned x = 0; x < 128; x++) {
			int pair = x % (n * m), u = pair / m, v = pair % m;

			assign[x] = 1u << u | 1u << (n + v);
			truth[x] = (mask >> pair) & 1;
			/* Without NOT, all inputs false gives false: such padding rows are never
			 * wrong, so every pair counts once. */
			if (!ALLOW_NOT && x >= (unsigned)(n * m))
				assign[x] = truth[x] = 0;
		}
		return;
	}
	if (NV > 7 || (1 << NV) > ROWBITS)
		die("only rep targets take more rows than ROWBITS or more than 7 inputs");
	for (unsigned x = 0; x < 128; x++)
		assign[x] = x & ((1u << NV) - 1);

	if (sscanf(spec, "thr:%d:%d%n", &n, &t, &used) == 2 && !spec[used]) {
		if (n != NV)
			die("the target's input count differs from the build");
		for (unsigned x = 0; x < 128; x++)
			truth[x] = __builtin_popcount(assign[x]) >= t;
		return;
	}
	if (sscanf(spec, "tt:%d:%n", &n, &used) == 1 && used) {
		const char *hex = spec + used;
		size_t len = strlen(hex);

		if (n != NV)
			die("the target's input count differs from the build");
		if (!len || strspn(hex, "0123456789abcdefABCDEF") != len ||
		    len > ((1u << NV) + 3) / 4)
			die("bad truth table");
		for (unsigned x = 0; x < 128; x++) {
			unsigned row = assign[x];

			if (row / 4 < len) {
				char ch = hex[len - 1 - row / 4];
				int d = ch <= '9' ? ch - '0' : (ch | 32) - 'a' + 10;

				truth[x] = (d >> (row % 4)) & 1;
			}
		}
		return;
	}
	for (const char *p = spec; ; p += *p == ',' || *p == '_') {
		int a, b;

		if (sscanf(p, "%d-%d%n", &a, &b, &used) != 2 || a < 0 || b < 0 ||
		    a >= NV || b >= NV || a == b)
			die("bad target");
		for (unsigned x = 0; x < 128; x++)
			truth[x] |= (x >> a) & (x >> b) & 1;
		p += used;
		if (!*p)
			return;
	}
}

/* Mask of the gates the output of a K gate genome uses. */
static uint64_t used_gates(const uint32_t *genes)
{
	uint64_t used = 1ull << (K - 1);

	for (int i = K - 1; i >= 0; i--) {
		if (!((used >> i) & 1))
			continue;
		if (GENE_A(genes[i]) >= NV)
			used |= 1ull << (GENE_A(genes[i]) - NV);
		if (GENE_OP(genes[i]) != OP_NOT && GENE_B(genes[i]) >= NV)
			used |= 1ull << (GENE_B(genes[i]) - NV);
	}
	return used;
}

static int not_gate_met(const uint32_t *genes)
{
	uint64_t used = used_gates(genes);
	int met = 0;

	for (int i = 0; i < K; i++) {
		unsigned a = GENE_A(genes[i]);

		if (!((used >> i) & 1) || GENE_OP(genes[i]) != OP_NOT || a < NV)
			continue;
		if (GENE_OP(genes[a - NV]) == OP_NOT)
			return 0;
		met = 1;
	}
	return met;
}

/* Used NOT gates beyond MAX_NOT. */
static unsigned excess_nots(const uint32_t *genes)
{
	uint64_t used = used_gates(genes);
	unsigned n = 0;

	for (int i = 0; i < K; i++)
		n += ((used >> i) & 1) && GENE_OP(genes[i]) == OP_NOT;
	return n > MAX_NOT ? n - MAX_NOT : 0;
}

/* CPU reference of the kernel's score on the 128 row table. */
static unsigned reference(const uint32_t *genes, int layout)
{
	unsigned wrong = 0;

	for (unsigned x = 0; x < ROWBITS; x++) {
		uint8_t v[NV + K];

		for (int i = 0; i < NV; i++)
			v[i] = (assign[x] >> i) & 1;
		for (int i = 0; i < K; i++) {
			unsigned a = GENE_A(genes[i]), b = GENE_B(genes[i]), op = GENE_OP(genes[i]);

			if (layout == FIXED) {
				a = (5 * i + 1) % (NV + i);
				b = (3 * i + 2) % (NV + i);
				if (b == a)
					b = (a + 1) % (NV + i);
			}
			if (a >= (unsigned)(NV + i) || b >= (unsigned)(NV + i) ||
			    op > (ALLOW_NOT ? OP_NOT : OP_OR))
				die("walker holds an invalid gene");
			v[NV + i] = op == OP_NOT ? !v[a] : op == OP_OR ? v[a] | v[b] : v[a] & v[b];
		}
		wrong += v[NV + K - 1] != truth[x];
	}
	wrong *= SCALE;
	if (NEED_NOT && !not_gate_met(genes))
		wrong += NOT_PENALTY * SCALE;
	if (ALLOW_NOT && MAX_NOT < K)
		wrong += EXCESS_PENALTY * SCALE * excess_nots(genes);
#ifdef SIZE_TARGET
	{
		int n = __builtin_popcountll(used_gates(genes));

		wrong += n > SIZE_TARGET ? n - SIZE_TARGET : 0;
	}
#endif
	return wrong;
}

static uint64_t splitmix(uint64_t *s)
{
	uint64_t z = (*s += 0x9e3779b97f4a7c15ull);

	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
	z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
	return z ^ (z >> 31);
}

static uint32_t random_op(uint64_t *s)
{
	if (ALLOW_NOT && !(splitmix(s) % 8))
		return OP_NOT;
	return splitmix(s) & 1;
}

/* Seed format: [["and", [a, b]], ["not", [a]], ...], output last. */
static void read_seed(const char *path, struct circ *c)
{
	static char buf[8192];
	FILE *fp = fopen(path, "r");
	size_t len;
	char *p = buf;

	if (!fp) {
		perror(path);
		exit(1);
	}
	len = fread(buf, 1, sizeof(buf) - 1, fp);
	buf[len] = 0;
	fclose(fp);
	c->k = 0;
	while ((p = strchr(p, '"'))) {
		int op, a, b = 0, used = 0;

		for (op = 0; op < 3; op++) {
			size_t n = strlen(opname[op]);

			if (!strncmp(p + 1, opname[op], n) && p[1 + n] == '"')
				break;
		}
		if (op == 3 || (op == OP_NOT && !ALLOW_NOT) || c->k >= MAXSEEDK)
			die("bad seed (unknown or disallowed gate, or too long)");
		p = strchr(p + 1, '"') + 1;
		if (sscanf(p, " , [ %d%n", &a, &used) != 1 || !used)
			die("bad seed");
		p += used;
		if (op != OP_NOT) {
			used = 0;
			if (sscanf(p, " , %d%n", &b, &used) != 1 || !used)
				die("bad seed");
			p += used;
		}
		if (a < 0 || b < 0 || a >= NV + c->k || b >= NV + c->k)
			die("bad seed wire");
		c->g[c->k++] = GENE(op, a, b);
	}
	if (!c->k)
		die("empty seed");
}

/* Remove gate j; its readers take one of its operands or a random earlier wire. */
static void drop_gate(struct circ *c, int j, uint64_t *s)
{
	uint32_t old = c->g[j];

	for (int i = j; i < c->k - 1; i++) {
		uint32_t g = c->g[i + 1];
		unsigned in[2] = { GENE_A(g), GENE_B(g) };

		for (int t = 0; t < 2; t++) {
			if (in[t] == (unsigned)(NV + j)) {
				unsigned r = splitmix(s) % 3;

				in[t] = r == 0 ? GENE_A(old) : r == 1 ? GENE_B(old)
					: splitmix(s) % (NV + i);
			} else if (in[t] > (unsigned)(NV + j)) {
				in[t]--;
			}
		}
		c->g[i] = GENE(GENE_OP(g), in[0], in[1]);
	}
	c->k--;
}

/* Add a gate that nothing reads, somewhere before the output. */
static void insert_gate(struct circ *c, uint64_t *s)
{
	int p = splitmix(s) % c->k;

	for (int i = c->k; i > p; i--) {
		uint32_t g = c->g[i - 1];
		unsigned a = GENE_A(g), b = GENE_B(g);

		a += a >= (unsigned)(NV + p);
		b += b >= (unsigned)(NV + p);
		c->g[i] = GENE(GENE_OP(g), a, b);
	}

	uint32_t op = random_op(s);
	uint32_t a = splitmix(s) % (NV + p), b = splitmix(s) % (NV + p);

	c->g[p] = GENE(op, a, b);
	c->k++;
}

/* starts[0] is the count, followed by that many K gate genomes. */
static void init_starts(uint32_t *starts, char **paths, int n, uint64_t s)
{
	static struct circ seed[MAXSEED];

	if (n > MAXSEED)
		die("too many seed circuits");
	for (int i = 0; i < n; i++)
		read_seed(paths[i], &seed[i]);
	starts[0] = n ? NSTARTS : 0;
	for (uint32_t j = 0; n && j < NSTARTS; j++) {
		struct circ c = seed[j % n];

		while (c.k > K)
			drop_gate(&c, splitmix(&s) % c.k, &s);
		while (c.k < K)
			insert_gate(&c, &s);
		memcpy(starts + 1 + (size_t)j * K, c.g, K * sizeof(c.g[0]));
	}
}

static void init_walkers(uint32_t *state, uint32_t n, uint32_t wave, int layout,
			 const uint32_t *starts, uint64_t s)
{
	memset(state, 0, (size_t)n * WALKER_WORDS * 4);
	for (uint32_t w = 0; w < n; w++) {
		uint32_t *p = state + (size_t)w * WALKER_WORDS;

		for (int i = 0; i < K; i++) {
			uint32_t a = splitmix(&s) % (NV + i), b = splitmix(&s) % (NV + i);
			uint32_t op = random_op(&s);

			/* UNIFORM: every lane of a subgroup starts with the same wiring */
			if (layout == UNIFORM && w % wave) {
				uint32_t lead = state[(size_t)(w - w % wave) * WALKER_WORDS + i];

				a = lead & 255;
				b = (lead >> 8) & 255;
			}
			p[i] = GENE(op, a, b);
		}
		if (starts[0])
			memcpy(p, starts + 1 + (size_t)(splitmix(&s) % starts[0]) * K, K * 4);
		for (int i = 0; i < 4; i++)
			p[W_RNG + i] = (uint32_t)splitmix(&s) | (i == 0);
		p[W_URNG] = layout == UNIFORM && w % wave ?
			state[(size_t)(w - w % wave) * WALKER_WORDS + W_URNG] :
			(uint32_t)splitmix(&s) | 1;
	}
}

static VkDevice dev;
static VkPhysicalDevice phys;

static void *create_buffer(VkDeviceSize size, VkBuffer *buf)
{
	VkBufferCreateInfo bi = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = size,
				  .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT };
	VkPhysicalDeviceMemoryProperties mp;
	VkMemoryRequirements req;
	VkDeviceMemory mem;
	void *ptr;
	const VkMemoryPropertyFlags host = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
					   VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
	const VkMemoryPropertyFlags want[2] = { host | VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, host };
	int type = -1;

	CHECK(vkCreateBuffer(dev, &bi, NULL, buf));
	vkGetBufferMemoryRequirements(dev, *buf, &req);
	vkGetPhysicalDeviceMemoryProperties(phys, &mp);
	for (int w = 0; w < 2 && type < 0; w++)
		for (uint32_t i = 0; i < mp.memoryTypeCount && type < 0; i++)
			if ((req.memoryTypeBits >> i & 1) &&
			    (mp.memoryTypes[i].propertyFlags & want[w]) == want[w])
				type = i;
	if (type < 0)
		die("no host visible memory");

	VkMemoryAllocateInfo ai = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
				    .allocationSize = req.size, .memoryTypeIndex = type };

	CHECK(vkAllocateMemory(dev, &ai, NULL, &mem));
	CHECK(vkBindBufferMemory(dev, *buf, mem, 0));
	CHECK(vkMapMemory(dev, mem, 0, VK_WHOLE_SIZE, 0, &ptr));
	return ptr;
}

static double wall(void)
{
	struct timespec ts;

	clock_gettime(CLOCK_MONOTONIC, &ts);
	return ts.tv_sec + ts.tv_nsec / 1e9;
}

/* Drop the gates the output does not use and write the circuit; output stays last. */
static void write_circuit(const uint32_t *genes, const char *path)
{
	int used[NV + K] = { 0 }, map[NV + K], n = 0;
	FILE *fp = fopen(path, "w");

	if (!fp)
		die("cannot write the circuit");
	used[NV + K - 1] = 1;
	for (int i = K - 1; i >= 0; i--) {
		if (!used[NV + i])
			continue;
		used[GENE_A(genes[i])] = 1;
		if (GENE_OP(genes[i]) != OP_NOT)
			used[GENE_B(genes[i])] = 1;
	}
	for (int i = 0; i < NV; i++)
		map[i] = i;
	fprintf(fp, "[");
	for (int i = 0; i < K; i++) {
		if (!used[NV + i])
			continue;
		fprintf(fp, "%s[\"%s\", [%d", n ? ", " : "", opname[GENE_OP(genes[i])],
			map[GENE_A(genes[i])]);
		if (GENE_OP(genes[i]) != OP_NOT)
			fprintf(fp, ", %d", map[GENE_B(genes[i])]);
		fprintf(fp, "]]");
		map[NV + i] = NV + n++;
	}
	fprintf(fp, "]\n");
	if (fclose(fp))
		die("cannot write the circuit");
	printf("found: %d gates, verified on all rows, written to %s\n", n, path);
}

static void print_stats(VkPipeline pipe)
{
	PFN_vkGetPipelineExecutableStatisticsKHR get = (PFN_vkGetPipelineExecutableStatisticsKHR)
		vkGetDeviceProcAddr(dev, "vkGetPipelineExecutableStatisticsKHR");
	VkPipelineExecutableInfoKHR ex = { .sType = VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_INFO_KHR,
					   .pipeline = pipe, .executableIndex = 0 };
	VkPipelineExecutableStatisticKHR st[64];
	uint32_t n = 64;

	for (int i = 0; i < 64; i++)
		st[i] = (VkPipelineExecutableStatisticKHR){
			.sType = VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_STATISTIC_KHR };
	if (!get || get(dev, &ex, &n, st) < 0)
		return;
	for (uint32_t i = 0; i < n; i++) {
		unsigned long long v = st[i].format == VK_PIPELINE_EXECUTABLE_STATISTIC_FORMAT_BOOL32_KHR ?
			st[i].value.b32 : st[i].value.u64;

		if (st[i].format == VK_PIPELINE_EXECUTABLE_STATISTIC_FORMAT_FLOAT64_KHR)
			printf("  stat %s = %g\n", st[i].name, st[i].value.f64);
		else
			printf("  stat %s = %llu\n", st[i].name, v);
	}
}

int main(int argc, char **argv)
{
	const char *want_name = NULL;
	uint32_t wave = 64, groups = 256;
	double seconds = 3;
	int layout = -1, verbose = 0, opt;
	const char *out = NULL, *target = NULL;
	uint64_t seed = 0;
	int seeded = 0;

	setvbuf(stdout, NULL, _IOLBF, 0);
	while ((opt = getopt(argc, argv, "d:w:g:s:l:o:r:t:v")) != -1) {
		switch (opt) {
		case 'd': want_name = optarg; break;
		case 'w': wave = atoi(optarg); break;
		case 'g': groups = atoi(optarg); break;
		case 's': seconds = atof(optarg); break;
		case 'l': layout = atoi(optarg); break;
		case 'v': verbose = 1; break;
		case 'o': out = optarg; break;
		case 't': target = optarg; break;
		case 'r': seed = strtoull(optarg, NULL, 0); seeded = 1; break;
		default: die("see the usage comment in host.c");
		}
	}
	if (!target || optind >= argc || layout < FIXED || layout > UNIFORM ||
	    (wave != 32 && wave != 64) || groups < 1 || groups > 4096)
		die("usage: see the comment at the top of host.c");
	if (out && layout == FIXED)
		die("-o needs a layout whose wiring is in the genome (1-3)");
	if ((ALLOW_NOT || optind + 1 < argc) && layout != PRIVATE && layout != SHARED)
		die("NOT gates and seed circuits need layout 1 or 2");
	parse_target(target);
	if (!seeded)
		seed = out ? (uint64_t)time(NULL) * 1000003u + getpid() : 1;

	VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
				  .apiVersion = VK_API_VERSION_1_3 };
	VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
				     .pApplicationInfo = &app };
	VkInstance inst;
	VkPhysicalDevice list[8];
	uint32_t count = 8;
	VkPhysicalDeviceProperties props;

	CHECK(vkCreateInstance(&ici, NULL, &inst));
	if (vkEnumeratePhysicalDevices(inst, &count, list) < 0)
		die("cannot list devices");
	/* with -d the first name match; otherwise a discrete GPU, then any GPU, never a CPU device */
	for (int pass = 0; pass < 3 && !phys; pass++)
		for (uint32_t i = 0; i < count && !phys; i++) {
			vkGetPhysicalDeviceProperties(list[i], &props);
			if (want_name ? pass == 0 && strstr(props.deviceName, want_name) :
			    pass == 1 ? props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU :
			    pass == 2 && props.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU)
				phys = list[i];
		}
	if (!phys)
		die("no device matches -d");

	/* a compute-only queue leaves the graphics queue to the desktop */
	VkQueueFamilyProperties qf[16];
	uint32_t nqf = 16, family = UINT32_MAX;

	vkGetPhysicalDeviceQueueFamilyProperties(phys, &nqf, qf);
	for (int pass = 0; pass < 2 && family == UINT32_MAX; pass++)
		for (uint32_t i = 0; i < nqf; i++)
			if ((qf[i].queueFlags & VK_QUEUE_COMPUTE_BIT) && qf[i].timestampValidBits &&
			    (pass || !(qf[i].queueFlags & VK_QUEUE_GRAPHICS_BIT))) {
				family = i;
				break;
			}
	if (family == UINT32_MAX)
		die("no compute queue with timestamps");

	float prio = 0.0f;
	VkDeviceQueueCreateInfo qci = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
					.queueFamilyIndex = family, .queueCount = 1,
					.pQueuePriorities = &prio };
	VkPhysicalDevicePipelineExecutablePropertiesFeaturesKHR pep = {
		.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PIPELINE_EXECUTABLE_PROPERTIES_FEATURES_KHR,
		.pipelineExecutableInfo = VK_TRUE };
	VkPhysicalDeviceVulkan13Features f13 = {
		.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .pNext = &pep,
		.subgroupSizeControl = VK_TRUE, .computeFullSubgroups = VK_TRUE };
	const char *ext = VK_KHR_PIPELINE_EXECUTABLE_PROPERTIES_EXTENSION_NAME;
	VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &f13,
				   .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci,
				   .enabledExtensionCount = 1, .ppEnabledExtensionNames = &ext };
	VkQueue queue;

	CHECK(vkCreateDevice(phys, &dci, NULL, &dev));
	vkGetDeviceQueue(dev, family, 0, &queue);

	uint32_t walkers = groups * 64;
	VkDeviceSize state_size = (VkDeviceSize)walkers * WALKER_WORDS * 4;
	VkBuffer buf[4];
	uint32_t *state = create_buffer(state_size, &buf[0]);
	uint32_t *table = create_buffer((NV + 1) * 16, &buf[1]);
	volatile uint32_t *hit = create_buffer((K + 1) * 4, &buf[2]);
	uint32_t *starts = create_buffer((NSTARTS * K + 1) * 4, &buf[3]);
	uint32_t *shadow = malloc(state_size);

	if (!shadow)
		die("out of memory");
	memset(table, 0, (NV + 1) * 16);
	for (unsigned x = 0; x < 128; x++) {
		for (int i = 0; i < NV; i++)
			table[i * 4 + x / 32] |= ((assign[x] >> i) & 1u) << (x % 32);
		table[NV * 4 + x / 32] |= (uint32_t)truth[x] << (x % 32);
	}
	memset((void *)hit, 0, (K + 1) * 4);
	init_starts(starts, argv + optind + 1, argc - optind - 1, ~seed);
	init_walkers(shadow, walkers, wave, layout, starts, seed);
	memcpy(state, shadow, state_size);

	/* pipeline */
	FILE *fp = fopen(argv[optind], "rb");
	static uint32_t code[1 << 18];

	if (!fp)
		die("cannot read the SPIR-V file");

	size_t len = fread(code, 1, sizeof(code), fp);

	fclose(fp);

	VkShaderModuleCreateInfo smi = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
					 .codeSize = len, .pCode = code };
	VkShaderModule module;
	VkDescriptorSetLayoutBinding bind[4];

	CHECK(vkCreateShaderModule(dev, &smi, NULL, &module));
	for (int i = 0; i < 4; i++)
		bind[i] = (VkDescriptorSetLayoutBinding){ .binding = i, .descriptorCount = 1,
			.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
			.stageFlags = VK_SHADER_STAGE_COMPUTE_BIT };

	VkDescriptorSetLayoutCreateInfo dsl = {
		.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
		.bindingCount = 4, .pBindings = bind };
	VkDescriptorSetLayout set_layout;
	VkPushConstantRange push = { VK_SHADER_STAGE_COMPUTE_BIT, 0, 4 };

	CHECK(vkCreateDescriptorSetLayout(dev, &dsl, NULL, &set_layout));

	VkPipelineLayoutCreateInfo pli = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
		.setLayoutCount = 1, .pSetLayouts = &set_layout,
		.pushConstantRangeCount = 1, .pPushConstantRanges = &push };
	VkPipelineLayout pl;

	CHECK(vkCreatePipelineLayout(dev, &pli, NULL, &pl));

	VkPipelineShaderStageRequiredSubgroupSizeCreateInfo rss = {
		.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
		.requiredSubgroupSize = wave };
	VkComputePipelineCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
		.flags = VK_PIPELINE_CREATE_CAPTURE_STATISTICS_BIT_KHR, .layout = pl,
		.stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
			   .pNext = &rss,
			   .flags = VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT,
			   .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = module,
			   .pName = "main" } };
	VkPipeline pipe;

	CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpi, NULL, &pipe));

	VkDescriptorPoolSize ps = { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 4 };
	VkDescriptorPoolCreateInfo dpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
		.maxSets = 1, .poolSizeCount = 1, .pPoolSizes = &ps };
	VkDescriptorPool pool;
	VkDescriptorSet set;

	CHECK(vkCreateDescriptorPool(dev, &dpi, NULL, &pool));

	VkDescriptorSetAllocateInfo dsa = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
		.descriptorPool = pool, .descriptorSetCount = 1, .pSetLayouts = &set_layout };

	CHECK(vkAllocateDescriptorSets(dev, &dsa, &set));
	for (int i = 0; i < 4; i++) {
		VkDescriptorBufferInfo info = { buf[i], 0, VK_WHOLE_SIZE };
		VkWriteDescriptorSet wr = { .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
			.dstSet = set, .dstBinding = i, .descriptorCount = 1,
			.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &info };

		vkUpdateDescriptorSets(dev, 1, &wr, 0, NULL);
	}

	VkCommandPoolCreateInfo cpci = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
		.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
		.queueFamilyIndex = family };
	VkCommandPool cpool;
	VkCommandBuffer cmd;
	VkQueryPoolCreateInfo qpi = { .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
		.queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 2 };
	VkQueryPool queries;
	VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
	VkFence fence;

	CHECK(vkCreateCommandPool(dev, &cpci, NULL, &cpool));

	VkCommandBufferAllocateInfo cba = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
		.commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
		.commandBufferCount = 1 };

	CHECK(vkAllocateCommandBuffers(dev, &cba, &cmd));
	CHECK(vkCreateQueryPool(dev, &qpi, NULL, &queries));
	CHECK(vkCreateFence(dev, &fci, NULL, &fence));

	uint32_t iters = 0;
	double measured = 0, gens = 0, last_ms = 0;
	int warm = 0;
	double started = wall(), reported = started;

	/* first submit scores the initial genomes; then grow the submit size and measure */
	for (;;) {
		VkCommandBufferBeginInfo begin = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
		VkMemoryBarrier mb = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
			.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
			.dstAccessMask = VK_ACCESS_HOST_READ_BIT };
		VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO,
			.commandBufferCount = 1, .pCommandBuffers = &cmd };
		uint64_t ts[2];

		CHECK(vkBeginCommandBuffer(cmd, &begin));
		vkCmdResetQueryPool(cmd, queries, 0, 2);
		vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
		vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &set, 0, NULL);
		vkCmdPushConstants(cmd, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 4, &iters);
		vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, queries, 0);
		vkCmdDispatch(cmd, groups, 1, 1);
		vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, queries, 1);
		vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
				     VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
		CHECK(vkEndCommandBuffer(cmd));
		CHECK(vkQueueSubmit(queue, 1, &si, fence));
		if (vkWaitForFences(dev, 1, &fence, VK_TRUE, 5000000000ull) != VK_SUCCESS)
			die("submit did not finish in 5 s");
		CHECK(vkResetFences(dev, 1, &fence));
		CHECK(vkGetQueryPoolResults(dev, queries, 0, 2, sizeof(ts), ts, 8,
					    VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
		last_ms = (ts[1] - ts[0]) * (double)props.limits.timestampPeriod / 1e6;

		if (!iters) {
			memcpy(shadow, state, state_size);
			for (uint32_t w = 0; w < walkers; w++) {
				const uint32_t *p = shadow + (size_t)w * WALKER_WORDS;

				if (reference(p, layout) != p[W_SCORE])
					die("initial scores differ from the CPU reference");
			}
			iters = 1;
			continue;
		}
		if (out && hit[0]) {
			uint32_t genes[K];

			for (int i = 0; i < K; i++)
				genes[i] = hit[1 + i];
			if (reference(genes, layout))
				die("the reported circuit is wrong");
			printf("after %.1f s\n", wall() - started);
			write_circuit(genes, out);
			break;
		}
		if (!warm) {
			double grow = TARGET_MS / (last_ms > 0.001 ? last_ms : 0.001);

			if (grow > 1.25 && iters < MAX_ITERS) {
				iters *= grow > 4 ? 4 : 2;
				continue;
			}
			warm = 1;
			continue;
		}
		measured += last_ms / 1e3;
		gens += (double)walkers * iters;
		if (out && wall() - reported >= 300) {
			reported = wall();
			printf("t=%.0fs cand=%.3g cand/s=%.3g\n", reported - started, 4 * gens,
			       4 * gens / measured);
		}
		if ((out ? wall() - started : measured) >= seconds)
			break;
	}

	memcpy(shadow, state, state_size);

	uint32_t found = 0, lowest = UINT32_MAX;

	for (uint32_t w = 0; w < walkers; w++) {
		const uint32_t *p = shadow + (size_t)w * WALKER_WORDS;

		if (reference(p, layout) != p[W_SCORE])
			die("scores after the search differ from the CPU reference");
		if (p[W_SCORE] < lowest)
			lowest = p[W_SCORE];
		if (p[W_FOUND]) {
			if (reference(p + K, layout))
				die("a reported circuit is wrong");
			found++;
		}
	}
	printf("device=\"%s\" layout=%d wave=%u walkers=%u iters=%u submit_ms=%.1f "
	       "gens/s=%.4g cand/s=%.4g walkers_with_circuit=%u lowest_score=%u check=ok\n",
	       props.deviceName, layout, wave, walkers, iters, last_ms,
	       measured ? gens / measured : 0, measured ? 4 * gens / measured : 0, found, lowest);
	if (verbose)
		print_stats(pipe);
	if (out)
		printf("wall_s=%.0f candidates=%.4g %s\n", wall() - started, 4 * gens,
		       hit[0] ? "HIT" : "no circuit");
	vkDeviceWaitIdle(dev);
	return out && !hit[0];
}
