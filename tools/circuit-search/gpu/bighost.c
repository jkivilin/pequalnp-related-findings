/* SPDX-License-Identifier: Apache-2.0 */
/*
 * Host for big.comp: circuit search over up to 32 * RW rows on the GPU.
 *
 * Usage: bighost [-d NAME] [-g WALKERS] [-s SECONDS] [-r SEED] -o OUT FILE KERNEL.spv
 *   FILE: the bigcgp row format ("rows NI NR" and NR lines "INPUTS TARGET", or a one-hot table
 *   "L R" and L row masks); any circuit after it is ignored. Built for NI inputs, K gates and RW
 *   row words (build_big.sh). Every walker starts from random genes.
 * Writes the first circuit with no wrong row to OUT, in the bigcgp gate format, after checking it
 * on every row; exit 1 when none is found in time.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <vulkan/vulkan.h>

#define WALKER_WORDS (2 * K + 4)
#define W_RNG (2 * K)
#define W_SCORE (2 * K + 1)
#define W_FOUND (2 * K + 3)
#define GA(g) ((g) & 0xffu)
#define GB(g) (((g) >> 8) & 0xffu)
#define GOP(g) ((g) >> 16)
#define TARGET_MS 200.0
#define CHECK(x) do { VkResult r_ = (x); if (r_ != VK_SUCCESS) { \
	fprintf(stderr, "%s failed: %d\n", #x, r_); exit(2); } } while (0)

static int nrows, onehot_l, onehot_r;
static uint64_t rowin[RW * 32];
static uint32_t table[(NI + 2) * RW];

static void die(const char *what)
{
	fprintf(stderr, "bighost: %s\n", what);
	exit(2);
}

static void read_rows(const char *path)
{
	FILE *f = fopen(path, "r");
	char head[16];
	int ni;

	if (!f || fscanf(f, "%15s", head) != 1)
		die("cannot read FILE");
	if (!strcmp(head, "rows")) {
		if (fscanf(f, "%d %d", &ni, &nrows) != 2 || ni != NI || nrows > RW * 32)
			die("FILE does not match the build (NI, RW)");
		for (int r = 0; r < nrows; r++) {
			unsigned long long x;
			int t;
			if (fscanf(f, "%llx %d", &x, &t) != 2)
				die("bad row");
			rowin[r] = x;
			table[NI * RW + r / 32] |= (uint32_t)(t != 0) << (r % 32);
		}
	} else {
		onehot_l = atoi(head);
		if (fscanf(f, "%d", &onehot_r) != 1 || onehot_l + onehot_r != NI ||
		    onehot_l * onehot_r > RW * 32)
			die("FILE does not match the build (NI, RW)");
		nrows = onehot_l * onehot_r;
		for (int u = 0; u < onehot_l; u++) {
			unsigned long long m;
			if (fscanf(f, "%llx", &m) != 1)
				die("bad row mask");
			for (int v = 0; v < onehot_r; v++) {
				int r = u * onehot_r + v;
				rowin[r] = 1ull << u | 1ull << (onehot_l + v);
				table[NI * RW + r / 32] |= (uint32_t)(m >> v & 1) << (r % 32);
			}
		}
	}
	fclose(f);
	for (int r = 0; r < nrows; r++) {
		for (int i = 0; i < NI; i++)
			table[i * RW + r / 32] |= (uint32_t)(rowin[r] >> i & 1) << (r % 32);
		table[(NI + 1) * RW + r / 32] |= 1u << (r % 32);
	}
}

/* Wrong rows of a genome, on the CPU. */
static int reference(const uint32_t *genes)
{
	int wrong = 0;
	for (int r = 0; r < nrows; r++) {
		uint8_t v[NI + K];
		for (int i = 0; i < NI; i++)
			v[i] = rowin[r] >> i & 1;
		for (int j = 0; j < K; j++) {
			uint32_t g = genes[j];
			v[NI + j] = GOP(g) == 0 ? v[GA(g)] & v[GB(g)] : GOP(g) == 1 ? v[GA(g)] | v[GB(g)] : !v[GA(g)];
		}
		wrong += v[NI + K - 1] != (table[NI * RW + r / 32] >> (r % 32) & 1);
	}
	return wrong;
}

static void write_circuit(const uint32_t *genes, const char *path)
{
	int used[NI + K] = { 0 }, map[NI + K], n = 0;
	FILE *f = fopen(path, "w");
	if (!f)
		die("cannot write OUT");
	used[NI + K - 1] = 1;
	for (int j = K - 1; j >= 0; j--)
		if (used[NI + j]) {
			used[GA(genes[j])] = 1;
			if (GOP(genes[j]) != 2)
				used[GB(genes[j])] = 1;
		}
	for (int i = 0; i < NI; i++)
		map[i] = i;
	for (int j = 0; j < K; j++)
		if (used[NI + j])
			map[NI + j] = NI + n++;
	if (onehot_l) {
		fprintf(f, "%d %d\n", onehot_l, onehot_r);
		for (int u = 0; u < onehot_l; u++) {
			unsigned long long m = 0;
			for (int v = 0; v < onehot_r; v++) {
				int r = u * onehot_r + v;
				m |= (unsigned long long)(table[NI * RW + r / 32] >> (r % 32) & 1) << v;
			}
			fprintf(f, "%llx\n", m);
		}
	} else {
		fprintf(f, "rows %d %d\n", NI, nrows);
		for (int r = 0; r < nrows; r++)
			fprintf(f, "%llx %u\n", (unsigned long long)rowin[r], table[NI * RW + r / 32] >> (r % 32) & 1);
	}
	fprintf(f, "%d\n", n);
	for (int j = 0; j < K; j++)
		if (used[NI + j])
			fprintf(f, "%u %d %d\n", GOP(genes[j]), map[GA(genes[j])],
				GOP(genes[j]) == 2 ? map[GA(genes[j])] : map[GB(genes[j])]);
	if (fclose(f))
		die("cannot write OUT");
	printf("FOUND %d gates in use, checked on all %d rows, written to %s\n", n, nrows, path);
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

static uint64_t splitmix(uint64_t *s)
{
	uint64_t z = (*s += 0x9e3779b97f4a7c15ull);
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
	z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
	return z ^ (z >> 31);
}

int main(int argc, char **argv)
{
	const char *want_name = NULL, *out = NULL;
	uint32_t walkers = 16384;
	double seconds = 60;
	uint64_t seed = (uint64_t)time(NULL) * 1000003u + getpid();
	int opt;

	setvbuf(stdout, NULL, _IOLBF, 0);
	while ((opt = getopt(argc, argv, "d:g:s:r:o:")) != -1) {
		switch (opt) {
		case 'd': want_name = optarg; break;
		case 'g': walkers = atoi(optarg); break;
		case 's': seconds = atof(optarg); break;
		case 'r': seed = strtoull(optarg, NULL, 0); break;
		case 'o': out = optarg; break;
		default: die("see the usage comment in bighost.c");
		}
	}
	if (!out || optind + 2 != argc || walkers < 1)
		die("usage: see the comment at the top of bighost.c");
	read_rows(argv[optind]);

	VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_3 };
	VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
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
					.queueFamilyIndex = family, .queueCount = 1, .pQueuePriorities = &prio };
	VkPhysicalDeviceVulkan13Features f13 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
		.subgroupSizeControl = VK_TRUE, .computeFullSubgroups = VK_TRUE };
	VkPhysicalDeviceVulkan12Features f12 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,
		.pNext = &f13, .shaderInt8 = VK_FALSE };
	VkPhysicalDeviceFeatures2 f2 = { .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &f12,
		.features = { .shaderInt64 = VK_TRUE } };
	VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &f2,
				   .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci };
	VkQueue queue;
	CHECK(vkCreateDevice(phys, &dci, NULL, &dev));
	vkGetDeviceQueue(dev, family, 0, &queue);

	VkDeviceSize state_size = (VkDeviceSize)walkers * WALKER_WORDS * 4;
	VkBuffer buf[3];
	uint32_t *state = create_buffer(state_size, &buf[0]);
	uint32_t *tab = create_buffer(sizeof(table), &buf[1]);
	volatile uint32_t *hit = create_buffer((K + 1) * 4, &buf[2]);
	uint32_t *shadow = calloc(1, state_size);
	if (!shadow)
		die("out of memory");
	memcpy(tab, table, sizeof(table));
	memset((void *)hit, 0, (K + 1) * 4);
	uint64_t s = seed;
	for (uint32_t w = 0; w < walkers; w++) {
		uint32_t *p = shadow + (size_t)w * WALKER_WORDS;
		for (int j = 0; j < K; j++) {
			uint64_t z = splitmix(&s);
			uint32_t n = NI + j;
			p[j] = (uint32_t)(z % n) | (uint32_t)((z >> 20) % n) << 8 | (uint32_t)((z >> 40) % 3) << 16;
		}
		p[W_RNG] = (uint32_t)splitmix(&s) | 1;
	}
	memcpy(state, shadow, state_size);

	FILE *fp = fopen(argv[optind + 1], "rb");
	static uint32_t code[1 << 18];
	if (!fp)
		die("cannot read the SPIR-V file");
	size_t len = fread(code, 1, sizeof(code), fp);
	fclose(fp);
	VkShaderModuleCreateInfo smi = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
					 .codeSize = len, .pCode = code };
	VkShaderModule module;
	CHECK(vkCreateShaderModule(dev, &smi, NULL, &module));
	VkDescriptorSetLayoutBinding bind[3];
	for (int i = 0; i < 3; i++)
		bind[i] = (VkDescriptorSetLayoutBinding){ .binding = i, .descriptorCount = 1,
			.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT };
	VkDescriptorSetLayoutCreateInfo dsl = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
		.bindingCount = 3, .pBindings = bind };
	VkDescriptorSetLayout set_layout;
	VkPushConstantRange push = { VK_SHADER_STAGE_COMPUTE_BIT, 0, 4 };
	CHECK(vkCreateDescriptorSetLayout(dev, &dsl, NULL, &set_layout));
	VkPipelineLayoutCreateInfo pli = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
		.setLayoutCount = 1, .pSetLayouts = &set_layout, .pushConstantRangeCount = 1, .pPushConstantRanges = &push };
	VkPipelineLayout pl;
	CHECK(vkCreatePipelineLayout(dev, &pli, NULL, &pl));
	VkPipelineShaderStageRequiredSubgroupSizeCreateInfo rss = {
		.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
		.requiredSubgroupSize = 32 };
	VkComputePipelineCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .layout = pl,
		.stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .pNext = &rss,
			   .flags = VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT,
			   .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = module, .pName = "main" } };
	VkPipeline pipe;
	CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpi, NULL, &pipe));
	VkDescriptorPoolSize ps = { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3 };
	VkDescriptorPoolCreateInfo dpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
		.maxSets = 1, .poolSizeCount = 1, .pPoolSizes = &ps };
	VkDescriptorPool pool;
	VkDescriptorSet set;
	CHECK(vkCreateDescriptorPool(dev, &dpi, NULL, &pool));
	VkDescriptorSetAllocateInfo dsa = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
		.descriptorPool = pool, .descriptorSetCount = 1, .pSetLayouts = &set_layout };
	CHECK(vkAllocateDescriptorSets(dev, &dsa, &set));
	for (int i = 0; i < 3; i++) {
		VkDescriptorBufferInfo info = { buf[i], 0, VK_WHOLE_SIZE };
		VkWriteDescriptorSet wr = { .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = set,
			.dstBinding = i, .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
			.pBufferInfo = &info };
		vkUpdateDescriptorSets(dev, 1, &wr, 0, NULL);
	}
	VkCommandPoolCreateInfo cpci = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
		.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = family };
	VkCommandPool cpool;
	VkCommandBuffer cmd;
	VkQueryPoolCreateInfo qpi = { .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
		.queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 2 };
	VkQueryPool queries;
	VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
	VkFence fence;
	CHECK(vkCreateCommandPool(dev, &cpci, NULL, &cpool));
	VkCommandBufferAllocateInfo cba = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
		.commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1 };
	CHECK(vkAllocateCommandBuffers(dev, &cba, &cmd));
	CHECK(vkCreateQueryPool(dev, &qpi, NULL, &queries));
	CHECK(vkCreateFence(dev, &fci, NULL, &fence));

	uint32_t iters = 0;
	double gpu_s = 0, kids = 0, started = wall(), reported = started;
	int warm = 0;
	for (;;) {
		VkCommandBufferBeginInfo begin = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
		VkMemoryBarrier mb = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
			.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT, .dstAccessMask = VK_ACCESS_HOST_READ_BIT };
		VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1,
			.pCommandBuffers = &cmd };
		uint64_t ts[2];
		CHECK(vkBeginCommandBuffer(cmd, &begin));
		vkCmdResetQueryPool(cmd, queries, 0, 2);
		vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
		vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &set, 0, NULL);
		vkCmdPushConstants(cmd, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 4, &iters);
		vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, queries, 0);
		vkCmdDispatch(cmd, walkers, 1, 1);
		vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, queries, 1);
		vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
				     0, 1, &mb, 0, NULL, 0, NULL);
		CHECK(vkEndCommandBuffer(cmd));
		CHECK(vkQueueSubmit(queue, 1, &si, fence));
		if (vkWaitForFences(dev, 1, &fence, VK_TRUE, 5000000000ull) != VK_SUCCESS)
			die("submit did not finish in 5 s");
		CHECK(vkResetFences(dev, 1, &fence));
		CHECK(vkGetQueryPoolResults(dev, queries, 0, 2, sizeof(ts), ts, 8,
					    VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
		double ms = (ts[1] - ts[0]) * (double)props.limits.timestampPeriod / 1e6;
		if (!iters) {
			memcpy(shadow, state, state_size);
			for (uint32_t w = 0; w < walkers && w < 64; w++)
				if ((uint32_t)reference(shadow + (size_t)w * WALKER_WORDS) != shadow[(size_t)w * WALKER_WORDS + W_SCORE])
					die("initial scores differ from the CPU reference");
			iters = 1;
			continue;
		}
		if (hit[0]) {
			uint32_t genes[K];
			for (int j = 0; j < K; j++)
				genes[j] = hit[1 + j];
			if (reference(genes))
				die("the reported circuit is wrong");
			printf("after %.1f s\n", wall() - started);
			write_circuit(genes, out);
			return 0;
		}
		if (!warm) {
			if (ms < TARGET_MS / 1.5 && iters < (1u << 24)) {
				iters *= ms < TARGET_MS / 4 ? 4 : 2;
				continue;
			}
			warm = 1;
			continue;
		}
		gpu_s += ms / 1e3;
		kids += 4.0 * walkers * iters;
		if (wall() - reported >= 60) {
			reported = wall();
			memcpy(shadow, state, state_size);
			uint32_t low = UINT32_MAX;
			for (uint32_t w = 0; w < walkers; w++)
				if (shadow[(size_t)w * WALKER_WORDS + W_SCORE] < low)
					low = shadow[(size_t)w * WALKER_WORDS + W_SCORE];
			printf("t=%.0fs children=%.3g (%.3g/s) lowest wrong rows now %u\n",
			       reported - started, kids, kids / gpu_s, low);
		}
		if (wall() - started >= seconds)
			break;
	}
	memcpy(shadow, state, state_size);
	for (uint32_t w = 0; w < walkers && w < 64; w++)
		if ((uint32_t)reference(shadow + (size_t)w * WALKER_WORDS) != shadow[(size_t)w * WALKER_WORDS + W_SCORE])
			die("scores after the search differ from the CPU reference");
	printf("device=\"%s\" walkers=%u iters=%u children=%.4g children/s=%.4g no circuit, check=ok\n",
	       props.deviceName, walkers, iters, kids, gpu_s ? kids / gpu_s : 0);
	vkDeviceWaitIdle(dev);
	return 1;
}
