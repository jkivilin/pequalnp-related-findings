import json, itertools, collections, importlib.util
spec = importlib.util.spec_from_file_location("join", "../tools/join.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
j = json.load(open('../out/join.json'))
A = {int(k): v['andor'] for k, v in j.items()}; A[0] = 0; A[0xFFFF] = 0
# npn map via orbit expansion
cls = {}
for t in range(65536):
    if t in cls: continue
    c = m.npn(t)
    # expand orbit
    orb = set()
    for mask in range(16):
        u = t
        for i in range(4):
            if mask >> i & 1: u = m.negin(u, i)
        for v in (u, 0xFFFF ^ u):
            for p in m.PERMS: orb.add(m.permute(v, p))
    for u in orb: cls[u] = c
print('classes', len(set(cls.values())))
E = set()
for t in range(65536):
    for r in range(16):
        a, b = cls[t], cls[t ^ (1 << r)]
        if a != b: E.add((min(a, b), max(a, b)))
print('edges (distinct classes)', len(E))
CA = {c: A[c] for c in set(cls.values())}
print('0x0180 A =', CA[cls[0x0180]], ' 0x0001 A =', CA[cls[1]])
top = sorted(c for c in CA if CA[c] == 10)
print('A=10 classes', [hex(c) for c in top])
cands = sorted(c for c in CA if CA[c] >= 9)
for excl in itertools.combinations(top, 2):
    EE = [e for e in E if e[0] not in excl and e[1] not in excl]
    h = collections.Counter(abs(CA[a] - CA[b]) for a, b in EE)
    print([hex(x) for x in excl], len(EE), sorted(h.items()))
h = collections.Counter(abs(CA[a] - CA[b]) for a, b in E); print('all', len(E), sorted(h.items()))
