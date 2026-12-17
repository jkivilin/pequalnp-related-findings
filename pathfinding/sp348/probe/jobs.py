"""Writes the job list: band f a 1, band f (a+1) 1, band f a 2 and f itself, for a few monotone f."""
import itertools, random
def table(n, fn): return sum(fn(tuple((t >> i) & 1 for i in range(n))) << t for t in range(1 << n))
def upclose(n, mins):
    return lambda x: int(any(all(x[i] for i in m) for m in mins))
def band(n, fn, a, w):
    def g(x):
        k = sum(x)
        return 0 if k < a else 1 if k >= a + w else fn(x)
    return g
E = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
tri = [[E.index(e) for e in itertools.combinations(T, 2)] for T in itertools.combinations(range(4), 3)]
pm = [[0,5],[1,4],[2,3]]
path2 = [[i,j] for i in range(6) for j in range(i+1,6) if set(E[i]) & set(E[j])]
fs = {"tri6": (6, upclose(6, tri)), "pm6": (6, upclose(6, pm)), "adj6": (6, upclose(6, path2))}
rng = random.Random(348)
C5 = [[i, (i + 1) % 5] for i in range(5)]
fs["adjc5"] = (5, upclose(5, C5))
fs["pair5"] = (5, upclose(5, [[0, 1], [2, 3]]))
fs["mix5"] = (5, upclose(5, [[0, 1, 2], [2, 3], [3, 4], [0, 4]]))
for r in range(7):
    n = 5
    mins = [sorted(rng.sample(range(n), rng.choice([2, 2, 3]))) for _ in range(rng.randint(3, 5))]
    fs[f"rnd5_{r}"] = (n, upclose(n, mins))
seen = set()
for name, (n, fn) in fs.items():
    print(n, format(table(n, fn), "x"), f"{name}_full")
    for a in range(1, n):
        for w in (1, 2):
            if a + w - 1 <= n:
                t = table(n, band(n, fn, a, w))
                print(n, format(t, "x"), f"{name}_a{a}_w{w}")
