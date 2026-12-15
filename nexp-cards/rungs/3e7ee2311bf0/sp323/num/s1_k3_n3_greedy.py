#!/usr/bin/env python3
"""python3 -I s1_k3_n3_greedy.py [rounds] [seed]. Certified upper bounds for class K3 at n = 3.
Lazy greedy set cover: collect images avoiding the current H from the exhaustive oracle k3_oracle (random search
order), recompute H as a greedy cover of the collected images (point 1 = (1,0,0), (0,1,0), (0,0,1) forced:
WLOG by GL_3(K)), and stop when the oracle certifies that H hits every K3 image. Then delete points while the
oracle still certifies. Prints every certified size."""
import sys, os, subprocess, random, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
n = 3; q = 8; N3 = 1 << (3 * n); POLY = 0xb


def gf_mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= POLY
    return r


M = np.array([[gf_mul(a, b) for b in range(q)] for a in range(q)], dtype=np.int64)


def oracle(H, limit, seed):
    p = subprocess.run([os.path.join(HERE, "k3_oracle"), str(n), str(limit), str(seed)],
                       input=" ".join(map(str, H)) + "\n", capture_output=True, text=True, check=True)
    out = []
    for line in p.stdout.splitlines():
        if line.startswith("AVOID"):
            w = list(map(int, line.split()[1:])); out.append((w[:n], w[n], w[n + 1], w[n + 2]))
    return out


def image_points(cols, r1, r2, r3):
    m = q - 1; v = np.arange(1, N3)
    def dot(r):
        return M[r & m, v & m] ^ M[(r >> n) & m, (v >> n) & m] ^ M[r >> (2 * n), v >> (2 * n)]
    Bt = np.zeros(q, dtype=np.int64)
    for x in range(q):
        for i in range(n):
            if x >> i & 1: Bt[x] ^= cols[i]
    Bi = np.zeros(q, dtype=np.int64); Bi[Bt] = np.arange(q)
    X, Y, Z = dot(r1), dot(r2), dot(r3)
    return set(v[Z == Bt[Bi[X] & Bi[Y]]].tolist())


def greedy(cons, forced, rng):
    H = set(forced); left = [c for c in cons if not (c & H)]
    while left:
        cnt = {}
        for c in left:
            for p in c: cnt[p] = cnt.get(p, 0) + 1
        best = max(cnt.values()); p = rng.choice([x for x, k in cnt.items() if k == best])
        H.add(p); left = [c for c in left if p not in c]
    # drop redundant points (with respect to the collected images)
    for p in sorted(H - set(forced), key=lambda _: rng.random()):
        if all(c & (H - {p}) for c in cons): H.discard(p)
    return H


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 400; rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    forced = [1, 1 << n, 1 << (2 * n)]; cons = []; H = set(forced); t0 = time.time(); bestsize = None
    for r in range(rounds):
        found = oracle(sorted(H), 40, rng.randrange(10 ** 6))
        if not found:
            print("round %d: CERTIFIED |H| = %d (%d images collected, %.0fs)" % (r, len(H), len(cons), time.time() - t0), flush=True)
            # try deleting points one at a time
            for p in sorted(H, key=lambda _: rng.random()):
                T = sorted(H - {p})
                if not oracle(T, 1, 0): H.discard(p); print("  deletion -> certified %d" % len(H), flush=True)
            bestsize = len(H); break
        for f in found: cons.append(image_points(*f))
        H = greedy(cons, forced, rng)
        if r % 10 == 0: print("round %d: %d images, greedy |H| = %d (%.0fs)" % (r, len(cons), len(H), time.time() - t0), flush=True)
    m = q - 1
    if bestsize:
        print("K3 n=3 certified hitting set, %d points:" % bestsize,
              " ".join("(%d,%d,%d)" % (v & m, (v >> n) & m, v >> (2 * n)) for v in sorted(H)))


if __name__ == "__main__":
    main()
