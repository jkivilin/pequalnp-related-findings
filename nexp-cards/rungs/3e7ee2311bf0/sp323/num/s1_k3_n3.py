#!/usr/bin/env python3
"""python3 -I s1_k3_n3.py [passes] [seed]. Upper bound for class K3 at n = 3, certified by the exhaustive oracle
k3_oracle (built from k3_oracle.c here). Start from the affine K-plane {(1, s, t)} (64 points, hits every K3
image), delete points in random order while the oracle still certifies that every K3 image is hit; repeat
with swaps (delete two, add one) for the given number of passes. Prints the smallest certified set."""
import sys, os, subprocess, random, time

HERE = os.path.dirname(os.path.abspath(__file__))
n = 3; q = 8


def hits_all(H):
    p = subprocess.run([os.path.join(HERE, "k3_oracle"), str(n), "1"], input=" ".join(map(str, H)) + "\n",
                       capture_output=True, text=True, check=True)
    return "DONE 0" in p.stdout


def main():
    passes = int(sys.argv[1]) if len(sys.argv) > 1 else 2; rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
    H = [1 | (s << n) | (t << (2 * n)) for s in range(q) for t in range(q)]
    assert hits_all(H); t0 = time.time()
    order = H[:]; rng.shuffle(order)
    for v in order:
        T = [x for x in H if x != v]
        if hits_all(T): H = T
    print("greedy deletion: %d points (%.0fs)" % (len(H), time.time() - t0), flush=True)
    allpts = list(range(1, 1 << (3 * n)))
    for p in range(passes):
        improved = False
        for _ in range(200):
            a, b = rng.sample(H, 2); c = rng.choice(allpts)
            T = [x for x in H if x not in (a, b)] + ([c] if c not in H else [])
            if len(T) < len(H) and hits_all(T):
                H = T; improved = True
                print("  swap -> %d points (%.0fs)" % (len(H), time.time() - t0), flush=True)
        if not improved: break
    m = q - 1
    print("K3 n=3: certified hitting set of %d points:" % len(H),
          " ".join("(%d,%d,%d)" % (v & m, (v >> n) & m, v >> (2 * n)) for v in sorted(H)))


if __name__ == "__main__":
    main()
