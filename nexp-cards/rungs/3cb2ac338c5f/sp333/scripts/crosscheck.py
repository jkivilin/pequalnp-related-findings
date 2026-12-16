"""Cross-check pcount C binaries against gf.py on random bases."""
import sys, os, random, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, classes, independent
here = os.path.dirname(os.path.abspath(__file__))
rng = random.Random(1)
for n in (4, 6, 8):
    poly = IRRED[n]
    for t in range(15 if n < 8 else 4):
        while True:
            B = [rng.randrange(1, 1 << n) for _ in range(n)]
            if independent(B):
                break
        P = max(len(c) for c in classes(B, n, poly))
        out = subprocess.run([os.path.join(here, f"pcount{n}"), "eval"] + [str(b) for b in B],
                             capture_output=True, text=True).stdout
        Pc = int(out.split()[0][2:])
        assert P == Pc, (n, B, P, Pc)
    print("n", n, "ok")
