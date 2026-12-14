"""Real degree-D closure (original variables) on a t-model-stuck instance.
U given in the tsys block coordinates (value triples of b1,b2,b3 with b1=q+r+s, b2=q+s, b3=q+r)."""
import sys, functools, time
import f2, closure as cl
from xl import closure_D
import tsys

B = [0b111, 0b101, 0b011]  # b1,b2,b3 in (q, xz+z, yz+z) coordinates (bit0 = q)

def W_from_U(U, n):
    d = len(U)
    eqs = [sum(U[k][i] << (3 * i) for i in range(n)) for k in range(d)]  # dot product in c-coordinates
    cs = f2.nullspace(eqs, 3 * n)
    out = []
    for c in cs:
        v = 0
        for i in range(n):
            for a in range(3):
                if (c >> (3 * i + a)) & 1:
                    v ^= B[a] << (3 * i)
        out.append(v)
    return out

if __name__ == "__main__":
    which = sys.argv[1]; Dmax = int(sys.argv[2])
    cases = {
        "n3": (3, [[1, 2, 6], [5, 4, 1]]),
        "n6": (6, [[0, 6, 1, 5, 7, 5], [1, 6, 6, 7, 1, 1], [0, 3, 1, 6, 7, 1], [0, 5, 7, 5, 0, 5], [6, 1, 2, 1, 7, 0]]),
        "n7": (7, [[6, 7, 2, 3, 7, 6, 5], [7, 5, 0, 2, 7, 6, 0], [2, 5, 6, 4, 3, 0, 6], [2, 2, 3, 7, 3, 2, 2], [7, 2, 0, 0, 7, 2, 3]]),
    }
    n, U = cases[which]
    assert tsys.is_valid(U, n, len(U)), "not valid"
    print("t-model left:", tsys.linearize(U, n, len(U)))
    N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
    key = W_from_U(U, n)
    W = [functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(3 * n) if (v >> k) & 1], 0) for v in key]
    print("n", n, "dimW", len(W), flush=True)
    for D in range(3, Dmax + 1):
        t0 = time.time()
        r = len(closure_D(W, D, n, nm, 3 * n))
        print("D", D, "closure dim", r, "of", 3 * n, f"({time.time() - t0:.0f}s)", flush=True)
        if r == 3 * n:
            break
