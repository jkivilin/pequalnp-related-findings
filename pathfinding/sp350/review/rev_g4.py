import sys, itertools
sys.path.insert(0, sys.argv[1])
import cr_lib
def G(b):
    idx = {}
    for i in range(1,b+1):
        for j in range(1,b+1): idx[(i,j)] = len(idx)
    E = [(idx[(i,k)], idx[(i,k+1)]) for i in range(1,b+1) for k in range(1,b)]
    E += [(idx[(i,j)], idx[(j,i)]) for i in range(1,b+1) for j in range(i+1,b+1)]
    return len(idx), E, idx
for b in (4,):
    nv, E, idx = G(b)
    beta = [0]*nv; beta[idx[(1,1)]] = 1
    for q in (2,3,5,7):
        cr_lib.run(f"G_{b} unit charge at (1,1)", nv, E, beta, q, t1=(q==2))
    # charge on every vertex (all local types with beta=1); sum = 16, use q=3 (16 = 1 mod 3), q=5 (16=1 mod 5)
    for q in (3,5):
        cr_lib.run(f"G_{b} all-ones charge", nv, E, [1]*nv, q, t1=False)
# mutation check: should FAIL
try:
    nv, E, idx = G(4); beta=[0]*nv; beta[idx[(1,1)]]=1
    cr_lib.run("mutated", nv, E, beta, 3, t1=False, mutate=True)
    print("MUTATION NOT CAUGHT")
except AssertionError as e:
    print("mutation caught:", e)
