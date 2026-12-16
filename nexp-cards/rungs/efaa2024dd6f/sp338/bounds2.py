#!/usr/bin/env python3
# Elementary necessary conditions for a spanning T in F2^d with N points and no product triple
# (code C = [N, d], no three pairwise disjoint nonzero words), w = least weight of C:
#   (1) Griesmer and Hamming (sphere-packing) bounds for [N, d, w];
#   (2) if w < d: the words disjoint from a least-weight word contain a [N-w, d-w, >= max(w, d-w)] code
#       (pairwise meeting; least weight w' >= w and w + w' >= d): Griesmer and Hamming for it.
# Prints the least N passing these tests, to show how far elementary bounds reach.  python3 -I bounds2.py
from math import comb
G=lambda k,D: sum(-(-D//2**i) for i in range(k))
def hamming_ok(n,k,D):
    t=(D-1)//2
    return (1<<k)*sum(comb(n,i) for i in range(t+1)) <= (1<<n)
def feasible(N,d):
    for w in range(1,N+1):
        if G(d,w)>N: break
        if not hamming_ok(N,d,w): continue
        if w>=d: return w
        n2,k2,D2=N-w,d-w,max(w,d-w)
        if n2>=k2 and G(k2,D2)<=n2 and hamming_ok(n2,k2,D2): return w
    return None
print("   d  least N passing   N/d   floor(5d/2)   witness w")
for d in (7,10,20,50,100,200,400,800):
    N=d
    while feasible(N,d) is None: N+=1
    print("%4d %10d %10.3f %8d %10d"%(d,N,N/d,5*d//2,feasible(N,d)))
