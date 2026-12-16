#!/usr/bin/env python3
# Independent check of the larger examples: a spanning T has a product triple iff its evaluation code has
# three pairwise disjoint nonzero codewords (equivalence proved by hand, tested against the raw definition in
# verify.py).  Here: explicit T for d = 7..10 and 12; each must span and have no such triple.
# Usage: python3 -I verify2.py
par=lambda x: bin(x).count("1")&1
def words(d,T): return [sum(par(m&t)<<j for j,t in enumerate(T)) for m in range(1,1<<d)]
def rank(T):
    piv={}
    for v in T:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; break
    return len(piv)
def no_triple(d,T):
    assert len(set(T))==len(T) and 0 not in T and rank(T)==d
    W=words(d,T); assert 0 not in W
    for i,u in enumerate(W):
        for v in W[i+1:]:
            if u&v: continue
            uv=u|v
            for w in W:
                if w&uv==0: return False
    return True
def intersecting(k,cols):
    W=words(k,cols)
    return 0 not in W and all(u&v for i,u in enumerate(W) for v in W[i+1:])
basis=lambda d:[1<<i for i in range(d)]
E={7:[3,29,46,116,79], 8:[94,57,238,182,195,253], 9:[207,119,27,226,350,156,360,291,397],
   10:[368,830,487,751,595,216,178,837,858,155]}
ok=True
for d,e in E.items():
    T=basis(d)+e; r=no_triple(d,T); ok&=r
    print("d=%d N=%d (floor(5d/2)=%d): spans, no three pairwise disjoint nonzero codewords: %s"%(d,len(T),5*d//2,r))
I={2:[1,3,2],3:[3,5,2,1,4,6],4:[7,15,12,6,13,1,2,8,4],5:[27,10,7,30,19,16,8,9,31,11,21,25,15],
   6:[16,29,42,1,52,34,58,61,5,20,56,22,15,28,27]}
for k,c in I.items():
    r=intersecting(k,c); ok&=r; print("intersecting [%d,%d] code: %s"%(len(c),k,r))
# two-block example at d = 12: two copies of the intersecting [15,6] code on disjoint coordinates
T=[c for c in I[6]]+[c<<6 for c in I[6]]; r=no_triple(12,T); ok&=r
print("d=12 N=%d (floor(5d/2)=30) two-block: %s"%(len(T),r))
print("ALL PASS" if ok else "SOME FAIL")
