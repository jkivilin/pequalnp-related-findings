#!/usr/bin/env python3
# Independent check from the raw definition (no basis trick):
# T (list of nonzero points of F2^d, as ints) "has a product triple" iff there are linearly independent
# forms a, b, c with c(t) = a(t) b(t) for all t in T.   Usage: python3 -I verify.py
import itertools, random
par=lambda x: bin(x).count("1")&1
def has_triple(d,T):
    F=range(1,1<<d)
    for a in F:
        va=[par(a&t) for t in T]
        for b in range(a+1,1<<d):
            vb=[par(b&t) for t in T]; prod=[x&y for x,y in zip(va,vb)]
            for c in F:
                if c==a or c==b or c==a^b: continue
                if all(par(c&t)==p for t,p in zip(T,prod)): return (a,b,c)
    return None
def disjoint_triple(d,T):
    W=[sum(par(m&t)<<j for j,t in enumerate(T)) for m in range(1<<d)]
    nz=[w for w in W[1:]]
    if 0 in nz: return "zero word (T does not span)"
    for i,u in enumerate(nz):
        for v in nz[i+1:]:
            if u&v: continue
            uv=u|v
            for w in nz:
                if w&uv==0: return (u,v,w)
    return None
ok=True
ex={3:[1,2,3],  4:[1,2,4,8,15], 5:[1,2,4,8,16,3,5,30], 6:[1,2,4,8,16,32,3,28,45,54]}
for d,T in ex.items():
    r=has_triple(d,T); print("d=%d T=%s (N=%d, 5d/2=%d): product triple %s"%(d,T,len(T),5*d//2,r)); ok&=(r is None)
print("d=3 spanning example [1,2,4,3]:",has_triple(3,[1,2,4,3]),"; disjoint-triple test:",disjoint_triple(3,[1,2,4,3]))
# exhaustive minimality from the definition, d=3 and d=4
for d,target in [(3,3),(4,5)]:
    pts=list(range(1,1<<d)); least=None
    for N in range(1,target+1):
        cnt=sum(1 for T in itertools.combinations(pts,N) if has_triple(d,list(T)) is None)
        print("d=%d: sets of size %d with no product triple: %d"%(d,N,cnt))
        if cnt and least is None: least=N
    ok&=(least==target)
# equivalence check on random spanning sets, d=4,5: product triple <=> three pairwise disjoint nonzero words
rng=random.Random(1); agree=0; tot=0
for d in (4,5):
    for _ in range(150):
        N=rng.randrange(d,2*d+3); T=rng.sample(range(1,1<<d),min(N,(1<<d)-1))
        dt=disjoint_triple(d,T)
        if isinstance(dt,str): continue
        tot+=1; agree+=((has_triple(d,T) is None)==(dt is None))
print("equivalence on random spanning sets: %d of %d agree"%(agree,tot)); ok&=(agree==tot)
# sample: d=5, size 7: every sampled set has a product triple
bad=0
for _ in range(300):
    T=rng.sample(range(1,32),7)
    if has_triple(5,T) is None: bad+=1
print("d=5, 300 random 7-sets with no product triple:",bad); ok&=(bad==0)
print("ALL PASS" if ok else "SOME FAIL")
