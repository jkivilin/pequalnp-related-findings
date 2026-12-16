#!/usr/bin/env python3
# Tests of two lemmas for sets T in F2^d (points as ints), from the raw definition of a product triple
# (independent forms a,b,c with c = ab on T).  Usage: python3 -I lemmas.py
import itertools, random
par=lambda x: bin(x).count("1")&1
def has_triple(d,T):
    for a in range(1,1<<d):
        va=[par(a&t) for t in T]
        for b in range(a+1,1<<d):
            vb=[par(b&t) for t in T]; pr=[x&y for x,y in zip(va,vb)]
            for c in range(1,1<<d):
                if c==a or c==b or c==a^b: continue
                if all(par(c&t)==p for t,p in zip(T,pr)): return True
    return False
def rank(vs):
    piv={}
    for v in vs:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; break
    return len(piv)
# ---- (P) projection: V = span of the last r coordinates after a random change of basis is modelled by
# choosing r independent forms' common kernel complement; simpler: V = span(V_gens); pi = reduction modulo V.
def project(d,T,gens):
    # returns (d', T') : image of T \ V in F2^d / V, as ints in a d'-dim coordinate system
    piv={}
    for v in gens:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; break
    hs=sorted(piv,reverse=True)
    def red(t):
        for h in hs:
            if (t>>h)&1: t^=piv[h]
        return t
    free=[i for i in range(d) if i not in piv]
    out=set()
    for t in T:
        r=red(t)
        if r==0: continue
        out.add(sum(((r>>i)&1)<<k for k,i in enumerate(free)))
    return len(free),sorted(out)
rng=random.Random(5); ok=True
exact={4:[1,2,4,8,15],5:[1,2,4,8,16,3,5,30],6:[1,2,4,8,16,32,3,28,45,54]}
tests=0
for d,T in exact.items():
    for _ in range(40 if d<6 else 12):
        r=rng.randrange(1,3)
        gens=rng.sample(range(1,1<<d),r)
        d2,T2=project(d,T,gens)
        if d2<3: continue
        tests+=1
        if has_triple(d2,T2): ok=False; print("PROJECTION FAILS",d,T,gens)
print("(P) projection of sets with no product triple: %d tests, all without a triple: %s"%(tests,ok))
# random spanning triple-free sets at d = 5 (found by rejection), then projections
found=0; tries=0
while found<25 and tries<4000:
    tries+=1; T=[1,2,4,8,16]+rng.sample([x for x in range(1,32) if bin(x).count("1")>1],rng.randrange(3,6))
    if has_triple(5,T): continue
    found+=1
    for _ in range(6):
        gens=rng.sample(range(1,32),rng.randrange(1,3)); d2,T2=project(5,T,gens)
        if d2>=3 and has_triple(d2,T2): ok=False; print("PROJECTION FAILS",T,gens)
print("(P) on %d random sets at d = 5 with no triple: %s"%(found,ok))
# ---- (E) extension: T' = T x 0 + (0,1) + {(r,1): r in R}.  Criterion: T' has no product triple iff T has none
# and for every pair of independent forms a, b that is disjoint on T (ab = 0 on T) or nested on T (ab = a on T),
# some r in R has (a(r), b(r)) != (0,0).
def criterion(d,T,R):
    for a in range(1,1<<d):
        va=[par(a&t) for t in T]
        for b in range(1,1<<d):
            if b==a: continue
            vb=[par(b&t) for t in T]; pr=[x&y for x,y in zip(va,vb)]
            if (not any(pr)) or pr==va:
                if all(par(a&r)==0 and par(b&r)==0 for r in R): return False
    return True
def extend(d,T,R): return d+1, T+[1<<d]+[r|(1<<d) for r in R]
agree=0; tot=0
# spanning T only: for T = [1,2,3] in F2^3 (rank 2) the criterion is false (37 of 80 random R disagree)
for d,T in [(3,[1,2,4,3]),(4,[1,2,4,8,15]),(4,[1,2,4,8,3,5,14]),(4,[1,2,4,8,3,12,6]),(4,[1,2,4,8,7,11,13,14])]:
    if has_triple(d,T) or rank(T)<d: continue
    for _ in range(60):
        R=rng.sample(range(1,1<<d),rng.randrange(0,4))
        d2,T2=extend(d,T,R); tot+=1
        agree+=(criterion(d,T,R)==(not has_triple(d2,T2)))
print("(E) criterion against the definition: %d of %d agree"%(agree,tot)); ok&=(agree==tot)
# least |R| for the exact minimal examples
for d,T in exact.items():
    if d>5: break
    best=None
    for m in range(0,5):
        for R in itertools.combinations(range(1,1<<d),m):
            if criterion(d,T,list(R)): best=(m,R); break
        if best: break
    print("d=%d N=%d: least |R| = %s, so an extension to d+1 with %s points (N0(%d) is %d)"%(d,len(T),best[0],len(T)+1+best[0],d+1,{5:8,6:10}[d+1]))
print("ALL PASS" if ok else "SOME FAIL")
