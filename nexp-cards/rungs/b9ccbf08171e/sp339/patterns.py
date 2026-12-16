#!/usr/bin/env python3
# Label patterns of a nonzero basis quadruple.  Vertices 0..3, six edges; the label of an edge is a vector
# of prime exponents.  Necessary conditions (334): (A) the six labels are pairwise non-dividing;
# (T) in every triangle each label divides the lcm of the other two, i.e. for each prime the maximum
# exponent on the triangle is attained at least twice.
# For one prime, only the order pattern of the six exponents matters, and an exponent function with (T) on
# four points takes at most 3 distinct values, so values 0..2 cover all cases.
# Usage: python3 -I patterns.py
import itertools
V=range(4); E=list(itertools.combinations(V,2)); TRI=list(itertools.combinations(V,3))
idx={e:i for i,e in enumerate(E)}
def ultra(f):
    for a,b,c in TRI:
        x=sorted((f[idx[(a,b)]],f[idx[(a,c)]],f[idx[(b,c)]]))
        if x[1]!=x[2]: return False
    return True
U=[f for f in itertools.product(range(3),repeat=6) if ultra(f)]
# check the claim "at most 3 distinct values" by enumerating with values 0..5 as well
U6=[f for f in itertools.product(range(6),repeat=6) if ultra(f)]
print("one prime: %d exponent patterns with values 0..2; max number of distinct values among patterns with values 0..5: %d"%(len(U),max(len(set(f)) for f in U6)))
def antichain(fs):
    lab=[tuple(f[i] for f in fs) for i in range(6)]
    for i in range(6):
        for j in range(6):
            if i!=j and all(x<=y for x,y in zip(lab[i],lab[j])): return False
    return True
for P in (1,2,3):
    n=sum(1 for fs in itertools.product(U,repeat=P) if antichain(fs))
    print("%d prime(s): %d label patterns satisfying (A) and (T)"%(P,n))
# four primes: existence and an example (not an exhaustive count)
ex=None; cnt=0
for fs in itertools.product(U,repeat=4):
    if all(max(f)<=1 for f in fs) and antichain(fs):
        cnt+=1
        if ex is None: ex=fs
print("4 primes, exponents 0/1 only: %d patterns; example edge labels:"%cnt,[tuple(f[i] for f in ex) for i in range(6)] if ex else None)
