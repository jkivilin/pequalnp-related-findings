# Independent depth<=2: min over DNF/CNF of 1 + #prime implicants with >=2 literals in a min cover
# where single-literal primes are free; special: f literal ->0, f single cube/clause/OR-of-lits/AND-of-lits ->1.
import itertools, sys
import numpy as np
FULL=0xFFFF
def lit(i,pos):
    p=sum(1<<r for r in range(16) if (r>>i&1)==pos)
    return p
cubes=[]  # (mask, nlits)
for ch in itertools.product((None,0,1),repeat=4):
    m=FULL; k=0
    for i,c in enumerate(ch):
        if c is not None: m&=lit(i,c); k+=1
    cubes.append((m,k))
def dnfcost(f):
    imps=[(m,k) for m,k in cubes if m & ~f & FULL==0]
    primes=[(m,k) for m,k in imps if not any(m2!=m and m2&m==m for m2,_ in imps)]
    if any(k==0 for _,k in primes): return None  # constant 1
    free=0
    paid=[]
    for m,k in primes:
        if k==1: free|=m
        else: paid.append(m)
    rest=f & ~free
    # min cover of rest by paid, iterative deepening with branching on a minterm
    best=[None]
    def rec(unc,budget):
        if unc==0: return True
        if budget==0: return False
        r=(unc & -unc)
        for m in paid:
            if m&r and rec(unc & ~m,budget-1): return True
        return False
    b=0
    while not rec(rest,b): b+=1
    return b, (len(paid)>0 or True)
lits=set(lit(i,p) for i in range(4) for p in (0,1))
cubeset=set(m for m,k in cubes if k>=1)
out=np.full(65536,255,dtype=np.uint8)
for f in range(1,FULL):
    if f in lits: out[f]=0; continue
    g=FULL^f
    if f in cubeset or g in cubeset: out[f]=1; continue
    a=dnfcost(f)[0]; b=dnfcost(g)[0]
    if a==0 or b==0: out[f]=1; continue
    out[f]=1+min(a,b)
d=np.load(sys.argv[1])
diff=[f for f in range(1,FULL) if out[f]!=d[f]]
print("diffs",len(diff),[hex(x) for x in diff[:10]])
import collections
print(sorted(collections.Counter(out[1:FULL].tolist()).items()))
for t in (0x6996,0xe8e8,0xfee8,0xe880,0x1668,0x9696,0x7888):print(hex(t),out[t])
