import itertools
reps="e8a8e800e8888000 eac8e880e8c0c000 eaeaea80ea808080 eee8e888eaa0c000 eee8e8a0ee808880 eee8e8a0ee88a000 eee8e8a8ea888888 eee8e8a8eac0c080 eee8e8e0eaa0c000 eee8e8e0eea0a080 eeeaeaa8eac0c800 eeeaeac0ecc8e080 eeeaeee8eee8a888 feeaeac8eee0ea00 feeaeae8eee0ea00 feeaeae8fc88c000 feeaece8eee0e000 feeaeee0eeeac880 feeafce8fce8a888 feeafce8fee8c8c0 feeafce8fee8cc80 feeafeeafeeaa880 feeefae8fea8f080 feeefee0feeaa880 feeefee8feeee8a0 fefefee8feeefa88".split()
perms=list(itertools.permutations(range(6)))
ptab=[[sum(((t>>i)&1)<<p[i] for i in range(6)) for t in range(64)] for p in perms]
def canon(f): return min(sum(((f>>t)&1)<<pt[t] for t in range(64)) for pt in ptab)
def dual(f): return sum((1-((f>>(63-t))&1))<<t for t in range(64))
R=[int(x,16) for x in reps]; S=set(R)
assert all(canon(f)==f for f in R)
pairs=set(); selfd=0
for f in R:
    d=canon(dual(f)); assert d in S, hex(f)
    if d==f: selfd+=1
    pairs.add((min(f,d),max(f,d)))
print('closed under duality; self-dual classes',selfd,'; classes up to duality',len(pairs))
for a,b in sorted(pairs): print('%016x <-> %016x'%(a,b))
