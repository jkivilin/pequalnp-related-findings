import numpy as np, sys
N=5; R=32; FULL=(1<<R)-1
X=[sum(1<<t for t in range(R) if (t>>i)&1) for i in range(N)]
def close(S):
    l=np.array(sorted(S),dtype=np.uint64)
    out=[l]
    for i in range(len(l)):
        out.append(l[i]&l[i:]); out.append(l[i]|l[i:])
    return np.unique(np.concatenate(out))
DM=[np.array(sorted({0,FULL,*X,*[FULL^x for x in X]}),dtype=np.uint64)]
DM.append(close(set(DM[0].tolist()))); DM.append(close(set(DM[1].tolist())))
print('DM<=0,1,2 sizes',[len(a) for a in DM])
D2=DM[2]; D2s=set(D2.tolist())
def in_next(f,A):
    """is f = g op h with g,h in array A (or in A)?"""
    if f in set(A.tolist()): return True
    B=A[(A|np.uint64(f))==np.uint64(f)]; U=A[(A&np.uint64(f))==np.uint64(f)]
    for g in B:
        need=np.uint64(f)&~g
        if np.any((B&need)==need): return True
    nf=np.uint64(FULL^f)
    for g in U:
        need=nf&g
        if np.any((U&need)==0): return True
    return False
jobs=[l.split() for l in open(sys.argv[1])]
bad=[];big=[]
for tt,orb,md in jobs:
    f=int(tt,16); md=int(md)
    if md-1<=2:
        lvl=DM[md-1]
        ok = int(f) not in set(lvl.tolist())
    elif md-1==3:
        ok = not in_next(f,D2)
    else:
        big.append(tt); continue
    if not ok: bad.append(tt)
print('classes',len(jobs),'D<M found (counterexamples):',bad,'unchecked (M>=5):',big)
D3=close(set(D2.tolist())); print('DM<=3 size',len(D3))
f=int('fee8e880',16)
maj=sum(1<<t for t in range(R) if bin(t).count('1')>=3)
print('fee8e880 is MAJ5:',f==maj)
B=D3[(D3|np.uint64(f))==np.uint64(f)]; U=D3[(D3&np.uint64(f))==np.uint64(f)]
print('below',len(B),'above',len(U))
print('MAJ5 in DM<=4:',in_next(f,D3))
