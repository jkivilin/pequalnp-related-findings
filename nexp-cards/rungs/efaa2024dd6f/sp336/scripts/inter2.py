#!/usr/bin/env python3
# Intersecting-code search for one (k, n), self-contained: python3 -I inter2.py K N SEED ITERS RESTARTS
import sys, random
def words(cols,k):
    W=[0]*(1<<k)
    for j,c in enumerate(cols):
        for m in range(1,1<<k):
            if bin(m&c).count("1")&1: W[m]|=1<<j
    return W
def bad(W):
    n=0; L=len(W)
    for a in range(1,L):
        wa=W[a]
        if wa==0: return 10**9
        for b in range(a+1,L):
            if wa&W[b]==0: n+=1
    return n
k,n,seed,iters,rest=map(int,sys.argv[1:6]); rng=random.Random(seed)
for r in range(rest):
    cols=[rng.randrange(1,1<<k) for _ in range(n)]; cur=bad(words(cols,k))
    for it in range(iters):
        if cur==0: break
        j=rng.randrange(n); old=cols[j]; cols[j]=rng.randrange(1,1<<k); new=bad(words(cols,k))
        if new<=cur: cur=new
        else: cols[j]=old
    print("k=%d n=%d restart %d: best bad pairs %d %s"%(k,n,r,cur,cols if cur==0 else ""),flush=True)
    if cur==0: break
