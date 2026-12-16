#!/usr/bin/env python3
# Search for short binary linear intersecting codes [n,k] (any two nonzero codewords share a coordinate).
# Self-contained; usage: python3 -I inter.py KMAX SEED
import sys, random
def words(cols, k):
    # cols: list of k-bit ints (columns of a generator matrix); word for message m has bit j = parity(m & cols[j])
    W=[0]*(1<<k)
    for j,c in enumerate(cols):
        for m in range(1,1<<k):
            if bin(m&c).count("1")&1: W[m]|=1<<j
    return W
def bad_pairs(W):
    n=0
    L=len(W)
    for a in range(1,L):
        wa=W[a]
        if wa==0: return 10**9
        for b in range(a+1,L):
            if wa&W[b]==0: n+=1
    return n
def search(k,n,rng,iters):
    cols=[rng.randrange(1,1<<k) for _ in range(n)]
    cur=bad_pairs(words(cols,k))
    for it in range(iters):
        if cur==0: return cols
        j=rng.randrange(n); old=cols[j]; cols[j]=rng.randrange(1,1<<k)
        new=bad_pairs(words(cols,k))
        if new<=cur: cur=new
        else: cols[j]=old
    return cols if cur==0 else None
if __name__=="__main__":
    kmax=int(sys.argv[1]); rng=random.Random(int(sys.argv[2]))
    best={1:[1]}
    print("k=1 n=1 cols=[1]")
    for k in range(2,kmax+1):
        found=None
        n=3*k  # start high, go down
        while True:
            c=None
            for tries in range(6):
                c=search(k,n,rng,4000 if k<=5 else 1500)
                if c: break
            if c: found=(n,c); n-=1
            else: break
        print("k=%d n=%d cols=%s"%(k,found[0],found[1]),flush=True)
