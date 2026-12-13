#!/usr/bin/env python3
"""Side project 248 (mine): cross-check of the block-symmetric LP reduction in d_theorem*.py against the direct
word-cover LP over all words and all class points (3x3 threshold toy, b <= 5), plus the best adaptive tree by
recursion over the vertex rules.  Float (HiGHS)."""
import itertools, math
import numpy as np
from scipy.optimize import linprog
probs=[1/64,17/64,38/64,8/64]; q=[1.0,63/64,46/64,8/64]; mu=117/64; c=[0,.137,1.55,3.0]
for b in (2,3,4,5):
    words=[w for w in itertools.product(range(4),repeat=b) if sum(c[i] for i in w)<=b+1e-12]
    pts=list(itertools.product(range(1,4),repeat=b))
    A=np.array([[1.0 if all(x[k]>=w[k] for k in range(b)) else 0.0 for w in words] for x in pts])
    rhs=np.array([math.prod(x) for x in pts],dtype=float)
    cost=np.array([math.prod(q[i] for i in w) for w in words])
    r=linprog(cost,A_ub=-A,b_ub=-rhs,bounds=(0,None),method="highs")
    # tree DP by brute recursion over vertex rules
    verts=[]
    feas=lambda a: all(a[0]+sum(a[1:r+1])>=r for r in (1,2,3))
    for a in itertools.product(range(4),repeat=4):
        if feas(a) and all(not feas(a[:i]+(a[i]-1,)+a[i+1:]) for i in range(4) if a[i]>0): verts.append(a)
    from functools import lru_cache
    @lru_cache(None)
    def V(k,beta):
        if beta < -1e-9: return math.inf
        if k==0: return 1.0
        best=math.inf
        for a in verts:
            s=sum(a[i]*q[i]/mu*V(k-1,round(beta-c[i],3)) for i in range(4) if a[i])
            best=min(best,s)
        return best
    print(b, "direct LP", r.fun/mu**b, "tree", V(b,float(b)), len(words), len(pts))
    if b==3:
        x=r.x; 
        for w,v in zip(words,x):
            if v>1e-9: print("   ",w, v*math.prod(q[i] for i in w)/mu**b)
