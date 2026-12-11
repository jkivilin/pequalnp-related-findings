import itertools, numpy as np
from scipy.optimize import linprog
pts=list(itertools.product((0,1),repeat=4))
mons=[S for d in range(3) for S in itertools.combinations(range(4),d)]
A=np.array([[1 if all(x[i] for i in S) else 0 for x in pts] for S in mons])
b0=np.array([1 if (sum(x)==1 or sum(x)==4) else 0 for x in pts])
m=A@b0
# exhaustive Boolean fibre
cnt=0
for bits in range(1<<16):
    b=np.array([(bits>>i)&1 for i in range(16)])
    if np.array_equal(A@b,m): cnt+=1
print('Boolean fibre size',cnt)
# LP: maximize sum over b0=0 of y minus over b0=1 (distance from b0)
c=np.where(b0==1,1.0,-1.0)
r=linprog(c,A_eq=A,b_eq=m,bounds=(0,1),method='highs')
print('LP min of sum (y on ones) - (y on zeros):',r.fun,' b0 value:',b0.sum())
print('LP point differs from b0:', np.abs(r.x-b0).max())
