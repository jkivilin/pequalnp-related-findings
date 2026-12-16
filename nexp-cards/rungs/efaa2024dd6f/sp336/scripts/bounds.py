#!/usr/bin/env python3
# Lower bound on N0(d) (least size of T in F2^d with no product triple) from the Griesmer bound, and the
# first-moment upper bound 3d-2.  Usage: python3 -I bounds.py
import math
G=lambda k,delta: sum(-(-delta//2**i) for i in range(k))      # Griesmer: length of an [n,k,>=delta] code
def lb_span(d):
    best=None
    for w in range(1,4*d):
        v=G(d,w)
        if w<d: v=max(v, w+G(d-w,max(w,d-w)))
        best=v if best is None else min(best,v)
    return best
exact={3:3,4:5,5:8,6:10,7:12}; found={8:14,9:18,10:20,11:24,12:30}
print(" d  Griesmer-LB  rank(d-1)-LB  N0 exact / best found  floor(5d/2)  3d-2")
ok=True
for d in range(3,13):
    a=lb_span(d); b=G(d-1,d-1); lo=min(a,b); val=exact.get(d,found.get(d))
    ok&=(lo<=val<=3*d-2)
    print("%2d  %6d %12d   %s %-3d %16d %7d"%(d,a,b,"=" if d in exact else "<=",val,5*d//2,3*d-2))
for d in (20,50,100,1000):
    print("d=%d: lower bound %d = %.3f d (2d - log2 d - 3 = %.1f); 5d/2 = %d"%(d,min(lb_span(d),G(d-1,d-1)),min(lb_span(d),G(d-1,d-1))/d,2*d-math.log2(d)-3,5*d//2))
print("ALL PASS" if ok else "SOME FAIL")
