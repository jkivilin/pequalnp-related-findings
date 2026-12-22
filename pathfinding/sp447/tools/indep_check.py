import sys, itertools
sys.argv=['x','4']
import importlib.util
spec=importlib.util.spec_from_file_location("g","grid.py"); g=importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
thr=lambda t,p: len(p)>=t
def val(a,p):
    if a[0]=='Q': return thr(3,p-{a[1]})
    if a[0]=='R': return thr(2,p-{a[1],a[2]})
    if a[0]=='V': return thr(3,p-{a[1],a[2]})
for k in range(4,27):
    best=min((g.grid(k,a) for a in range(2,k//2+1)), key=lambda co: co[0].size())
    c,out=best; n=3*k; ok=True
    for t in itertools.combinations(range(n),3):
        p=set(t); v=[]
        for a in c.nodes:
            v.append(val(a,p) if a[0] in 'QRV' else (v[a[1]] and v[a[2]]) if a[0]=='and' else (v[a[1]] or v[a[2]]))
        if v[out] != (len(p & set(range(k)))<=1): ok=False; break
    # also: gates only and/or with fan-in 2, inputs only Q/R/V with distinct pairs
    assert all(a[0] in ('Q','R','V','and','or') for a in c.nodes)
    assert all(a[1]!=a[2] for a in c.nodes if a[0] in 'RV')
    print(k, c.size(), ok, 2*k-5+k%2)
