import json, collections
import numpy as np
def spearmanr(a,b):
    import numpy as np
    ra=np.argsort(np.argsort(a,kind="stable"));rb=np.argsort(np.argsort(b,kind="stable"))
    return (np.corrcoef(ra,rb)[0,1],)
R=[json.loads(l) for l in open('../out/aigfree.jsonl')]
IN=[0xAAAA,0xCCCC,0xF0F0,0xFF00]; bad=0; n=0
for r in R:
    if not r.get('gates'): continue
    v=list(IN)
    for op,ins in r['gates']:
        v.append(0xFFFF^v[ins[0]] if op=='not' else (v[ins[0]]&v[ins[1]] if op=='and' else v[ins[0]]|v[ins[1]]))
        assert all(i < len(v)-1 for i in ins)
    k=sum(1 for g in r['gates'] if g[0]!='not'); n+=1
    if v[-1]!=r['rep'] or k!=r['andor']: bad+=1
print('records',len(R),'circuits re-evaluated',n,'bad',bad)
j=json.load(open('../out/join.json'))
T=sorted(int(k) for k in j); C=np.array([j[str(t)]['circuit'] for t in T]); A=np.array([j[str(t)]['andor'] for t in T]); L=np.array([j[str(t)]['leaves'] for t in T])
nl=L>1; g=(L-1-A)[nl]
print('gap hist',sorted(collections.Counter(g.tolist()).items()),'mean',round(g.mean(),3),'gap>1',int((g>1).sum()))
print('C-A',sorted(collections.Counter((C-A).tolist()).items()))
print('pearson CL',round(np.corrcoef(C,L)[0,1],3),'AL',round(np.corrcoef(A,L)[0,1],3),'CA',round(np.corrcoef(C,A)[0,1],3),'spearman AL',round(spearmanr(A,L)[0],3))
for name,t in (('parity',0x6996),('ex2of4',0x1668),('xor3',0x9696),('maj3',0xE8E8),('mux',0xE4E4),('0x16e9',0x16e9),('0x02cf',0x02cf)):
    print(name, j[str(t)])
m=nl&(A>0); r=(L-1)[m]/A[m]; print('max ratio',r.max(),'count',int((r==r.max()).sum()))
print('L/C min', min(L[i]/C[i] for i in range(len(T)) if C[i]>0), 'L-C range', (L-C).min(), (L-C).max())
