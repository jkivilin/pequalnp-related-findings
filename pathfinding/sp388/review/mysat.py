# Independent SAT check: level one-hot depth encoding (or pure topological order for D=0 meaning unbounded).
import json, sys, time, multiprocessing as mp
from pysat.solvers import Solver
FULL=0xFFFF
LIT=[]
for i in range(4):
    p=sum(1<<r for r in range(16) if r>>i&1); LIT+=[p,FULL^p]
def enc(table,s,D):
    n=[0]
    def nv(): n[0]+=1; return n[0]
    A=[nv() for g in range(s)]
    SEL=[[nv() for w in range(8+g)] for g in range(s)]
    V=[[nv() for r in range(16)] for g in range(s)]
    LV=[[nv() for l in range(D)] for g in range(s)] if D else None
    cl=[]
    if D:
        for g in range(s):
            cl.append(LV[g][:])
            for i in range(D):
                for j in range(i+1,D): cl.append([-LV[g][i],-LV[g][j]])
            for h in range(g):
                sw=SEL[g][8+h]
                for l in range(D):
                    cl.append([-sw,-LV[g][l]]+[LV[h][k] for k in range(l)])
    for g in range(s):
        a=A[g]
        for r in range(16):
            v=V[g][r]
            # AND: v -> each selected input true; OR: v <- any selected input true
            wa=[-a,v]; wo=[a,-v]
            for w in range(8):
                x=SEL[g][w]
                if LIT[w]>>r&1: cl.append([a,-x,v]); wo.append(x)
                else: cl.append([-a,-x,-v]); wa.append(x)
            for h in range(g):
                x=SEL[g][8+h]; u=V[h][r]
                cl.append([-a,-x,u,-v]); cl.append([a,-x,-u,v])
                k=nv(); cl+= [[-k,x],[-k,-u]]; wa.append(k)   # selected and false
                m=nv(); cl+= [[-m,x],[-m,u]]; wo.append(m)   # selected and true
            cl.append(wa); cl.append(wo)
    for r in range(16):
        cl.append([V[s-1][r] if table>>r&1 else -V[s-1][r]])
    return n[0],cl
def solve(table,s,D,name):
    if s<=0: return s==0 and table in LIT
    nv,cl=enc(table,s,D)
    with Solver(name=name,bootstrap_with=cl) as S: return S.solve()
def job(x):
    t,D,size=x; t0=time.time()
    sat=solve(t,size,D,"glucose4"); uns=not solve(t,size-1,D,"glucose4") if size>=1 else True
    return {"rep":t,"D":D,"size":size,"sat_at":sat,"unsat_below":uns,"sec":round(time.time()-t0,1)}
if __name__=="__main__":
    recs=[json.loads(l) for l in open(sys.argv[1])]
    S={(r["rep"],r["D"]):r["size"] for r in recs}
    skip=set(int(x,16) for x in sys.argv[3].split(",")) if len(sys.argv)>3 else set()
    jobs=[]
    for (t,D),sz in S.items():
        if D==3 and t not in skip: jobs.append((t,3,sz)); jobs.append((t,0,sz))  # D=0: unbounded; expect same as D=3
    jobs.sort(key=lambda j:j[2])
    with mp.Pool(14) as p, open(sys.argv[2],"w") as f:
        for r in p.imap_unordered(job,jobs):
            f.write(json.dumps(r)+"\n"); f.flush()
