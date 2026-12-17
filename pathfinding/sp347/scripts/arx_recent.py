import sys,importlib.util
s=importlib.util.spec_from_file_location('arx','/home/jussi/sources/pequalnp/side-project347_workdir/scripts/arx.py'); m=importlib.util.module_from_spec(s); s.loader.exec_module(m)
for i,ti,au,pc,sm in m.q(sys.argv[1],n=int(sys.argv[3]),start=sys.argv[2]):
    print(' %s [%s] %s | %s'%(i,pc,ti[:140],', '.join(a.split()[-1] for a in au[:5])))
