import re,html,sys,subprocess,os
D='/home/jussi/sources/pequalnp/side-project347_workdir/papers/search/'
for a in sys.argv[1:]:
    y,n=a.split('-')
    f=D+'eccc_abs_%s_%s.html'%(y,n)
    if not os.path.exists(f) or os.path.getsize(f)<1000:
        subprocess.run(['curl','-sSL','-m','60','-A','Mozilla/5.0 research-client','-o',f,'https://eccc.weizmann.ac.il/report/20%s/%s/'%(y,n)])
    t=open(f,errors='replace').read()
    t=re.sub(r'<script.*?</script>|<style.*?</style>','',t,flags=re.S)
    t=html.unescape(re.sub(r'<[^>]+>',' ',t)); t=re.sub(r'\s+',' ',t)
    i=t.find('TR'+y+'-'+n)
    j=t.find('ISSN 1433-8092',i)
    print('#### '+t[i:(j if j>0 else i+3000)][:3200]); print()
