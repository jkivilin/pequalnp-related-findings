import sys,urllib.request,urllib.parse,re,html,time,hashlib,os
D='/home/jussi/sources/pequalnp/side-project347_workdir/papers/search/'
def q(query,n=40,start='202501010000'):
    sq='(%s) AND submittedDate:[%s TO 202612312359]'%(query,start)
    url='https://export.arxiv.org/api/query?'+urllib.parse.urlencode({'search_query':sq,'max_results':n,'sortBy':'submittedDate','sortOrder':'descending'})
    f=D+'arx_'+hashlib.md5(url.encode()).hexdigest()[:10]+'.xml'
    if not os.path.exists(f):
        req=urllib.request.Request(url,headers={'User-Agent':'research-client/1.0'})
        open(f,'wb').write(urllib.request.urlopen(req,timeout=60).read()); time.sleep(3)
    t=open(f,errors='replace').read()
    out=[]
    for e in re.findall(r'<entry>(.*?)</entry>',t,flags=re.S):
        i=re.search(r'<id>.*?abs/(.*?)</id>',e).group(1)
        ti=re.sub(r'\s+',' ',html.unescape(re.search(r'<title>(.*?)</title>',e,flags=re.S).group(1)))
        au=re.findall(r'<name>(.*?)</name>',e)
        pc=re.search(r'primary_category[^>]*term="([^"]+)"',e)
        sm=re.sub(r'\s+',' ',html.unescape(re.search(r'<summary>(.*?)</summary>',e,flags=re.S).group(1)))
        out.append((i,ti,au,pc.group(1) if pc else '',sm))
    return out
if __name__=='__main__':
    L=int(os.environ.get('ABS','0'))
    for query in sys.argv[1:]:
        print('== '+query)
        for i,ti,au,pc,sm in q(query):
            print(' %s [%s] %s | %s'%(i,pc,ti[:150],', '.join(a.split()[-1] for a in au[:6])))
            if L: print('     '+sm[:L])
