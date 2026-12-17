import sys,urllib.request,re,html
ids=','.join(sys.argv[2:]); L=int(sys.argv[1])
req=urllib.request.Request('https://export.arxiv.org/api/query?max_results=50&id_list='+ids,headers={'User-Agent':'research-client/1.0'})
t=urllib.request.urlopen(req,timeout=60).read().decode('utf8','replace')
for e in re.findall(r'<entry>(.*?)</entry>',t,flags=re.S):
    g=lambda p: re.sub(r'\s+',' ',html.unescape(re.search(p,e,flags=re.S).group(1)))
    c=re.search(r'<arxiv:comment[^>]*>(.*?)</arxiv:comment>',e,flags=re.S)
    print('##',g(r'<id>.*?abs/(.*?)</id>'),'|',g(r'<published>(.*?)T'),'|',g(r'<title>(.*?)</title>'),'|',', '.join(re.findall(r'<name>(.*?)</name>',e)[:8]),'| comment:',re.sub(r'\s+',' ',c.group(1))[:200] if c else '-')
    print(g(r'<summary>(.*?)</summary>')[:L]); print()
