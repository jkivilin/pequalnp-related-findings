import re,html,sys
t=open(sys.argv[1],errors='replace').read()
t=re.sub(r'<script.*?</script>|<style.*?</style>','',t,flags=re.S)
# split on report anchors
parts=re.split(r'(?=<a[^>]+href="/report/\d{4}/\d+/?")',t)
seen=set()
for p in parts:
    m=re.match(r'<a[^>]+href="/report/(\d{4})/(\d+)/?"',p)
    if not m: continue
    key=m.group(1)[2:]+'-'+m.group(2)
    txt=html.unescape(re.sub(r'<[^>]+>',' ',p)); txt=re.sub(r'\s+',' ',txt).strip()
    if key in seen: 
        continue
    seen.add(key)
    print('TR'+key+' | '+txt[:int(sys.argv[2]) if len(sys.argv)>2 else 300])
