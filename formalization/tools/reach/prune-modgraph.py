import os,re,sys,json
root=sys.argv[1]  # formalization dir
mods={}
for d,_,fs in os.walk(os.path.join(root,'lemmas')):
  for f in fs:
    if f.endswith('.lean'):
      p=os.path.join(d,f); m=os.path.relpath(p,root)[:-5].replace('/','.')
      imps=[]
      for line in open(p,encoding='utf8'):
        s=line.strip()
        if s.startswith('import '): imps+=s.split()[1:]
        elif s.startswith('public import '): imps+=s.split()[2:]
        elif s=='' or s.startswith('--') or s.startswith('module') or s.startswith('prelude'): continue
        elif s.startswith('/-'): continue
        else: break
      mods[m]=imps
json.dump(mods,open(sys.argv[2],'w'))
imported=set(i for v in mods.values() for i in v)
tops=sorted(m for m in mods if m not in imported)
open(sys.argv[3],'w').write('\n'.join(tops)+'\n')
print(len(mods),'modules',len(tops),'tops')
