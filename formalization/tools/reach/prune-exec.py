# usage: exec.py PLAN.json OUT.tsv BATCHFILE   (BATCHFILE: modules to delete, one per line)
import sys,json,re,os,collections,subprocess
Z='/tmp/claude-1000/track-z'; F='/home/kirill/work/ska-scratch/wt/ska-formalization-z/formalization'
plan=json.load(open(sys.argv[1]))
rows=[l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
batch=[l.strip() for l in open(sys.argv[3]) if l.strip()]
def path(m): return F+'/'+m.replace('.','/')+'.lean'
def scan():
  mods={}
  for d,_,fs in os.walk(F+'/lemmas'):
    for f in fs:
      if f.endswith('.lean'):
        p=os.path.join(d,f); m=os.path.relpath(p,F)[:-5].replace('/','.')
        imps=[]
        for line in open(p,encoding='utf8'):
          s=line.strip()
          if s.startswith('import '): imps+=s.split()[1:]
          elif s.startswith('public import '): imps+=s.split()[2:]
          elif s=='' or s.startswith('--') or s.startswith('module') or s.startswith('prelude') or s.startswith('/-'): continue
          else: break
        mods[m]=imps
  return mods
mods=scan()
gone=set(batch)
for m in batch: assert m in mods, m
def expand(i,seen):
  if i not in gone: return [i]
  if i in seen: return []
  seen.add(i); out=[]
  for j in mods.get(i,[]): out+=expand(j,seen)
  return out
newmods={m:v for m,v in mods.items() if m not in gone}
changed={}
for m,imps in newmods.items():
  if not any(i in gone for i in imps): continue
  new=[]
  for i in imps:
    for j in expand(i,set()):
      if j not in new: new.append(j)
  changed[m]=new
# minimize changed lists against the new graph
newg=dict(newmods); newg.update(changed)
memo={}
def clos(m):
  if m in memo: return memo[m]
  s=set()
  for i in newg.get(m,[]): s.add(i); s|=clos(i)
  memo[m]=s; return s
for m,new in changed.items():
  keep=[i for i in new if not any(i in clos(j) for j in new if j!=i)]
  changed[m]=keep
# rewrite files
for m,new in changed.items():
  p=path(m); L=open(p,encoding='utf8').read().split('\n')
  idx=[k for k,l in enumerate(L) if re.match(r'^(public )?import ',l.strip()) and k<200]
  # only the header import lines
  hdr=[];
  for k,l in enumerate(L):
    s=l.strip()
    if re.match(r'^(public )?import ',s): hdr.append(k)
    elif s=='' or s.startswith('--') or s.startswith('module') or s.startswith('prelude'): continue
    else: break
  pub=any(L[k].strip().startswith('public import') for k in hdr)
  pre='public import ' if pub else 'import '
  first=hdr[0]
  L=[l for k,l in enumerate(L) if k not in hdr[1:]]
  L[first:first+1]=[pre+i for i in new]
  open(p,'w',encoding='utf8').write('\n'.join(L))
# audit lines
names_gone=set(r[5] for r in rows if r[0] in gone)
names_left=set(r[5] for r in rows if r[0] not in gone)
if len(sys.argv)>4: names_left-=set(json.load(open(sys.argv[4])))
bylast=collections.defaultdict(set)
for n in names_left:
  parts=n.split('.')
  for k in range(1,len(parts)+1): bylast['.'.join(parts[-k:])].add(n)
audits=[m for m in newmods if m.split('.')[-1].startswith('Audit')]
emptied=[];removed=0
for m in audits:
  p=path(m); L=open(p,encoding='utf8').read().split('\n'); out=[]
  for l in L:
    mm=re.match(r'^(?:#print\s+axioms|#check)\s+@?(\S+)',l)
    if mm:
      x=mm.group(1).replace('«','').replace('»','').rstrip(')').lstrip('(@')
      if x.startswith('_root_.'): x=x[7:]
      if not bylast.get(x):
        removed+=1; continue
    out.append(l)
  if out!=L: open(p,'w',encoding='utf8').write('\n'.join(out))
  if not any(re.match(r'^#print\s+axioms',l) for l in out) and any(re.match(r'^#print',l) for l in L): emptied.append(m)
for m in batch: os.remove(path(m))
print('deleted',len(batch),'imports rewritten in',len(changed),'audit lines removed',removed,'audit files emptied',emptied)
json.dump(dict(changed=changed,emptied=emptied),open(sys.argv[3]+'.res.json','w'))
