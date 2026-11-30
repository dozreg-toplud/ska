# usage: prune.py PLAN.json OUT.tsv  -> edits kept files in place, writes removed names to PLAN.json.removed
import sys,json,re,os,collections
F='/home/kirill/work/ska-scratch/wt/ska-formalization-z/formalization'
plan=json.load(open(sys.argv[1])); rows=[l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
live=set(plan['live']); dead=set(plan['dead'])
bymod=collections.defaultdict(list)
for m,a,b,u,fl,n,k in rows: bymod[m].append((int(a),int(b),n,k))
KW=re.compile(r'^((private|protected|noncomputable|partial|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\b')
removed=[];stats=collections.Counter();skipped=collections.Counter()
delb=collections.defaultdict(list)
for m,a,b,t in plan['delblocks']: delb[m].append((a,b))
for m,ds in bymod.items():
  if m.startswith('lemmas.Pill') or m in dead or m.split('.')[-1].startswith('Audit'): continue
  p=F+'/'+m.replace('.','/')+'.lean'
  if not os.path.exists(p): continue
  L=open(p,encoding='utf8').read().split('\n')
  livel=set()
  for a,b,n,k in ds:
    if n in live: livel.update(range(a,b+1))
  # mutual regions
  mut=[];st=None
  for i,l in enumerate(L,1):
    if l.startswith('mutual'): st=i
    elif l.startswith('end') and st is not None and l.strip()=='end': mut.append((st,i)); st=None
  cut=set()
  for a,b,n,k in ds:
    if n in live: continue
    if any(i in livel for i in range(a,b+1)): continue
    if any(x<=a<=y for x,y in mut): skipped['mutual']+=1; continue
    # the keyword line: skip docstring and attributes
    j=a; inDoc=False
    while j<=b:
      s=L[j-1].strip()
      if inDoc:
        if '-/' in s: inDoc=False
        j+=1; continue
      if s.startswith('/--'):
        if '-/' not in s[3:]: inDoc=True
        j+=1; continue
      if s.startswith('@[') :
        # attribute may span until ']' then the decl on the same line
        rest=s[s.index(']')+1:].strip() if ']' in s else ''
        if rest and KW.match(rest): break
        j+=1; continue
      break
    s=L[j-1].strip() if j<=b else ''
    if j<=b and s.startswith('@[') and ']' in s: s=s[s.index(']')+1:].strip()
    if not KW.match(s): skipped[s.split()[0] if s else '?']+=1; continue
    rng=set(range(a,b+1))
    # a preceding `open ... in` / `set_option ... in`
    q=a-1
    while q>=1 and re.match(r'^(open|set_option|omit|include|variable)\b.*\bin\s*$',L[q-1]): rng.add(q); q-=1
    cut|=rng; removed.append(n); stats[k]+=1
  for a,b in delb.get(m,[]):
    cut|=set(range(a,b+1)); stats['block']+=1
    q=a-1   # a docstring right above the deleted command
    if q>=1 and L[q-1].rstrip().endswith('-/'):
      r=q
      while r>=1 and not L[r-1].lstrip().startswith(('/--','/-')): r-=1
      if r>=1 and L[r-1].lstrip().startswith('/--'): cut|=set(range(r,q+1))
  if not cut: continue
  out=[]
  for i,l in enumerate(L,1):
    if i in cut: continue
    if not l.strip() and out and not out[-1].strip() and (i-1) in cut: continue
    out.append(l)
  open(p,'w',encoding='utf8').write('\n'.join(out))
  stats['files']+=1; stats['lines']+=len(L)-len(out)
print(dict(stats)); print('skipped',dict(skipped.most_common(15)))
json.dump(removed,open(sys.argv[1]+'.removed','w'))
