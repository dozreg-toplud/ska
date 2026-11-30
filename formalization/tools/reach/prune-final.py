# heavy: heavy.sh 4G python3 final.py OUT.tsv ROOTS.lst PLAN.json
import sys,collections,re,json,os
Z='/tmp/claude-1000/track-z'; F='/home/kirill/work/ska-scratch/wt/ska-formalization-z/formalization'
tsv,rootsf,outp=sys.argv[1:4]
G={};MOD={}
for l in open(tsv+'.edges'):
  p=l.rstrip('\n').split('\t'); MOD[p[0]]=p[1]; G[p[0]]=p[2].split() if len(p)>2 and p[2] else []
rows=[l.rstrip('\n').split('\t') for l in open(tsv)]
D={r[5]:(r[0],int(r[1]),int(r[2]),r[6]) for r in rows}
mods=json.load(open(Z+'/mods.json'))
src={m:open(F+'/'+m.replace('.','/')+'.lean',encoding='utf8').read() for m in mods if not m.startswith('lemmas.Pill')}
import functools
NOPRUNE={'lemmas.Hoon.JabBy'}
META2=re.compile(r'^(@\[[^\]]*\]\s*)?((private|partial|noncomputable)\s+)*meta\b',re.M)
SIMPB=re.compile(r'\b(?:simp|dsimp|simp_all|simpa|simp_arith|simp_wf|norm_num)\b[^\[\n]{0,40}\[([^\]]*)\]',re.S)
@functools.lru_cache(maxsize=None)
def clos(m):
  seen=set(); st=[m]
  while st:
    x=st.pop()
    if x in seen: continue
    seen.add(x); st+=mods.get(x,[])
  return seen
def reach(roots,base=frozenset()):
  seen=set(base); st=list(roots)
  while st:
    n=st.pop()
    if n in seen: continue
    seen.add(n); st+=G.get(n,[])
  return seen
def lines(s):
  c=set()
  for n in s:
    if n in D and not D[n][0].startswith('lemmas.Pill'):
      m,a,b,k=D[n]; c.update((m,i) for i in range(a,b+1))
  return len(c)
bymod=collections.defaultdict(list)
for n,(m,a,b,k) in D.items(): bymod[m].append(n)
bylast=collections.defaultdict(set)
for n in D:
  parts=n.split('.')
  for k in range(1,len(parts)+1): bylast['.'.join(parts[-k:])].add(n)
tok=re.compile(r"[A-Za-z_][A-Za-z0-9_'.!?]*|«[^»]*»")
CHK=re.compile(r'^(#guard|#eval|example|#reduce|#check|attribute|deriving|export|variable|include|omit|(@\[[^\]]*\]\s*)?((local|scoped|private|public|partial|meta)\s+)*(macro|macro_rules|syntax|elab|elab_rules|notation|infixl?|infixr|prefix|postfix|initialize|meta))\b')
STARTER=re.compile(r'^(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|#|@\[|/-|--|namespace|section|end\b|open|variable|include|omit|set_option|attribute|private|protected|noncomputable|macro|syntax|elab|notation|infix|prefix|postfix|local|scoped|mutual|universe|deriving|export|initialize|meta|partial|unsafe|opaque|axiom|nonrec|public)\b')
def blocksR(m):
  out=[];cur=None;st=0
  L=src[m].split('\n')
  def fin(cur,st):
    while cur and not cur[-1].strip(): cur=cur[:-1]
    out.append((st,st+len(cur)-1,'\n'.join(cur)))
  depth=0
  for i,line in enumerate(L,1):
    d0=depth
    depth+=line.count('/-')-line.count('-/')
    if depth<0: depth=0
    if d0>0:
      if cur is not None: cur.append(line)
      continue
    if line and not line[0].isspace() and STARTER.match(line):
      if cur is not None: fin(cur,st); cur=None
      if CHK.match(line): cur=[line]; st=i
    elif cur is not None: cur.append(line)
  if cur is not None: fin(cur,st)
  return out
def blocks(m): return [t for a,b,t in blocksR(m)]

KWD=re.compile(r'^((private|protected|noncomputable|partial|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\b')
@functools.lru_cache(maxsize=None)
def mutual_regions(m):
  L=src[m].split('\n'); mut=[]; st=None
  for i,l in enumerate(L,1):
    if l.startswith('mutual'): st=i
    elif l.strip()=='end' and st is not None: mut.append((st,i)); st=None
  return tuple(mut)
def deletable(n):
  m,a,b,k=D[n]
  if any(x<=a<=y for x,y in mutual_regions(m)): return False
  L=src[m].split('\n'); j=a; inDoc=False
  while j<=b:
    t=L[j-1].strip()
    if inDoc:
      if '-/' in t: inDoc=False
      j+=1; continue
    if t.startswith('/--'):
      if '-/' not in t[3:]: inDoc=True
      j+=1; continue
    if t.startswith('@['):
      rest=t[t.index(']')+1:].strip() if ']' in t else ''
      if rest and KWD.match(rest): return True
      j+=1; continue
    break
  t=L[j-1].strip() if j<=b else ''
  return bool(KWD.match(t))
def resolve(m,text):
  cl=clos(m); res=set()
  for t in tok.findall(re.sub(r'--.*','',text)):
    t=t.strip('.').replace('«','').replace('»','')
    parts=t.split('.')
    cs=[]
    for k in range(len(parts),0,-1):
      cs=[c for c in bylast.get('.'.join(parts[:k]),()) if D[c][0] in cl]
      if cs: break
    loc=[c for c in cs if D[c][0]==m]
    if loc: res.update(loc)
    elif len(cs)<=4: res.update(cs)
  return res
def line_at(m,a): return src[m].split('\n')[a-1] if m in src else ''
# instances: declared with `instance` (look at the decl's lines)
def is_instance(n):
  m,a,b,k=D[n]
  if m not in src: return False
  L=src[m].split('\n')[a-1:b]
  for x in L:
    s=x.strip()
    if s.startswith('/--') or s.startswith('@[') and not 'instance' in s: continue
    return bool(re.match(r'^(@\[[^\]]*\]\s*)?((private|protected|noncomputable|scoped|local)\s+)*instance\b',s))
  return False
isAudit=lambda m: m.split('.')[-1].startswith('Audit')
META=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(syntax|macro_rules|macro|elab_rules|elab|declare_syntax_cat|notation|infixl?|infixr|prefix|postfix|register_simp_attr|initialize)\b',re.M)
roots0=set(l.strip() for l in open(rootsf) if l.strip() and not l.startswith('#'))
live=reach(roots0)
nonpill=[m for m in mods if not m.startswith('lemmas.Pill')]
dead0=set(m for m in nonpill if not any(n in live for n in bymod.get(m,[])))
# meta files: keep when a file outside dead0 uses a keyword they define
metakeep=[]
for m in sorted(dead0):
  kws=re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:syntax|macro|elab)\s+"([^"]+)"',src[m],re.M)
  kws+=re.findall(r'^\s*register_simp_attr\s+(\w+)',src[m],re.M)
  if not kws: continue
  users=[u for u in nonpill if u not in dead0 and u!=m and any(re.search(r'(?<![\w"])'+re.escape(k.strip())+r'(?![\w"])',src[u]) for k in kws)]
  if users: metakeep.append((m,kws,users[:3]))
# checks in dead files: keep when they need no non-check file that is deleted (by imports)
DATA=re.compile(r'(Check|Data|Dump|Ex|Examples|Tally)[A-Z0-9]?\w{0,3}$')
def has_chk(m): return any(b.startswith(('#guard','#eval','example','#reduce','#check')) for b in blocks(m))
chk=[m for m in sorted(dead0) if has_chk(m) and not isAudit(m)]
datam=set(m for m in dead0 if DATA.search(m.split('.')[-1]) or m in chk)
TH=int(os.environ.get('TH','100'))
INST=os.environ.get('INST','1')=='1'
FRONT=set(sys.argv[4].split(',')) if len(sys.argv)>4 else set()
chkkeep=[];chkdrop=[]
isaux=lambda c: re.search(r'(^|\.)inst[A-Z]',c) or '.match_' in c or '._' in c or '.proof_' in c or D[c][3]=='ctor'
for m in chk:
  ids=set()
  for b in blocks(m): ids|=resolve(m,b)
  tg=set(c for c in ids if D[c][0]!=m)
  for n in bymod[m]: tg|=set(c for c in G.get(n,[]) if c in D and D[c][0]!=m)
  isaux=lambda c: re.search(r'(^|\.)inst[A-Z]',c) or '.match_' in c or '._' in c or '.proof_' in c or D[c][3]=='ctor'
  need=sorted(set(c for c in tg if c not in live and D[c][0] not in datam and not isaux(c) and not D[c][0].startswith('lemmas.Pill')))
  add=reach(ids|set(bymod[m]),frozenset(live))-live
  need=[c for c in add if c in D and D[c][0]!=m and D[c][0] not in datam and not isaux(c)]
  if lines(need)<=TH: need=[]
  if m in FRONT: need=[]
  (chkdrop if need else chkkeep).append((m,[x.split('.')[-1] for x in need[:4]]))
chkset=set(m for m,_ in chkkeep)
extra=set()
for m,_ in chkkeep:
  extra|=set(bymod[m])
  for b in blocks(m): extra|=resolve(m,b)
for m,_,_ in metakeep: extra|=set(bymod[m])
keptfiles=set(nonpill)-dead0|set(m for m,_ in chkkeep)|set(m for m,_,_ in metakeep)
# check blocks of kept files, instances of kept files
it=0
while True:
  it+=1
  e2=set(extra)
  liveP=reach(roots0|extra)
  delblocks=[]
  for m in keptfiles:
    if isAudit(m) or m in chkset: continue
    for a,b,t in blocksR(m):
      ids=resolve(m,t)
      add=reach(ids,frozenset(liveP))-liveP
      bad=lines([c for c in add if c in D and D[c][0] not in datam and not isaux(c)])>TH
      if t.startswith(('#guard','#eval','example','#reduce','#check')) and bad: delblocks.append((m,a,b,t.split('\n')[0][:80]))
      else: e2|=ids
    if INST:
      for n in bymod[m]:
        if D[n][3]=='def' and is_instance(n): e2.add(n)
  # identifiers in the source of every declaration that stays (simp/rw/unfold by name: rfl lemmas leave no
  # trace in the term), and every simp-like attributed declaration of a kept file
  liveQ=reach(roots0|e2)
  for m in keptfiles:
    if isAudit(m) or m not in src: continue
    L=src[m].split('\n')
    for n in bymod[m]:
      a,b=D[n][1],D[n][2]
      head=' '.join(L[a-1:min(b,a+3)])
      if n in liveQ:
        body='\n'.join(L[a-1:b])
        for g in SIMPB.findall(body): e2|=resolve(m,g)
      elif re.search(r'@\[[^\]]*\b(simp|nock_exec|grind|aesop|ext|congr)\b',head) and D[n][3]=='thm': e2.add(n)
  for m in keptfiles:
    if m in src and META2.search(src[m]): e2|=set(bymod[m])
    if m in NOPRUNE: e2|=set(bymod[m])
  for m in keptfiles:
    if m in src and not isAudit(m):
      for n in bymod[m]:
        if not deletable(n): e2.add(n)
  live2=reach(roots0|e2)
  dead2=set(m for m in nonpill if not any(n in live2 for n in bymod.get(m,[])))-set(m for m,_ in chkkeep)-set(m for m,_,_ in metakeep)
  dead2-=set(m for m in nonpill if isAudit(m))
  kf2=set(nonpill)-dead2
  if kf2==keptfiles and e2==extra: break
  keptfiles=kf2; extra=e2
print('iterations',it,'live0 lines',lines(live),'final live lines',lines(live2))
print('dead0',len(dead0),'final dead files',len(dead2),'lines',sum(src[m].count('\n') for m in dead2))
print('meta kept',metakeep)
print('checks kept',len(chkkeep),sum(src[m].count('\n') for m,_ in chkkeep),[m for m,_ in chkkeep])
print('checks dropped',[(m,n) for m,n in chkdrop])
print('blocks deleted in kept files',len(delblocks),sum(b-a+1 for m,a,b,t in delblocks))
json.dump(dict(delblocks=delblocks,dead=sorted(dead2),extra=sorted(extra-roots0),chkkeep=[m for m,_ in chkkeep],chkdrop=[m for m,_ in chkdrop],metakeep=[m for m,_,_ in metakeep],live=sorted(n for n in live2 if n in D)),open(outp,'w'))
# diagnostic: what the extra roots add, grouped by the file of the root
contrib=collections.Counter()
byf=collections.defaultdict(set)
for n in extra-roots0:
  if n in D: byf[D[n][0]].add(n)
base=frozenset(live)
for m,ids in byf.items():
  add=reach(ids,base)-base
  contrib[m]=lines(add)
print('top contributors',contrib.most_common(25))
