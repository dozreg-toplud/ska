import sys,re,collections
S=sys.argv[1]; W=int(sys.argv[2])
KW=set("theorem def have show by intro intros exact refine apply simp rw cases rcases obtain with fun match at only omega decide rfl constructor induction generalizing split next case unfold calc let in if then else do return".split())
ident=re.compile(r"[A-Za-z_][A-Za-z_0-9'.!?]*")
def shape(s): return ident.sub(lambda m: m.group(0) if m.group(0) in KW else 'X', re.sub(r'\d+','N',s))
rows=[l.rstrip('\n').split('\t') for l in open(S+'/reach/out3.tsv')]
live=collections.defaultdict(set)
for m,a,b,u,fl,n in rows:
  if fl[0]=='1' and not m.startswith('lemmas.Pill'):
    f=m.replace('.','/')+'.lean'
    live[f].update(range(int(a),int(b)+1))
seqs={}
for f,ls in live.items():
  L=[]
  for i,line in enumerate(open(f,encoding='utf8'),1):
    s=line.strip()
    if i in ls and s and not s.startswith('--'): L.append((i,' '.join(s.split())))
  seqs[f]=L
for mode in ('exact','shape'):
  cnt=collections.Counter(); where=collections.defaultdict(set)
  N=lambda s: s if mode=='exact' else shape(s)
  T={f:[N(s) for _,s in L] for f,L in seqs.items()}
  for f,L in T.items():
    for i in range(len(L)-W+1):
      h=hash(tuple(L[i:i+W])); cnt[h]+=1; where[h].add(f)
  cov=0;tot=0;pair=collections.Counter()
  for f,L in T.items():
    m=[0]*len(L)
    for i in range(len(L)-W+1):
      h=hash(tuple(L[i:i+W]))
      if cnt[h]>1:
        for j in range(i,i+W): m[j]=1
    cov+=sum(m);tot+=len(L)
  print(mode,W,'live non-pill code lines',tot,'in repeated windows',cov,f'{100*cov/tot:.1f}%')
