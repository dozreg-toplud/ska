import sys,collections
rows=[l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
cov=collections.defaultdict(dict)  # file -> line -> best flag
for m,a,b,u,fl,n,*_ in rows:
  f=m.replace('.','/')+'.lean'; a=int(a); b=int(b)
  live='1' in fl[:1]; any_=fl[1:2]=='1'
  v=2 if live else (1 if any_ else 0)
  d=cov[f]
  for i in range(a,b+1): d[i]=max(d.get(i,-1),v)
tot=collections.Counter(); per=collections.defaultdict(collections.Counter); perfile=collections.defaultdict(collections.Counter)
for f,d in cov.items():
  top=f.split('/')[1] if f.count('/')>1 else 'root'
  for i,v in d.items():
    k=['dead-to-all-gaps','old-gaps-only','live-gap16'][v]
    tot[k]+=1; per[top][k]+=1; perfile[f][k]+=1
print('decl lines',sum(tot.values()),dict(tot))
for t,c in per.items(): print(t,dict(c))
# files fully non-live
full=[(sum(c.values()),f) for f,c in perfile.items() if c['live-gap16']==0]
print('files with no live decl:',len(full),'lines',sum(x for x,_ in full))
part=sorted(((c['dead-to-all-gaps']+c['old-gaps-only'],f,dict(c)) for f,c in perfile.items() if c['live-gap16']>0),reverse=True)[:5]
print(part)
# declarations kinds
th=collections.Counter()
for m,a,b,u,fl,n,*_ in rows:
  th[('live' if fl[0]=='1' else 'notlive', 'refd' if u=='1' else 'unref')]+=1
print(th)
