import re,sys,os
F='/home/kirill/work/ska-scratch/wt/ska-formalization-z/formalization'
gone=set()
for f in sys.argv[1:]:
  for l in open(f):
    l=l.strip()
    if l: gone.add(l[len('lemmas.'):].replace('.','/')+'.lean')
gone_base={g.split('/')[-1] for g in gone}
exists=lambda rel: os.path.exists(F+'/lemmas/'+rel)
L=open(F+'/README.md').read().split('\n'); out=[]; dropped=0; edited=0
for l in L:
  if l.startswith('|') and not l.startswith('|---'):
    cells=l.split('|')
    c1=cells[1]
    names=re.findall(r'`([^`]+\.lean)`',c1)
    if names:
      def isgone(n):
        n2=n[len('lemmas/'):] if n.startswith('lemmas/') else n
        if '/' in n2: return n2 in gone and not exists(n2)
        return n2 in gone_base and not any(exists(d+'/'+n2) for d in ['','Ska','Compiler','Glue','Hoon'])
      g=[n for n in names if isgone(n)]
      if g and len(g)==len(names): dropped+=1; continue
      if g:
        for n in g: c1=re.sub(r',?\s*`'+re.escape(n)+r'`','',c1)
        c1=re.sub(r'^\s*,\s*',' ',c1)
        cells[1]=c1; l='|'.join(cells); edited+=1
  out.append(l)
open(F+'/README.md','w').write('\n'.join(out))
print('rows dropped',dropped,'rows edited',edited)
