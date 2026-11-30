import sys,re,collections,subprocess,os
Z='/tmp/claude-1000/track-z'; K='/home/kirill/work/ska-scratch/formalization-keep'; R=K+'/reports-2026-11-28'
WT='/home/kirill/work/ska-scratch/wt/ska-formalization-z'
rows=[l.rstrip('\n').split('\t') for l in open(Z+'/out0.tsv')]
names=[r[5] for r in rows]; nameset=set(names)
bylast=collections.defaultdict(set)
for n in names:
  parts=n.split('.')
  for k in range(1,len(parts)+1): bylast['.'.join(parts[-k:])].add(n)
decls_of=collections.defaultdict(list)
for r in rows: decls_of[r[0]].append(r[5])
mods=set(decls_of)
def okTok(t):
  last=t.split('.')[-1]
  return bool(re.search(r"[_0-9']",last) or re.search(r"[A-Z]",last[1:]) or len(last)>=7 or last[:1].isupper() and len(last)>=4)
tok=re.compile(r"[A-Za-z_][A-Za-z0-9_'.!?*«»/]*")
def names_in(text):
  out=set()
  for b in re.findall(r'`([^`\n]+)`',text):
    for t in tok.findall(b):
      t=t.strip('.')
      if '*' in t:
        pre=t.split('*')[0].split('.')[-1]
        if len(pre)>=3 and not '/' in t: out.update(n for n in names if n.split('.')[-1].startswith(pre))
        continue
      if '/' in t: continue
      if okTok(t) and t in bylast: out.update(bylast[t])
  return out
def git(*a): return subprocess.run(['git','-C',WT]+list(a),capture_output=True,text=True).stdout
merges=[l.split() for l in git('log','--merges','--first-parent','--format=%h %s','d804232b').splitlines()]
bytrack=collections.defaultdict(list)
for h,*s in merges:
  m=re.search(r"formalization-ska-(\w)'",' '.join(s))
  if m: bytrack[m.group(1)].append(h)
def merge_files(h):
  fs=git('diff','--name-only','--diff-filter=AM',h+'^1',h).split()
  return [f[len('formalization/'):-5].replace('/','.') for f in fs if f.startswith('formalization/lemmas/') and f.endswith('.lean') and '/Pill/' not in f]
rep={'A':['track-A-a50fb517cf7fb8f55.md'],'C':['track-C-acf11a786e320869e.md'],'D':['track-D-prev-a7d745ee0941df841.md'],
 'F':['track-F-ad2d9744ed11cc968.md','track-F-prev-ab73f87e76be01c52.md'],'G':['track-G-a1aee2b7e8af3c8ca.md'],
 'I':['track-I-a0176d5fa23698e40.md'],'J':['track-J-a05e8145820a53c8b.md'],'K':['track-K-ab97e6f6ff08c3c0a.md'],
 'O':['track-O-a14749077351f68bb.md'],'P':['track-P-af14e721bd228ef3f.md'],'Q':['track-Q-ab69dcd23d215a214.md'],
 'S':['track-S-acfa8e01ff14d0716.md'],'T':['track-T-a6c045af50483615e.md']}
br={'A':'a','C':'c','D':'d','F':'e','G':'h','I':'i','J':'b','K':'g','O':'o','P':'p','Q':'q','S':'s','T':'t'}
sets={}
for T,fs in rep.items():
  txt=''.join(open(R+'/'+f).read() for f in fs)
  s=names_in(txt)
  ms=bytrack.get(br[T],[])
  last1=set(merge_files(ms[0])) if ms else set()
  last2=set(merge_files(ms[1])) if len(ms)>1 else set()
  fs1=set(n for m in last1 if not m.split('.')[-1].startswith('Audit') for n in decls_of.get(m,[]))
  fs2=set(n for m in last2 if not m.split('.')[-1].startswith('Audit') for n in decls_of.get(m,[]))
  sets['rep'+T]=s; sets['m1'+T]=fs1; sets['m2'+T]=fs2
  print(T,'report names',len(s),'last merge',ms[:1],len(last1),'files',len(fs1),'decls; 2nd',ms[1:2],len(last2),len(fs2))
# handoff tracks table and brief examples
H=open(K+'/HANDOFF-2026-11-28.md').read(); H=H[H.index('## Tracks'):]
sets['handoff']=names_in(H)
sets['hoonreadme']=names_in(open(WT+'/formalization/tools/hoon/README.md').read())
base=set(l.strip() for l in open(Z+'/roots3.lst') if l.strip())
for m in ['lemmas.Assembly','lemmas.StatementEval','lemmas.CueExample','lemmas.DecExample','lemmas.Ska.StaleWitness','lemmas.Glue.Wire17','lemmas.Glue.Assemble16']:
  base.update(decls_of.get(m,[]))
brief=names_in(open(K+'/BRIEF-Z-2026-11-30.md').read())
base|=brief
wit=set(n for n in names if re.search(r'_false$|^not_|Witness|witness',n.split('.')[-1]))
sets['witness']=wit
sets['base']=base
for k,v in sets.items(): open(f'{Z}/rs-{k}.lst','w').write('\n'.join(sorted(v))+'\n')
print({k:len(v) for k,v in sets.items()})
allr=set().union(*sets.values())
open(Z+'/rs-all.lst','w').write('\n'.join(sorted(allr))+'\n')
print('all',len(allr))
open(Z+'/setnames.txt','w').write(' '.join(sets.keys()))
