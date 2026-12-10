# usage: python3 tools/run/meas.py FILE.lean ...   (per declaration of each file: lines of statement or definition, lines of proof; per file the totals and the lines of comments and blanks)
import re, sys
for f in sys.argv[1:]:
    L=open(f).read().split('\n')
    starts=[n for n,l in enumerate(L) if re.match(r'^(private |protected )?(theorem|def|structure|abbrev|mutual)\b',l)]
    starts.append(len(L))
    out=[]
    for a,b in zip(starts,starts[1:]):
        e=b
        while True:
            e0=e
            while e>a+1 and (L[e-1].strip()=='' or L[e-1].startswith('set_option') or L[e-1].startswith('end ') or L[e-1].startswith('open ')): e-=1
            if e>a+1 and L[e-1].rstrip().endswith('-/'):
                k=e-1
                while k>a and not L[k].startswith('/-'): k-=1
                if k>a: e=k
            if e==e0: break
        t=L[a].split(); kind=t[0]; name=t[1] if len(t)>1 else ''
        if kind!='theorem': st=e-a; pr=0
        else:
            st=e-a
            for n in range(a,e):
                if re.search(r':=\s*(by)?\s*$',L[n]) or re.search(r':= by\b',L[n]):
                    st=n-a+1; break
                if n>a and re.match(r'^\s+\|',L[n]):
                    st=n-a; break
            pr=e-a-st
        out.append((kind,name,st,pr))
    s=sum(x[2] for x in out); p=sum(x[3] for x in out)
    print(f"== {f}: {len(L)-1} lines; statements and definitions {s}, proofs {p}, comments and blank {len(L)-1-s-p}")
    for k,n,s_,p_ in out: print(f"   {k[:3]} {n:28s} st {s_:3d} pr {p_:3d}")
