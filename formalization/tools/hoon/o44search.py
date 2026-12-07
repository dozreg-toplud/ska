#!/usr/bin/env python3
"""o44search.py (track O44, 2026-12-07, TEST ONLY): the prints of o44search.hoon.
  o44search.py --rb OUT          the [%o44 %rb ..] prints of the first evaluation (up to the first
                                 [%o44 %total ..]) as TSV: n-args, formula (Polish), bad blocks, blocks
  o44search.py --total OUT       the first [%o44 %total ..] and every [%o44 %found ..]
  o44search.py --lean TSV        Lean data (`import checks.Ska.KidMeetTwinWitness`), one `#eval` per
                                 straight (smallest first): the model's level-1 kid at every raw bad
                                 block, and where it fails, its `+alias` after the structural loop
  o44search.py --lean48 TSV      (track O48) Lean data (`import checks.Ska.KidParCheck`) and a `main`
                                 (`lake env lean --run`), one line per straight (smallest first): the
                                 parameter-rule form raw (`levelsK .. true`), `aliasReads` where it fails,
                                 and (at most 60 blocks: the model's `+alias` is slow on big maps) the raw
                                 map's covered bad blocks that the model's `+alias` keeps (`soundK`)"""
import re
import sys


def prints(path):
    txt = open(path).read()
    t = txt.find('%total')
    t = txt.find(']', t)
    txt = txt[:t + 1]
    out, i = [], 0
    while True:
        j = txt.find('%o44', i)
        if j < 0:
            return out
        k = txt.rfind('[', 0, j)
        depth, e = 0, k
        while True:
            ch = txt[e]
            if ch == '[':
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0:
                    break
            elif ch == "'":
                e = txt.index("'", e + 1)
            e += 1
        out.append(' '.join(txt[k:e + 1].split()))
        i = e + 1


def rb(path):
    for s in prints(path):
        if '%rb' not in s.split()[:3]:
            continue
        m = re.match(r"\[ ?%o44 %rb '([^']*)' (\d+) (\d+) '([^']*)' ?\]$", s)
        assert m, s[:300]
        print(m.group(3), m.group(1).replace(' ', ''), m.group(2), m.group(4).replace(' ', ''), sep='\t')


def total(path):
    for s in prints(path):
        if '%total' in s or '%found' in s:
            print(s)


def lean(path, o48=False):
    rows = [l.rstrip('\n').split('\t') for l in open(path) if l.strip()]
    rows.sort(key=lambda r: len(r[3]))
    w = sys.stdout.write
    w('import checks.Ska.%s\n\nnamespace Formalization.SkaModel.O44Search\n\n'
      % ('KidParCheck' if o48 else 'KidMeetTwinWitness'))
    w('open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck\n'
      '  KidPassCheck KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness OptRingCheck\n\n')
    step, names = 32, []
    for c in range(0, len(rows), step):
        nm = 'its%d' % (c // step)
        names.append(nm)
        w('def %s : List (Nat × String) := [\n' % nm)
        w(',\n'.join('  (%s, "%s")' % (r[0], r[3]) for r in rows[c:c + step]))
        w(']\n\n')
    w('def its : List (Nat × String) := ' + (' ++ '.join(names) or '[]') + '\n\n')
    if o48:
        w('''open KidParCheck in
def main : IO Unit := do
  for (p, i) in its.zipIdx do
    let l := unmug (blocksOf p.2)
    let f := (levelsK true mkOne 2 3 p.1 l true).all (·.2.2.1 != 0)
    let a := if f then "-" else toString (aliasReads p.1 l)
    let k := if l.length ≤ 60 then toString ((soundK p.1 [l]).map (·.2)) else "-"
    IO.println s!"{i} {l.length} form {f} alias {a} kept {k}"
    (← IO.getStdout).flush

end Formalization.SkaModel.O44Search

def main : IO Unit := Formalization.SkaModel.O44Search.main
''')
        return
    w('''/-- per straight: (index, a level-1 kid at every raw bad block (the model's `levelsK`), and if not,
whether the model's `+alias` after the structural loop keeps `ReadsIn` (`aliasReads`)) -/
def one (i : Nat) : Nat × Bool × Bool :=
  match its[i]? with
  | none => (i, false, false)
  | some (n, s) => let l := unmug (blocksOf s)
    let a := (levelsK false mkOne 2 1 n l).all (·.2.2.1 != 0)
    (i, a, if a then true else aliasReads n l)

''')
    for k in range(len(rows)):
        w('#eval one %d\n' % k)
    w('\n')
    w('''end Formalization.SkaModel.O44Search
''')


if __name__ == '__main__':
    {'--rb': rb, '--total': total, '--lean': lean,
     '--lean48': lambda p: lean(p, True)}[sys.argv[1]](sys.argv[2])
