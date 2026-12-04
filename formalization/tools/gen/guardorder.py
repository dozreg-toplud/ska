#!/usr/bin/env python3
"""guardorder.py (track I21): which executed guards run a model through a fold of a set or a map.

Usage (from formalization/, the library built):
    python3 tools/gen/guardorder.py OUTDIR            # writes OUTDIR/Dep.lean, OUTDIR/toks.txt
    heavy.sh 8G lake env lean OUTDIR/Dep.lean         # writes OUTDIR/depout.txt (about 2 minutes)
    python3 tools/gen/guardorder.py OUTDIR --table    # prints the table (tools/gen/guardorder.txt)

For every file with a `#guard` or an `example .. := by decide` it takes the identifiers of those
commands, resolves them in the environment (the file and its imports), closes them under "the
value of a definition mentions" (theorems are not followed) and lists the definitions reached whose
value mentions `HoonSet.toList`, `HoonMapKeys.keys` or `Opt.MapKeys.keys` (the FOLD SITES), and the
container instances reached.  It is exact about definitions (it reads the elaborated terms), and
coarse in one way: a model that is one recursion (`run`) reaches every fold of that recursion.
Not a MANIFEST row: it generates no build input.
"""
LEAN_TAIL = r'''
open Lean Elab Command

def strToName (s : String) : Name := (s.splitOn ".").foldl (fun n c => Name.str n c) Name.anonymous

partial def closure (used : Name → Array Name) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: r =>
    let (todo, seen) := (used n).foldl (fun (acc : List Name × NameSet) m =>
      if acc.2.contains m then acc else (m :: acc.1, acc.2.insert m)) (r, seen)
    closure used todo seen

elab "#depscan" : command => do
  let env ← getEnv
  let txt ← IO.FS.readFile "TOKS"
  let guardToks : List (String × List String) := (txt.splitOn "\n").filterMap fun l => match l.splitOn " " with | m :: r => if m = "" then none else some (m, r) | [] => none
  let mods := env.header.moduleNames
  let isOurs (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => let m := mods[i.toNat]!; (`lemmas).isPrefixOf m && !(`lemmas.Pill).isPrefixOf m
    | none => false
  -- values of our defs
  let mut usedM : Std.HashMap Name (Array Name) := {}
  let mut byLast : Std.HashMap String (Array Name) := {}
  let mut insts : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    if !isOurs n then continue
    let v? : Option Expr := match ci with
      | .defnInfo v => some v.value
      | .opaqueInfo v => some v.value
      | _ => none
    if let some v := v? then
      let mut u := v.getUsedConstants
      let ur := n ++ `_unsafe_rec
      if env.contains ur then u := u.push ur
      usedM := usedM.insert n u
      if let .str _ s := n then byLast := byLast.insert s ((byLast.getD s #[]).push n)
      let hd := ci.type.getForallBody.getAppFn
      if hd.isConst then
        let c := hd.constName!
        if c.toString.endsWith "HoonSet" || c.toString.endsWith "HoonMap" || c.toString.endsWith "HoonMapKeys" || c.toString.endsWith "MapKeys" then
          insts := insts.insert n
  let used (n : Name) : Array Name := usedM.getD n #[]
  let isSrc (n : Name) : Bool :=
    let s := n.toString
    s.endsWith "HoonSet.toList" || s.endsWith "HoonMapKeys.keys" || s.endsWith "MapKeys.keys"
  let mut sites : NameSet := {}
  for (n, u) in usedM.toList do
    if u.any isSrc && !insts.contains n then sites := sites.insert n
  -- transitive imports
  let modIdx : Std.HashMap Name Nat := (mods.zipIdx.foldl (fun m (x, i) => m.insert x i) {})
  let mut out : Array String := #[]
  for (ms, toks) in guardToks do
    let m := strToName ms
    let some mi := modIdx[m]? | continue
    -- reachable modules
    let mut seenM : Std.HashSet Nat := {}
    let mut st : List Nat := [mi]
    seenM := seenM.insert mi
    while !st.isEmpty do
      let i := st.head!; st := st.tail!
      for imp in env.header.moduleData[i]!.imports do
        if let some j := modIdx[imp.module]? then
          if !seenM.contains j then seenM := seenM.insert j; st := j :: st
    let mut roots : List Name := []
    for t in toks do
      let tn := strToName t
      let last := match tn with | .str _ s => s | _ => ""
      for c in byLast.getD last #[] do
        if tn.isSuffixOf c then
          if let some ci := env.getModuleIdxFor? c then
            if seenM.contains ci.toNat then roots := c :: roots
    let cl := closure used roots (roots.foldl (fun s n => s.insert n) {})
    let short (n : Name) : String := match n with
      | .str (.str _ a) b => if a.length > 0 && a.front.isUpper then a ++ "." ++ b else b
      | .str _ b => b
      | _ => n.toString
    let ss := (cl.toList.filter sites.contains).map short
    let is := (cl.toList.filter insts.contains).map fun n =>
      short n ++ "@" ++ (match env.getModuleIdxFor? n with | some i => (mods[i.toNat]!).toString | none => "")
    out := out.push s!"{ms} | {" ".intercalate ss.mergeSort} | {" ".intercalate is.mergeSort}"
  IO.FS.writeFile "DEPOUT" ("\n".intercalate out.toList ++ "\n")

#depscan
'''
import re, os, sys, collections

ident = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
hdr = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe |scoped |local )*'
                 r'(def|theorem|lemma|instance|abbrev|example|structure|class|inductive|#guard|#eval|mutual|end|'
                 r'namespace|section|open|variable|/--|/-!|set_option)\b')
CONT = ['LS', 'FM', 'RL', 'TL', 'LM', 'TSet', 'CSet', 'TreapMap']
# the fold sites, read one by one (report track-I21, section 1.2)
SENS = {'Comp.sureRequireLook': 'S1', 'Comp.sureOfS': 'S2', 'Comp.sectThread': 'M1', 'Comp.mapBlocks': 'M2',
        'Opt.revCfg': 'O1', 'Opt.readersOf': 'O1'}
BLIND = {'Comp.leapLok', 'Comp.setRun', 'Comp.intoLok', 'Comp.splitLok', 'Lazy.seen', 'Comp.difM',
         'Comp.hasProxies', 'Comp.renameBlocks', 'Comp.coerceLok', 'Comp.intoLokS', 'Comp.splitLokS',
         'Comp.sofsHas', 'Comp.mapVals', 'Comp.softFuel', 'Opt.nexOf', 'Opt.usesOf', 'Comp.Looks',
         'Opt.removeEmptyMiddle', 'Opt.removeUselessBranching', 'Opt.trimOpened', 'Opt.trimRun', 'Opt.allDefs'}

def scan():
    rows = []
    for root, _, fs in os.walk('lemmas'):
        if '/Pill' in root:
            continue
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            p = os.path.join(root, f)
            toks, cont, st = set(), set(), {'cur': None, 'blk': [], 'n': 0}
            def flush():
                if st['cur'] == 'g' or (st['cur'] == 'e' and any('decide' in x for x in st['blk'])):
                    st['n'] += 1
                    for x in st['blk']:
                        toks.update(ident.findall(x.split('--')[0]))
                st['blk'] = []
            for l in open(p, errors='replace'):
                if len(l) > 20000:
                    continue
                for c in CONT:
                    if re.search(r'(?<![\w.])' + c + r'\b', l):
                        cont.add(c)
                m = hdr.match(l)
                if m:
                    flush()
                    k = m.group(1)
                    st['cur'] = 'g' if k == '#guard' else ('e' if k == 'example' else None)
                if st['cur']:
                    st['blk'].append(l)
            flush()
            if st['n']:
                rows.append((p[:-5].replace('/', '.'), st['n'], sorted(toks), sorted(cont)))
    return sorted(rows)

def main():
    out = sys.argv[1]
    rows = scan()
    if '--table' not in sys.argv:
        open(out + '/toks.txt', 'w').write('\n'.join(r[0] + ' ' + ' '.join(r[2]) for r in rows) + '\n')
        tail = LEAN_TAIL.replace('TOKS', out + '/toks.txt').replace('DEPOUT', out + '/depout.txt')
        open(out + '/Dep.lean', 'w').write('import Lean\n' + '\n'.join('import ' + r[0] for r in rows) + '\n' + tail)
        print(len(rows), 'guard files')
        return
    info = {r[0]: r for r in rows}
    print('# file | guards | containers named or reached | sensitive folds reached | other folds reached | verdict')
    for l in open(out + '/depout.txt'):
        r = l.rstrip('\n').split(' | ') + ['', '']
        sites = set(r[1].split())
        cont = set(info[r[0]][3])
        for x in r[2].split():
            for c in CONT + ['cs']:
                if c in x.split('@')[0].split('.')[-1]:
                    cont.add('CSet' if c == 'cs' else c)
        sens = sorted(set(SENS[s] for s in sites if s in SENS))
        rest = sorted(s for s in sites if s not in SENS)
        local = [s for s in rest if s not in BLIND]
        verdict = 'ORDER-SENSITIVE' if sens else ('ORDER-BLIND (folds commute)' if rest else 'ORDER-BLIND (no fold)')
        print(' | '.join([r[0].replace('lemmas.', '', 1).replace('.', '/') + '.lean', str(info[r[0]][1]),
                          ' '.join(sorted(cont)) or '-', ' '.join(sens) or '-',
                          ' '.join(x.split('.')[-1] for x in rest) or '-', verdict]))

if __name__ == '__main__':
    main()
