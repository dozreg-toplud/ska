import Lean
open Lean

/-! Liveness of declarations: which lemma-side constants are reachable from given roots.
Usage (from `formalization/`, through `heavy.sh 8G`):
  lake env lean --run tools/reach/Reach.lean TOPS OUT ROOTS1 [ROOTS2 ...]
TOPS: a file of module names (one per line), imported together.
ROOTSi: a file name (one root per line, `#` comments) or a comma-separated list of names.
OUT: (and OUT.edges: name, module, the lemma-side constants it uses) one row per lemma-side constant with a source range:
  module, start line, end line, referenced by another lemma constant (0/1),
  one flag per root set, name, kind.
Missing roots are printed to stderr. -/

def rng (env : Environment) (n : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n

def used (ci : ConstantInfo) : Array Name := Id.run do
  let mut a := ci.getUsedConstantsAsSet.toArray
  match ci with
  | .inductInfo v => a := a ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => a := a.push v.induct
  | _ => pure ()
  return a

def reach (env : Environment) (roots : Array Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut st := roots
  while st.size > 0 do
    let n := st.back!; st := st.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in used ci do
        if !seen.contains c then st := st.push c
  return seen

def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "ax" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"

def readRoots (s : String) : IO (Array Name) := do
  if (← System.FilePath.pathExists s) then
    let ls ← IO.FS.lines s
    return (ls.filter fun l => l.trimAscii.toString ≠ "" && !l.startsWith "#").map
      fun l => l.trimAscii.toString.toName
  else return (s.splitOn ",").toArray.map String.toName

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := ((← IO.FS.lines args[0]!).filter (· ≠ "")).map fun s => ({module := s.toName} : Import)
  let env ← importModules mods {} (loadExts := true)
  let mut decls : Array (Name × String × Nat × Nat) := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if (`lemmas).isPrefixOf m then
        if let some r := rng env n then
          decls := decls.push (n, m.toString, r.range.pos.line, r.range.endPos.line)
  let mut usedS : NameHashSet := {}
  for (n, _) in decls do
    if let some ci := env.find? n then
      for c in used ci do
        if c != n then usedS := usedS.insert c
  let out ← IO.FS.Handle.mk args[1]! .write
  let mut rootSets := #[]
  for s in args.drop 2 do
    let rs ← readRoots s
    for r in rs do
      if !env.contains r then IO.eprintln s!"missing root: {r}"
    rootSets := rootSets.push rs
  let sets := rootSets.map (reach env)
  -- the graph among lemma-side constants (any, with or without a range): OUT.edges
  let eo ← IO.FS.Handle.mk (args[1]! ++ ".edges") .write
  let modOf := fun (c : Name) => match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]!
    | none => Name.anonymous
  let isLem := fun (c : Name) => (`lemmas).isPrefixOf (modOf c)
  for (n, ci) in env.constants.map₁.toList do
    if isLem n then
      let us := (used ci).filter fun c => c != n && isLem c
      eo.putStrLn s!"{n}\t{modOf n}\t{String.intercalate " " (us.toList.map toString)}"
  for (n, m, a, b) in decls do
    let flags := String.join (sets.toList.map fun s => if s.contains n then "1" else "0")
    let k := match env.find? n with | some ci => kind ci | none => "?"
    out.putStrLn s!"{m}\t{a}\t{b}\t{if usedS.contains n then 1 else 0}\t{flags}\t{n}\t{k}"
