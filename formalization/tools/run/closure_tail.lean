-- usage: cat ROOT.lean tools/run/closure_tail.lean > T.lean && heavy.sh 6G lake env lean T.lean > closure.tsv   (the constants of the project that the declarations of ROOT.lean depend on, through types and values: name, kind, module, first line, last line)
namespace RunClosureTool
open Lean Elab Command

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

def depsOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray ++ v.all.toArray
    | .ctorInfo v => #[v.induct]
    | .recInfo v => v.all.toArray
    | _ => #[])

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut todo : List Name := env.constants.map₂.foldl (fun acc n _ => n :: acc) []
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let (isProj, modName) := match env.getModuleIdxFor? n with
      | none => (true, `_root)
      | some i =>
        let m := env.header.moduleNames[i.toNat]!
        (m.getRoot == `lemmas || m.getRoot == `checks || m.getRoot == `core, m)
    if !isProj then continue
    -- the implementation of a `partial def` / `implemented_by`
    let extra := match Lean.Compiler.getImplementedBy? env n with | some m => #[m] | none => #[]
    for d in depsOf ci ++ extra do
      if !seen.contains d then todo := d :: todo
    let rg ← liftCoreM (findDeclarationRanges? n)
    let (a, b) := match rg with
      | some r => (toString r.range.pos.line, toString r.range.endPos.line)
      | none => ("-", "-")
    IO.println s!"{n}\t{kindOf ci}\t{modName}\t{a}\t{b}"

end RunClosureTool
