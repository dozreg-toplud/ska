import proofs.Link.Analysis.CompTarjanLink

/-!
# `+scc-of`: the constants of the gate and its battery on the pill

The constants `sccCore`, `sccArmN`, `sccBat`, `sccMiss`, `sccGetF`, `sccTestF`, `sccHitF`,
their `kernel_rfl` facts, `sccBat_eq` and `sccBat_run`.  `scoLib` is the library of the compiler's core `Pill.cor`.

The arm `6111` of the core `sccCore` (axis `7` of the library) is
`[7 [8 [1 bunt] [1 bat] 0 1] [11 [%fast [1 clue]] [0 1]]]`, and its battery `sccBat` (409 cells) is
`[8 get [6 ?=(@ s) miss hit]]`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel Compiler

/-- The library of the compiler's core. -/
def scoLib : Noun := match cor with | Noun.cell _ (Noun.cell _ (Noun.cell _ t)) => t | _ => A 0

/-- The core of `+scc-of` (`..ride`): axis `7` of the library. -/
def sccCore : Noun := (slot? 7 scoLib).getD (A 0)
/-- The arm `6111` of `sccCore`. -/
def sccArmN : Noun := (slot? 6111 sccCore).getD (A 0)
/-- The battery of the gate (409 cells). -/
def sccBat : Noun := (slot? 109 sccArmN).getD (A 0)
/-- The cache miss (373 cells). -/
def sccMiss : Noun := (slot? 62 sccBat).getD (A 0)

/-- `s=(~(get by sccs) b)`. -/
def sccGetF : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143))))
    (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))
/-- `?=(@ s)`. -/
def sccTestF : Noun := C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))
/-- `[u.s sccs]`. -/
def sccHitF : Noun := C (C (A 0) (A 5)) (C (A 0) (A 59))

theorem sccBat_eq : sccBat = C (A 8) (C sccGetF (C (A 6) (C sccTestF (C sccMiss sccHitF)))) := by kernel_rfl

/-- The battery on a sample, with the hit branch open. -/
theorem sccBat_run (sub : Noun) :
    nock sub sccBat = (nock sub sccGetF).bind fun s =>
      (nock (C s sub) sccTestF).bind fun t =>
        if t = A 0 then nock (C s sub) sccMiss else if t = A 1 then nock (C s sub) sccHitF else none := by
  conv => lhs; rw [sccBat_eq]
  simp only [nock_exec]
  cases nock sub sccGetF with
  | none => rfl
  | some s =>
    simp only [Option.bind_some]
    cases nock (C s sub) sccTestF with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      rcases t with (_ | _ | t) | ⟨_, _⟩ <;> simp [nock_exec, Nock.pick]

end Link
end Formalization
