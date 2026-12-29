import proofs.generated.ArmParts.GateCut
import proofs.generated.ArmParts.WorkerAxes
import proofs.generated.Pill.Arms
import proofs.Link.Analysis.CompTarjanLink

/-!
# `+scc-of`: the constants of the gate and its battery on the pill

The constants `sccCore`, `sccArmN`, `sccBat`, `sccMiss`, `sccGetF`, `sccTestF`, `sccHitF`,
their `kernel_rfl` facts, `sccBat_eq` and `sccBat_run`.  `scoLib` is the library of the compiler's core `Pill.cor`.

The arm `+scc-of` of `sccCore` is
`[7 [8 [1 bunt] [1 bat] 0 1] [11 [%fast [1 clue]] [0 1]]]`, and its battery `sccBat` (409 cells) is
`[8 get [6 ?=(@ s) miss hit]]`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel Compiler

/-- The library of the compiler's core. -/
def scoLib : Noun := match cor with | Noun.cell _ (Noun.cell _ (Noun.cell _ t)) => t | _ => A 0

/-- The core of `+scc-of` (`..ride`) in the library. -/
def sccCore : Noun := (slot? WorkerAxis.s4ToK scoLib).getD (A 0)
/-- The arm `+scc-of` of `sccCore`. -/
def sccArmN : Noun := (slot? armtab.«s6/scc-of».cax sccCore).getD (A 0)
/-- The battery of the gate (409 cells). -/
def sccBat : Noun := (slot? WorkerAxis.fastBody sccArmN).getD (A 0)
/-- The cache miss (373 cells). -/
def sccMiss : Noun := (slot? WorkerAxis.sccMiss sccBat).getD (A 0)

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
