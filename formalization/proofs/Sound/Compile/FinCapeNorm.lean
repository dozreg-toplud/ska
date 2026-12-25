import proofs.Sound.Compile.FinClsSide
import proofs.Sound.Compile.FinQRetPure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CAPE-NORM) at the compiles of the driver, and `NaryOK` of a run with no premise about the nomm

(CAPE-NORM) at a compile is `capeNorm S.cape = true` for the states `S : MemberSteps ..` of the compile of a
bell `b`: the cape that `+collapse-shape` and `+coerce-lazy` take is the cape of the sock of the bell
(`MemberSteps.less : b.less = Sock.mk cape dat`).  The invariant of the analysis gives it: a bell of the code
table has a normal sock (`sockNorm_tabX`, from `InvB`), and the driver compiles members of the code table only
(`compileAll_drv`, `Total.Members`).

1. `capeNorm_of_less`: the cape of a compile is the cape of the bell's sock;
2. `capeNorm_of_run`: (CAPE-NORM) at every `done` event of a run of the driver, from the norm of the table;
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- **The cape of a compile is the cape of the bell's sock**: (CAPE-NORM) of the bell is (CAPE-NORM) of the
compile. -/
theorem capeNorm_of_less {b : Bell} (hn : sockNorm b.less = true) {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {nm : Nomm} {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    capeNorm S.cape = true := by
  have h := hn
  rw [S.less] at h
  exact h

/-- **(CAPE-NORM) at the driver's compiles**: at a `done` event of a run of the driver on a table whose bells
have normal socks, the cape of the compile is normal.  No premise about the nomm. -/
theorem capeNorm_of_run {T : Tab} (htb : Total.TabOK T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd e.b nm pes str) : capeNorm S.cape = true := by
  obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1⟩ :=
    compileAll_drv htb l _ _ c log hmem hls (fun _ h => by cases h) h e he hk
  obtain ⟨⟨m, hm⟩, -⟩ := hmb e.b hbo
  exact capeNorm_of_less (hn e.b m hm) S

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

end QRet
end SkaModel
end Formalization
