import proofs.Sound.Compile.FinProgTop
import proofs.Sound.Interpreter.Statements
import proofs.Sound.Compile.FinQRetPure
import proofs.Sound.Analysis.PokeAna

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The root bell of a `%full` poke: the subject fits it and its formula is the ovum's

The contract asks of the code of a `%full` poke `[u f]` a bell whose sock the subject `u` fits and whose formula is
`f`.  Both are theorems of the scan here, at the bell of the `%ir`:


* `scanArmX_root`: the scan is entered at the root `[[& u] f]` (Hoon 2064), so the root bell that it returns has
  the formula `f` (by computation) and a sock that `u` fits (`skaPoke_root_fits`: the bake only forgets);

* `armsI_jetRoot`: the instance of the final theorem has no jetted root. -/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The root bell of the scan arm of `%full`**: its formula is the formula of the poke, and the subject of the
poke fits its sock. -/
theorem scanArmX_root {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} (hB : InvB lib L) {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    r.1.fol = f ∧ SkaModel.Fits r.1.less s := by
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, held, h5, rfl⟩ := h
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨code, hpi, -⟩ := hB.ghost
  unfold skaPokeB at hk
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, -, he⟩ := hk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  exact ⟨rfl, skaPoke_root_fits env hpi (wf_root s) (normSock_yes s) hroot hsk s rfl⟩

/-- The instance of the pokes of the top statement has no jetted root (`jetRootN`: the top admits no `%jets` poke, so
`jets-hot` stays empty). -/
theorem armsI_jetRoot (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool) :
    ∀ j h b, (armsI A0 env fold frozen).jetRoot j h b = none := fun _ _ _ => rfl

end QRet
end SkaModel
end Formalization

section Axioms
open Formalization.SkaModel.QRet
end Axioms
