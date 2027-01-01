import proofs.Link.State.ArityCore
import proofs.Sound.Interpreter.ClueOf
import proofs.Sound.Optimizer.GapOpt

/-!
# The part `clue` of the checks: the clue registers hold values where they are read

`cluePass_of_code` (`proofs/Sound/Interpreter/ClueOf.lean`) takes two statements about the code that the pokes
answer with.  The counts of the calls are `arityCode` (`ArityCore.lean`).  The other, `ClueCode`, says that on
every path from the entry of such code, started with enough values, every real read finds a value; the real
reads of `%hdp`, `%hde` and `%htp` have the clue register (`Path.poleReads`).  This file proves it at the pill's
model of the poke.

* `dire_entry`, `full_entry`: the code that a poke answers with is `+optimize` of an entry `s0` of a cache of the
  state behind the poke (`Fast.step_cached`).  That state has the invariant `InvP`, so its entries have `EntryOK`
  on every list of at least `n-args` values, against every oracle (`CacheOpt.entry`, which is static: the
  certificate of the registers that may hold poison, `proofs/Sound/Optimizer/EntryStatic.lean`), and what
  `+optimize` returns keeps `EntryOK` (`CacheOpt.keeps`); `+optimize` keeps `n-args` (`Opt.optArm_need`).
* **`clueCode`**: `ClueCode` at `CoreInvariantA`, the first conjunct `ReadsOK` of `EntryOK`.
* **`cluePass_pill`**: the part `clue`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `SaneCore.lean`). -/
local instance libAtC : LibAt libP := ⟨⟩

/-- **The code that a `%dire` poke answers with has `EntryOK`** on every list of at least `n-args` values, against
every oracle. -/
theorem dire_entry {cr cr' : Noun} {a b : Bell} {m : Bool} {c : Straight TM} {n : Noun} (hK : CoreInvariantA cr)
    (e : pkFr bridge pillPoke cr (Ovum.dire a m) = some (Prod.ir b c n, cr')) (args : List Noun)
    (hle : c.nargs ≤ args.length) : EntryAll libP c args := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  obtain ⟨-, st, st', hd, hd', hp1, hInv, hInv', hA', -⟩ := coreInvariantA_poke hK (Or.inl ⟨a, m, rfl⟩) e
  have hN : InvXN (M := FinMap) (H := Unit) libP st := (hInv.1.1.at (A 0)).n
  simp only [pokeSF] at hp1
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
  simp only [Prod.mk.injEq, Prod.ir.injEq] at he
  obtain ⟨⟨hba, rfl, -⟩, rfl⟩ := he
  obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun _ => hN) hp
  have hCO : CacheOpt libP p.2 := cacheOpt_static keepsCache p.2 hInv'
  obtain ⟨-, hna⟩ := Opt.optArm_need ho
  have hg : Treap.get p.2.cache.mono a = some s0 ∨ Treap.get p.2.cache.nary a = some s0 := by
    cases m with
    | true => exact Or.inl (by simpa using hc)
    | false => exact Or.inr (by simpa using hc)
  intro σ O gul st2 t
  exact ((hCO.keeps a s0 _ hg ho).2.2.2 libP σ O gul st2 args t
    (hCO.entry a s0 args hg (by rw [← hna]; exact hle) σ O gul st2 t)).2

/-- **The code that a `%full` poke answers with has `EntryOK`** on every list of at least `n-args` values, against
every oracle. -/
theorem full_entry {cr cr' : Noun} {s f : Noun} {b : Bell} {c : Straight TM} {n : Noun} (hK : CoreInvariantA cr)
    (e : pkFr bridge pillPoke cr (Ovum.full s f) = some (Prod.ir b c n, cr')) (args : List Noun)
    (hle : c.nargs ≤ args.length) : EntryAll libP c args := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  obtain ⟨-, st, st', hd, hd', hp1, hInv, hInv', hA', -⟩ := coreInvariantA_poke hK (Or.inr ⟨s, f, rfl⟩) e
  simp only [pokeSF] at hp1
  obtain ⟨r, hr, hp1⟩ := Option.bind_eq_some_iff.mp hp1
  rw [armsI_jetRoot] at hp1
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
  simp only [Prod.mk.injEq, Prod.ir.injEq] at he
  obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
  obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun h => by cases h) hp
  have hg : Treap.get p.2.cache.mono r.1 = some s0 := by simpa using hc
  have hCO : CacheOpt libP p.2 := cacheOpt_static keepsCache p.2 hInv'
  obtain ⟨-, hna⟩ := Opt.optArm_need ho
  intro σ O gul st2 t
  exact ((hCO.keeps r.1 s0 _ (Or.inl hg) ho).2.2.2 libP σ O gul st2 args t
    (hCO.entry r.1 s0 args (Or.inl hg) (by rw [← hna]; exact hle) σ O gul st2 t)).2

/-- **Every real read of the code that the pokes answer with finds a value**, the clue registers of `%hdp`,
`%hde` and `%htp` among them. -/
theorem clueCode : ClueCode libP (pkFr bridge pillPoke) CoreInvariantA where
  dire := fun cr a mono b c n cr' b0 hK e hb0 O gul st2 vals t hle es y k hs hk =>
    (dire_entry hK e vals hle _ O gul st2 t).1 es y k ⟨b0, hb0, hs⟩ hk
  full := fun cr s f b c n cr' b0 hK e hb0 O gul st2 vals t hle es y k hs hk =>
    (full_entry hK e vals hle _ O gul st2 t).1 es y k ⟨b0, hb0, hs⟩ hk

/-- **The part `clue`**: on the path that runs, the clue register of each `%hdp`, `%hde` and `%htp` holds a
value. -/
theorem cluePass_pill :
    CluePass Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt)
      (ReachI Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) Pill.cor) :=
  cluePass_of_code Glue.libP coreInvariantA_keep
    (reachI_keeps Glue.libP coreInvariantA_keep (fun _ _ _ _ _ hI hp => coreInvariantA_fast hI hp)
      coreInvariantA_start)
    arityCode clueCode

end Top
end SkaModel
end Formalization
