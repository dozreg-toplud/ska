import proofs.Link.State.SaneCore
import proofs.Total.RetsFit
import proofs.Sound.Interpreter.RetOf

/-!
# A product returns in the shape its caller takes

The part `ret` of `ChecksPass`, which says that no assertion of the interpreter fires (`RetPass`,
`proofs/Sound/Interpreter/ChecksParts.lean`), at the pill's model of the poke.  It is `retPass_of_code`
(`proofs/Sound/Interpreter/RetOf.lean`) at the statement `retCode` of this file, which has no run in it.

* `FitX st`: every straight of the two caches of the state returns in its shape, at the table of shapes of the
  state (`Total.CacheFit (Total.shapeSt st) st.cache`, `proofs/Total/RetsFit.lean`).
* `CoreInvariantT`: `CoreInvariantS`, and the core reads as a state with `FitX`.  The pokes keep it
  (`coreInvariantT_poke`, `coreInvariantT_fast`, from `Total.pokeFit` and `Total.fastFit`), and the pill's core has
  it.
* `fitAt_opt`: `+optimize` keeps the clause: every pass keeps `RetsWf` at one table and one shape
  (`Opt.optArm_parts`, `Opt.switchChains_retsWf`).
* `FitC cr r c`: the core reads as a state at whose table of shapes the code `c` returns in the shape `r`.
* **`retCode`**: `RetCode` at `CoreInvariantT` and `FitC`.  The code that `%dire a |` answers with is `+optimize`
  of the entry of `nary.cache` at `a` (`Fast.step_cached`), which returns in the shape that the table has for
  `a`; `rets.cache` has an entry for `a` behind the poke (`Total.dire_retsSt`), which is that shape
  (`Total.retsSt_le_shapeSt`).  The callee of a tail call has an entry in the table of the caller's state, equal
  to the shape of the caller (`Total.fitAt_jmp`), and the table only grows over the pokes
  (`Total.shapeSt_poke`), so the code of the callee returns in the shape of the caller.  An entry of `rets.cache`
  stays over the pokes (`Total.retsSt_poke`).
* **`retPass_pill`**: the part `ret`.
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
local instance libAtT : LibAt libP := ⟨⟩

/-- **`+optimize` keeps the clause of the shape.** -/
theorem fitAt_opt {sh : RetsOf} {r : Rets} {s c : Straight TM} (hok : Total.OptPre s)
    (hA : Opt.ArgsFree s.nargs s.blocks) (ho : optArm passesH s = some c) (hf : Total.FitAt sh r s) :
    Total.FitAt sh r c := by
  intro R hR
  obtain ⟨sf, bl, hP, hsw, -⟩ := Opt.optArm_parts hok (hf R hR) hA ho
  exact Opt.switchChains_retsWf hsw hP.rets

/-- **Every straight of the two caches returns in its shape**, at the table of shapes of the state. -/
def FitX (st : SX) : Prop := Total.CacheFit (Total.shapeSt st) st.cache

/-- **The invariant of the cores with `FitX`.** -/
def CoreInvariantT : Noun → Prop := fun cr => CoreInvariantS cr ∧ InvFr bridge FitX cr

/-- **The pill's `cor` has `CoreInvariantT`.** -/
theorem coreInvariantT_start : CoreInvariantT cor :=
  ⟨coreInvariantS_start, emptyN (), bridge_hd0,
    fun b s h => by simp [emptyN, Treap.get_empty] at h, fun b s h => by simp [emptyN, Treap.get_empty] at h⟩

/-- **A `%dire` or a `%full` poke that returns keeps `CoreInvariantT`**; both cores read as states, and the
table of shapes and `rets.cache` of the state behind have the entries of the state before. -/
theorem coreInvariantT_poke {cr cr' : Noun} {ov : Ovum} {p : Prod TM}
    (hI : CoreInvariantT cr) (hov : DireOrFull ov) (hp : pkFr bridge pillPoke cr ov = some (p, cr')) :
    CoreInvariantT cr' ∧ ∃ st st' : SX, bridge.dec cr = some st ∧ bridge.dec cr' = some st' ∧
      pillPoke st ov = some (p, st') ∧ InvP st ∧ InvP st' ∧ ArgsX st' ∧ FitX st' ∧
      RetsOf.le (Total.shapeSt st) (Total.shapeSt st') ∧ RetsOf.le (Total.retsSt st) (Total.retsSt st') := by
  have hW := Total.walkGivesOptimizerInputMono
  have hWN := Total.walkGivesOptimizerInput
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  have hsoft : SoftRetX FinMap Total.Regs libP sccFuelX := softRetX_all hWN' sccFuelX libP
  have hS' := (coreInvariantS_poke hI.1 hov hp).1
  obtain ⟨st, st', hd, hInv, hp1, hd', hInv'⟩ := poke_after hW hWN (KP.inv hI.1.1) hov hp
  obtain ⟨st0, hd0, hfit⟩ := hI.2
  rw [hd] at hd0
  cases hd0
  obtain ⟨st2, hd2, hX'⟩ := hS'.2
  rw [hd'] at hd2
  cases hd2
  have hM : QRet.InvM (gul := A 0) libP st := hInv.1.1.at (A 0)
  have hfit' : FitX st' :=
    Total.pokeFit (libS := libP) (gul := A 0) pillArms hsoft hW' hWN' hF hM hov hp1 hfit
  have hsh := Total.shapeSt_poke (libS := libP) (gul := A 0) pillArms hsoft hW' hWN' hF hM hov hp1
  have hrt := Total.retsSt_poke (libS := libP) (gul := A 0) pillArms hsoft hW' hWN' hF hM hov hp1
  exact ⟨⟨hS', st', hd', hfit'⟩, st, st', hd, hd', hp1, hInv, hInv', hX', hfit', hsh, hrt⟩

/-- **A `%fast` poke that returns keeps `CoreInvariantT`.** -/
theorem coreInvariantT_fast {cr cr' : Noun} {r : Bool} {q : Noun} {p : Prod TM} (hI : CoreInvariantT cr)
    (hp : pkFr bridge pillPoke cr (Ovum.fast r q) = some (p, cr')) : CoreInvariantT cr' := by
  have hW := Total.walkGivesOptimizerInputMono
  have hWN := Total.walkGivesOptimizerInput
  refine ⟨coreInvariantS_fast hI.1 hp, ?_⟩
  obtain ⟨st0, hd0, hI0, -⟩ := hI.1.1
  obtain ⟨st1, hd1, hfit⟩ := hI.2
  rw [hd0] at hd1
  cases hd1
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨-, hok'⟩ := invP_fast hW hWN hI0 (bridge.dec_ok cr st0 hd0) hp1
  exact ⟨st', bridge.dec_enc cr _ p st0 st' hd0 hok',
    Total.fastFit pillArms (modelEnv pillSoftSpot) pillFold pillFrozen _ hp1 hfit⟩

/-- **The pokes of the interpreter keep `CoreInvariantT`.** -/
theorem coreInvariantT_keep : PokeKeeps (pkFr bridge pillPoke) CoreInvariantT where
  dire := fun cr b m p cr' hI hp => (coreInvariantT_poke hI (Or.inl ⟨b, m, rfl⟩) hp).1
  full := fun cr s f p cr' hI hp => (coreInvariantT_poke hI (Or.inr ⟨s, f, rfl⟩) hp).1

/-- **The code that a `%dire` poke answers with**: it is of the bell asked; by subject it returns one noun; by
arguments `rets.cache` has an entry for the bell behind the poke, the table of shapes has the same, and the code
returns in it. -/
theorem dire_fit {cr cr' : Noun} {a b : Bell} {m : Bool} {c : Straight TM} {n : Noun} (hK : CoreInvariantT cr)
    (e : pkFr bridge pillPoke cr (Ovum.dire a m) = some (Prod.ir b c n, cr')) :
    ∃ st st' : SX, bridge.dec cr = some st ∧ bridge.dec cr' = some st' ∧
      RetsOf.le (Total.shapeSt st) (Total.shapeSt st') ∧ b = a ∧
      (m = true → Total.FitAt (Total.shapeSt st') Rets.one c) ∧
      (m = false → ∃ v, Total.retsSt st' a = some v ∧ Total.shapeSt st' a = some v ∧
        Total.FitAt (Total.shapeSt st') v c) := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  obtain ⟨-, st, st', hd, hd', hp1, hInv, hInv', hX', hfit', hsh, -⟩ :=
    coreInvariantT_poke hK (Or.inl ⟨a, m, rfl⟩) e
  have hN : InvXN (M := FinMap) (H := Unit) libP st := (hInv.1.1.at (A 0)).n
  have hN' : InvXN (M := FinMap) (H := Unit) libP st' := (hInv'.1.1.at (A 0)).n
  have hp0 := hp1
  simp only [pokeSF] at hp1
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
  simp only [Prod.mk.injEq, Prod.ir.injEq] at he
  obtain ⟨⟨hba, rfl, -⟩, rfl⟩ := he
  obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun _ => hN) hp
  refine ⟨st, p.2, hd, hd', hsh, by first | exact hba | exact hba.symm, fun hm => ?_, fun hm => ?_⟩
  · subst hm
    have hg : Treap.get p.2.cache.mono a = some s0 := by simpa using hc
    exact fitAt_opt (hN'.inv.inv.mono a s0 hg).1 (hX'.1.m a s0 hg) ho (hfit'.1 a s0 hg)
  · subst hm
    have hg : Treap.get p.2.cache.nary a = some s0 := by simpa using hc
    obtain ⟨r, hr, hf⟩ := hfit'.2 a s0 hg
    obtain ⟨v, hv⟩ := Total.dire_retsSt hStep _ hN.inv (hInv.1.1.at (A 0)).nr hp0
    have hv' : Total.shapeSt p.2 a = some v := Total.retsSt_le_shapeSt hN'.inv.inv.inv a v hv
    have e2 : r = v := Option.some.inj (hr.symm.trans hv')
    subst e2
    exact ⟨r, hv, hr, fitAt_opt (hN'.nary a s0 hg).1 (hX'.1.q.q a s0 hg) ho hf⟩

/-- **The code that a `%full` poke answers with returns one noun.** -/
theorem full_fit {cr cr' : Noun} {s f : Noun} {b : Bell} {c : Straight TM} {n : Noun} (hK : CoreInvariantT cr)
    (e : pkFr bridge pillPoke cr (Ovum.full s f) = some (Prod.ir b c n, cr')) :
    ∃ st' : SX, bridge.dec cr' = some st' ∧ Total.FitAt (Total.shapeSt st') Rets.one c := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  obtain ⟨-, st, st', hd, hd', hp1, hInv, hInv', hX', hfit', -, -⟩ :=
    coreInvariantT_poke hK (Or.inr ⟨s, f, rfl⟩) e
  have hN' : InvXN (M := FinMap) (H := Unit) libP st' := (hInv'.1.1.at (A 0)).n
  simp only [pokeSF] at hp1
  obtain ⟨r, hr, hp1⟩ := Option.bind_eq_some_iff.mp hp1
  rw [armsI_jetRoot] at hp1
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
  simp only [Prod.mk.injEq, Prod.ir.injEq] at he
  obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
  obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun h => by cases h) hp
  have hg : Treap.get p.2.cache.mono r.1 = some s0 := by simpa using hc
  exact ⟨p.2, hd', fitAt_opt (hN'.inv.inv.mono r.1 s0 hg).1 (hX'.1.m r.1 s0 hg) ho (hfit'.1 r.1 s0 hg)⟩

/-- **The core reads as a state at whose table of shapes the code returns in the shape `r`.** -/
def FitC (cr : Noun) (r : Rets) (c : Straight TM) : Prop :=
  ∃ st : SX, bridge.dec cr = some st ∧ Total.FitAt (Total.shapeSt st) r c

/-- The code that the poke answers with for the callee of a tail call returns in the shape of the caller. -/
theorem jmp_fit {cr : Noun} {st : SX} {r : Rets} {a : Bell} (hK : CoreInvariantT cr)
    (hd : bridge.dec cr = some st) (ha : Total.shapeSt st a = some r) :
    ∀ (b : Bell) (c : Straight TM) (n : Noun) (cr' : Noun),
      pkFr bridge pillPoke cr (Ovum.dire a false) = some (Prod.ir b c n, cr') → FitC cr' r c := by
  intro b c n cr' e
  obtain ⟨st1, st', hd1, hd', hsh, -, -, hn⟩ := dire_fit hK e
  rw [hd] at hd1
  cases hd1
  obtain ⟨v, -, hv, hf⟩ := hn rfl
  have e2 : v = r := Option.some.inj (hv.symm.trans (hsh a r ha))
  subst e2
  exact ⟨st', hd', hf⟩

/-- **The code that the pokes answer with returns in the shape its caller takes.** -/
theorem retCode : RetCode (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) CoreInvariantT FitC where
  fit := fun r c =>
    { dire := fun cr b m p cr' h hp => by
        obtain ⟨hK, st0, hd0, hf⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, -, hsh, -⟩ := coreInvariantT_poke hK (Or.inl ⟨b, m, rfl⟩) hp
        rw [hd] at hd0
        cases hd0
        exact ⟨hK', st', hd', hf.mono hsh⟩
      full := fun cr s f p cr' h hp => by
        obtain ⟨hK, st0, hd0, hf⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, -, hsh, -⟩ := coreInvariantT_poke hK (Or.inr ⟨s, f, rfl⟩) hp
        rw [hd] at hd0
        cases hd0
        exact ⟨hK', st', hd', hf.mono hsh⟩ }
  kept := fun a v =>
    { dire := fun cr b m p cr' h hp => by
        obtain ⟨hK, hv⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, -, -, hrt⟩ := coreInvariantT_poke hK (Or.inl ⟨b, m, rfl⟩) hp
        rw [retsFr_eq bridge Total.retsSt hd] at hv
        refine ⟨hK', ?_⟩
        rw [retsFr_eq bridge Total.retsSt hd']
        exact hrt a v hv
      full := fun cr s f p cr' h hp => by
        obtain ⟨hK, hv⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, -, -, hrt⟩ := coreInvariantT_poke hK (Or.inr ⟨s, f, rfl⟩) hp
        rw [retsFr_eq bridge Total.retsSt hd] at hv
        refine ⟨hK', ?_⟩
        rw [retsFr_eq bridge Total.retsSt hd']
        exact hrt a v hv }
  fin := fun cr r c o b hK hF hb => by
    obtain ⟨st, hd, hf⟩ := hF
    obtain ⟨f1, f2, f3, f4⟩ := Total.fitAt_fin hf hb
    cases hfin : b.fin with
    | dox v n => exact f1 v n hfin
    | don x => exact f2 x hfin
    | jsp a x => exact f3 a x hfin
    | jsf a x n => exact f4 a x n hfin
    | jmp a v => exact jmp_fit hK hd (Total.fitAt_jmp hf hb (Or.inl ⟨v, hfin⟩))
    | jmf a v n => exact jmp_fit hK hd (Total.fitAt_jmp hf hb (Or.inr ⟨v, n, hfin⟩))
    | _ => exact True.intro
  nary := fun cr a b c n cr' hK e => by
    obtain ⟨st, st', hd, hd', hsh, hba, -, hn⟩ := dire_fit hK e
    obtain ⟨v, hv, -, hf⟩ := hn rfl
    exact ⟨hba, v, by rw [retsFr_eq bridge Total.retsSt hd']; exact hv, st', hd', hf⟩
  mono := fun cr a b c n cr' hK e => by
    obtain ⟨st, st', hd, hd', hsh, hba, hm, -⟩ := dire_fit hK e
    exact ⟨st', hd', hm rfl⟩
  full := fun cr s f b c n cr' hK e => full_fit hK e

/-- **The part `ret`**: on the path that runs, a product returns in the shape its caller takes, and
`rets.cache` keeps the shape of a callee over its run. -/
theorem retPass_pill :
    RetPass Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt)
      (ReachI Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) Pill.cor) :=
  retPass_of_code Glue.libP coreInvariantT_keep
    (reachI_keeps Glue.libP coreInvariantT_keep (fun _ _ _ _ _ hI hp => coreInvariantT_fast hI hp)
      coreInvariantT_start)
    retCode

end Top
end SkaModel
end Formalization
