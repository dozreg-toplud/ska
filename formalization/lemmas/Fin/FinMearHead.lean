import lemmas.Fin.FinMearCold
import lemmas.RunS.RunBornMean

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The head of the trap rebuilt on the cold path of a deferred `%mean` (track FIN, run eighteen)

`mackSame_reb` (`lemmas/Fin/FinMearCold.lean`) has ONE named premise, `hhead`: the head of the rebuilt trap is the
arm's formula.  Since the seventh Hoon round `+soft-emit` hands `+soft-cons` the sock `kno`: the callee's sock with
axis 2 KNOWN as the arm's formula (`softKno`; `So.knit [& fol.b] (So.tel less.b)`).  Here `hhead` is a THEOREM, with
no case split on the need:

* `subjectOf_reb` (`lemmas/RunS/RunBornCut.lean`) is generic in the sock it rebuilds from, so at `kno` it gives
  `Reb nd kno x S` (`x` the trap, which fits `kno` because it fits the bell and its head is the formula);
* under a sock that knows a noun whole, a rebuilt noun IS the noun (`reb_known`); so the head of `S` is the head of
  `x` whatever the need has at axis 2: a register (it holds the head of `x`), a part handed on (it is the part of
  `x`), nothing (the data of `kno` there, which is the formula) (`reb_kno_head`);
* and `S` is `x` rebuilt for the bell's own sock as well (`reb_kno_less`), which is `hreb` of `mackSame_reb`.  The
  one need this fails for is `%none` at the root (the rebuilt noun would be `[fol d]` with `d` the data of the tail
  of the sock); the cold path has a failed try, so its need is not `%none`.

`hhead_of` is the statement at any `tom` and store that hold the pieces of the cut (the premises of
`subjectOf_reb`); `cold_trap` is its instance at the birth of the soft call (the terms of `born_run_eq2`,
`lemmas/RunS/RunBornMean.lean`); `cold_frameRel` is `FrameRel` of the frame pushed there.  What the caller owes:
the trap fits the sock of the bell and is a cell with the bell's formula as its head, which is `trap_of_fits`
(`lemmas/RunS/RunTrapFit.lean`), i.e. `Annot.mean` as it stands.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

/-- **Under a sock that knows the noun whole, the rebuilt noun is the noun.** -/
theorem reb_known : ∀ (nd : NeedOrd) (d y : Noun), Reb nd (Sock.mk Cape.yes d) d y → y = d
  | NeedOrd.none, d, y, h => by
    have h' : y = d ∨ ∃ c d', Sock.mk Cape.yes d = Sock.mk c d' ∧ y = d' := h
    rcases h' with h | ⟨c, d', e, rfl⟩
    · exact h
    · cases e; rfl
  | NeedOrd.pair p q, Noun.cell a b, y, h => by
    have h' : y = C a b ∨ ∃ c e, y = C c e ∧ Reb p (Sock.mk Cape.yes a) a c ∧ Reb q (Sock.mk Cape.yes b) b e := h
    rcases h' with h | ⟨c, e, rfl, h1, h2⟩
    · exact h
    · rw [reb_known p a c h1, reb_known q b e h2]
  | NeedOrd.pair _ _, Noun.atom a, y, h => h
  | NeedOrd.this, _, _, h => h
  | NeedOrd.both _ _, _, _, h => h
  | NeedOrd.lax _ _, _, _, h => h

/-- **The head of a noun rebuilt under `kno` is the formula**: `kno` is `[[& r] [f d]]`, the noun is `[f t]`. -/
theorem reb_kno_head {nd : NeedOrd} {r : Cape} {f d t y : Noun}
    (h : Reb nd (Sock.mk (Cape.cell Cape.yes r) (C f d)) (C f t) y) : ∃ t', y = C f t' := by
  cases nd with
  | none =>
    have h' : y = C f t ∨ ∃ c d', Sock.mk (Cape.cell Cape.yes r) (C f d) = Sock.mk c d' ∧ y = d' := h
    rcases h' with h | ⟨c, d', e, rfl⟩
    · exact ⟨t, h⟩
    · cases e; exact ⟨d, rfl⟩
  | pair p q =>
    have h' : y = C f t ∨ ∃ c e, y = C c e ∧ Reb p (Sock.mk Cape.yes f) f c ∧ Reb q (Sock.mk r d) t e := h
    rcases h' with h | ⟨c, e, rfl, h1, -⟩
    · exact ⟨t, h⟩
    · exact ⟨e, by rw [reb_known p f c h1]⟩
  | this => exact ⟨t, h⟩
  | both _ _ => exact ⟨t, h⟩
  | lax _ _ => exact ⟨t, h⟩

/-- **A noun rebuilt under `kno` is rebuilt under every sock with the tail of `kno`**, where the need is not
`%none` at the root. -/
theorem reb_kno_less {nd : NeedOrd} {r : Cape} {f d t y : Noun} {k : Sock} (hnd : nd ≠ NeedOrd.none)
    (hk : So.tel k = Sock.mk r d)
    (h : Reb nd (Sock.mk (Cape.cell Cape.yes r) (C f d)) (C f t) y) : Reb nd k (C f t) y := by
  cases nd with
  | none => exact absurd rfl hnd
  | pair p q =>
    have h' : y = C f t ∨ ∃ c e, y = C c e ∧ Reb p (Sock.mk Cape.yes f) f c ∧ Reb q (Sock.mk r d) t e := h
    rcases h' with h | ⟨c, e, rfl, h1, h2⟩
    · exact Or.inl h
    · have e1 := reb_known p f c h1
      subst e1
      exact Or.inr ⟨_, e, rfl, Reb.refl p _ _, by rw [hk]; exact h2⟩
  | this => exact h
  | both _ _ => exact h
  | lax _ _ => exact h

/-- **The shape of `kno`** (`softKno` at kind 2, the seventh Hoon round): `[[& r] [f d]]`, `[r d]` the tail of the
sock. -/
theorem kno_shape {k : Sock} (hk : k ≠ Sock.void) (f : Noun) :
    ∃ r d, So.tel k = Sock.mk r d ∧
      So.knit (Sock.mk Cape.yes f) (So.tel k) = Sock.mk (Cape.cell Cape.yes r) (C f d) := by
  have ht := tel_ne_void hk
  cases hT : So.tel k with
  | void => exact absurd hT ht
  | mk r d =>
    refine ⟨r, d, rfl, ?_⟩
    show (if Ca.con Cape.yes r = Cape.no then Sock.dunno else Sock.mk (Ca.con Cape.yes r) (C f d)) = _
    have hc : Ca.con Cape.yes r = Cape.cell Cape.yes r := by simp [Ca.con]
    rw [hc, if_neg (by simp)]

/-- The tail of a cell that fits a sock fits the tail of the sock (no premise on the cape). -/
theorem fits_tel_any {k : Sock} {a b : Noun} (hf : SkaModel.Fits k (C a b)) : SkaModel.Fits (So.tel k) b := by
  cases k with
  | void => exact hf.elim
  | mk c d =>
    cases c with
    | no => cases d <;> trivial
    | yes =>
      have e : C a b = d := hf
      subst e
      show b = b
      rfl
    | cell ch ct =>
      cases d with
      | atom n => trivial
      | cell dh dt =>
        show FitsCape ct dt b
        have hf' : (ch.isNo && ct.isNo) = true ∨ ∃ dh' dt' nh nt, C dh dt = C dh' dt' ∧ C a b = C nh nt ∧
            FitsCape ch dh' nh ∧ FitsCape ct dt' nt := hf
        rcases hf' with h | ⟨_, _, _, _, e1, e2, _, h2⟩
        · have hn : ct.isNo = true := by
            cases hh : ch.isNo <;> simp_all
          cases ct with
          | no => trivial
          | yes => cases hn
          | cell x y => exact Or.inl hn
        · cases e1; cases e2; exact h2

/-- **`hhead` and `hreb` of `mackSame_reb`, at the subject that `+soft-cons` rebuilds from `kno`.**  `[fol t]` is
the trap (it fits the sock of the bell, its head is the formula of the bell); `tom` holds the failed tries of the
cut of the trap, the store holds the nouns of the cut in its registers (the premises of `subjectOf_reb`).  The
subject is there, its head is the formula of the bell, and where the need is not `%none` it is the trap rebuilt
for the sock of the bell. -/
theorem hhead_of (sur : NeedOrd) (bl : Bell) (tom : List (Nat × Noun)) (m : RunSpec.Regs) {t : Noun}
    (htom : ∀ p ∈ tom, slot? p.1 (C bl.fol t) = some p.2)
    {ned : Need} {c : Cut} (hc : softCut sur bl.less ned (C bl.fol t) 1 1 = some c) (hnl : noLax ned = true)
    (hfit : SkaModel.Fits bl.less (C bl.fol t))
    (htr : ∀ t ∈ c.tries, (t.1, t.2.1) ∈ tom) (hown : ∀ o ∈ c.own, HoonMap.get m o.1 = some (some o.2)) :
    ∃ S, subjectOf tom m ned 1 (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less)) = some S ∧
      (∃ t', S = C bl.fol t') ∧ (ned ≠ Need.none → Reb (needToOrd ned) bl.less (C bl.fol t) S) := by
  have hv : bl.less ≠ Sock.void := by
    intro e; rw [e] at hfit; exact hfit.elim
  obtain ⟨r, d, hT, hK⟩ := kno_shape hv bl.fol
  have hft : SkaModel.Fits (Sock.mk r d) t := by rw [← hT]; exact fits_tel_any hfit
  have hfk : SkaModel.Fits (Sock.mk (Cape.cell Cape.yes r) (C bl.fol d)) (C bl.fol t) :=
    Or.inr ⟨bl.fol, d, bl.fol, t, rfl, rfl, rfl, hft⟩
  have hx1 : slot? 1 (C bl.fol t) = some (C bl.fol t) := by simp [slot?, axisPath, axisPathFuel, slotAtPath]
  rw [hK]
  obtain ⟨S, hS, hreb⟩ := subjectOf_reb sur bl.less (C bl.fol t) tom m htom ned (C bl.fol t) 1 _ c (by omega) hx1
    hc hnl hfk htr hown
  refine ⟨S, hS, reb_kno_head hreb, fun hn => reb_kno_less ?_ hT hreb⟩
  cases ned <;> simp_all [needToOrd]

/-- **The trap pushed on the cold path at the birth of the soft call** (the terms of `born_run_eq2`,
`lemmas/RunS/RunBornMean.lean`: `softJump` at kind 2 pushes `[%mean S]`): `S` is there, its head is the formula of
the bell, and it is the trap rebuilt for the sock of the bell. -/
theorem cold_trap (sur : NeedOrd) (bl : Bell) (subNed : Need) (m1 : RunSpec.Regs) {t : Noun} {ct : Cut}
    (hct : softCut sur bl.less subNed (C bl.fol t) 1 1 = some ct) (hnil : ct.tries ≠ [])
    (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hfit : SkaModel.Fits bl.less (C bl.fol t)) :
    ∃ S, subjectOf (ct.tries.map fun t => (t.1, t.2.1)) (fillTries ct.tries (fillOwn ct.own m1)) subNed 1
          (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less)) = some S ∧
      (∃ t', S = C bl.fol t') ∧ Reb (needToOrd subNed) bl.less (C bl.fol t) S := by
  have hx1 : slot? 1 (C bl.fol t) = some (C bl.fol t) := by simp [slot?, axisPath, axisPathFuel, slotAtPath]
  obtain ⟨S, hS, hh, hr⟩ := hhead_of sur bl (ct.tries.map fun t => (t.1, t.2.1))
    (fillTries ct.tries (fillOwn ct.own m1))
    (fun p hp => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hp
      exact softCut_slot sur bl.less (C bl.fol t) subNed (C bl.fol t) 1 ct (by omega) hx1 hct t' ht')
    hct hnl hfit (fun t' ht' => List.mem_map.2 ⟨t', ht', rfl⟩)
    (fun o ho => by
      rw [(fillTries_loc ct.tries).out _ o.1 (fun ⟨t', ht', hin⟩ =>
        softCut_own_tries sur bl.less subNed (C bl.fol t) 1 1 ct hct hnd o ho t' ht' hin)]
      exact fillOwn_get_mem ct.own m1 o ho (softCut_own_nodup sur bl.less subNed (C bl.fol t) 1 1 ct hct hnd))
  refine ⟨S, hS, hh, hr ?_⟩
  intro e
  rw [e, softCut_none] at hct
  cases hct
  exact hnil rfl

/-- **The frame pushed on the cold path stands for `+mink`'s `[%mean trap]`**, at the code table of a state of
the pokes: `frameRel_mear_real` with `hhead` and `hreb` discharged by `cold_trap`. -/
theorem cold_frameRel {M : Type → Type → Type} [Treap M] {L : LongB M} (hK : InvK libT L)
    {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt (realOf L.code) (gneed G) (PureS (realOf L.code)) b s.need)
    (N : Needs) {bl : Bell} {nm : Nomm} (hb : realOf L.code bl = some nm)
    (sur : NeedOrd) {subNed : Need} (hn : gneed G bl = some (needToOrd subNed)) (m1 : RunSpec.Regs) {t : Noun} {ct : Cut}
    (hct : softCut sur bl.less subNed (C bl.fol t) 1 1 = some ct) (hnil : ct.tries ≠ [])
    (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hfit : SkaModel.Fits bl.less (C bl.fol t)) :
    ∃ S, subjectOf (ct.tries.map fun t => (t.1, t.2.1)) (fillTries ct.tries (fillOwn ct.own m1)) subNed 1
          (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less)) = some S ∧
      FrameRel libT N (Tag.mean, S) (Tag.mean, C bl.fol t) := by
  obtain ⟨S, hS, hh, hr⟩ := cold_trap sur bl subNed m1 hct hnil hnl hnd hfit
  exact ⟨S, hS, frameRel_mear_real hK hG hb hn hfit rfl hr hh⟩

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.hhead_of
#print axioms Formalization.SkaModel.QRet.cold_trap
#print axioms Formalization.SkaModel.QRet.cold_frameRel
