import lemmas.RunS.RunBornMean

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The frame of (BORN-MEAN), read off: the cold frame is the trap rebuilt, with the formula at its head

Track RN1, run forty-two, 2026-12-23.  `born_law2C` (`lemmas/RunS/RunBornMean.lean`) says which mean frame the born
blocks of a deferred `%mean` push (`BornFrame`): `[%meaf bell parts]` on the hot path, `[%mean S]` on the cold one,
`S` what `+soft-cons` takes back.  The walk needs the cold frame read off INSIDE `lemmas/RunS` (the node fact
`cold` of the class `BlurAt`, `MeanFrames.cold`, takes `Reb` and the head of `S`), so the chain that track FIN
proved in `lemmas/Fin/FinMearHead.lean` (run eighteen: `reb_known`, `reb_kno_head`, `reb_kno_less`, `kno_shape`,
`fits_tel_any`, `hhead_of`, `cold_trap`, all in the namespace `QRet`) stands here again in the namespace
`RunSpec`, word for word: it reads only `subjectOf_reb` (`RunBornCut.lean`) and the shape of `kno`.  FIN's
originals may become these.

* `BornFrame.reb` (was the leaf `RunBornFrame.lean`): the frame at a subject `[fol.bell t]` that fits.
* `BornFrame.alike`: **the frame of (BORN-MEAN) is alike, as a frame of a trace register, to the frame
  `[%mean trap]` of the reference**, from the node facts `hot` and `cold` of the oracle of the answers.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}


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
theorem hhead_of (sur : NeedOrd) (bl : Bell) (tom : List (Nat × Noun)) (m : Regs) {t : Noun}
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
theorem cold_trap (sur : NeedOrd) (bl : Bell) (subNed : Need) (m1 : Regs) {t : Noun} {ct : Cut}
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

/-- **The frame of (BORN-MEAN) at a subject with the arm's formula at its head**: the frame of the hot path with
the split of the subject, or a plain `%mean` frame whose trap has the arm's formula at its head and is `Reb` of
the subject. -/
theorem BornFrame.reb {bl : Bell} {subNed : Need} {sur : NeedOrd} {t : Noun} {fr : Frame}
    (h : BornFrame bl subNed sur (C bl.fol t) fr) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hfit : SkaModel.Fits bl.less (C bl.fol t)) :
    (∃ vals, split (needToOrd subNed) (C bl.fol t) = some vals ∧ fr = (Tag.meaf, C bl.toNoun (listNoun id vals))) ∨
    ∃ t', fr = (Tag.mean, C bl.fol t') ∧ Reb (needToOrd subNed) bl.less (C bl.fol t) (C bl.fol t') := by
  rcases h with h | ⟨ct, m1, S, hct, hnil, hS, rfl⟩
  · exact Or.inl h
  · obtain ⟨S', hS', ⟨t', rfl⟩, hr⟩ := cold_trap sur bl subNed m1 hct hnil hnl hnd hfit
    rw [hS] at hS'
    cases hS'
    exact Or.inr ⟨t', rfl, hr⟩

/-- **The frame of (BORN-MEAN) is alike, as a frame of a trace register, to the frame of the reference**: at a
trap that fits the sock of the bell and has its formula at its head, at a bell whose formula is a cell, by the
node facts `hot` and `cold`. -/
theorem BornFrame.alike {O : Oracle σ} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (hO : OracleAtA O ans gul code env n k) {bl : Bell} {subNed : Need} {bNed sur : NeedOrd} {x : Noun} {fr : Frame}
    (h : BornFrame bl subNed sur x fr) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hord : needToOrd subNed = bNed) (hbn : env.need bl = some bNed) (hnb : ∃ nb, code bl = some nb)
    (hfit : SkaModel.Fits bl.less x) (hhead : ∃ t, x = C bl.fol t) (hcell : ∃ a c, bl.fol = C a c) :
    blurT fr = blurT (Tag.mean, x) := by
  obtain ⟨t, rfl⟩ := hhead
  subst hord
  rcases h.reb hnl hnd hfit with ⟨vals, hs, rfl⟩ | ⟨t', rfl, hr⟩
  · exact hO.mean.hot bl _ _ vals hbn hnb hcell hfit ⟨t, rfl⟩ hs
  · exact hO.mean.cold bl _ _ _ hbn hnb hfit ⟨t, rfl⟩ hr ⟨t', rfl⟩

#print axioms cold_trap
#print axioms BornFrame.reb
#print axioms BornFrame.alike

end Formalization.SkaModel.RunSpec
