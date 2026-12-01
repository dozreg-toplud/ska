import lemmas.Ska.CompGenFour0
import lemmas.Ska.CompHintTree
import lemmas.Ska.CompIndirectWrap

/-!
# Every annotated hint-free, call-free nomm of the shape `shapeOK` is in `Frag0`

README Gaps 12.39, item 12 (s).  `Frag0 lib P f nm` (`CompGenClassS.lean`)
reads the formula `f` only through how `+mink` runs it on the subjects of
`P`.  So the annotation `Annot lib code P f nm` of a hint-free, call-free
nomm (`pure`) gives it, by ONE induction on the annotation
(**`frag0_of_annot`**): the structural cases with the formulas themselves
(`minkCC_cons`, `minkC7_seven`, `minkC6_six`, `minkC3_three`, `minkC4_four`,
`minkC5_five`), the formula forms of a `%7` nomm (`[8 b c]`:
`frag0_eight`, with `+know`'s folded `[0 1]` (`n8g`) or folded pair (`n8l`);
`[9 a c]`: `minkC7_nine`; an inlined `[2 b c]`: `minkC7_inline`), and the
annotations that keep the nomm of another formula (`%memo`, a `%6` whose
test is constant) by `Frag0.as`: the class is closed under `MinkAsP`.  An
atom formula (nomm `[0 0]` by `Annot.crash`) is a leaf, and as the first
operand of a `%5` it runs as `[0 0]` (`MinkC5.atomHead`).

`shapeOK`: what the class still asks of the NOMM (no formula premise is
left): a `[7 p q]` has `p` of `consShape` or `q` without `%6` (the one
clause since C15: a `%10` may hold a `%6`, `Frag0.n10` is structural by
`minkCC_ten`).  **`frag0_iff`**: for an annotated nomm, `Frag0` holds
exactly when the nomm is `pure` and `shapeOK`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-! ## The class is closed under `MinkAsP` and under fewer subjects -/

theorem MinkEq.as {lib : Lib} {P : Noun → Prop} {f' f : Noun} {nm : Nomm} (A : MinkAsP lib P f' f)
    (M : MinkEq lib P f nm) : MinkEq lib P f' nm :=
  fun s hs gul tm r => ⟨fun ⟨_, hn⟩ => let ⟨n', _, h'⟩ := A.fwd hs hn; (M s hs gul tm r).mp ⟨n', h'⟩,
    fun e => A.bwd hs ((M s hs gul tm r).mpr e)⟩

theorem MinkCC.as {lib : Lib} {P : Noun → Prop} {K : Noun → Noun → Option Noun} {f' f fh ft : Noun}
    (A : MinkAsP lib P f' f) (M : MinkCC lib P K f fh ft) : MinkCC lib P K f' fh ft where
  fwd := fun hs hm => by
    obtain ⟨n', hn, h'⟩ := A.fwd hs hm
    obtain ⟨n1, h1, H⟩ := M.fwd hs h'
    exact ⟨n1, Nat.le_trans h1 hn, H⟩
  bwd := fun hs hh =>
    ⟨fun hn => A.bwd hs ((M.bwd hs hh).1 hn), fun x rt ex ht =>
      ⟨fun hn => A.bwd hs (((M.bwd hs hh).2 x rt ex ht).1 hn),
        fun y r ey er => A.bwd hs (((M.bwd hs hh).2 x rt ex ht).2 y r ey er)⟩⟩

theorem MinkC7.as {lib : Lib} {P : Noun → Prop} {f' f fb fc : Noun} (A : MinkAsP lib P f' f)
    (M : MinkC7 lib P f fb fc) : MinkC7 lib P f' fb fc where
  fwd := fun hs hm => by
    obtain ⟨n', hn, h'⟩ := A.fwd hs hm
    obtain ⟨n1, h1, rb, hb, H⟩ := M.fwd hs h'
    refine ⟨n1, Nat.le_trans h1 hn, rb, hb, ?_⟩
    rcases H with H | ⟨u, e, n2, h2, hc⟩
    · exact Or.inl H
    · exact Or.inr ⟨u, e, n2, Nat.le_trans h2 hn, hc⟩
  bwd := fun hs hb =>
    ⟨fun hn => A.bwd hs ((M.bwd hs hb).1 hn), fun u r eu hr => A.bwd hs ((M.bwd hs hb).2 u r eu hr)⟩

theorem MinkC6.as {lib : Lib} {P : Noun → Prop} {f' f fb fc fd : Noun} (A : MinkAsP lib P f' f)
    (M : MinkC6 lib P f fb fc fd) : MinkC6 lib P f' fb fc fd where
  fwd := fun hs hm => by
    obtain ⟨n', hn, h'⟩ := A.fwd hs hm
    obtain ⟨n1, h1, H⟩ := M.fwd hs h'
    exact ⟨n1, Nat.le_trans h1 hn, H⟩
  bwd := fun hs hb =>
    ⟨fun hn => A.bwd hs ((M.bwd hs hb).1 hn), fun r e hc => A.bwd hs ((M.bwd hs hb).2.1 r e hc),
      fun r e hc => A.bwd hs ((M.bwd hs hb).2.2.1 r e hc),
      fun p e h0 h1 => A.bwd hs ((M.bwd hs hb).2.2.2 p e h0 h1)⟩

theorem MinkC4.as {lib : Lib} {P : Noun → Prop} {f' f fb : Noun} (A : MinkAsP lib P f' f)
    (M : MinkC4 lib P f fb) : MinkC4 lib P f' fb where
  fwd := fun hs hm => by
    obtain ⟨n', hn, h'⟩ := A.fwd hs hm
    obtain ⟨n1, h1, H⟩ := M.fwd hs h'
    exact ⟨n1, Nat.le_trans h1 hn, H⟩
  bwd := fun hs hb => A.bwd hs (M.bwd hs hb)

theorem MinkC3.as {lib : Lib} {P : Noun → Prop} {f' f fb : Noun} (A : MinkAsP lib P f' f)
    (M : MinkC3 lib P f fb) : MinkC3 lib P f' fb where
  fwd := fun hs hm => by
    obtain ⟨n', hn, h'⟩ := A.fwd hs hm
    obtain ⟨n1, h1, H⟩ := M.fwd hs h'
    exact ⟨n1, Nat.le_trans h1 hn, H⟩
  bwd := fun hs hb => A.bwd hs (M.bwd hs hb)

theorem MinkC5.as {lib : Lib} {P : Noun → Prop} {f' f fb fc : Noun} (A : MinkAsP lib P f' f)
    (M : MinkC5 lib P f fb fc) : MinkC5 lib P f' fb fc where
  fwd := fun hs hm => by
    obtain ⟨n', hn, h'⟩ := A.fwd hs hm
    obtain ⟨n1, h1, H⟩ := M.fwd hs h'
    exact ⟨n1, Nat.lt_of_lt_of_le h1 hn, H⟩
  bwd := fun hs hb =>
    ⟨fun hn => A.bwd hs ((M.bwd hs hb).1 hn), fun x rc ex hc =>
      ⟨fun hn => A.bwd hs (((M.bwd hs hb).2 x rc ex hc).1 hn),
        fun y ey => A.bwd hs (((M.bwd hs hb).2 x rc ex hc).2 y ey)⟩⟩

/-- **The class is closed under `MinkAsP`**: a formula that `+mink` runs as
`f`, with no more fuel, is in the class with `f`'s nomm. -/
theorem Frag0.as {lib : Lib} {P : Noun → Prop} {f' f : Noun} {nm : Nomm} (h : Frag0 lib P f nm)
    (A : MinkAsP lib P f' f) : Frag0 lib P f' nm := by
  cases h with
  | n0 M => exact Frag0.n0 (M.as A)
  | n1 M => exact Frag0.n1 (M.as A)
  | n10 E ha M hv hq => exact Frag0.n10 (E.as A) ha (M.as A) hv hq
  | cons E M hp hq => exact Frag0.cons (E.as A) (M.as A) hp hq
  | n7 E M hp hq hs => exact Frag0.n7 (E.as A) (M.as A) hp hq hs
  | n6 E M hc ha hb => exact Frag0.n6 (E.as A) (M.as A) hc ha hb
  | n4 E M hp => exact Frag0.n4 (E.as A) (M.as A) hp
  | n3 E M hp => exact Frag0.n3 (E.as A) (M.as A) hp
  | n5 E M hfb hp hq => exact Frag0.n5 (E.as A) (M.as A) hfb hp hq

theorem img_mono {lib : Lib} {P P' : Noun → Prop} (h : ∀ s, P' s → P s) (fb : Noun) :
    ∀ y, Img lib P' fb y → Img lib P fb y :=
  fun _ ⟨x, gul, hx, hm⟩ => ⟨x, gul, h x hx, hm⟩

/-- **The class on fewer subjects.** -/
theorem Frag0.mono {lib : Lib} {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : Frag0 lib P f nm) :
    ∀ {P' : Noun → Prop}, (∀ s, P' s → P s) → Frag0 lib P' f nm := by
  induction h with
  | n0 M => exact fun h => Frag0.n0 (fun s hs => M s (h s hs))
  | n1 M => exact fun h => Frag0.n1 (fun s hs => M s (h s hs))
  | n10 E ha M _ _ ihv ihq => exact fun h => Frag0.n10 (fun s hs => E s (h s hs)) ha (M.mono h) (ihv h) (ihq h)
  | cons E M _ _ ihp ihq => exact fun h => Frag0.cons (fun s hs => E s (h s hs)) (M.mono h) (ihp h) (ihq h)
  | n7 E M _ _ hs ihp ihq =>
    exact fun h => Frag0.n7 (fun s hs => E s (h s hs)) (M.mono h) (ihp h) (ihq (img_mono h _)) hs
  | n6 E M _ _ _ ihc iha ihb =>
    exact fun h => Frag0.n6 (fun s hs => E s (h s hs)) (M.mono h) (ihc h) (iha h) (ihb h)
  | n4 E M _ ih =>
    exact fun h => Frag0.n4 (fun s hs => E s (h s hs)) ⟨fun hs hm => M.fwd (h _ hs) hm, fun hs hb => M.bwd (h _ hs) hb⟩
      (ih h)
  | n3 E M _ ih =>
    exact fun h => Frag0.n3 (fun s hs => E s (h s hs)) ⟨fun hs hm => M.fwd (h _ hs) hm, fun hs hb => M.bwd (h _ hs) hb⟩
      (ih h)
  | n5 E M hfb _ _ ihp ihq =>
    exact fun h => Frag0.n5 (fun s hs => E s (h s hs)) ⟨fun hs hm => M.fwd (h _ hs) hm, fun hs hb => M.bwd (h _ hs) hb⟩
      hfb (ihp h) (ihq h)

/-! ## The formulas that run as another -/

/-- **A `%6` whose test returns the atom `v` on every subject** runs as the
branch `v` names. -/
theorem minkAsP_six {lib : Lib} {P : Noun → Prop} {b c d e : Noun} {v : Nat}
    (hb : ∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A v)))
    (hce : (v = 0 ∧ e = c) ∨ (v = 1 ∧ e = d)) : MinkAsP lib P (n4 (A 6) b c d) e where
  fwd := fun {gul n tm s r} hs hm => by
    obtain ⟨n', hn', rb, hb', hcase⟩ := minkF_sixC hm
    have e0 := mink_det_zero (hb s gul hs) hb'
    subst e0
    rcases hcase with ⟨hnz, _⟩ | ⟨e1, hc⟩ | ⟨e1, hd⟩ | ⟨p, e1, h0, h1, _⟩
    · exact absurd rfl (hnz _)
    · simp only [Tone.zero.injEq, Noun.atom.injEq] at e1
      rcases hce with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact ⟨n', Nat.le_of_lt hn', hc⟩
      · omega
    · simp only [Tone.zero.injEq, Noun.atom.injEq] at e1
      rcases hce with ⟨h, _⟩ | ⟨_, rfl⟩
      · omega
      · exact ⟨n', Nat.le_of_lt hn', hd⟩
    · simp only [Tone.zero.injEq] at e1
      subst e1
      rcases hce with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl h0
      · exact absurd rfl h1
  bwd := fun hs hm => mink_six_of hb hce hs hm

/-- **`[11 [%memo h] f]` with a clue that returns** runs as the call
`[2 [0 1] [1 f]]`. -/
theorem minkAsP_memo {lib : Lib} {P : Noun → Prop} {h f : Noun}
    (hh : ∀ x gul, P x → ∃ c, Mink lib gul [] x h (Tone.zero c)) :
    MinkAsP lib P (n3 (A 11) (C (A Tag.memo) h) f) (n3 (A 2) (slot 1) (quote f)) where
  fwd := fun {gul n tm s r} hs hm => by
    have hst : stopTag Tag.memo = false := by decide
    cases n with
    | zero => simp [minkF] at hm
    | succ n0 =>
      rw [minkF_succ_eq] at hm
      simp only [minkStep, hst, Bool.false_eq_true, if_false] at hm
      have hf : minkF lib gul n0 tm s f = some r := by
        rcases tbind_eq_some hm with ⟨_, _, h1⟩ | ⟨hh', hnz⟩
        · rw [tbind_zero_id] at h1; exact h1
        · obtain ⟨c0, hc0⟩ := hh s gul hs
          exact absurd (mink_det_zero hc0 hh') (hnz c0)
      obtain ⟨n1, rfl⟩ := minkF_pos hf
      exact ⟨n1 + 2, Nat.le_refl _, by rw [minkF_call1]; exact hf⟩
  bwd := fun hs hm => mink_memo_of hh hs (mink_call1.mp hm)

theorem minkF_slot0 {lib : Lib} {gul : Noun} {m : Nat} {tm : Trace} {s : Noun} :
    minkF lib gul (m + 1) tm s (slot 0) = some (Tone.two tm) := by
  rw [minkF_slot, slot?_zero]

theorem mink_slot0 {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {r : Tone} :
    Mink lib gul tm s (slot 0) r ↔ r = Tone.two tm := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨m, rfl⟩ := minkF_pos h
    rw [minkF_slot0] at h
    simp only [Option.some.injEq] at h
    exact h.symm
  · rintro rfl
    exact ⟨1, minkF_slot0⟩

/-- **`[0 0]` runs as an atom formula**: both crash at once. -/
theorem minkAsP_slot0 (lib : Lib) (P : Noun → Prop) (k : Nat) : MinkAsP lib P (slot 0) (A k) where
  fwd := fun {gul n tm s r} _ hm => by
    obtain ⟨m, rfl⟩ := minkF_pos hm
    have e := mink_slot0.mp ⟨_, hm⟩
    subst e
    exact ⟨m + 1, Nat.le_refl _, minkF_atom⟩
  bwd := fun _ hm => by
    rw [mink_atom] at hm
    subst hm
    exact mink_slot0.mpr rfl

/-- **A `%5` whose first operand is an atom** runs `[0 0]` first as well:
both crash at once. -/
theorem MinkC5.atomHead {lib : Lib} {P : Noun → Prop} {f fq : Noun} {k : Nat} (M : MinkC5 lib P f (A k) fq) :
    MinkC5 lib P f (slot 0) fq where
  fwd := fun {s gul n tm r} hs hm => by
    obtain ⟨n', hn', rb, e1, H⟩ := M.fwd hs hm
    obtain ⟨m, rfl⟩ := minkF_pos e1
    rw [minkF_atom] at e1
    simp only [Option.some.injEq] at e1
    subst e1
    refine ⟨m + 1, hn', Tone.two tm, minkF_slot0, ?_⟩
    rcases H with H | ⟨x, ex, _⟩
    · exact Or.inl H
    · cases ex
  bwd := fun {s gul tm rb} hs hb => by
    rw [mink_slot0] at hb
    subst hb
    exact ⟨fun _ => (M.bwd hs (mink_atom.mpr rfl)).1 (fun _ e => by cases e), fun x rc ex _ => Tone.noConfusion ex⟩

/-- **An atom formula as the head of a pair**: `+mink` on any atom is the
cons of an atom formula and anything, both crash at once. -/
theorem minkCC_atom (lib : Lib) (P : Noun → Prop) {K : Noun → Noun → Option Noun} (j k : Nat) (ft : Noun) :
    MinkCC lib P K (A j) (A k) ft where
  fwd := fun {s gul n tm r} _ hm => by
    obtain ⟨m, rfl⟩ := minkF_pos hm
    rw [minkF_atom] at hm
    simp only [Option.some.injEq] at hm
    subst hm
    exact ⟨m + 1, Nat.le_refl _, _, minkF_atom, Or.inl ⟨fun _ e => Tone.noConfusion e, rfl⟩⟩
  bwd := fun {s gul tm rh} _ hh => by
    rw [mink_atom] at hh
    subst hh
    exact ⟨fun _ => mink_atom.mpr rfl, fun x rt ex _ => Tone.noConfusion ex⟩

/-! ## `[8 b c]` -/

/-- **`[8 b c]` as the `%7` nomm `[7 [p r] q]`** (`r` the nomm of `[0 1]`,
`Annot.n8` and `Annot.n8g`): `b` a cell, the formula runs `[b [0 1]]` then
`c` (`minkC7_eight`); `b` an atom, it crashes at once as the atom `0` does
(`minkC7_eightAtom`, `minkCC_atom`). -/
theorem frag0_eight {lib : Lib} {P : Noun → Prop} {b c : Noun} {p r q : Nomm}
    (E : MinkEq lib P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p r) q)) (hb : Frag0 lib P b p)
    (hr : Frag0 lib P (slot 1) r) (hq : Frag0 lib (Img8 lib P b) c q)
    (hs : consShape (Nomm.cons p r) = true ∨ noSix q = true) :
    Frag0 lib P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p r) q) := by
  cases b with
  | atom k =>
    have Mc : MinkCC lib P consK (A 0) (A k) (slot 1) := minkCC_atom lib P 0 k _
    refine Frag0.n7 E (minkC7_eightAtom lib P k c)
      (Frag0.cons (cs_minkEq_cons (pureK_cons p r) Mc hb.minkEq hr.minkEq) Mc hb hr) (hq.mono ?_) hs
    rintro y ⟨x, gul, _, hm⟩
    have := mink_atom.mp hm
    cases this
  | cell a1 a2 =>
    have Mc : MinkCC lib P consK (C (C a1 a2) (slot 1)) (C a1 a2) (slot 1) := minkCC_cons lib P ⟨a1, a2, rfl⟩ _
    refine Frag0.n7 E (minkC7_eight lib P a1 a2 c)
      (Frag0.cons (cs_minkEq_cons (pureK_cons p r) Mc hb.minkEq hr.minkEq) Mc hb hr) (hq.mono ?_) hs
    rintro y ⟨x, gul, hx, n, hm⟩
    obtain ⟨n', _, rh, eh, H⟩ := Mc.fwd hx hm
    rcases H with ⟨hnz, e⟩ | ⟨x1, rfl, rt, et, ⟨hnz, e⟩ | ⟨y1, rfl, e⟩⟩
    · exact absurd e.symm (hnz y)
    · exact absurd e.symm (hnz y)
    · obtain ⟨m, rfl⟩ := minkF_pos et
      rw [minkF_slot1'] at et
      have e : Tone.zero y = Tone.zero (C x1 y1) := e
      simp only [Option.some.injEq, Tone.zero.injEq] at et e
      subst et e
      exact ⟨x, x1, gul, hx, ⟨m + 1, eh⟩, rfl⟩

/-! ## The annotation gives the class -/

/-- **What the class still asks of a hint-free, call-free nomm**: a
`[7 p q]` has `p` of `consShape` or `q` without `%6` (else `p` runs at a
goal with entries: phase F).  Nothing else: since C15 a `%10` may hold a
`%6` (`+into` of a sure goal is the third way of `ConsHow`). -/
def shapeOK : Nomm → Bool
  | Nomm.cons p q => shapeOK p && shapeOK q
  | Nomm.n3 p => shapeOK p
  | Nomm.n4 p => shapeOK p
  | Nomm.n5 p q => shapeOK p && shapeOK q
  | Nomm.n6 c a b => shapeOK c && shapeOK a && shapeOK b
  | Nomm.n7 p q => shapeOK p && shapeOK q && (consShape p || noSix q)
  | Nomm.n10 _ v q => shapeOK v && shapeOK q
  | _ => true

/-- A nomm without `%6` has the shape. -/
theorem shapeOK_of_noSix : ∀ (nm : Nomm), noSix nm = true → shapeOK nm = true
  | Nomm.cons p q, h | Nomm.n5 p q, h => by
    simp only [noSix, Bool.and_eq_true] at h
    simp only [shapeOK, shapeOK_of_noSix p h.1, shapeOK_of_noSix q h.2, Bool.and_self]
  | Nomm.n7 p q, h => by
    simp only [noSix, Bool.and_eq_true] at h
    simp only [shapeOK, shapeOK_of_noSix p h.1, shapeOK_of_noSix q h.2, h.2, Bool.or_true, Bool.and_self]
  | Nomm.n3 p, h | Nomm.n4 p, h => by
    simp only [noSix] at h
    simp only [shapeOK, shapeOK_of_noSix p h]
  | Nomm.n6 _ _ _, h => by simp [noSix] at h
  | Nomm.n10 _ v q, h => by
    simp only [noSix, Bool.and_eq_true] at h
    simp only [shapeOK, shapeOK_of_noSix v h.1, shapeOK_of_noSix q h.2, Bool.and_self]
  | Nomm.n0 _, _ | Nomm.n1 _, _ | Nomm.n2 _ _ _, _ | Nomm.n11s _ _ _, _ | Nomm.n11d _ _ _ _, _ | Nomm.n12 _ _, _
  | Nomm.mean _ _ _ _ _, _ => rfl

theorem minkEq_annot {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (hp : nm.pure = true) (hA : Annot lib code P f nm) : MinkEq lib P f nm :=
  fun s hs gul tm r => mink_pure hok hp hA hs gul tm r

/-- **THE ANNOTATION GIVES THE CLASS**: a hint-free, call-free nomm
(`pure`) of the shape `shapeOK` is in `Frag0` with any formula that
annotates it on `P`, whatever the annotation folded (`+know`'s literals,
constant `%6` tests, `[8 b c]`, `[9 a c]`, inlined calls, `%memo`, atom
formulas). -/
theorem frag0_of_annot {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (hA : Annot lib code P f nm) (hp : nm.pure = true) (hs : shapeOK nm = true) :
    Frag0 lib P f nm := by
  induction hA with
  | @cons P a1 a2 b p q h1 h2 ih1 ih2 =>
    have E := minkEq_annot hok hp (Annot.cons h1 h2)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true] at hs
    exact Frag0.cons E (minkCC_cons lib P ⟨a1, a2, rfl⟩ b) (ih1 hp.1 hs.1) (ih2 hp.2 hs.2)
  | n0 => exact Frag0.n0 (minkEq_annot hok hp Annot.n0)
  | n1 => exact Frag0.n1 (minkEq_annot hok hp Annot.n1)
  | indirect _ _ _ _ => simp [Nomm.pure] at hp
  | direct _ _ _ _ _ _ _ => simp [Nomm.pure] at hp
  | @inline P b c g p q h1 hc h3 ih1 ih3 =>
    have E := minkEq_annot hok hp (Annot.inline h1 hc h3)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true] at hs
    exact Frag0.n7 E (minkC7_inline lib hc) (ih1 hp.1 hs.1.1) (ih3 hp.2 hs.1.2) hs.2
  | @n3 P b p h ih =>
    have E := minkEq_annot hok hp (Annot.n3 h)
    simp only [Nomm.pure] at hp
    simp only [shapeOK] at hs
    exact Frag0.n3 E (minkC3_three lib P b) (ih hp hs)
  | @n4 P b p h ih =>
    have E := minkEq_annot hok hp (Annot.n4 h)
    simp only [Nomm.pure] at hp
    simp only [shapeOK] at hs
    exact Frag0.n4 E (minkC4_four lib P b) (ih hp hs)
  | @n5 P b c p q h1 h2 ih1 ih2 =>
    have E := minkEq_annot hok hp (Annot.n5 h1 h2)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true] at hs
    cases b with
    | cell a1 a2 => exact Frag0.n5 E (minkC5_five lib P _ c) ⟨a1, a2, rfl⟩ (ih1 hp.1 hs.1) (ih2 hp.2 hs.2)
    | atom k =>
      exact Frag0.n5 E (minkC5_five lib P (A k) c).atomHead ⟨_, _, rfl⟩ ((ih1 hp.1 hs.1).as (minkAsP_slot0 lib P k))
        (ih2 hp.2 hs.2)
  | @n6 P b c d p q r h1 h2 h3 ih1 ih2 ih3 =>
    have E := minkEq_annot hok hp (Annot.n6 h1 h2 h3)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true] at hs
    exact Frag0.n6 E (minkC6_six lib P b c d) (ih1 hp.1.1 hs.1.1) (ih2 hp.1.2 hs.1.2) (ih3 hp.2 hs.2)
  | @n7 P b c p q h1 h2 ih1 ih2 =>
    have E := minkEq_annot hok hp (Annot.n7 h1 h2)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true] at hs
    exact Frag0.n7 E (minkC7_seven lib P b c) (ih1 hp.1 hs.1.1) (ih2 hp.2 hs.1.2) hs.2
  | @n8 P b c p q h1 h2 ih1 ih2 =>
    have E := minkEq_annot hok hp (Annot.n8 h1 h2)
    simp only [Nomm.pure, Bool.and_eq_true, Bool.and_true] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true, Bool.and_true] at hs
    exact frag0_eight E (ih1 hp.1 hs.1.1) (Frag0.n0 (minkEq_n0 lib P 1)) (ih2 hp.2 hs.1.2) hs.2
  | @n9 P axis c q r h1 h2 ih1 ih2 =>
    have E := minkEq_annot hok hp (Annot.n9 h1 h2)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true] at hs
    exact Frag0.n7 E (minkC7_nine lib P axis c) (ih1 hp.1 hs.1.1) (ih2 hp.2 hs.1.2) hs.2
  | @n10 P axis v t p q ha h1 h2 ih1 ih2 =>
    have E := minkEq_annot hok hp (Annot.n10 ha h1 h2)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true] at hs
    exact Frag0.n10 E ha (minkCC_ten lib P ha v t) (ih1 hp.1 hs.1) (ih2 hp.2 hs.2)
  | n11s _ _ => simp [Nomm.pure] at hp
  | n11d _ _ _ _ => simp [Nomm.pure] at hp
  | n11c _ _ _ _ => simp [Nomm.pure] at hp
  | mean _ _ _ _ => simp [Nomm.pure] at hp
  | n12 _ _ _ _ => simp [Nomm.pure] at hp
  | bare _ => simp [Nomm.pure] at hp
  | memo hh _ ih => exact (ih hp hs).as (minkAsP_memo hh)
  | crash hc => exact Frag0.n0 (minkEq_annot hok hp (Annot.crash hc))
  | fold hv => exact Frag0.n1 (minkEq_annot hok hp (Annot.fold hv))
  | six0 hb _ ih => exact (ih hp hs).as (minkAsP_six hb (Or.inl ⟨rfl, rfl⟩))
  | six1 hb _ ih => exact (ih hp hs).as (minkAsP_six hb (Or.inr ⟨rfl, rfl⟩))
  | @n8g P b c p r q h1 h2 h3 ih1 ih2 ih3 =>
    have E := minkEq_annot hok hp (Annot.n8g h1 h2 h3)
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true] at hs
    exact frag0_eight E (ih1 hp.1.1 hs.1.1.1) (ih2 hp.1.2 hs.1.1.2) (ih3 hp.2 hs.1.2) hs.2
  | @n8l P b c y d q hb h2 ih2 =>
    have E := minkEq_annot hok hp (Annot.n8l hb h2)
    simp only [Nomm.pure, Bool.true_and] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.true_and] at hs
    refine Frag0.n7 E (minkC7_eightL lib hb) (Frag0.n1 (minkEq_n1 lib P _)) ((ih2 hp hs.1).mono ?_) (Or.inl rfl)
    rintro z ⟨x, gul, hx, n, hm⟩
    obtain ⟨m, rfl⟩ := minkF_pos hm
    rw [minkF_succ_eq] at hm
    simp only [minkStep, Option.some.injEq, Tone.zero.injEq] at hm
    obtain ⟨hby, rfl⟩ := hb x gul hx
    exact ⟨x, y, gul, hx, hby, hm.symm⟩
  | bareLit _ _ => simp [Nomm.pure] at hp

/-- **A nomm of the class has the shape.** -/
theorem Frag0.shapeOK {lib : Lib} {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : Frag0 lib P f nm) :
    shapeOK nm = true := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | n10 _ _ _ _ _ ihv ihq => simp [Comp.shapeOK, ihv, ihq]
  | cons _ _ _ _ ihp ihq => simp [Comp.shapeOK, ihp, ihq]
  | n7 _ _ _ _ hs ihp ihq =>
    rcases hs with hs | hs <;> simp [Comp.shapeOK, ihp, ihq, hs]
  | n6 _ _ _ _ _ ihc iha ihb => simp [Comp.shapeOK, ihc, iha, ihb]
  | n4 _ _ _ ih => simp [Comp.shapeOK, ih]
  | n3 _ _ _ ih => simp [Comp.shapeOK, ih]
  | n5 _ _ _ _ _ ihp ihq => simp [Comp.shapeOK, ihp, ihq]

/-- **THE CLASS, EXACTLY**: for a nomm annotated by `f` on `P`, `Frag0`
holds exactly when the nomm is hint-free and call-free (`pure`) and has the
shape `shapeOK`. -/
theorem frag0_iff {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (hA : Annot lib code P f nm) :
    Frag0 lib P f nm ↔ nm.pure = true ∧ shapeOK nm = true :=
  ⟨fun h => ⟨h.pure, h.shapeOK⟩, fun h => frag0_of_annot hok hA h.1 h.2⟩

end Comp
end SkaModel
end Formalization
