import proofs.Sound.Analysis.AppMask
import proofs.Sound.Analysis.FolLoopSound
import proofs.Sound.Analysis.WantMono

/-!
# `fol-loop` is sound on the subjects of its code requirement

The cases here (`rgood_op0` to `rgood_op12`, `rgood_cons`, `rgood_call`) are
those of the induction over `fol-loop`, relative to the code requirement.  A run of `fol-loop` in a function on the subject sock
`bus` reaches a noun `z` from a subject `X'` of `app:ca W bus`, where `W`
covers the final `want` of the function; what holds of `z` is `RP`: the
provenance invariant on `X'` and the static condition of the subject sock
(`StatOK`).  The result is `RGood`:

* `annot`: the nomm satisfies `Annot` on the nouns reached so (`RSub`);
* `prod`: every product, from a noun reached so, is reached so with the
  product sock and provenance;
* `saf`, `safe`, `sff` as in `Good`, the last two on the nouns reached so,
  and `sff` given that `W` covers the provenance of the product.

The table is assumed to be right relative to the call site (`RTab`): the
callee's code requirement holds of every noun that fits it cut down to what
it uses of the call's subject sock, the bell has code, and on every subject
of its code requirement the callee's product satisfies the provenance
invariant and the static condition on the call's subject sock.  The
function's subject sock is assumed well formed (`WellFormed`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **What the relative proofs assume of the table of callees**, for an
answer `d` to a call of `f` on the subject sock `s`. -/
structure RTab (lib : Lib) (code : Bell → Option Nomm) (tab : Tab) : Prop where
  less : ∀ s f d lc dl, tab s f = some d → s ≠ Sock.void → d.less = Sock.mk lc dl →
    ∀ y, Fits (Ca.app lc s) y → Fits d.less y
  code : ∀ s f d, tab s f = some d → ∃ nb, code ⟨d.less, f⟩ = some nb
  prod : ∀ s f d, tab s f = some d → s ≠ Sock.void → ∀ y gul p, Fits d.less y →
    Mink lib gul [] y f (Tone.zero p) → ProvR y d.prod d.map p ∧ StatOK s d.prod d.map

/-- What holds of a result `out` of `fol-loop` on `fol` and `sub`, relative
to the code requirement. -/
structure RGood (lib : Lib) (code : Bell → Option Nomm) (bus : Sock) (W : Cape) (fol : Noun)
    (sub : Anno) (out : FolOut) : Prop where
  annot : Annot lib code (RSub bus W sub) fol out.nomm
  prod : ∀ X' z gul p, RP bus W sub X' z → Mink lib gul [] z fol (Tone.zero p) →
    RP bus W out.prod X' p
  saf : out.saf = true →
    ∃ d, out.prod.sock = Sock.mk Cape.yes d ∧ ∀ x gul, RSub bus W sub x → Mink lib gul [] x fol (Tone.zero d)
  safe : safeNomm out.nomm = true →
    ∀ x gul, RSub bus W sub x → ∃ c, Mink lib gul [] x fol (Tone.zero c)
  sff : safeFolFol out.nomm = true → ∀ d, out.prod.sock = Sock.mk Cape.yes d →
    (∀ q, (distribute Cape.yes out.prod.src).Has q → W.Has q) →
    ∀ x gul, RSub bus W sub x → Mink lib gul [] x fol (Tone.zero d)

/-- `W` covers the `want` of `g`. -/
def WCov (W : Cape) (g : Gen) : Prop := ∀ q, g.want.Has q → W.Has q

theorem WCov.of_le {W : Cape} {g g' : Gen} (h : WCov W g') (hl : WantLe g g') : WCov W g :=
  fun q hq => h q (hl q hq)

/-- Every result of the recursion whose `want` `W` covers is `RGood`. -/
def GoRGood (lib : Lib) (code : Bell → Option Nomm) (bus : Sock) (W : Cape) (go : FolGo) : Prop :=
  ∀ fol sub mk bc df gen out gen', go fol sub mk bc df gen = some (out, gen') → WCov W gen' →
    RGood lib code bus W fol sub out

/-! ## Helpers -/

theorem provO_yes (y n : Noun) : ProvO y (Sock.mk Cape.yes n) (A 0) (some n) where
  nonvoid := by simp
  exact := exactAt_zero _ _
  const := fun π _ => fitsOpt_sockAt π (show Fits (Sock.mk Cape.yes n) n from rfl)
  dark := fun π _ h => absurd h (capeAt_yes_ne_dark π)

theorem RGood.of_plain {lib : Lib} {code : Bell → Option Nomm} {bus : Sock} {W : Cape} {fol : Noun}
    {sub : Anno} {out : FolOut} (ha : Annot lib code (RSub bus W sub) fol out.nomm)
    (hp : ∀ X' z gul p, RP bus W sub X' z → Mink lib gul [] z fol (Tone.zero p) → RP bus W out.prod X' p)
    (hsaf : out.saf = false) (hs : safeNomm out.nomm = false) (hf : safeFolFol out.nomm = false) :
    RGood lib code bus W fol sub out where
  annot := ha
  prod := hp
  saf := fun h => by rw [hsaf] at h; cases h
  safe := fun h => by rw [hs] at h; cases h
  sff := fun h => by rw [hf] at h; cases h

theorem RGood.of_dunno {lib : Lib} {code : Bell → Option Nomm} {bus : Sock} {W : Cape} {fol : Noun}
    {sub : Anno} {out : FolOut} (ha : Annot lib code (RSub bus W sub) fol out.nomm)
    (hd : out.prod = Anno.dunno) (hsaf : out.saf = false) (hs : safeNomm out.nomm = false) :
    RGood lib code bus W fol sub out where
  annot := ha
  prod := fun X' z _ _ hz _ => by
    rw [hd]; exact ⟨hz.req, provO_iff.mp (provO_dunno X' _), statOK_dunno _ _⟩
  saf := fun h => by rw [hsaf] at h; cases h
  safe := fun h => by rw [hs] at h; cases h
  sff := fun _ d he _ _ _ => by rw [hd] at he; cases he

/-- A result of a formula that crashes at once: the nomm is `[%0 0]` and the product is `%void`. -/
theorem RGood.of_crash {lib : Lib} {code : Bell → Option Nomm} {bus : Sock} {W : Cape} {fol : Noun}
    {sub : Anno} {out : FolOut} (hc : CrashesAtOnce lib fol) (hfs : ∀ P, FuelSame lib P fol)
    (hn : out.nomm = Nomm.n0 0)
    (hd : out.prod.sock = Sock.void) (hsaf : out.saf = false) :
    RGood lib code bus W fol sub out where
  annot := by rw [hn]; exact Annot.crash hc (hfs _)
  prod := fun _ z gul _ _ hm => by cases Mink.det hm (hc gul [] z)
  saf := fun h => by rw [hsaf] at h; cases h
  safe := fun h => by rw [hn] at h; cases h
  sff := fun _ d he _ _ _ => by rw [hd] at he; cases he

theorem RGood.transfer {lib : Lib} {code : Bell → Option Nomm} {bus : Sock} {W : Cape} {fol fol' : Noun}
    {sub : Anno} {out : FolOut} (G : RGood lib code bus W fol' sub out)
    (heq : ∀ x gul p, RSub bus W sub x → (Mink lib gul [] x fol (Tone.zero p) ↔ Mink lib gul [] x fol' (Tone.zero p)))
    (ha : Annot lib code (RSub bus W sub) fol out.nomm) : RGood lib code bus W fol sub out where
  annot := ha
  prod := fun X' z gul p hz hm => G.prod X' z gul p hz ((heq z gul p ⟨X', hz⟩).mp hm)
  saf := fun hs => by
    obtain ⟨d, hd, md⟩ := G.saf hs
    exact ⟨d, hd, fun x gul hx => (heq x gul d hx).mpr (md x gul hx)⟩
  safe := fun hn x gul hx => by
    obtain ⟨c, mc⟩ := G.safe hn x gul hx
    exact ⟨c, (heq x gul c hx).mpr mc⟩
  sff := fun hn d hd hW x gul hx => (heq x gul d hx).mpr (G.sff hn d hd hW x gul hx)

theorem rsub_img {lib : Lib} {bus : Sock} {W : Cape} {sub a : Anno} {b : Noun}
    (h : ∀ X' z gul y, RP bus W sub X' z → Mink lib gul [] z b (Tone.zero y) → RP bus W a X' y) :
    ∀ y, Img lib (RSub bus W sub) b y → RSub bus W a y := by
  intro y ⟨x, gul, ⟨X', hx⟩, hm⟩
  exact ⟨X', h X' x gul y hx hm⟩

theorem slot_of_slotO {a : Nat} {q : List Bool} {x d : Noun} (hq : axisPath a = some q)
    (h : slotO (some x) q = some d) : slot? a x = some d := by
  simpa [slot?, hq, slotO] using h

section Cases

variable {lib : Lib} {code : Bell → Option Nomm} {tab : Tab} {go : FolGo} {bus : Sock} {W : Cape}
  {fol : Noun} {sub : Anno} {mk : Option Noun} {bc df : Bool} {gen gen' : Gen} {out : FolOut}

/-! ## The cases without calls -/

theorem rgood_other (hs : shape fol = Shape.other)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) : RGood lib code bus W fol sub out := by
  simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact RGood.of_crash (shape_other_crashes hs lib) (shape_other_fuel hs lib) rfl rfl rfl

theorem rgood_op1 {p : Noun} (hs : shape fol = Shape.op1 p)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact {
    annot := Annot.n1
    prod := fun X' _ _ _ hz hm => by
      rw [mink_inv_n1 hm]; exact ⟨hz.req, provO_iff.mp (provO_yes X' p), statOK_zero _ _⟩
    saf := fun _ => ⟨p, rfl, fun x _ _ => mink_mk_n1 x p⟩
    safe := fun _ x _ _ => ⟨p, mink_mk_n1 x p⟩
    sff := fun _ d he _ x _ _ => by cases he; exact mink_mk_n1 x _ }

theorem rgood_op0 {p : Nat} (hs : shape fol = Shape.op0 p)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨pr, hpr, rfl, rfl⟩ := h
  refine ⟨Annot.n0, ?_, fun h => (by cases h), fun h => (by cases h), ?_⟩
  · intro X' z gul y hz hm
    have hy := mink_inv_n0 hm
    split at hpr
    · rename_i h0; subst h0; cases (slot?_zero z).symm.trans hy
    · split at hpr
      · rename_i h1; subst h1; cases hpr
        simp only [slot?_one, Option.some.injEq] at hy
        subst hy; exact hz
      · rename_i h0 h1
        obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hpr
        obtain ⟨q, hq⟩ := axisPath_pos p (by omega)
        rw [pull_eq_sockAt (by omega) hq] at hs'
        cases hs'
        refine ⟨hz.req, ?_, statOK_slot hz.stat (by omega) hq⟩
        have := provO_slot (provO_iff.mpr hz.prov) (by omega) hq
        have e : slotO (some z) q = some y := by simpa [slot?, hq, slotO] using hy
        rw [e] at this
        exact provO_iff.mp this
  · intro _ d he hW x gul ⟨X', hz⟩
    split at hpr
    · cases hpr; cases he
    · split at hpr
      · rename_i h1; subst h1; cases hpr
        have := known_at (provO_iff.mpr hz.prov) hz.stat hz.req [] (by simpa [springAt] using hW) he
        simp only [slotO_nil, Option.some.injEq] at this
        subst this
        exact mink_mk_n0 (slot?_one _)
      · rename_i h0 h1
        obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hpr
        obtain ⟨q, hq⟩ := axisPath_pos p (by omega)
        rw [pull_eq_sockAt (by omega) hq] at hs'
        cases hs'
        have hsl : springAt sub.src q = Pi.slot sub.src p := by
          have := springAt_slot p sub.src q [] (by omega) hq
          simpa [springAt] using this.symm
        have := known_at (provO_iff.mpr hz.prov) hz.stat hz.req q (by rw [hsl]; exact hW) he
        exact mink_mk_n0 (slot_of_slotO hq this)

theorem rgood_op3 (IH : GoRGood lib code bus W go) (hM : GoMono go) {a b : Noun}
    (hs : shape fol = Shape.op3 a b) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, g1⟩, h1, rfl, rfl⟩ := h
  exact RGood.of_dunno (Annot.n3 (IH _ _ _ _ _ _ _ _ h1 hW).annot) rfl rfl rfl

theorem rgood_op4 (IH : GoRGood lib code bus W go) {a b : Noun}
    (hs : shape fol = Shape.op4 a b) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, g1⟩, h1, rfl, rfl⟩ := h
  exact RGood.of_dunno (Annot.n4 (IH _ _ _ _ _ _ _ _ h1 hW).annot) rfl rfl rfl

theorem rgood_op5 (IH : GoRGood lib code bus W go) (hM : GoMono go) {a b q : Noun}
    (hs : shape fol = Shape.op5 a b q) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, g1⟩, h1, ⟨q', g2⟩, h2, rfl, rfl⟩ := h
  exact RGood.of_dunno (Annot.n5 (IH _ _ _ _ _ _ _ _ h1 (hW.of_le (hM _ _ _ _ _ _ _ _ h2))).annot
    (IH _ _ _ _ _ _ _ _ h2 hW).annot) rfl rfl rfl

theorem rgood_op12 (IH : GoRGood lib code bus W go) (hM : GoMono go) {a b q : Noun}
    (hs : shape fol = Shape.op12 a b q) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, g1⟩, h1, ⟨q', g2⟩, h2, rfl, rfl⟩ := h
  exact RGood.of_dunno (Annot.n12 (IH _ _ _ _ _ _ _ _ h1 (hW.of_le (hM _ _ _ _ _ _ _ _ h2))).annot
    (IH _ _ _ _ _ _ _ _ h2 hW).annot) rfl rfl rfl

theorem rgood_op6 (IH : GoRGood lib code bus W go) (hM : GoMono go) {a b q r : Noun}
    (hs : shape fol = Shape.op6 a b q r) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, g1⟩, h1, ⟨q', g2⟩, h2, ⟨r', g3⟩, h3, rfl, rfl⟩ := h
  have W3 : WCov W g3 := hW
  have W2 : WCov W g2 := hW.of_le (hM _ _ _ _ _ _ _ _ h3)
  have W1 : WCov W g1 := W2.of_le (hM _ _ _ _ _ _ _ _ h2)
  have Gq := IH _ _ _ _ _ _ _ _ h2 W2
  have Gr := IH _ _ _ _ _ _ _ _ h3 W3
  refine RGood.of_plain (Annot.n6 (IH _ _ _ _ _ _ _ _ h1 W1).annot Gq.annot Gr.annot) ?_ rfl rfl rfl
  intro X' x gul y hx hm
  rcases mink_inv_n6 hm with hc | hd
  · have R := Gq.prod X' x gul y hx hc
    exact ⟨R.req, provO_iff.mp (provO_doubleInt_left _ _ (provO_iff.mpr R.prov)),
      statOK_doubleInt_left _ _ R.prov.nonvoid R.stat⟩
  · have R := Gr.prod X' x gul y hx hd
    exact ⟨R.req, provO_iff.mp (provO_doubleInt_right _ _ (provO_iff.mpr R.prov)),
      statOK_doubleInt_right _ _ R.prov.nonvoid R.stat⟩

theorem rgood_op7 (IH : GoRGood lib code bus W go) (hM : GoMono go) {a b q : Noun}
    (hs : shape fol = Shape.op7 a b q) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, g1⟩, h1, ⟨q', g2⟩, h2, rfl, rfl⟩ := h
  have Gp := IH _ _ _ _ _ _ _ _ h1 (hW.of_le (hM _ _ _ _ _ _ _ _ h2))
  have Gq := IH _ _ _ _ _ _ _ _ h2 hW
  refine RGood.of_plain (Annot.n7 Gp.annot (Gq.annot.mono (rsub_img Gp.prod))) ?_ rfl rfl rfl
  intro X' x gul y hx hm
  obtain ⟨z, m1, m2⟩ := mink_inv_n7 hm
  exact Gq.prod X' z gul y (Gp.prod X' x gul z hx m1) m2

theorem rgood_cons (IH : GoRGood lib code bus W go) (hM : GoMono go) {a b q : Noun}
    (hs : shape fol = Shape.cons a b q) (h : folStep tab go fol sub mk bc df gen = some (out, gen'))
    (hW : WCov W gen') : RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨l, g1⟩, h1, ⟨r, g2⟩, h2, rfl, rfl⟩ := h
  have Gl := IH _ _ _ _ _ _ _ _ h1 (hW.of_le (hM _ _ _ _ _ _ _ _ h2))
  have Gr := IH _ _ _ _ _ _ _ _ h2 hW
  have hsafe : (consProd l r).2 = true → ∃ dl dr, (consProd l r).1.sock = Sock.mk Cape.yes (C dl dr) ∧
      (∀ x gul, RSub bus W sub x → Mink lib gul [] x (C a b) (Tone.zero dl)) ∧
      (∀ x gul, RSub bus W sub x → Mink lib gul [] x q (Tone.zero dr)) := by
    unfold consProd
    split
    · rename_i hc
      intro _
      obtain ⟨dl, hl, ml⟩ := Gl.saf hc.1
      obtain ⟨dr, hr, mr⟩ := Gr.saf hc.2.1
      refine ⟨dl, dr, ?_, ml, mr⟩
      simp only [hl, hr, Sock.data]
    · intro h; cases h
  refine ⟨Annot.cons Gl.annot Gr.annot, ?_, ?_, ?_, ?_⟩
  · intro X' x gul p hx hm
    obtain ⟨p1, p2, rfl, m1, m2⟩ := mink_inv_cons hm
    have R1 := Gl.prod X' x gul p1 hx m1
    have R2 := Gr.prod X' x gul p2 hx m2
    unfold consProd
    split
    · rename_i hc
      obtain ⟨dl, hl, ml⟩ := Gl.saf hc.1
      obtain ⟨dr, hr, mr⟩ := Gr.saf hc.2.1
      have e1 := Mink.det m1 (ml x gul ⟨X', hx⟩)
      have e2 := Mink.det m2 (mr x gul ⟨X', hx⟩)
      cases e1; cases e2
      simp only [hl, hr, Sock.data]
      exact ⟨hx.req, provO_iff.mp (provO_yes X' _), statOK_zero _ _⟩
    · refine ⟨hx.req, provO_iff.mp (provO_knit ?_ ?_), statOK_knit R1.stat R2.stat⟩
      · rw [slotO_some_cell_false]; exact provO_iff.mpr R1.prov
      · rw [slotO_some_cell_true]; exact provO_iff.mpr R2.prov
  · intro hc
    obtain ⟨dl, dr, he, ml, mr⟩ := hsafe hc
    exact ⟨C dl dr, he, fun x gul hx => mink_mk_cons (ml x gul hx) (mr x gul hx)⟩
  · intro hn x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hn
    obtain ⟨c1, m1⟩ := Gl.safe hn.1 x gul hx
    obtain ⟨c2, m2⟩ := Gr.safe hn.2 x gul hx
    exact ⟨C c1 c2, mink_mk_cons m1 m2⟩
  · intro _ d he _ x gul hx
    have hc : (consProd l r).2 = true := by
      revert he
      unfold consProd
      split
      · intro _; rfl
      · intro he; exact absurd he (knit_ne_yes _ _ _)
    obtain ⟨dl, dr, he', ml, mr⟩ := hsafe hc
    rw [he] at he'
    cases he'
    exact mink_mk_cons (ml x gul hx) (mr x gul hx)

/-! ## Calls -/

theorem rgood_call (hT : RTab lib code tab) (hwf : WellFormed bus) (IH : GoRGood lib code bus W go)
    (hM : GoMono go) {b c : Noun} {s f : FolOut}
    (Gs : RGood lib code bus W b sub s) (Gf : RGood lib code bus W c sub f) {g2 : Gen}
    (h : callStep tab go mk bc df s f g2 = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W (n3 (A 2) b c) sub out := by
  unfold callStep at h
  split at h
  · -- a void subject or formula: no run reaches the call
    rename_i hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine RGood.of_plain (Annot.indirect Gs.annot Gf.annot) ?_ rfl rfl rfl
    intro X' x gul p hx hm
    obtain ⟨y, g, m1, m2, _⟩ := mink_inv_n2 hm
    have f1 := (Gs.prod X' x gul y hx m1).prov.nonvoid
    have f2 := (Gf.prod X' x gul g hx m2).prov.nonvoid
    rcases hv with hv | hv
    · exact absurd hv f1
    · exact absurd hv f2
  · rename_i hv
    simp only [not_or] at hv
    split at h
    · rename_i fa fb hfp
      -- the formula of the call is known
      have hg : (∀ q, (distribute Cape.yes f.prod.src).Has q → W.Has q) →
          ∀ X' x gul g, RP bus W sub X' x → Mink lib gul [] x c (Tone.zero g) → g = C fa fb := by
        intro hWf X' x gul g hx hm
        have R := Gf.prod X' x gul g hx hm
        have := known_at (provO_iff.mpr R.prov) R.stat R.req [] (by simpa [springAt] using hWf)
          (by rw [hfp]; rfl)
        simpa [slotO, slotAtPath] using this
      split at h
      · -- inlined
        rename_i hin
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨i, g3⟩, hi, rfl, rfl⟩ := h
        have hWf : ∀ q, (distribute Cape.yes f.prod.src).Has q → W.Has q := fun q hq =>
          hW q (hM _ _ _ _ _ _ _ _ hi q (by show (Ca.uni _ _).Has q; rw [uni_has]; exact Or.inr hq))
        have Gi := IH _ _ _ _ _ _ _ _ hi hW
        refine RGood.of_plain (Annot.inline Gs.annot ?_ (Gi.annot.mono (rsub_img Gs.prod)) ?_) ?_ rfl rfl rfl
        · exact fun x gul hx => Gf.sff hin.2.2.2 _ hfp hWf x gul hx
        · exact Bake.annot_sff_fuel Gf.annot hin.2.2.2 fun x gul hx => ⟨_, Gf.sff hin.2.2.2 _ hfp hWf x gul hx⟩
        · intro X' x gul p hx hm
          obtain ⟨y, g, m1, m2, m3⟩ := mink_inv_n2 hm
          rw [hg hWf X' x gul g hx m2] at m3
          exact Gi.prod X' y gul p (Gs.prod X' x gul y hx m1) m3
      · -- a direct call
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨d, hd, h⟩ := h
        split at h
        · cases h
        · rename_i lc dl hdl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hWf : ∀ q, (distribute Cape.yes f.prod.src).Has q → W.Has q := fun q hq =>
            hW q (by show (Ca.uni _ (Ca.uni _ _)).Has q; rw [uni_has, uni_has]; exact Or.inr (Or.inl hq))
          have hWs : ∀ q, (distribute lc s.prod.src).Has q → W.Has q := fun q hq =>
            hW q (by show (Ca.uni _ (Ca.uni _ _)).Has q; rw [uni_has, uni_has]; exact Or.inr (Or.inr hq))
          obtain ⟨nb, hnb⟩ := hT.code _ _ d hd
          have hless : ∀ X' x gul y, RP bus W sub X' x → Mink lib gul [] x b (Tone.zero y) →
              Fits d.less y := fun X' x gul y hx hm => by
            have R := Gs.prod X' x gul y hx hm
            exact hT.less _ _ d lc dl hd hv.1 hdl y (call_sub_fits (provO_iff.mpr R.prov) R.stat hwf R.req hWs)
          refine RGood.of_plain (Annot.direct (bl := ⟨d.less, C fa fb⟩) Gs.annot Gf.annot hnb ?_ ?_
              (fun _ _ y _ _ => siteFits_dunno _ _ y))
            ?_ rfl rfl rfl
          · intro x gul y ⟨X', hx⟩ hm; exact hless X' x gul y hx hm
          · intro x gul g ⟨X', hx⟩ hm; exact hg hWf X' x gul g hx hm
          · intro X' x gul p hx hm
            obtain ⟨y, g, m1, m2, m3⟩ := mink_inv_n2 hm
            rw [hg hWf X' x gul g hx m2] at m3
            have R := Gs.prod X' x gul y hx m1
            obtain ⟨hpR, hpS⟩ := hT.prod _ _ d hd hv.1 y gul p (hless X' x gul y hx m1) m3
            refine ⟨R.req, ?_, statOK_compose hv.1 R.stat hpS⟩
            exact provO_iff.mp (provO_compose (provO_iff.mpr R.prov) (provO_iff.mpr hpR)
              (hpS.toStatS hpR.nonvoid) (hpS.toShapeOK hpR.nonvoid) hpS.darkIncl)
    · -- an indirect call
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact RGood.of_dunno (Annot.indirect Gs.annot Gf.annot) rfl rfl rfl

/-- The subject of a function, with the provenance of a whole subject. -/
theorem provR_top {S : Sock} (hS : S ≠ Sock.void) (x : Noun) : ProvR x S (A 1) x where
  nonvoid := hS
  exact := fun π a e _ => by
    rw [springAt_atom 1 π (by omega)] at e
    cases e
    have := axisPath_pegPath 1 π [] (by omega) rfl
    simp [slot?, this]
  const := fun π e => by
    rw [springAt_atom 1 π (by omega)] at e
    injection e with e'
    exact absurd e' (pegPath_ne_zero 1 π (by omega))
  dark := fun π hm _ =>
    absurd (hm _ (springAt_atom 1 π (by omega))) (pegPath_ne_zero 1 π (by omega))

theorem peg_top : ∀ a : Nat, peg 1 a = a := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  match a with
  | 0 => rw [peg]
  | 1 => rw [peg]
  | 2 => rw [peg]
  | 3 => rw [peg]
  | b + 4 =>
    rw [peg, ih ((b + 4) / 2) (by omega)]
    omega

/-- The part of the subject at an axis is from that axis. -/
theorem slot_top {a : Nat} (ha : a ≠ 0) : Pi.slot (A 1) a = A a := by
  rw [Pi.slot]
  split
  · rename_i h; rw [h]
  · show A (peg 1 a) = A a
    rw [peg_top]
  · exact fun h => absurd h (by omega)

/-- A call whose formula is known pins it. -/
theorem callStep_want {tab : Tab} {go : FolGo} (hM : GoMono go) {mk : Option Noun} {df : Bool} {s f : FolOut}
    {gen gen' : Gen} {out : FolOut} {fa fb : Noun} (h : callStep tab go mk false df s f gen = some (out, gen'))
    (hf : f.prod.sock = Sock.mk Cape.yes (C fa fb)) (hs : s.prod.sock ≠ Sock.void) :
    ∀ r, (distribute Cape.yes f.prod.src).Has r → gen'.want.Has r := by
  unfold callStep at h
  rw [ite_eq_right (by rw [hf]; simp [hs]), hf] at h
  simp only at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨i, g3⟩, hi, rfl, rfl⟩ := h
    exact fun q hq => hM _ _ _ _ _ _ _ _ hi q (by show (Ca.uni _ _).Has q; rw [uni_has]; exact Or.inr hq)
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨d, _, h⟩ := h
    split at h
    · cases h
    · cases h
      intro r hr
      show (Ca.uni _ (Ca.uni _ _)).Has r
      rw [uni_has, uni_has]
      exact Or.inr (Or.inl hr)

/-- The product of a value of `+ev`, whose sock and provenance are those of the value. -/
theorem evVal_prov {k : Sock} {y : Noun} (hk : k ≠ Sock.void) : ∀ (v : EvVal) (s : Sock) (z : Noun), v.NoAx0 →
    evSockOf k v = some s → s ≠ Sock.void → v.denote y = some z →
    ProvR y s (evSpringOf v) z ∧ StatOK k s (evSpringOf v) := by
  intro v
  induction v with
  | konst n =>
    intro s z _ hs _ hz
    cases hs; cases hz
    exact ⟨provO_iff.mp (provO_yes y _), statOK_zero _ _⟩
  | rest a =>
    intro s z ha hs _ hz
    have ha : a ≠ 0 := ha
    obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
    simp only [evSockOf, pull_eq_sockAt (by omega) hq, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, statOK_axis k ha hq⟩
    have := provO_slot (provO_iff.mpr (provR_top hk y)) (by omega) hq
    have e : slotO (some y) q = some z := by simpa [EvVal.denote, slot?, hq, slotO] using hz
    rw [e] at this
    rw [slot_top ha] at this
    exact provO_iff.mp this
  | pair h t ih1 ih2 =>
    intro s z hn hs hv hz
    simp only [evSockOf, EvVal.denote, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs hz
    obtain ⟨sh, h1, st, h2, rfl⟩ := hs
    obtain ⟨zh, h3, zt, h4, rfl⟩ := hz
    have hv1 : sh ≠ Sock.void := fun e => hv (by rw [e]; cases st <;> rfl)
    have hv2 : st ≠ Sock.void := fun e => hv (by rw [e]; cases sh <;> rfl)
    obtain ⟨p1, s1⟩ := ih1 sh zh hn.1 h1 hv1 h3
    obtain ⟨p2, s2⟩ := ih2 st zt hn.2 h2 hv2 h4
    refine ⟨provO_iff.mp (provO_knit ?_ ?_), statOK_knit s1 s2⟩
    · rw [slotO_some_cell_false]; exact provO_iff.mpr p1
    · rw [slotO_some_cell_true]; exact provO_iff.mpr p2

/-- What a call passes on and gets back, where `+ev` found a value of the product. -/
theorem rp_part {a : Anno} {X' y z : Noun} (R : RP bus W a X' y) {v : EvVal} {sok : Sock} (hn : v.NoAx0)
    (hs : evSockOf a.sock v = some sok) (hv : sok ≠ Sock.void) (hz : v.denote y = some z) :
    RP bus W ⟨sok, Pi.compose (evSpringOf v) a.src⟩ X' z := by
  obtain ⟨hpR, hpS⟩ := evVal_prov R.prov.nonvoid v sok z hn hs hv hz
  refine ⟨R.req, ?_, statOK_compose R.prov.nonvoid R.stat hpS⟩
  exact provO_iff.mp (provO_compose (provO_iff.mpr R.prov) (provO_iff.mpr hpR)
    (hpS.toStatS hpR.nonvoid) (hpS.toShapeOK hpR.nonvoid) hpS.darkIncl)

/-- What the annotation of a call with a bell says. -/
theorem annot_direct_inv {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {b c : Noun} {p q : Nomm}
    {bl : Bell} {k : Option Noun} {a : SiteK} (h : Annot lib code P (n3 (A 2) b c) (Nomm.n2 p q (some (bl, k, a)))) :
    Annot lib code P b p ∧ Annot lib code P c q ∧ (∃ nb, code bl = some nb) ∧
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → Fits bl.less y) ∧
      (∀ x gul g, P x → Mink lib gul [] x c (Tone.zero g) → g = bl.fol) ∧
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → SiteFits lib bl.fol a y) := by
  cases h with
  | direct h1 h2 h3 h4 h5 h6 => exact ⟨h1, h2, ⟨_, h3⟩, h4, h5, h6⟩

/-- A call whose product is a value of `+ev` has that value in its field `e`. -/
theorem annot_setVal {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {b c : Noun} {n : Nomm} (v : EvVal)
    (h : Annot lib code P (n3 (A 2) b c) n)
    (hv : ∀ p q bl k a, n = Nomm.n2 p q (some (bl, k, a)) → ∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) →
      ∀ gul' z, Mink lib gul' [] y bl.fol (Tone.zero z) → v.denote y = some z) :
    Annot lib code P (n3 (A 2) b c) (setVal v n) := by
  cases n with
  | n2 p q i =>
    cases i with
    | none => exact h
    | some i =>
      obtain ⟨bl, k, a⟩ := i
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := annot_direct_inv h
      obtain ⟨nb, h3⟩ := h3
      refine Annot.direct h1 h2 h3 h4 h5 fun x gul y hx hm => ⟨(h6 x gul y hx hm).sock, ?_⟩
      intro w hw gul' z hz
      cases hw
      exact hv _ _ _ _ _ rfl x gul y hx hm gul' z hz
  | _ => exact h

/-- **The `%2` case with the try of `+ev`.** -/
theorem rgood_fold (hT : RTab lib code tab) (hwf : WellFormed bus) (IH : GoRGood lib code bus W go)
    (hM : GoMono go) {b c : Noun} {s f : FolOut}
    (Gs : RGood lib code bus W b sub s) (Gf : RGood lib code bus W c sub f) {g2 : Gen}
    (h : foldStep tab go mk bc df s f g2 = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W (n3 (A 2) b c) sub out := by
  have hg : ∀ fa fb, f.prod.sock = Sock.mk Cape.yes (C fa fb) →
      (∀ q, (distribute Cape.yes f.prod.src).Has q → W.Has q) →
      ∀ X' x gul g, RP bus W sub X' x → Mink lib gul [] x c (Tone.zero g) → g = C fa fb := by
    intro fa fb hfp hWf X' x gul g hx hm
    have R := Gf.prod X' x gul g hx hm
    have := known_at (provO_iff.mpr R.prov) R.stat R.req [] (by simpa [springAt] using hWf)
      (by rw [hfp]; rfl)
    simpa [slotO, slotAtPath] using this
  rcases foldStep_cases h with ⟨fa, fb, pro, rid, fas, used, hfp, hnv, rfl, rfl, ok, rfl, rfl⟩ |
    ⟨fa, fb, val, sok, src, rid, fas, used, o, hfp, hnv, rfl, rfl, ok, hc, rfl⟩ | h
  · -- the run ended in a known noun
    have hWf : ∀ q, (distribute Cape.yes f.prod.src).Has q → W.Has q := fun q hq =>
      hW q (by show (Ca.uni _ _).Has q; rw [uni_has]; exact Or.inr hq)
    have hWr : ∀ q, (distribute rid s.prod.src).Has q → W.Has q := fun q hq =>
      hW q (by show (Ca.uni (Ca.uni _ _) _).Has q; rw [uni_has, uni_has]; exact Or.inl (Or.inr hq))
    obtain ⟨hret, hfu⟩ := ok lib bus W hwf hWr
    have himg : ∀ y, Img lib (RSub bus W sub) b y → RSub bus W s.prod y := fun y hy => rsub_img Gs.prod y hy
    have hgf : ∀ x gul g, RSub bus W sub x → Mink lib gul [] x c (Tone.zero g) → g = C fa fb :=
      fun x gul g ⟨X', hx⟩ hm => hg fa fb hfp hWf X' x gul g hx hm
    have hpro : ∀ x gul p, RSub bus W sub x → Mink lib gul [] x (n3 (A 2) b c) (Tone.zero p) → p = pro := by
      intro x gul p hx hm
      obtain ⟨y, g, m1, m2, m3⟩ := mink_inv_n2 hm
      rw [hgf x gul g hx m2] at m3
      cases Mink.det m3 (hret y gul (himg y ⟨x, gul, hx, m1⟩))
      rfl
    have hall : safeNomm s.nomm = true ∧ safeNomm f.nomm = true → ∀ x gul, RSub bus W sub x →
        Mink lib gul [] x (n3 (A 2) b c) (Tone.zero pro) := by
      intro hs x gul hx
      obtain ⟨y, m1⟩ := Gs.safe hs.1 x gul hx
      obtain ⟨g, m2⟩ := Gf.safe hs.2 x gul hx
      have e := hgf x gul g hx m2
      subst e
      exact mink_mk_n2 m1 m2 (hret y gul (himg y ⟨x, gul, hx, m1⟩))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Annot _ _ _ _ (foldNomm s.nomm f.nomm pro)
      unfold foldNomm
      split
      · rename_i hs
        refine Annot.fold (fun x gul hx => hall hs x gul hx) ?_
        exact FuelSame.call (fun x gul hx => Gs.safe hs.1 x gul hx) (Bake.annot_safe_fuel Gs.annot hs.1)
          (fun x gul hx => Gf.safe hs.2 x gul hx) (Bake.annot_safe_fuel Gf.annot hs.2) hgf
          (fun x gul y hx hm => ⟨x, gul, hx, hm⟩) (hfu.mono himg)
      · exact Annot.foldKeep Gs.annot Gf.annot hgf (fun y gul hy => hret y gul (himg y hy)) (hfu.mono himg)
    · intro X' x gul p hx hm
      rw [hpro x gul p ⟨X', hx⟩ hm]
      exact ⟨hx.req, provO_iff.mp (provO_yes X' _), statOK_zero _ _⟩
    · intro hs
      simp only [foldOut, Bool.and_eq_true] at hs
      exact ⟨pro, rfl, fun x gul hx => hall hs x gul hx⟩
    · intro hs x gul hx
      simp only [foldOut, foldNomm] at hs
      split at hs
      · rename_i hs'; exact ⟨pro, hall hs' x gul hx⟩
      · cases hs
    · intro hs d hd _ x gul hx
      cases hd
      simp only [foldOut, foldNomm] at hs
      split at hs
      · rename_i hs'; exact hall hs' x gul hx
      · cases hs
  · -- the product is known in part
    obtain ⟨hden, hn0, hsok, rfl, hsv⟩ := ok
    have Go := rgood_call hT hwf IH hM Gs Gf hc hW
    have hWf : ∀ q, (distribute Cape.yes f.prod.src).Has q → W.Has q := fun q hq =>
      hW q (callStep_want hM hc hfp hnv q hq)
    have hWr : ∀ q, (distribute rid s.prod.src).Has q → W.Has q := fun q hq =>
      hW q (callStep_mono hM hc q (by show (Ca.uni _ _).Has q; rw [uni_has]; exact Or.inr hq))
    have hden := hden lib bus W hwf hWr
    obtain ⟨hsaf, hnm⟩ := callStep_plain hc
    refine RGood.of_plain (annot_setVal val Go.annot ?_) ?_ hsaf ?_ ?_
    · intro p q bl k a hn x gul y ⟨X', hx⟩ hm gul' z hz
      have e := (callStep_site hc hn).1
      rw [hfp] at e
      cases bl; cases e
      exact hden y gul' z ⟨X', Gs.prod X' x gul y hx hm⟩ hz
    · intro X' x gul p hx hm
      obtain ⟨y, g, m1, m2, m3⟩ := mink_inv_n2 hm
      rw [hg fa fb hfp hWf X' x gul g hx m2] at m3
      have R := Gs.prod X' x gul y hx m1
      exact rp_part R hn0 hsok hsv (hden y gul p ⟨X', R⟩ m3)
    · show safeNomm (setVal val o.nomm) = false
      rcases hnm with ⟨q, e⟩ | ⟨i, e⟩ <;> rw [e]
      · rfl
      · cases i <;> rfl
    · show safeFolFol (setVal val o.nomm) = false
      rcases hnm with ⟨q, e⟩ | ⟨i, e⟩ <;> rw [e]
      · rfl
      · cases i <;> rfl
  · exact rgood_call hT hwf IH hM Gs Gf h hW

theorem rgood_op2 (hT : RTab lib code tab) (hwf : WellFormed bus) (IH : GoRGood lib code bus W go)
    (hM : GoMono go) {a b q : Noun} (hs : shape fol = Shape.op2 a b q)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s', g1⟩, h1, ⟨f', g2⟩, h2, h⟩ := h
  have W2 : WCov W g2 := hW.of_le (foldStep_mono hM h)
  have W1 : WCov W g1 := W2.of_le (hM _ _ _ _ _ _ _ _ h2)
  exact rgood_fold hT hwf IH hM (IH _ _ _ _ _ _ _ _ h1 W1) (IH _ _ _ _ _ _ _ _ h2 W2) h hW

/-! ## Edits and hints -/

theorem rgood_op10 (IH : GoRGood lib code bus W go) (hM : GoMono go) {ax : Nat} {don r1 r2 : Noun}
    (hs : shape fol = Shape.op10 ax don r1 r2)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs] at h
  split at h
  · rename_i hax
    subst hax
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact RGood.of_crash (fun gul t s => ⟨1, by simp [minkF, minkStep]⟩)
      (fuelSame_of_one fun gul y => ⟨Tone.two [], by simp [minkF, minkStep]⟩) rfl rfl rfl
  · rename_i hax
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨dn, g1⟩, h1, ⟨rc, g2⟩, h2, sk, hd, rfl, rfl⟩ := h
    have Gd := IH _ _ _ _ _ _ _ _ h1 (hW.of_le (hM _ _ _ _ _ _ _ _ h2))
    have Gr := IH _ _ _ _ _ _ _ _ h2 hW
    refine RGood.of_plain (Annot.n10 hax Gd.annot Gr.annot) ?_ rfl rfl rfl
    intro X' x gul p hx hm
    obtain ⟨tg, vv, m1, m2, he⟩ := mink_inv_n10 hm
    have R1 := Gr.prod X' x gul tg hx m1
    have R2 := Gd.prod X' x gul vv hx m2
    exact ⟨hx.req, provO_iff.mp (provO_darn (provO_iff.mpr R1.prov) (provO_iff.mpr R2.prov) he hd),
      statOK_darn R1.stat R2.stat hd⟩

theorem rgood_op11s_plain (IH : GoRGood lib code bus W go) {p : Nat} {a b : Noun}
    (hs : shape fol = Shape.op11s p a b) (hp : p ≠ Tag.bare)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, hp, ite_false, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨q, g1⟩, h1, rfl, rfl⟩ := h
  have Gq := IH _ _ _ _ _ _ _ _ h1 hW
  refine ⟨Annot.n11s Gq.annot, ?_, fun h => (by cases h), ?_, ?_⟩
  · exact fun X' x gul y hx hm => Gq.prod X' x gul y hx (mink_inv_n11s hm)
  · intro hn x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hn
    obtain ⟨c, mc⟩ := Gq.safe hn.2 x gul hx
    exact ⟨c, mink_mk_n11s _ mc⟩
  · intro hn d he hW' x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hn
    exact mink_mk_n11s _ (Gq.sff hn.2 d he hW' x gul hx)

/-! ## The arm of a trap

`Annot.mean` says that every product of the trap formula is a cell whose head is the formula of the bell.  In
the relative setting the nouns reached come from a subject of the code requirement only, so that fact needs
the requirement `W` to cover the provenance of axis 2 of the trap: the direct call `[2 [0 1] 0 2]` puts it in
`want` (`callStep`), which `GoArm` reads off one level of `fol-loop`. -/

/-- **The call of the arm of a trap takes its formula from axis 2 and wants it**: where the recursion
answers `[2 [0 1] 0 2]` with a direct call of the bell `bl`, the sock of the subject at axis 2 is the formula
of `bl`, fully known, and the `want` behind the call covers the provenance of that axis. -/
def GoArm (go : FolGo) : Prop :=
  ∀ sub mk bc df gen out gen' p q bl k a,
    go (n3 (A 2) (slot 1) (slot 2)) sub mk bc df gen = some (out, gen') →
    out.nomm = Nomm.n2 p q (some (bl, k, a)) →
    So.pull sub.sock 2 = some (Sock.mk Cape.yes bl.fol) ∧
    ∀ r, (distribute Cape.yes (Pi.slot sub.src 2)).Has r → gen'.want.Has r

theorem shape_slot2 : shape (slot 2) = Shape.op0 2 := rfl

/-- One level of `fol-loop` on `[2 [0 1] 0 2]`, over a recursion that answers `[0 1]` and `[0 2]` as
`fol-loop` does. -/
theorem folStep_arm {tab : Tab} {go : FolGo}
    (h0 : ∀ sub mk bc df gen r, go (slot 1) sub mk bc df gen = some r → r.1 = ⟨Nomm.n0 1, sub, false⟩)
    (h2 : ∀ sub mk bc df gen r, go (slot 2) sub mk bc df gen = some r →
      ∃ s, So.pull sub.sock 2 = some s ∧ r.1 = ⟨Nomm.n0 2, ⟨s, Pi.slot sub.src 2⟩, false⟩)
    {sub : Anno} {mk : Option Noun} {bc df : Bool} {gen gen' : Gen} {out : FolOut} {p q : Nomm} {bl : Bell}
    {k : Option Noun} {a : SiteK}
    (h : folStep tab go (n3 (A 2) (slot 1) (slot 2)) sub mk bc df gen = some (out, gen'))
    (hn : out.nomm = Nomm.n2 p q (some (bl, k, a))) :
    So.pull sub.sock 2 = some (Sock.mk Cape.yes bl.fol) ∧
      ∀ r, (distribute Cape.yes (Pi.slot sub.src 2)).Has r → gen'.want.Has r := by
  have hs : shape (n3 (A 2) (slot 1) (slot 2)) = Shape.op2 (A 0) (A 1) (slot 2) := rfl
  simp only [folStep, hs, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs1, f, hf1, h⟩ := h
  have es := h0 _ _ _ _ _ _ hs1
  obtain ⟨sk, hpull, ef⟩ := h2 _ _ _ _ _ _ hf1
  have key : f.1.prod.sock = Sock.mk Cape.yes bl.fol ∧
      ∀ r, (distribute Cape.yes f.1.prod.src).Has r → gen'.want.Has r := by
    rcases foldStep_cases h with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, o, _, _, _, _, _, hc, rfl⟩ | h
    · simp only [foldOut, foldNomm] at hn
      split at hn <;> cases hn
    · obtain ⟨a', hn', _⟩ := setVal_inv hn
      exact callStep_site hc hn'
    · exact callStep_site h hn
  rw [ef] at key
  exact ⟨by rw [hpull]; exact congrArg some key.1, key.2⟩

/-- **A noun reached with a sock that knows its head is a cell with that head**, where the code requirement
covers the provenance of the head. -/
theorem rp_arm_cell {bus : Sock} {W : Cape} {a : Anno} {X' y F : Noun} (h : RP bus W a X' y)
    (hp : So.pull a.sock 2 = some (Sock.mk Cape.yes F))
    (hW : ∀ r, (distribute Cape.yes (Pi.slot a.src 2)).Has r → W.Has r) : ∃ t, y = C F t := by
  have hq : axisPath 2 = some [false] := by simp [axisPath, axisPathFuel]
  have e1 : Pi.slot a.src 2 = springAt a.src [false] := by
    have := springAt_slot 2 a.src [false] [] (by omega) hq
    simpa [springAt] using this
  rw [pull_eq_sockAt (by omega) hq] at hp
  have hs : sockAt a.sock ([false] ++ []) = Sock.mk Cape.yes F := Option.some.inj hp
  have hk := known_part' (provO_iff.mpr h.prov) h.stat h.req [false] (by rw [← e1]; exact hW) _ [] F rfl hs
  cases y with
  | atom n => simp [slotO, slotAtPath] at hk
  | cell u t =>
    simp only [slotO, List.append_nil, Option.bind_some, slotAtPath, Option.some.injEq] at hk
    exact ⟨t, by rw [hk]⟩

theorem rgood_op11d (IH : GoRGood lib code bus W go) (hM : GoMono go) (hA : GoArm go) (hS : GoSafN go) {tag : Nat}
    {h1 h2 f : Noun}
    (hs : shape fol = Shape.op11d tag h1 h2 f)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs, Option.bind_eq_some_iff] at h
  obtain ⟨⟨hh, g1⟩, hh1, h⟩ := h
  split at h
  · -- a safe %memo: the call [2 [0 1] 1 f], memoized
    rename_i hm
    obtain ⟨htag, hsaf, _⟩ := hm
    subst htag
    have G' := IH _ _ _ _ _ _ _ _ h hW
    have Gh := IH _ _ _ _ _ _ _ _ hh1 (hW.of_le (hM _ _ _ _ _ _ _ _ h))
    obtain ⟨dh, _, mh⟩ := Gh.saf hsaf
    have hret : ∀ x gul, RSub bus W sub x → ∃ c, Mink lib gul [] x (C h1 h2) (Tone.zero c) :=
      fun x gul hx => ⟨dh, mh x gul hx⟩
    exact G'.transfer (fun x gul p hx => mink_memo_iff (hret x gul hx))
      (Annot.memo hret G'.annot (Bake.annot_safe_fuel Gh.annot (hS _ _ _ _ _ _ _ _ hh1 hsaf)))
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨arm, g2⟩, ha, ⟨fr, g3⟩, hf1, rfl, rfl⟩ := h
    have Gf := IH _ _ _ _ _ _ _ _ hf1 hW
    have Gh := IH _ _ _ _ _ _ _ _ hh1
      ((hW.of_le (hM _ _ _ _ _ _ _ _ hf1)).of_le (meanArm_mono hM ha))
    have hprod : ∀ X' x gul p, RP bus W sub X' x →
        Mink lib gul [] x (n3 (A 11) (C (A tag) (C h1 h2)) f) (Tone.zero p) → RP bus W fr.prod X' p :=
      fun X' x gul p hx hm => Gf.prod X' x gul p hx (mink_inv_n11d hm).2
    have hsafe : ∀ x gul, RSub bus W sub x → safeNomm hh.nomm = true → safeNomm fr.nomm = true →
        ∃ c, Mink lib gul [] x (n3 (A 11) (C (A tag) (C h1 h2)) f) (Tone.zero c) := by
      intro x gul hx s1 s2
      obtain ⟨c1, m1⟩ := Gh.safe s1 x gul hx
      obtain ⟨c2, m2⟩ := Gf.safe s2 x gul hx
      exact ⟨c2, mink_mk_n11d _ m1 m2⟩
    have hsff : ∀ x gul d, RSub bus W sub x → safeNomm hh.nomm = true → safeFolFol fr.nomm = true →
        fr.prod.sock = Sock.mk Cape.yes d → (∀ q, (distribute Cape.yes fr.prod.src).Has q → W.Has q) →
        Mink lib gul [] x (n3 (A 11) (C (A tag) (C h1 h2)) f) (Tone.zero d) := by
      intro x gul d hx s1 s2 hd hW'
      obtain ⟨c1, m1⟩ := Gh.safe s1 x gul hx
      exact mink_mk_n11d _ m1 (Gf.sff s2 d hd hW' x gul hx)
    have hsaf : decide ((tag = Tag.spot ∨ tag = Tag.mean) ∧ hh.saf = true ∧ fr.saf = true) = true →
        ∃ d, fr.prod.sock = Sock.mk Cape.yes d ∧
          ∀ x gul, RSub bus W sub x → Mink lib gul [] x (n3 (A 11) (C (A tag) (C h1 h2)) f) (Tone.zero d) := by
      intro hd
      simp only [decide_eq_true_eq] at hd
      obtain ⟨d1, _, m1⟩ := Gh.saf hd.2.1
      obtain ⟨d2, e2, m2⟩ := Gf.saf hd.2.2
      exact ⟨d2, e2, fun x gul hx => mink_mk_n11d _ (m1 x gul hx) (m2 x gul hx)⟩
    cases harm : arm with
    | none =>
      subst harm
      refine ⟨Annot.n11d Gh.annot Gf.annot, hprod, hsaf, ?_, ?_⟩
      · intro hn x gul hx
        simp only [safeNomm, Bool.and_eq_true] at hn
        exact hsafe x gul hx hn.1.2 hn.2
      · intro hn d hd hW' x gul hx
        simp only [safeFolFol, Bool.and_eq_true] at hn
        exact hsff x gul d hx hn.1.2 hn.2 hd hW'
    | some bk =>
      obtain ⟨bl, k⟩ := bk
      have htag := meanArm_tag ha (by rw [harm]; simp)
      subst htag
      subst harm
      obtain ⟨co, cp, cq, ck, hco, hn⟩ := meanArm_call ha
      have hW2 := hW.of_le (hM _ _ _ _ _ _ _ _ hf1)
      have Gco := IH _ _ _ _ _ _ _ _ hco hW2
      -- the two facts of the direct call `[2 [0 1] 0 2]` on the products of the trap formula
      have harm := Gco.annot.arm_call rfl hn
      obtain ⟨hpl, hwa⟩ := hA _ _ _ _ _ _ _ _ _ _ _ _ hco hn
      have htrap : ∀ x gul y, RSub bus W sub x → Mink lib gul [] x (C h1 h2) (Tone.zero y) →
          Fits bl.less y ∧ ∃ t, y = C bl.fol t := by
        intro x gul y ⟨X', hx⟩ hm
        have R := Gh.prod X' x gul y hx hm
        exact ⟨harm.1 y ⟨X', R⟩, rp_arm_cell R hpl fun r hr => hW2 r (hwa r hr)⟩
      refine ⟨Annot.mean Gh.annot Gf.annot (Gco.annot.n2_code hn)
        (fun x gul y hx hm => (htrap x gul y hx hm).1) (fun x gul y hx hm => (htrap x gul y hx hm).2)
        (by
          obtain ⟨fa, fb, hp2⟩ := meanArm_pull ha
          have e := hpl.symm.trans hp2
          simp only [Option.some.injEq, Sock.mk.injEq, true_and] at e
          exact ⟨fa, fb, e⟩),
        hprod, hsaf, ?_, ?_⟩
      · intro hn x gul hx
        simp only [safeNomm, Bool.and_eq_true] at hn
        exact hsafe x gul hx hn.1 hn.2
      · intro hn d hd hW' x gul hx
        simp only [safeFolFol, Bool.and_eq_true] at hn
        exact hsff x gul d hx hn.1 hn.2 hd hW'

/-! ## A hint whose tag is a cell, analysed as under `%$` -/

theorem rgood_op11c (IH : GoRGood lib code bus W go) {x y h1 h2 f : Noun}
    (hs : shape fol = Shape.op11c x y h1 h2 f)
    (h : folStep tab go fol sub mk bc df gen = some (out, gen')) (hW : WCov W gen') :
    RGood lib code bus W fol sub out := by
  have hf := shape_eq hs (by simp)
  simp only [Shape.fol] at hf
  subst hf
  simp only [folStep, hs] at h
  have G' := IH _ _ _ _ _ _ _ _ h hW
  exact G'.transfer (fun _ _ _ _ => mink_ctag_iff) (annot_ctag G'.annot)

end Cases

/-! ## Consequences for a function -/

/-- A subject of the code requirement is reached at the start, with the
subject `[bus 1]`. -/
theorem rp_top {bus : Sock} {W : Cape} {x : Noun} (hx : Fits (Ca.app W bus) x) :
    RP bus W ⟨bus, A 1⟩ x x := by
  have hb : bus ≠ Sock.void := by
    intro e; subst e; rw [app_void] at hx; exact hx
  exact ⟨hx, provR_top hb x, statOK_top bus⟩

end SkaModel
end Formalization
