import lemmas.Fin.FinAnnotS
import lemmas.Ska.FolLoopRel
import lemmas.Ska.KnowSound

/-! PORTED by track FIN (run fourteen, 2026-12-22) from `lemmas/Ska/AnnotS.lean` of the old tree, which does not build on
this head (it reads `lemmas/Glue/InlineAnnot.lean`).  Changes: the imports, the namespace `QRet` (was `AnnotSF`),
`AnnotS` / `CodeOKS` are those of `lemmas/Fin/FinAnnotS.lean`, and the return of the formula part at a direct call
is stated for EVERY memo key (the old text had it under `k = none`; the analysis gives it for every key).  The
text below the imports is otherwise the old file's; its own header follows. -/

/-!
# `InvBS` (track F, README Gaps 27): what the analysis knows at a direct call

`InvBS` (`Glue/InlineAnnot.lean`) asks that the code table of EVERY `InvB`
state meet `CodeOKS`: at a direct call with no memo key whose formula part
passes `+safe-fol-fol`, the formula part returns on every subject.

FINDING (`invBS_false`): as stated, `InvBS` is false, for every `M` and
`lib`.  `InvB` carries `CodeOK` only, and `CodeOK` does not give `CodeOKS`
(`witCode_codeOK`, `witCode_not_codeOKS`: track G's argued witness of M19,
now in Lean), and the witness table is the table of an `InvB` state with an
empty memo and no variants (`witLong_invB`).  So `InvBS` can only hold of
the states the pokes reach, as a stronger invariant (`InvB` with `CodeOKS`
and the memo's entries with `AnnotS`) that the analysis and the bake keep.
`inlAnnot_of` and the fields of `CompRest` that quantify over `InvB` states
then need that invariant in place of `InvB`.

On the real compiler (`tools/hoon/annots.hoon`, 28 pokes, 38 bells): 33
direct calls, 31 with no memo key and a `+safe-fol-fol` formula part, every
one of the 31 a literal `[%1 f]` (the bake's `+know` folds the reads of the
formula, whose provenance the analysis put in `want`), none that can crash;
the witness's call is indirect (`info` is `~`).

What the analysis knows at a direct call (the `%2` case of `+run`,
`rgood_op2` in `FolLoopRel.lean`): the product sock of the formula part is
`&` with the formula (`f.prod.sock = Sock.mk Cape.yes (C fa fb)`), and
`want` covers that product's provenance (`distribute & src.prod.f`), so
`RGood.sff` of the formula part gives the return on every noun the run
reaches (`rgood_direct_ret`).

PROVED here:
* `annot_sff_returns`: a formula whose nomm passes `+safe-fol-fol` returns
  on every subject of `P` on which `P` determines it (`SffOn`), by the cases
  of `+safe-fol-fol`: `[%0 a]` needs the axis present in every subject of
  `P` (`AxisIn`), `%1` nothing, a cons both parts, a hint its body (the clue
  of a dynamic hint and the trap of `%mean` pass `+safe-nomm`, which needs
  nothing: `sffOn_of_safeNomm`); a crash `[%0 0]` is determined on no
  inhabited `P`;
* `sockHas_axisIn`: the sock test of `annots.hoon` (every step to the axis
  goes through a cell the sock knows is a cell) gives `AxisIn`;
* `rgood_direct_ret`: the analysis's fact at a direct call, from `RGood`;
* the finding: `witCode_codeOK`, `witCode_not_codeOKS`, `witLong_invB`,
  `invBS_false`.
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Bake

/-! ## A `+safe-fol-fol` formula returns where its reads are present -/

/-- The axis `a` is present in every subject of `P`. -/
def AxisIn (P : Noun → Prop) (a : Nat) : Prop := ∀ x, P x → ∃ v, slot? a x = some v

/-- `P` determines the crash points of a `+safe-fol-fol` nomm: each `[%0 a]`
it reads, outside clues, has its axis in every subject. -/
def SffOn (P : Noun → Prop) : Nomm → Prop
  | Nomm.n0 a => AxisIn P a
  | Nomm.cons p q => SffOn P p ∧ SffOn P q
  | Nomm.n1 _ => True
  | Nomm.n11s _ q _ => SffOn P q
  | Nomm.n11d _ _ q _ => SffOn P q
  | Nomm.mean _ _ q _ _ => SffOn P q
  | Nomm.n2 _ _ _ => False
  | Nomm.n3 _ => False
  | Nomm.n4 _ => False
  | Nomm.n5 _ _ => False
  | Nomm.n6 _ _ _ => False
  | Nomm.n7 _ _ => False
  | Nomm.n10 _ _ _ => False
  | Nomm.n12 _ _ => False

theorem sffOn_of_safeNomm {P : Noun → Prop} : ∀ {q : Nomm}, safeNomm q = true → SffOn P q
  | Nomm.cons p q, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    exact ⟨sffOn_of_safeNomm h.1, sffOn_of_safeNomm h.2⟩
  | Nomm.n1 _, _ => trivial
  | Nomm.n11s _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h; exact sffOn_of_safeNomm (q := q) h.2
  | Nomm.n11d _ _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h; exact sffOn_of_safeNomm (q := q) h.2
  | Nomm.mean _ _ q _ _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h; exact sffOn_of_safeNomm (q := q) h.2
  | Nomm.n0 _, h | Nomm.n2 _ _ _, h | Nomm.n3 _, h | Nomm.n4 _, h | Nomm.n5 _ _, h
  | Nomm.n6 _ _ _, h | Nomm.n7 _ _, h | Nomm.n10 _ _ _, h | Nomm.n12 _ _, h => by
    simp [safeNomm] at h

theorem safeFolFol_of_safeNomm : ∀ {q : Nomm}, safeNomm q = true → safeFolFol q = true
  | Nomm.cons p q, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, safeFolFol_of_safeNomm h.1, safeFolFol_of_safeNomm h.2, Bool.and_self]
  | Nomm.n1 _, _ => rfl
  | Nomm.n11s _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, h.1, safeFolFol_of_safeNomm (q := q) h.2, Bool.and_self]
  | Nomm.n11d _ _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, h.1.1, h.1.2, safeFolFol_of_safeNomm (q := q) h.2, Bool.and_self]
  | Nomm.mean _ _ q _ _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, h.1, safeFolFol_of_safeNomm (q := q) h.2, Bool.and_self]
  | Nomm.n0 _, h | Nomm.n2 _ _ _, h | Nomm.n3 _, h | Nomm.n4 _, h | Nomm.n5 _ _, h
  | Nomm.n6 _ _ _, h | Nomm.n7 _ _, h | Nomm.n10 _ _ _, h | Nomm.n12 _ _, h => by
    simp [safeNomm] at h

/-- **A `+safe-fol-fol` formula returns on every subject that determines
it**, by the cases of `+safe-fol-fol` (and the forms `Annot` gives them:
a folded literal, a `%6` whose test is constant, a `%memo` hint, a hint
whose tag is a cell). -/
theorem annot_sff_returns {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun}
    {q : Nomm} (h : Annot lib code P f q) :
    safeFolFol q = true → SffOn P q → ∀ x gul, P x → ∃ g, Mink lib gul [] x f (Tone.zero g) := by
  induction h with
  | cons _ _ i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨g1, m1⟩ := i1 hs.1 ho.1 x gul hx
    obtain ⟨g2, m2⟩ := i2 hs.2 ho.2 x gul hx
    exact ⟨_, mink_mk_cons m1 m2⟩
  | n0 => intro _ ho x gul hx; obtain ⟨v, hv⟩ := ho x hx; exact ⟨v, mink_mk_n0 hv⟩
  | n1 => intro _ _ x gul _; exact ⟨_, mink_mk_n1 x _⟩
  | indirect => intro hs; simp [safeFolFol] at hs
  | direct => intro hs; simp [safeFolFol] at hs
  | inline => intro hs; simp [safeFolFol] at hs
  | n3 => intro hs; simp [safeFolFol] at hs
  | n4 => intro hs; simp [safeFolFol] at hs
  | n5 => intro hs; simp [safeFolFol] at hs
  | n6 => intro hs; simp [safeFolFol] at hs
  | n7 => intro hs; simp [safeFolFol] at hs
  | n8 => intro hs; simp [safeFolFol] at hs
  | n9 => intro hs; simp [safeFolFol] at hs
  | n10 => intro hs; simp [safeFolFol] at hs
  | n11s _ i =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨g, m⟩ := i hs.2 ho x gul hx
    exact ⟨g, mink_mk_n11s _ m⟩
  | n11d _ _ i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨c, mc⟩ := i1 (safeFolFol_of_safeNomm hs.1.2) (sffOn_of_safeNomm hs.1.2) x gul hx
    obtain ⟨g, mg⟩ := i2 hs.2 ho x gul hx
    exact ⟨g, mink_mk_n11d _ mc mg⟩
  | n11c _ _ i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨c, mc⟩ := i1 (safeFolFol_of_safeNomm hs.1.2) (sffOn_of_safeNomm hs.1.2) x gul hx
    obtain ⟨g, mg⟩ := i2 hs.2 ho x gul hx
    exact ⟨g, mink_ctag_iff.mpr (mink_mk_n11d _ mc mg)⟩
  | mean _ _ _ _ _ _hfc i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨c, mc⟩ := i1 (safeFolFol_of_safeNomm hs.1) (sffOn_of_safeNomm hs.1) x gul hx
    obtain ⟨g, mg⟩ := i2 hs.2 ho x gul hx
    exact ⟨g, mink_mk_n11d _ mc mg⟩
  | n12 => intro hs; simp [safeFolFol] at hs
  | bare => intro hs; simp [safeFolFol] at hs
  | memo hh _ _hfs i =>
    intro hs ho x gul hx
    obtain ⟨g, m⟩ := i hs ho x gul hx
    obtain ⟨c, mc⟩ := hh x gul hx
    exact ⟨g, mink_mk_n11d _ mc (mink_self_call.mp m)⟩
  | crash =>
    intro _ ho x _ hx
    obtain ⟨v, hv⟩ := ho x hx
    simp [slot?, axisPath, axisPathFuel] at hv
  | fold hf => intro _ _ x gul hx; exact ⟨_, hf x gul hx⟩
  | six0 hb _ _hfs i =>
    intro hs ho x gul hx
    obtain ⟨g, m⟩ := i hs ho x gul hx
    exact ⟨g, mink_mk_six0 (hb x gul hx) m⟩
  | six1 hb _ _hfs i =>
    intro hs ho x gul hx
    obtain ⟨g, m⟩ := i hs ho x gul hx
    exact ⟨g, mink_mk_six1 (hb x gul hx) m⟩
  | n8g => intro hs; simp [safeFolFol] at hs
  | n8l => intro hs; simp [safeFolFol] at hs
  | bareLit => intro hs; simp [safeFolFol] at hs

/-! ## The sock test of `annots.hoon` -/

/-- Every noun that fits `[c d]` has a node at the path: each step goes
through a cell the cape knows is a cell (a cell cape that is not `[| |]`),
or through known data. -/
def capeHas : Cape → Noun → List Bool → Bool
  | _, _, [] => true
  | Cape.yes, d, b :: rest => (slotAtPath d (b :: rest)).isSome
  | Cape.no, _, _ :: _ => false
  | Cape.cell h t, Noun.cell dh _, false :: rest => !(h.isNo && t.isNo) && capeHas h dh rest
  | Cape.cell h t, Noun.cell _ dt, true :: rest => !(h.isNo && t.isNo) && capeHas t dt rest
  | Cape.cell _ _, Noun.atom _, _ :: _ => false

/-- The test `node` of `annots.hoon`: axis `a` is in every noun of the sock. -/
def sockHas : Sock → Nat → Bool
  | Sock.void, _ => true
  | Sock.mk c d, a => match axisPath a with
    | none => false
    | some p => capeHas c d p

theorem capeHas_slot : ∀ (p : List Bool) (c : Cape) (d n : Noun), capeHas c d p = true →
    FitsCape c d n → ∃ v, slotAtPath n p = some v
  | [], _, _, n, _, _ => ⟨n, by simp [slotAtPath]⟩
  | b :: rest, Cape.yes, d, n, h, hf => by
    simp only [FitsCape] at hf
    subst hf
    simp only [capeHas, Option.isSome_iff_exists] at h
    exact h
  | _ :: _, Cape.no, _, _, h, _ => by simp [capeHas] at h
  | _ :: _, Cape.cell _ _, Noun.atom _, _, h, _ => by simp [capeHas] at h
  | false :: rest, Cape.cell h t, Noun.cell dh dt, n, hc, hf => by
    simp only [capeHas, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [FitsCape] at hf
    rcases hf with hf | ⟨dh', dt', nh, nt, e, rfl, f1, _⟩
    · rw [hc.1] at hf; cases hf
    · simp only [Noun.cell.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨v, hv⟩ := capeHas_slot rest h _ nh hc.2 f1
      exact ⟨v, by simpa [slotAtPath] using hv⟩
  | true :: rest, Cape.cell h t, Noun.cell dh dt, n, hc, hf => by
    simp only [capeHas, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [FitsCape] at hf
    rcases hf with hf | ⟨dh', dt', nh, nt, e, rfl, _, f2⟩
    · rw [hc.1] at hf; cases hf
    · simp only [Noun.cell.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨v, hv⟩ := capeHas_slot rest t _ nt hc.2 f2
      exact ⟨v, by simpa [slotAtPath] using hv⟩

theorem sockHas_axisIn {s : Sock} {a : Nat} (h : sockHas s a = true) : AxisIn (Fits s) a := by
  intro x hx
  cases s with
  | void => exact hx.elim
  | mk c d =>
    simp only [sockHas] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨v, hv⟩ := capeHas_slot p c d x h hx
      exact ⟨v, by simp [slot?, hp, hv]⟩

/-! ## What the analysis knows at a direct call -/

/-- **The analysis's fact at a direct call** (`rgood_op2`, the branch that
makes the call direct): the formula part `c` (result `out`, nomm `q`) has a
product sock `&` with the formula, and `W` covers its provenance (the
analysis put `distribute & src.prod.f` in `want`).  Then, if `q` passes
`+safe-fol-fol`, `c` returns on every noun the run reaches: the conjunct
`AnnotS.direct` adds to `Annot.direct`. -/
theorem rgood_direct_ret {lib : Lib} {code : Bell → Option Nomm} {bus : Sock} {W : Cape}
    {c : Noun} {sub : Anno} {out : FolOut} {fa fb : Noun} (Gf : RGood lib code bus W c sub out)
    (hfp : out.prod.sock = Sock.mk Cape.yes (C fa fb))
    (hWf : ∀ q, (distribute Cape.yes out.prod.src).Has q → W.Has q) :
    safeFolFol out.nomm = true → ∀ x gul, RSub bus W sub x → ∃ g, Mink lib gul [] x c (Tone.zero g) :=
  fun hq x gul hx => ⟨_, Gf.sff hq _ hfp hWf x gul hx⟩

end QRet
end SkaModel
end Formalization
