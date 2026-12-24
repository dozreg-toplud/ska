import lemmas.Bwd.BwdRet
import lemmas.Run.Model.Ska.FolLoop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part fifteen: the formula part of a direct call that the code does not run (track BWD, run one,
2026-12-22; item 8a of the list, on the model of the Hoon round of `+safe-fol-fol`)

Five sites of the compiler read `+safe-fol-fol` and, when it answers `&`, do not run the formula part `q` of a
direct call `[%2 p q info]`.  Since the Hoon round the test is `[%0 @]  !=(0 p.nomm)`: a fetch at a nonzero axis, a
constant, a cons of two accepted parts, a safe hint or a `%mean` over one.  This file says what such a part does in
the reference, by the cases of the test, with no premise:

* `safeNomm_ret`: a nomm that `+safe-nomm` accepts returns A PRODUCT, on every subject, trace and scry gate (it
  reads nothing);
* `sffAxes`: the axes that a `+safe-fol-fol` nomm fetches (a clue and the trap of a `%mean` fetch nothing);
* `safeFolFol_axes_ne`: **what the Hoon round adds**: none of them is `0`;
* `sff_ret`, `sff_retF`: **a formula part that `+safe-fol-fol` accepts returns a product on every subject that
  has the axes it fetches** (the reference `nommF`, every trace and scry gate, no fuel bound from a callee: it
  holds no call).  With the model of before the round the statement was false at `[%0 0]`, whose axis no subject
  has; with `safeFolFol_axes_ne` the hypothesis asks only for nonzero axes (`sff_retF_ne`);
* `safeFolFol_noCall`: such a part holds no call, so it RETURNS (a product or a crash) on every subject
  (`sff_returns`): the converse (BWD) owes nothing where the code skips it.

That every subject of a direct call HAS the axes (the analysis knows the product of the formula part whole) is
not here: it is the clause of `AnnotS.direct` that track FIN proves of the analysis (`CodeOKS`,
`lemmas/Fin/FinAnnotS.lean`, `FinQRet*.lean`; `QRet.annot_sff_returns` is the twin of `sff_ret` on the formula,
under `Annot`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **A nomm that `+safe-nomm` accepts returns a product**, whatever the subject, the trace, the scry gate and the
oracle: it fetches nothing and calls nothing. -/
theorem safeNomm_ret (lib : Lib) (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk : Trace → Noun → Noun → Option Tone) :
    ∀ (nm : Nomm), safeNomm nm = true → ∀ (t : Trace) (s : Noun),
      ∃ v, nommO lib gul ask mk t s nm = some (Tone.zero v) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h t s
    simp only [safeNomm, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := ihp h.1 t s
    obtain ⟨b, hb⟩ := ihq h.2 t s
    exact ⟨C a b, by simp only [nommO, ha, hb, tbind]⟩
  | n1 k => intro _ t s; exact ⟨k, by simp only [nommO]⟩
  | n11s tag q f ih =>
    intro h t s
    simp only [safeNomm, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := ih h.2 t s
    exact ⟨a, by simp only [nommO, ha, tbind]⟩
  | n11d tag c q f ihc ihq =>
    intro h t s
    simp only [safeNomm, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := ihc h.1.2 t s
    obtain ⟨b, hb⟩ := ihq h.2 (if stopTag tag then (tag, a) :: t else t) s
    exact ⟨b, by simp only [nommO, ha, hb, tbind]⟩
  | mean p b q f k ihp ihq =>
    intro h t s
    simp only [safeNomm, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := ihp h.1 t s
    obtain ⟨c, hc⟩ := ihq h.2 ((Tag.mean, a) :: t) s
    exact ⟨c, by simp only [nommO, ha, hc, tbind]⟩
  | n0 _ => intro h; simp [safeNomm] at h
  | n2 _ _ _ => intro h; simp [safeNomm] at h
  | n3 _ => intro h; simp [safeNomm] at h
  | n4 _ => intro h; simp [safeNomm] at h
  | n5 _ _ => intro h; simp [safeNomm] at h
  | n6 _ _ _ => intro h; simp [safeNomm] at h
  | n7 _ _ => intro h; simp [safeNomm] at h
  | n10 _ _ _ => intro h; simp [safeNomm] at h
  | n12 _ _ => intro h; simp [safeNomm] at h

/-- The axes that a `+safe-fol-fol` nomm fetches: its `[%0 a]` outside the clue of a hint and the trap of a
`%mean` (which pass `+safe-nomm` and fetch nothing). -/
def sffAxes : Nomm → List Nat
  | Nomm.n0 a => [a]
  | Nomm.cons p q => sffAxes p ++ sffAxes q
  | Nomm.n11s _ q _ => sffAxes q
  | Nomm.n11d _ _ q _ => sffAxes q
  | Nomm.mean _ _ q _ _ => sffAxes q
  | _ => []

/-- **What the Hoon round of `+safe-fol-fol` adds**: an accepted part fetches no axis `0`. -/
theorem safeFolFol_axes_ne : ∀ (nm : Nomm), safeFolFol nm = true → ∀ a ∈ sffAxes nm, a ≠ 0 := by
  intro nm
  induction nm with
  | n0 a =>
    intro h b hb
    simp only [sffAxes, List.mem_singleton] at hb
    subst hb
    simpa [safeFolFol] using h
  | cons p q ihp ihq =>
    intro h a ha
    simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [sffAxes, List.mem_append] at ha
    exact ha.elim (ihp h.1 a) (ihq h.2 a)
  | n11s tag q f ih =>
    intro h a ha
    simp only [safeFolFol, Bool.and_eq_true] at h
    exact ih h.2 a (by simpa only [sffAxes] using ha)
  | n11d tag c q f _ ihq =>
    intro h a ha
    simp only [safeFolFol, Bool.and_eq_true] at h
    exact ihq h.2 a (by simpa only [sffAxes] using ha)
  | mean p b q f k _ ihq =>
    intro h a ha
    simp only [safeFolFol, Bool.and_eq_true] at h
    exact ihq h.2 a (by simpa only [sffAxes] using ha)
  | n1 _ => intro _ a ha; simp [sffAxes] at ha
  | n2 _ _ _ => intro _ a ha; simp [sffAxes] at ha
  | n3 _ => intro _ a ha; simp [sffAxes] at ha
  | n4 _ => intro _ a ha; simp [sffAxes] at ha
  | n5 _ _ => intro _ a ha; simp [sffAxes] at ha
  | n6 _ _ _ => intro _ a ha; simp [sffAxes] at ha
  | n7 _ _ => intro _ a ha; simp [sffAxes] at ha
  | n10 _ _ _ => intro _ a ha; simp [sffAxes] at ha
  | n12 _ _ => intro _ a ha; simp [sffAxes] at ha

/-- **A formula part that `+safe-fol-fol` accepts returns a product on every subject that has the axes it
fetches**, whatever the trace, the scry gate and the oracle. -/
theorem sff_ret (lib : Lib) (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk : Trace → Noun → Noun → Option Tone) (s : Noun) :
    ∀ (nm : Nomm), safeFolFol nm = true → (∀ a ∈ sffAxes nm, ∃ v, slot? a s = some v) → ∀ (t : Trace),
      ∃ v, nommO lib gul ask mk t s nm = some (Tone.zero v) := by
  intro nm
  induction nm with
  | n0 a =>
    intro _ hx t
    obtain ⟨v, hv⟩ := hx a (by simp [sffAxes])
    exact ⟨v, by simp only [nommO, hv]⟩
  | cons p q ihp ihq =>
    intro h hx t
    simp only [safeFolFol, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := ihp h.1 (fun a ha => hx a (by simp only [sffAxes, List.mem_append]; exact Or.inl ha)) t
    obtain ⟨b, hb⟩ := ihq h.2 (fun a ha => hx a (by simp only [sffAxes, List.mem_append]; exact Or.inr ha)) t
    exact ⟨C a b, by simp only [nommO, ha, hb, tbind]⟩
  | n1 k => intro _ _ t; exact ⟨k, by simp only [nommO]⟩
  | n11s tag q f ih =>
    intro h hx t
    simp only [safeFolFol, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := ih h.2 (fun a ha => hx a (by simpa only [sffAxes] using ha)) t
    exact ⟨a, by simp only [nommO, ha, tbind]⟩
  | n11d tag c q f _ ihq =>
    intro h hx t
    simp only [safeFolFol, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := safeNomm_ret lib gul ask mk c h.1.2 t s
    obtain ⟨b, hb⟩ := ihq h.2 (fun a ha => hx a (by simpa only [sffAxes] using ha))
      (if stopTag tag then (tag, a) :: t else t)
    exact ⟨b, by simp only [nommO, ha, hb, tbind]⟩
  | mean p b q f k _ ihq =>
    intro h hx t
    simp only [safeFolFol, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := safeNomm_ret lib gul ask mk p h.1 t s
    obtain ⟨c, hc⟩ := ihq h.2 (fun a ha => hx a (by simpa only [sffAxes] using ha)) ((Tag.mean, a) :: t)
    exact ⟨c, by simp only [nommO, ha, hc, tbind]⟩
  | n2 _ _ _ => intro h; simp [safeFolFol] at h
  | n3 _ => intro h; simp [safeFolFol] at h
  | n4 _ => intro h; simp [safeFolFol] at h
  | n5 _ _ => intro h; simp [safeFolFol] at h
  | n6 _ _ _ => intro h; simp [safeFolFol] at h
  | n7 _ _ => intro h; simp [safeFolFol] at h
  | n10 _ _ _ => intro h; simp [safeFolFol] at h
  | n12 _ _ => intro h; simp [safeFolFol] at h

/-- The same of the reference `nommF`: with some fuel, whatever the table. -/
theorem sff_retF (code : Bell → Option Nomm) (gul : Noun) {nm : Nomm} (h : safeFolFol nm = true) {s : Noun}
    (hx : ∀ a ∈ sffAxes nm, ∃ v, slot? a s = some v) (t : Trace) :
    ∃ m v, nommF libT gul code m t s nm = some (Tone.zero v) := by
  obtain ⟨v, hv⟩ := sff_ret libT gul (fun _ _ _ => none) (fun _ _ _ => none) s nm h hx t
  obtain ⟨m, hm⟩ := (nommO_ev code gul (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) nm t s _ hv).exists
  exact ⟨m, v, hm⟩

/-- **Item 8a as the round leaves it**: an accepted formula part returns a product on every subject that has the
NONZERO axes it fetches; it fetches no other. -/
theorem sff_retF_ne (code : Bell → Option Nomm) (gul : Noun) {nm : Nomm} (h : safeFolFol nm = true) {s : Noun}
    (hx : ∀ a ∈ sffAxes nm, a ≠ 0 → ∃ v, slot? a s = some v) (t : Trace) :
    ∃ m v, nommF libT gul code m t s nm = some (Tone.zero v) :=
  sff_retF code gul h (fun a ha => hx a ha (safeFolFol_axes_ne nm h a ha)) t

/-- A nomm that `+safe-nomm` accepts holds no call. -/
theorem safeNomm_noCall : ∀ (nm : Nomm), safeNomm nm = true → noCall nm = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ihp h.1, ihq h.2, Bool.and_self]
  | n1 _ => intro _; rfl
  | n11s tag q f ih =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ih h.2]
  | n11d tag c q f ihc ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ihc h.1.2, ihq h.2, Bool.and_self]
  | mean p b q f k ihp ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ihp h.1, ihq h.2, Bool.and_self]
  | n0 _ => intro h; simp [safeNomm] at h
  | n2 _ _ _ => intro h; simp [safeNomm] at h
  | n3 _ => intro h; simp [safeNomm] at h
  | n4 _ => intro h; simp [safeNomm] at h
  | n5 _ _ => intro h; simp [safeNomm] at h
  | n6 _ _ _ => intro h; simp [safeNomm] at h
  | n7 _ _ => intro h; simp [safeNomm] at h
  | n10 _ _ _ => intro h; simp [safeNomm] at h
  | n12 _ _ => intro h; simp [safeNomm] at h

/-- **A formula part that `+safe-fol-fol` accepts holds no call.** -/
theorem safeFolFol_noCall : ∀ (nm : Nomm), safeFolFol nm = true → noCall nm = true := by
  intro nm
  induction nm with
  | n0 _ => intro _; rfl
  | cons p q ihp ihq =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [noCall, ihp h.1, ihq h.2, Bool.and_self]
  | n1 _ => intro _; rfl
  | n11s tag q f ih =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [noCall, ih h.2]
  | n11d tag c q f _ ihq =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [noCall, safeNomm_noCall c h.1.2, ihq h.2, Bool.and_self]
  | mean p b q f k _ ihq =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [noCall, safeNomm_noCall p h.1, ihq h.2, Bool.and_self]
  | n2 _ _ _ => intro h; simp [safeFolFol] at h
  | n3 _ => intro h; simp [safeFolFol] at h
  | n4 _ => intro h; simp [safeFolFol] at h
  | n5 _ _ => intro h; simp [safeFolFol] at h
  | n6 _ _ _ => intro h; simp [safeFolFol] at h
  | n7 _ _ => intro h; simp [safeFolFol] at h
  | n10 _ _ _ => intro h; simp [safeFolFol] at h
  | n12 _ _ => intro h; simp [safeFolFol] at h

/-- **The formula part that the code does not run RETURNS in the reference** (a product or a crash), on every
subject and trace: nothing is owed for it by the converse. -/
theorem sff_returns {gul : Noun} (code : Bell → Option Nomm) {nm : Nomm} (h : safeFolFol nm = true) (t : Trace)
    (s : Noun) : ∃ m r, nommF libT gul code m t s nm = some r :=
  nommF_noCall code (safeFolFol_noCall nm h) t s

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms safeFolFol_axes_ne
open Formalization.SkaModel.RunSpec in
#print axioms sff_retF_ne
open Formalization.SkaModel.RunSpec in
#print axioms sff_returns
