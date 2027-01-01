import proofs.Sound.Rets.FormSound

/-!
# P1: a product has the pairs of the shape that `+rets-scc` found

`RetsSound lib b ret`: every product of `+mink` on the formula of the bell `b`, on a subject that fits the bell, is
a cell wherever the shape `ret` has a pair (`+eval-parts` takes it apart).  The statement is about Nock and names
no state, so an entry of `rets.cache` that is true stays true over every later poke.

* `loc_sound`: the forms of an SCC at a fixed point of `+form-of` are true of the products of its members.  By
  induction on the fuel of `+mink`, with `formGo_sound` for the step.  Any fixed point will do, not only the least.
* `retsLoop_spec`: the loop of `+rets-scc` ends at such a fixed point, or with no form at all when its fuel
  runs out.
* **`retsFix_sound`**, **`retsScc_sound`**: `+rets-scc` keeps "every entry of `rets.cache` is true".
* `retsSound_nomm`: the same said of a run of the nomm of the code table, the wording that the laws of `+run` take
  (the field `rets` of `EnvOK`).

What is assumed of the tables is what the proof of master has: `CodeOK` of the code table, and that the inlined
nomm of a bell stands for its formula on the subjects of the bell (`InlAnnot`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **P1 for one bell and one shape**: every product of the bell's formula on a subject that fits the bell has
the pairs of the shape. -/
def RetsSound (lib : Lib) (b : Bell) (ret : Rets) : Prop :=
  ∀ (x gul v : Noun), Fits b.less x → Mink lib gul [] x b.fol (Tone.zero v) → (ret.parts v).isSome = true

/-- **Every entry of `rets.cache` is true.** -/
def RetsAllSound (lib : Lib) (rets : Bell → Option Rets) : Prop :=
  ∀ b r, rets b = some r → RetsSound lib b r

theorem retsSound_one (lib : Lib) (b : Bell) : RetsSound lib b Rets.one := fun _ _ _ _ _ => rfl

theorem retsAllSound_empty (lib : Lib) : RetsAllSound lib (fun _ => none) := fun _ _ h => by cases h

/-- **P1 in the wording of the laws of `+run`**: on a run of a nomm that stands for the formula of the bell (the
nomm of the code table, the nomm that `+inlined` gives), at any fuel, trace and scry gate. -/
theorem retsSound_annot {lib : Lib} {code : Bell → Option Nomm} (hc : CodeOK lib code) {b : Bell} {nb : Nomm}
    {ret : Rets} (hs : RetsSound lib b ret) (hA : Annot lib code (Fits b.less) b.fol nb) (gul : Noun) :
    ∀ x, Fits b.less x → ∀ (m : Nat) (t : Trace) (v : Noun),
      nommF lib gul code m t x nb = some (Tone.zero v) → (ret.parts v).isSome = true := by
  intro x hx m t v h
  obtain ⟨n, hn⟩ := (nomm_bwd lib gul code hc m _ _ _ t x _ hA hx h).exists
  exact hs x gul v hx ⟨n, mink_nil_of_zero hn⟩

/-- P1 on a run of the nomm of the code table. -/
theorem retsSound_nomm {lib : Lib} {code : Bell → Option Nomm} (hc : CodeOK lib code) {b : Bell} {nb : Nomm}
    {ret : Rets} (hs : RetsSound lib b ret) (hcb : code b = some nb) (gul : Noun) :
    ∀ x, Fits b.less x → ∀ (m : Nat) (t : Trace) (v : Noun),
      nommF lib gul code m t x nb = some (Tone.zero v) → (ret.parts v).isSome = true :=
  retsSound_annot hc hs (hc b nb hcb) gul

section

variable {lib : Lib} {code : Bell → Option Nomm}
variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {scc : List Bell} {ext : Bell → Option Rets}

/-! ## A fixed point is true -/

/-- What one member asks of the forms `loc` at a round of `+rets-scc` that leaves it as it is: it has a driver,
or its form is the capped form of its inlined nomm on `loc`. -/
def StepFix (inl : Bell → Option Nomm) (hot : Bell → Bool) (scc : List Bell) (ext : Bell → Option Rets)
    (loc : Loc) (m : Bell) : Prop :=
  hot m = true ∨ ∃ nm f0, inl m = some nm ∧ formOf nm ProdForm.one scc loc ext = some f0 ∧
    formCap f0 formDepth = (loc m).getD ProdForm.top

/-- A member with a driver has the form `%one`. -/
def HotOne (hot : Bell → Bool) (scc : List Bell) (loc : Loc) : Prop :=
  ∀ m, m ∈ scc → hot m = true → loc m = some ProdForm.one

/-- **The forms at a fixed point are true of the products of the members**, and the shapes of the bells outside
are true of theirs: at every fuel of `+mink`. -/
theorem loc_sound (hc : CodeOK lib code)
    (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    (hext : RetsAllSound lib ext) {loc : Loc} (hhot : HotOne hot scc loc)
    (hfix : ∀ m, m ∈ scc → StepFix inl hot scc ext loc m) :
    ∀ N, CallsFit lib (callForm scc loc ext) N := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro bl x y gul t hfit hrun
  unfold callForm
  by_cases hm : bl ∈ scc
  · rw [ite_eq_left hm]
    rcases hfix bl hm with hh | ⟨nm, f0, hnm, hf0, hcap⟩
    · rw [hhot bl hm hh]; exact ffits_one y
    · rw [← hcap]
      unfold formOf at hf0
      obtain ⟨out, hout, rfl⟩ := omap hf0
      have hgo : GoFit lib gul code scc loc ext N := formGo_sound hc N ih N (Nat.le_refl N)
      exact formCap_sound _ _ _ (hgo (hinl bl nm hnm) hfit hrun (ffits_one x) hout).1
  · rw [ite_eq_right hm]
    cases he : ext bl with
    | none => exact ffits_one y
    | some r => exact (rfits_iff r y).mp (hext bl r he x gul y hfit ⟨N, mink_nil_of_zero hrun⟩)

/-! ## The loop ends at a fixed point -/

/-- One member of a round: where the flag is still off behind it, the forms are as before and the member is at
its fixed point. -/
theorem retsStep_quiet {x x' : Bool × Loc} {m : Bell} (h : retsStep inl hot scc ext x m = some x')
    (hq : x'.1 = false) : x.1 = false ∧ x'.2 = x.2 ∧ StepFix inl hot scc ext x.2 m := by
  unfold retsStep at h
  by_cases hh : hot m = true
  · rw [ite_eq_left hh] at h; cases h; exact ⟨hq, rfl, Or.inl hh⟩
  · rw [ite_eq_right hh] at h
    obtain ⟨nm, hnm, h⟩ := obind h
    obtain ⟨f0, hf0, h⟩ := omap h
    by_cases he : formCap f0 formDepth = (x.2 m).getD ProdForm.top
    · simp only [he, ite_true] at h
      subst h
      exact ⟨hq, rfl, Or.inr ⟨nm, f0, hnm, hf0, he⟩⟩
    · simp only [he, ite_false] at h
      subst h
      cases hq

/-- One member keeps `%one` at the members with a driver. -/
theorem retsStep_hot {x x' : Bool × Loc} {m : Bell} (h : retsStep inl hot scc ext x m = some x')
    (hh : HotOne hot scc x.2) : HotOne hot scc x'.2 := by
  unfold retsStep at h
  by_cases hm : hot m = true
  · rw [ite_eq_left hm] at h; cases h; exact hh
  · rw [ite_eq_right hm] at h
    obtain ⟨nm, hnm, h⟩ := obind h
    obtain ⟨f0, hf0, h⟩ := omap h
    by_cases he : formCap f0 formDepth = (x.2 m).getD ProdForm.top
    · simp only [he, ite_true] at h; subst h; exact hh
    · simp only [he, ite_false] at h
      subst h
      intro b hb hbh
      have hne : b ≠ m := fun e => hm (e ▸ hbh)
      simp only [Loc.put, hne, ite_false]
      exact hh b hb hbh

theorem retsFold_quiet : ∀ (l : List Bell) (x res : Bool × Loc),
    l.foldlM (retsStep inl hot scc ext) x = some res → res.1 = false →
    x.1 = false ∧ res.2 = x.2 ∧ ∀ m, m ∈ l → StepFix inl hot scc ext x.2 m := by
  intro l
  induction l with
  | nil =>
    intro x res h hq
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨hq, rfl, fun _ hm => by cases hm⟩
  | cons m l ih =>
    intro x res h hq
    simp only [List.foldlM_cons] at h
    obtain ⟨x', hx', h⟩ := obind h
    obtain ⟨h1, h2, h3⟩ := ih x' res h hq
    obtain ⟨g1, g2, g3⟩ := retsStep_quiet hx' h1
    refine ⟨g1, h2.trans g2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact g3
    · rw [← g2]; exact h3 b hb

theorem retsFold_hot : ∀ (l : List Bell) (x res : Bool × Loc),
    l.foldlM (retsStep inl hot scc ext) x = some res → HotOne hot scc x.2 → HotOne hot scc res.2 := by
  intro l
  induction l with
  | nil => intro x res h hh; simp only [List.foldlM_nil] at h; cases h; exact hh
  | cons m l ih =>
    intro x res h hh
    simp only [List.foldlM_cons] at h
    obtain ⟨x', hx', h⟩ := obind h
    exact ih x' res h (retsStep_hot hx' hh)

/-- **The loop of `+rets-scc` ends with no form at all, or at a fixed point of every member.** -/
theorem retsLoop_spec : ∀ (fuel : Nat) (loc0 loc : Loc), HotOne hot scc loc0 →
    retsLoop inl hot scc ext fuel loc0 = some loc →
    loc = (fun _ => none) ∨ (HotOne hot scc loc ∧ ∀ m, m ∈ scc → StepFix inl hot scc ext loc m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro loc0 loc hh h
    unfold retsLoop at h
    obtain ⟨res, hres, h⟩ := omap h
    unfold retsRound at hres
    by_cases ha : res.1 = true
    · rw [ite_eq_left ha] at h; exact Or.inl h.symm
    · rw [ite_eq_right ha] at h
      subst h
      obtain ⟨_, e, hf⟩ := retsFold_quiet scc _ _ hres (by simpa using ha)
      exact Or.inr ⟨retsFold_hot scc _ _ hres hh, fun m hm => by rw [e]; exact hf m hm⟩
  | succ fuel ih =>
    intro loc0 loc hh h
    unfold retsLoop at h
    obtain ⟨res, hres, h⟩ := obind h
    unfold retsRound at hres
    by_cases ha : res.1 = true
    · rw [ite_eq_left ha] at h
      exact ih res.2 loc (retsFold_hot scc _ _ hres hh) h
    · rw [ite_eq_right ha] at h
      cases h
      obtain ⟨_, e, hf⟩ := retsFold_quiet scc _ _ hres (by simpa using ha)
      exact Or.inr ⟨retsFold_hot scc _ _ hres hh, fun m hm => by rw [e]; exact hf m hm⟩

theorem hotOne_loc0 : HotOne hot scc (retsLoc0 hot scc) := by
  intro m hm hh
  simp [retsLoc0, hm, hh]

/-! ## P1 -/

theorem rget_append_new (loc : Loc) (scc : List Bell) (ext : RTbl) (b : Bell) :
    rget (retsNew loc scc ++ ext) b = if b ∈ scc then some (retsOf loc b) else rget ext b := by
  unfold retsNew
  induction scc with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.cons_append, rget, List.mem_cons]
    by_cases e : m = b
    · subst e; simp
    · have e' : ¬ b = m := fun h => e h.symm
      simp only [e, e', ite_false, false_or]
      exact ih

/-- **P1 for one SCC**: the shapes that the fixed point of `+rets-scc` writes are true, when the shapes it found
in `rets.cache` are. -/
theorem retsFix_sound (hc : CodeOK lib code)
    (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {ext rets' : RTbl} (hext : RetsAllSound lib (rget ext))
    (h : retsFix inl hot scc ext = some rets') : RetsAllSound lib (rget rets') := by
  unfold retsFix at h
  obtain ⟨loc, hloc, rfl⟩ := omap h
  intro b r hb
  rw [rget_append_new] at hb
  by_cases hm : b ∈ scc
  · simp only [hm, ite_true, Option.some.injEq] at hb
    subst hb
    rcases retsLoop_spec retsFuel _ _ hotOne_loc0 hloc with rfl | ⟨hh, hfix⟩
    · exact retsSound_one lib b
    · intro x gul v hfit ⟨n, hrun⟩
      have hf := loc_sound hc hinl hext hh hfix n b x v gul [] hfit hrun
      unfold callForm at hf
      rw [ite_eq_left hm] at hf
      exact (rfits_iff _ v).mpr (retsTrim_sound _ _ _ (ffits_formRets _ _ hf))
  · simp only [hm, ite_false] at hb
    exact hext b r hb

theorem rfold_keeps {α β : Type} {I : α → Prop} {f : α → β → Option α}
    (hf : ∀ x a x', I x → f x a = some x' → I x') :
    ∀ (l : List β) (x x' : α), I x → l.foldlM f x = some x' → I x' := by
  intro l
  induction l with
  | nil => intro x x' hx h; simp only [List.foldlM_nil] at h; cases h; exact hx
  | cons a l ih =>
    intro x x' hx h
    simp only [List.foldlM_cons] at h
    obtain ⟨y, hy, h⟩ := obind h
    exact ih y x' (hf x a y hx hy) h

/-- **P1**: `+rets-scc` keeps "every entry of `rets.cache` is true", for the SCC it is given and for the SCCs of
its callees that it does first. -/
theorem retsScc_sound (hc : CodeOK lib code)
    (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {kids : Bell → List Bell} {S : Bell → List Bell} :
    ∀ (fuel : Nat) (scc : List Bell) (rets rets' : RTbl), RetsAllSound lib (rget rets) →
      retsScc inl hot kids S fuel scc rets = some rets' → RetsAllSound lib (rget rets') := by
  intro fuel
  induction fuel with
  | zero => intro scc rets rets' _ h; simp [retsScc] at h
  | succ fuel ih =>
    intro scc rets rets' hr h
    unfold retsScc at h
    split at h
    · cases h; exact hr
    · obtain ⟨rets1, h1, h⟩ := obind h
      refine retsFix_sound hc hinl ?_ h
      refine rfold_keeps (I := fun r => RetsAllSound lib (rget r)) ?_ scc rets rets1 hr h1
      intro r0 m r1 hr0 hm
      obtain ⟨_, _, hm⟩ := obind hm
      refine rfold_keeps (I := fun r => RetsAllSound lib (rget r)) ?_ (kids m) r0 r1 hr0 hm
      intro r2 c r3 hr2 hc'
      split at hc'
      · cases hc'; exact hr2
      · exact ih _ _ _ hr2 hc'

end

end SkaModel
end Formalization
