import lemmas.Fin.FinShapeTop
import lemmas.Fin.FinAnnotS
import lemmas.Total.Inlined
import lemmas.Ska.SafeFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (INLINE): the nomm of `+inlined` stands for the formula of the bell (track FIN, run thirteen)

`InlAnnot T` (`FinShapeTop.lean`) asks that the nomm `member` compiles, `T.inl b`, be annotated for the formula of
the bell on the subjects of the bell.  Here it is a theorem of the table whose `inl` is the totality track's model
of `+inlined` (`withInl`, `inlinedM`, `lemmas/Total/Inlined.lean`, read only), from ONE fact of the code table that
`CodeOK` does not carry:

* (Q-RET), in `AnnotS` / `CodeOKS`: at a direct call `[%2 p q [c k]]` whose formula part `q` is
  `+safe-fol-fol`, the formula part RETURNS on every subject of the call, under every scry gate (`Annot.direct`
  only says what it returns when it does).  `+inlined` drops `q` with the call, so `Annot.inline` needs it.  It is
  the fact (FOL-A) of the report's section 15.7, and (FOL) with every scry gate in place of one: the code of a
  direct call does not run such a `q` either (Hoon comment at `+safe-fol-fol`: "Nomm 0 is safe for fol-fol, since
  all executable code is required to be present in the subject").  The other tests of `inlTry` (the callee
  is no hot jet, is alone in its SCC, does not call itself) and the size test are not needed for (INLINE): they
  make `+inlined` end, which is the totality track's `inlinedM_ret`.

`AnnotS`, `CodeOKS`, `AnnotS.toAnnot` (since run fourteen in `FinAnnotS.lean`) and the walk `inlWalk_annot` are the port of `lemmas/Glue/InlineAnnot.lean`
(the old tree, which does not build on this head: it imports `lemmas/Ska/CompModel.lean`) to the `inlWalk` and
`inlinedM` of the totality track.  That file's note stands: (INLINE) is NOT provable from `CodeOK` alone (its
witness: a direct call with `q = [0 7]` on subjects without the axis 7).

* `inlWalk_annot`: the walk of `+inlined` over a nomm with `AnnotS` gives a nomm with `Annot`, when every nomm the
  recursion returns has `Annot` at the callee's sock.
* `inlinedM_annot`: every result of `inlinedM`, at every fuel, under `CodeOKS`.
* **`inlAnnot_withInl`**: `InlAnnot (withInl T S rk)` from `CodeOKS libT T.code`.
* `folAt_of_annotS`, **`CodeOKS.folOK`**: `FolOK code` from `CodeOKS libT code`.  So the three premises `CodeOK`,
  `FolOK` (of (PROG), `FinProg.lean`) and `InlAnnot` (of `withInl` tables) are ONE fact of the analysis, `CodeOKS`.
  `CodeOKS` itself is a hypothesis here: the proofs of it for the scan (`lemmas/Ska/AnnotS*.lean`) are of the old
  model and do not build on this head.
-/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

section walk
variable {lib : Lib} {T : Tab} {S : Bell → List Bell × List Bell} {go : Bell → Option Nomm}

/-- What the callee recursion `go` must give: `Annot` at the callee's sock. -/
def GoOK (lib : Lib) (code : Bell → Option Nomm) (go : Bell → Option Nomm) : Prop :=
  ∀ c m, go c = some m → Annot lib code (SkaModel.Fits c.less) c.fol m

/-- **The walk of `+inlined` keeps the annotation.** -/
theorem inlWalk_annot (hgo : GoOK lib T.code go) {P f nm} (h : AnnotS lib T.code P f nm) :
    ∀ {nm'}, inlWalk T S go nm = some nm' → Annot lib T.code P f nm' := by
  induction h with
  | cons _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.cons (i1 ha) (i2 hd)
  | n0 => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact Annot.n0
  | n1 => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact Annot.n1
  | indirect _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.indirect (i1 ha) (i2 hd)
  | @direct P b c p q bl k nb _ hAc hc hy hg hret i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, d, hd, e⟩ := e
    have keep : Annot lib T.code P (n3 (A 2) b c) (Nomm.n2 a d (some (bl, k))) :=
      Annot.direct (i1 ha) (i2 hd) hc hy hg
    by_cases hok : inlTry T S q bl k = true
    · rw [if_pos hok, Option.map_eq_some_iff] at e
      obtain ⟨m, hm, e⟩ := e
      subst e
      by_cases hs : inlineMax < nommSize m
      · rw [if_pos hs]; exact keep
      · rw [if_neg hs]
        simp only [inlTry, Bool.and_eq_true] at hok
        obtain ⟨⟨-, hq⟩, -⟩ := hok
        refine Annot.inline (g := bl.fol) (i1 ha) (fun x gul hx => ?_) ?_
          (SkaModel.Bake.annot_sff_fuel hAc.toAnnot hq (hret hq))
        · obtain ⟨g, hmg⟩ := hret hq x gul hx
          have := hg x gul g hx hmg
          subst this
          exact hmg
        · exact (hgo bl m hm).mono (fun y ⟨x, gul, hx, hmy⟩ => hy x gul y hx hmy)
    · rw [if_neg hok, Option.some.injEq] at e
      subst e; exact keep
  | inline _ ht _ hfs i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.inline (i1 ha) ht (i2 hd) hfs
  | n3 _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, rfl⟩ := e
    exact Annot.n3 (i ha)
  | n4 _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, rfl⟩ := e
    exact Annot.n4 (i ha)
  | n5 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n5 (i1 ha) (i2 hd)
  | n6 _ _ _ i1 i2 i3 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, r, hr, rfl⟩ := e
    exact Annot.n6 (i1 ha) (i2 hd) (i3 hr)
  | n7 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n7 (i1 ha) (i2 hd)
  | n8 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ⟨a1, ha1, a2, ha2, rfl⟩, d, hd, rfl⟩ := e
    cases ha2
    exact Annot.n8 (i1 ha1) (i2 hd)
  | n9 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n9 (i1 ha) (i2 hd)
  | n10 hax _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n10 hax (i1 ha) (i2 hd)
  | n11s _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, rfl⟩ := e
    exact Annot.n11s (i ha)
  | n11d _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n11d (i1 ha) (i2 hd)
  | n11c _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n11c (i1 ha) (i2 hd)
  | mean _ _ hb hl hc hfc i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.mean (i1 ha) (i2 hd) hb hl hc hfc
  | n12 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact Annot.n12 (i1 ha) (i2 hd)
  | bare hb =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, rfl, d, rfl, rfl⟩ := e
    exact Annot.bare hb
  | memo hh _ hfs i => intro nm' e; exact Annot.memo hh (i e) hfs
  | crash hc hfs => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact Annot.crash hc hfs
  | fold hf hfs => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact Annot.fold hf hfs
  | six0 hb _ hfs i => intro nm' e; exact Annot.six0 hb (i e) hfs
  | six1 hb _ hfs i => intro nm' e; exact Annot.six1 hb (i e) hfs
  | n8g _ _ _ i1 i2 i3 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ⟨a1, ha1, a2, ha2, rfl⟩, d, hd, rfl⟩ := e
    exact Annot.n8g (i1 ha1) (i2 ha2) (i3 hd)
  | n8l hb _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, rfl, d, hd, rfl⟩ := e
    exact Annot.n8l hb (i hd)
  | bareLit hb hd =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, rfl, d, rfl, rfl⟩ := e
    exact Annot.bareLit hb hd

end walk

/-- **Every result of `+inlined` is annotated**, at every fuel, under `CodeOKS`. -/
theorem inlinedM_annot {lib : Lib} {T : Tab} (S : Bell → List Bell × List Bell) (hS : CodeOKS lib T.code) :
    ∀ fuel, GoOK lib T.code (inlinedM T S fuel) := by
  intro fuel
  induction fuel with
  | zero => intro c m h; simp [inlinedM] at h
  | succ f ih =>
    intro c m h
    simp only [inlinedM, Option.bind_eq_some_iff] at h
    obtain ⟨nb, hnb, hw⟩ := h
    exact inlWalk_annot ih (hS c nb hnb) hw

/-- **(INLINE) of the table whose `inl` is the model of `+inlined`**, from `CodeOKS`. -/
theorem inlAnnot_withInl {T : Tab} (S : Bell → List Bell × List Bell) (rk : Bell → Nat)
    (hS : CodeOKS libT T.code) : InlAnnot (withInl T S rk) :=
  fun b nm e => inlinedM_annot S hS (rk b + 1) b nm e

/-! ## (FOL) from the same clause -/

/-- **(FOL) from `AnnotS`**: on every subject of `P`, a formula part that the code of a direct call does not run
returns (`FolAt`, `Run/LawRun.lean`).  The walk of `FolAt` goes to the products of the head of a `%7` under
`nommF`, which are in the `Img` of the annotation (`img_nomm`). -/
theorem folAt_of_annotS {code : Bell → Option Nomm} (hc : CodeOK libT code) {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (h : AnnotS libT code P f nm) : ∀ x, P x → FolAt (gul := gul) code nm x := by
  induction h with
  | cons _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | n0 => intro x _; simp [FolAt]
  | n1 => intro x _; simp [FolAt]
  | indirect _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | direct _ hq _ _ _ hret i1 i2 =>
    intro x hx
    rw [FolAt]
    refine ⟨i1 x hx, i2 x hx, fun hs m t r hr => ?_⟩
    obtain ⟨g, hg⟩ := hret hs x gul hx
    obtain ⟨n, hn⟩ := (nomm_agree libT gul code hc hq.toAnnot hx t r).mpr ⟨m, hr⟩
    exact ⟨g, mink_det_zero hg hn⟩
  | inline hb _ _ _hfs i1 i2 =>
    intro x hx; rw [FolAt]
    exact ⟨i1 x hx, fun m t v hv => i2 v (img_nomm hc hb.toAnnot hx hv)⟩
  | n3 _ i => intro x hx; rw [FolAt]; exact i x hx
  | n4 _ i => intro x hx; rw [FolAt]; exact i x hx
  | n5 _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | n6 _ _ _ i1 i2 i3 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx, i3 x hx⟩
  | n7 hb _ i1 i2 =>
    intro x hx; rw [FolAt]
    exact ⟨i1 x hx, fun m t v hv => i2 v (img_nomm hc hb.toAnnot hx hv)⟩
  | n8 hb _ i1 i2 =>
    intro x hx; rw [FolAt]
    refine ⟨by rw [FolAt]; exact ⟨i1 x hx, by simp [FolAt]⟩, fun m t v hv => i2 v ?_⟩
    rcases nommF_cons_n0_inv hv with ⟨y, hy, hr⟩ | ⟨_, hnz⟩
    · cases hr
      obtain ⟨n, hn⟩ := (nomm_agree libT gul code hc hb.toAnnot hx t _).mpr ⟨m, hy⟩
      exact ⟨x, y, gul, hx, ⟨n, mink_nil_of_zero hn⟩, rfl⟩
    · exact absurd rfl (hnz v)
  | n9 hb _ i1 i2 =>
    intro x hx; rw [FolAt]
    exact ⟨i1 x hx, fun m t v hv => i2 v (img_nomm hc hb.toAnnot hx hv)⟩
  | n10 _ _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | n11s _ i => intro x hx; rw [FolAt]; exact i x hx
  | n11d _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | n11c _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | mean _ _ _ _ _ _hfc i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | n12 _ _ i1 i2 => intro x hx; rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩
  | bare _ => intro x _; simp [FolAt]
  | memo _ _ _hfs i => exact i
  | crash _ => intro x _; simp [FolAt]
  | fold _ => intro x _; simp [FolAt]
  | six0 _ _ _hfs i => exact i
  | six1 _ _ _hfs i => exact i
  | n8g hb hr _ i1 i2 i3 =>
    intro x hx; rw [FolAt]
    refine ⟨by rw [FolAt]; exact ⟨i1 x hx, i2 x hx⟩, fun m t v hv => i3 v ?_⟩
    cases m with
    | zero => simp [nommF] at hv
    | succ m' =>
      rw [nommF_cons] at hv
      obtain ⟨y, hy, h2⟩ := tbind_zero hv
      obtain ⟨w', hw, h3⟩ := tbind_zero h2
      cases h3
      obtain ⟨n2, hn2⟩ := (nomm_agree libT gul code hc hr.toAnnot hx t _).mpr ⟨m', hw⟩
      have e1 := minkF_det libT gul hn2 (minkF_slot1' libT gul 0 t x)
      cases e1
      obtain ⟨n1, hn1⟩ := (nomm_agree libT gul code hc hb.toAnnot hx t _).mpr ⟨m', hy⟩
      exact ⟨x, y, gul, hx, ⟨n1, mink_nil_of_zero hn1⟩, rfl⟩
  | n8l hb _ i =>
    intro x hx; rw [FolAt]
    refine ⟨by simp [FolAt], fun m t v hv => i v ?_⟩
    cases m with
    | zero => simp [nommF] at hv
    | succ m' =>
      rw [nommF_n1] at hv
      cases hv
      obtain ⟨hby, hxd⟩ := hb x gul hx
      subst hxd
      exact ⟨_, _, gul, hx, hby, rfl⟩
  | bareLit _ _ => intro x _; simp [FolAt]

/-- **(FOL) of the table from `CodeOKS`**: the premise `FolOK` of (PROG) (`FinProg.lean`) is the same fact of the
analysis as (INLINE)'s. -/
theorem CodeOKS.folOK {code : Bell → Option Nomm} (hS : CodeOKS libT code) : FolOK (gul := gul) code :=
  fun b nm x hb hx => folAt_of_annotS (gul := gul) hS.toCodeOK (hS b nm hb) x hx

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv
#print axioms Formalization.SkaModel.RunSpec.Drv.inlWalk_annot
#print axioms Formalization.SkaModel.RunSpec.Drv.inlinedM_annot
#print axioms Formalization.SkaModel.RunSpec.Drv.inlAnnot_withInl
#print axioms Formalization.SkaModel.RunSpec.Drv.folAt_of_annotS
#print axioms Formalization.SkaModel.RunSpec.Drv.CodeOKS.folOK
