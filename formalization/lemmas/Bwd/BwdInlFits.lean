import lemmas.Bwd.BwdGhostJ
import lemmas.Fin.FinInline
import lemmas.Fin.FinQRetTab

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `Fits` of the INLINED nomm of a bell, at every library and gate (track BWD, run five)

The backward clause of an entry by arguments born at the inlined nomm (`naryOKBL_contractBwdI`,
`BwdGhostJ.lean`) takes one input at that nomm, `hf`: the subject's `Fits` of the inlined nomm at every library
(`FitsL`).  `Fits code nm x` (`lemmas/Run/LawRun.lean`) is an annotation of `nm` at a set that holds `x`, and
(FOL) of `nm` at `x` (`FolAt`).  For the nomm of the code table both come from `CodeOKS` (`fits_of_table`,
`CodeOKS.folOK`).  For the inlined nomm FIN has the annotation (`inlWalk_annot`, `inlAnnot_tabX`), which is
`Annot`, not `AnnotS`, and (FOL) is read off `AnnotS` (`folAt_of_annotS`).  This file carries `AnnotS` through
the walk of `+inlined`.

* (`AnnotS` on fewer subjects is FIN's `AnnotS.mono`, `lemmas/Fin/FinQRetKnow.lean`.)
* `inlWalk_safeNomm`, `inlWalk_safeFolFol`: a nomm whose walk is `+safe-nomm` / `+safe-fol-fol` is so itself
  (the walk keeps the head of a nomm but at a direct call, whose results are neither).  So the clause (Q-RET) of
  a direct call that the walk KEEPS holds of the walked formula part.
* `inlWalk_annotS`, `inlinedM_annotS`, `inlAnnotS_withInl`: the walk of `+inlined` keeps `AnnotS` (FIN's
  `inlWalk_annot` with `AnnotS` in the conclusion).
* `InlAnnotS.fits`: `Fits` of the inlined nomm at one library and gate.
* `QRet.inlAnnotS_tabX`, **`QRet.fitsL_inl`** (`fitsL_inl_real`): at the table of the driver read off a state
  with the joint invariant, the inlined nomm of a bell `Fits` every subject of the bell, at every library and
  gate: `hf`.
* **`QRet.naryBornL_inputs`**: from `NaryBornL` at one gate, the nomm of the birth with `hin`, `NaryOKBL` and
  `hf`: the three inputs at the inlined nomm of `contractBwdAt_naryI`.  (The nomm of the birth is chosen per gate,
  so a consumer composes per gate and not through `naryOKBL_contractBwdX`, which takes one nomm for all gates.)
-/

set_option linter.unusedSimpArgs false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

section walk
variable {lib : Lib} {T : Tab} {S : Bell → List Bell × List Bell} {go : Bell → Option Nomm}

/-- **A nomm whose walk is `+safe-nomm` is `+safe-nomm`.** -/
theorem inlWalk_safeNomm : ∀ (nm d : Nomm), inlWalk T S go nm = some d → safeNomm d = true →
    safeNomm nm = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', rfl⟩ := e
    simp only [safeNomm, Bool.and_eq_true] at hd ⊢
    exact ⟨ihp a ha hd.1, ihq d' hd' hd.2⟩
  | n1 x => intro d _ _; rfl
  | n11s tag q body ihq =>
    intro d e hd
    simp only [inlWalk, Option.map_eq_some_iff] at e
    obtain ⟨d', hd', rfl⟩ := e
    simp only [safeNomm, Bool.and_eq_true] at hd ⊢
    exact ⟨hd.1, ihq d' hd' hd.2⟩
  | n11d tag h q body ihh ihq =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', rfl⟩ := e
    simp only [safeNomm, Bool.and_eq_true] at hd ⊢
    exact ⟨⟨hd.1.1, ihh a ha hd.1.2⟩, ihq d' hd' hd.2⟩
  | mean p b q body k ihp ihq =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', rfl⟩ := e
    simp only [safeNomm, Bool.and_eq_true] at hd ⊢
    exact ⟨ihp a ha hd.1, ihq d' hd' hd.2⟩
  | n0 a => intro d e hd; simp only [inlWalk, Option.some.injEq] at e; subst e; cases hd
  | n2 p q info _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', e⟩ := e
    cases info with
    | none => simp only [Option.some.injEq] at e; subst e; cases hd
    | some ck =>
      obtain ⟨c, k⟩ := ck
      simp only at e
      split at e
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 e
        split at hd <;> cases hd
      · simp only [Option.some.injEq] at e; subst e; cases hd
  | n3 p _ =>
    intro d e hd; simp only [inlWalk, Option.map_eq_some_iff] at e; obtain ⟨a, _, rfl⟩ := e; cases hd
  | n4 p _ =>
    intro d e hd; simp only [inlWalk, Option.map_eq_some_iff] at e; obtain ⟨a, _, rfl⟩ := e; cases hd
  | n5 p q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd
  | n6 p q r _ _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, r', _, rfl⟩ := e; cases hd
  | n7 p q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd
  | n10 ax v q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd
  | n12 p q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd

/-- **A nomm whose walk is `+safe-fol-fol` is `+safe-fol-fol`.** -/
theorem inlWalk_safeFolFol : ∀ (nm d : Nomm), inlWalk T S go nm = some d → safeFolFol d = true →
    safeFolFol nm = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', rfl⟩ := e
    simp only [safeFolFol, Bool.and_eq_true] at hd ⊢
    exact ⟨ihp a ha hd.1, ihq d' hd' hd.2⟩
  | n1 x => intro d _ _; rfl
  | n11s tag q body ihq =>
    intro d e hd
    simp only [inlWalk, Option.map_eq_some_iff] at e
    obtain ⟨d', hd', rfl⟩ := e
    simp only [safeFolFol, Bool.and_eq_true] at hd ⊢
    exact ⟨hd.1, ihq d' hd' hd.2⟩
  | n11d tag h q body _ ihq =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', rfl⟩ := e
    simp only [safeFolFol, Bool.and_eq_true] at hd ⊢
    exact ⟨⟨hd.1.1, inlWalk_safeNomm h a ha hd.1.2⟩, ihq d' hd' hd.2⟩
  | mean p b q body k _ ihq =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', rfl⟩ := e
    simp only [safeFolFol, Bool.and_eq_true] at hd ⊢
    exact ⟨inlWalk_safeNomm p a ha hd.1, ihq d' hd' hd.2⟩
  | n0 a => intro d e hd; simp only [inlWalk, Option.some.injEq] at e; subst e; exact hd
  | n2 p q info _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, d', hd', e⟩ := e
    cases info with
    | none => simp only [Option.some.injEq] at e; subst e; cases hd
    | some ck =>
      obtain ⟨c, k⟩ := ck
      simp only at e
      split at e
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 e
        split at hd <;> cases hd
      · simp only [Option.some.injEq] at e; subst e; cases hd
  | n3 p _ =>
    intro d e hd; simp only [inlWalk, Option.map_eq_some_iff] at e; obtain ⟨a, _, rfl⟩ := e; cases hd
  | n4 p _ =>
    intro d e hd; simp only [inlWalk, Option.map_eq_some_iff] at e; obtain ⟨a, _, rfl⟩ := e; cases hd
  | n5 p q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd
  | n6 p q r _ _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, r', _, rfl⟩ := e; cases hd
  | n7 p q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd
  | n10 ax v q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd
  | n12 p q _ _ =>
    intro d e hd
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, _, d', _, rfl⟩ := e; cases hd

/-- What the callee recursion `go` must give for `AnnotS`: `AnnotS` at the callee's sock. -/
def GoOKS (lib : Lib) (code : Bell → Option Nomm) (go : Bell → Option Nomm) : Prop :=
  ∀ c m, go c = some m → AnnotS lib code (SkaModel.Fits c.less) c.fol m

/-- **The walk of `+inlined` keeps `AnnotS`.**  FIN's `inlWalk_annot` (`FinInline.lean`) with `AnnotS` in the
conclusion: at a direct call that the walk keeps, (Q-RET) of the walked formula part is (Q-RET) of the formula
part (`inlWalk_safeFolFol`). -/
theorem inlWalk_annotS (hgo : GoOKS lib T.code go) {P f nm} (h : AnnotS lib T.code P f nm) :
    ∀ {nm'}, inlWalk T S go nm = some nm' → AnnotS lib T.code P f nm' := by
  induction h with
  | cons _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.cons (i1 ha) (i2 hd)
  | n0 => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact AnnotS.n0
  | n1 => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact AnnotS.n1
  | indirect _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.indirect (i1 ha) (i2 hd)
  | @direct P b c p q bl k nb _ hAc hc hy hg hret i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, d, hd, e⟩ := e
    have keep : AnnotS lib T.code P (n3 (A 2) b c) (Nomm.n2 a d (some (bl, k))) :=
      AnnotS.direct (i1 ha) (i2 hd) hc hy hg (fun hs => hret (inlWalk_safeFolFol q d hd hs))
    by_cases hok : inlTry T S q bl k = true
    · rw [if_pos hok, Option.map_eq_some_iff] at e
      obtain ⟨m, hm, e⟩ := e
      subst e
      by_cases hs : inlineMax < nommSize m
      · rw [if_pos hs]; exact keep
      · rw [if_neg hs]
        simp only [inlTry, Bool.and_eq_true] at hok
        obtain ⟨⟨-, hq⟩, -⟩ := hok
        refine AnnotS.inline (g := bl.fol) (i1 ha) (fun x gul hx => ?_) ?_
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
    exact AnnotS.inline (i1 ha) ht (i2 hd) hfs
  | n3 _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, rfl⟩ := e
    exact AnnotS.n3 (i ha)
  | n4 _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, rfl⟩ := e
    exact AnnotS.n4 (i ha)
  | n5 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n5 (i1 ha) (i2 hd)
  | n6 _ _ _ i1 i2 i3 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, r, hr, rfl⟩ := e
    exact AnnotS.n6 (i1 ha) (i2 hd) (i3 hr)
  | n7 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n7 (i1 ha) (i2 hd)
  | n8 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ⟨a1, ha1, a2, ha2, rfl⟩, d, hd, rfl⟩ := e
    cases ha2
    exact AnnotS.n8 (i1 ha1) (i2 hd)
  | n9 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n9 (i1 ha) (i2 hd)
  | n10 hax _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n10 hax (i1 ha) (i2 hd)
  | n11s _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, rfl⟩ := e
    exact AnnotS.n11s (i ha)
  | n11d _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n11d (i1 ha) (i2 hd)
  | n11c _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n11c (i1 ha) (i2 hd)
  | mean _ _ hb hl hc hfc i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.mean (i1 ha) (i2 hd) hb hl hc hfc
  | n12 _ _ i1 i2 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ha, d, hd, rfl⟩ := e
    exact AnnotS.n12 (i1 ha) (i2 hd)
  | bare hb =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, rfl, d, rfl, rfl⟩ := e
    exact AnnotS.bare hb
  | memo hh _ hfs i => intro nm' e; exact AnnotS.memo hh (i e) hfs
  | crash hc hfs => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact AnnotS.crash hc hfs
  | fold hf hfs => intro nm' e; simp only [inlWalk, Option.some.injEq] at e; subst e; exact AnnotS.fold hf hfs
  | six0 hb _ hfs i => intro nm' e; exact AnnotS.six0 hb (i e) hfs
  | six1 hb _ hfs i => intro nm' e; exact AnnotS.six1 hb (i e) hfs
  | n8g _ _ _ i1 i2 i3 =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, ⟨a1, ha1, a2, ha2, rfl⟩, d, hd, rfl⟩ := e
    exact AnnotS.n8g (i1 ha1) (i2 ha2) (i3 hd)
  | n8l hb _ i =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, rfl, d, hd, rfl⟩ := e
    exact AnnotS.n8l hb (i hd)
  | bareLit hb hd =>
    intro nm' e
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨a, rfl, d, rfl, rfl⟩ := e
    exact AnnotS.bareLit hb hd

end walk

/-- **Every result of `+inlined` has `AnnotS`**, at every fuel, under `CodeOKS`. -/
theorem inlinedM_annotS {lib : Lib} {T : Tab} (S : Bell → List Bell × List Bell) (hS : CodeOKS lib T.code) :
    ∀ fuel, GoOKS lib T.code (inlinedM T S fuel) := by
  intro fuel
  induction fuel with
  | zero => intro c m h; simp [inlinedM] at h
  | succ f ih =>
    intro c m h
    simp only [inlinedM, Option.bind_eq_some_iff] at h
    obtain ⟨nb, hnb, hw⟩ := h
    exact inlWalk_annotS ih (hS c nb hnb) hw

/-- **(INLINE) with (Q-RET)**: the nomm that `member` compiles for a bell has `AnnotS` for the formula of the
bell, on the subjects of the bell.  FIN's `InlAnnot` (`FinShapeTop.lean`) with `AnnotS`. -/
def InlAnnotS (T : Tab) : Prop :=
  ∀ b nm, T.inl b = some nm → AnnotS libT T.code (SkaModel.Fits b.less) b.fol nm

theorem InlAnnotS.toInlAnnot {T : Tab} (h : InlAnnotS T) : InlAnnot T := fun b nm e => (h b nm e).toAnnot

/-- (INLINE) with (Q-RET) of the table whose `inl` is the model of `+inlined`, from `CodeOKS`. -/
theorem inlAnnotS_withInl {T : Tab} (S : Bell → List Bell × List Bell) (rk : Bell → Nat)
    (hS : CodeOKS libT T.code) : InlAnnotS (withInl T S rk) :=
  fun b nm e => inlinedM_annotS S hS (rk b + 1) b nm e

/-- **`Fits` of the inlined nomm**, at one library and gate: its annotation at the sock of the bell, and (FOL)
from `AnnotS` (`folAt_of_annotS`). -/
theorem InlAnnotS.fits {T : Tab} (hc : CodeOK libT T.code) (h : InlAnnotS T) {b : Bell} {nm : Nomm} {x : Noun}
    (hi : T.inl b = some nm) (hx : SkaModel.Fits b.less x) : Fits (gul := gul) T.code nm x :=
  ⟨⟨_, _, (h b nm hi).toAnnot, hx⟩, folAt_of_annotS hc (h b nm hi) x hx⟩

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- (INLINE) with (Q-RET) of the table whose `inl` is the model of `+inlined` computed at every bell. -/
theorem inlAnnotS_tabX0 {L : LongB M} (hK : InvK libT L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) : Drv.InlAnnotS (tabX0 fS L j sccs scc) :=
  Drv.inlAnnotS_withInl (T := tab0X L j) _ _ hK.codeOKS

/-- **(INLINE) with (Q-RET) of the table of the driver read off the state**, under `InlInv` and `SccT` as FIN's
`inlAnnot_tabX`. -/
theorem inlAnnotS_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : Drv.InlAnnotS (tabX fS L j sccs scc inl) := by
  rw [tabX_eq hi hT]; exact inlAnnotS_tabX0 hK fS j sccs scc

/-- **THE INPUT `hf` OF THE BACKWARD CLAUSE AT THE INLINED NOMM**: at a state with the joint invariant, the
nomm that `+inlined` gives for a bell (`(tabX ..).inl b`, the nomm of `NaryBornL`) `Fits` every subject of the
bell, at every library and gate. -/
theorem fitsL_inl {st : StX M H} (hI : InvJ st) {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    (hT : SccT st.long.code (sccX sccFuelX st.long sccs scc)) {b : Bell} {nm : Nomm} {x : Noun}
    (hi : (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm)
    (hx : SkaModel.Fits b.less x) (gul : Noun) :
    FitsL (gul := gul) (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).code nm x := by
  intro lib'
  haveI : Comp.LibAt lib' := ⟨⟩
  have hinl : InlInv st.long st.jets st.cache.rest.inl := (hI lib' (A 0)).n.inv.inv.inv.inl
  exact Drv.InlAnnotS.fits (libS := lib') (gul := gul)
    (hI.codeOK lib' sccFuelX sccs scc st.cache.rest.inl)
    (inlAnnotS_tabX (libS := lib') (hI.invK lib') hinl hT) hi hx

/-- `fitsL_inl` in the form of the consumer: the code table of the state. -/
theorem fitsL_inl_real {st : StX M H} (hI : InvJ st) {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    (hT : SccT st.long.code (sccX sccFuelX st.long sccs scc)) {b : Bell} {nm : Nomm} {x : Noun}
    (hi : (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm)
    (hx : SkaModel.Fits b.less x) (gul : Noun) :
    FitsL (gul := gul) (realOf st.long.code) nm x := fitsL_inl hI hT hi hx gul

/-- **The inputs of the backward clause at the inlined nomm, from the birth, at one gate**: the nomm of
`NaryBornL` with `hin` (it is an annotation of the formula of the bell at its sock), `h` (`NaryOKBL` at the code
table of the state) and `hf` (it `Fits` every subject of the bell at every library and gate), the three inputs
at the inlined nomm of `contractBwdAt_naryI` (`BwdLiftContract.lean`). -/
theorem naryBornL_inputs {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st) {b : Bell}
    {s : Straight TM} {gul : Noun} (hB : NaryBornL st Q b s gul) :
    ∃ nm, Annot libT (realOf st.long.code) (SkaModel.Fits b.less) b.fol nm ∧
      RunSpec.NaryOKBL (gul := gul) (gneed Q) (realOf st.long.code) b nm s ∧
      ∀ x, SkaModel.Fits b.less x → ∀ gul', FitsL (gul := gul') (realOf st.long.code) nm x := by
  obtain ⟨sccs, scc, hT, nm, hi, hN⟩ := hB
  have hinl : InlInv st.long st.jets st.cache.rest.inl := (hI libS (A 0)).n.inv.inv.inv.inl
  exact ⟨nm, (inlAnnotS_tabX (hI.invK libS) hinl hT b nm hi).toAnnot, hN,
    fun x hx gul' => fitsL_inl hI hT hi hx gul'⟩

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.Drv.inlWalk_safeFolFol
#print axioms Formalization.SkaModel.RunSpec.Drv.inlWalk_annotS
#print axioms Formalization.SkaModel.RunSpec.Drv.inlinedM_annotS
#print axioms Formalization.SkaModel.RunSpec.Drv.InlAnnotS.fits
#print axioms Formalization.SkaModel.QRet.inlAnnotS_tabX
#print axioms Formalization.SkaModel.QRet.fitsL_inl
#print axioms Formalization.SkaModel.QRet.fitsL_inl_real
#print axioms Formalization.SkaModel.QRet.naryBornL_inputs
