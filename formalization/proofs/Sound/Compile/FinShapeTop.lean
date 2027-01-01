import proofs.Sound.Compile.FinShapeRun
import proofs.Sound.Compile.FinMine

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `SureOfSweep T` is a theorem

`SureOfSweep T` (`FinEnvRead.lean`): the `.sur` that a sweep compile of `member` (the modes `%may` and `%must`,
`sweepRes`) puts into `sure.cache` satisfies (SURE-READ).  It is the field `sweep` of `RdHyp T`.  Here it follows from L1 (`runShape_sure`, at the goal `%done`) and the root lemma
`sureOfS_read` (`+sure-of`, `+sure-at`).

What it takes of the table:
* `CodeOK libT T.code`, as every law of the tree;
* (CAPE-NORM): the cape of every bell of the code table is normal (as `RdHyp.norm`);
* (INLINE), `InlAnnot T`: the nomm that `member` compiles, `T.inl b` (the product of `+inlined`, Hoon 4158, which
  the driver model takes as a parameter), is annotated for the formula of the bell on the subjects of the bell.
  `SureOfSweep` compiles `T.inl b` and claims about the nomm of the code table (`FinEnvRead.lean`, the note on
  (INLINE)); the two are tied through `+mink` (`nomm_agree`).  Where `T.inl b` IS the nomm of the code table this
  is `CodeOK`.

What it takes of the state (already hypotheses of `SureOfSweep`, given by `st_env` in the induction over
the run): `EnvOK` (its fields `pure` and `nolax`) and `SureRead` of the environment. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-- **(INLINE)**: the nomm that `member` compiles for a bell stands for the formula of the bell, on the subjects
of the bell. -/
def InlAnnot (T : Tab) : Prop :=
  ∀ b nm, T.inl b = some nm → Annot libT T.code (SkaModel.Fits b.less) b.fol nm

/-- The environment of `+run-shape` at a state of the driver satisfies what L1 takes. -/
theorem shEnv_senvOf {T : Tab} (hc : CodeOK libT T.code) {scc : List Bell} {ml top : Tbl NeedOrd} {c : Cache}
    (hen : EnvOK (gul := gul) (envOf T scc ml top c) (sndOf T.code) T.code) (hsr : SureRead (gul := gul) (envOf T scc ml top c) T.code) :
    ShEnv (gul := gul) (senvOf T scc ml top c) where
  hc := hc
  pure := fun b hb nb hnb x hx m t r hr => hen.pure b nb (Or.inr hb) hnb x hx m t r hr
  sure := fun b nb hnb x hx z a h1 h2 m t r hr => hsr b nb hnb x hx z a h1 h2 m t r hr
  nolax := hen.nolax

/-- **(SURE-OF) of `+run-shape`**: `SureOfSweep T` from `CodeOK`, (CAPE-NORM) and (INLINE). -/
theorem sureOfSweep_of {T : Tab} (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hi : InlAnnot T) : SureOfSweep (gul := gul) T := by
  intro scc ml top c b nm mi must r hinl _ _ hen hsr hmi hsw nb hnb x hx z a h1 h2 m t r' hr'
  unfold sweepRes at hsw
  cases hless : b.less with
  | void => rw [hless] at hsw; cases hsw
  | mk cape d =>
    rw [hless] at hsw
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsw
    obtain ⟨⟨l, st⟩, hrun, col, -, shape, -, sur, hsur, rfl⟩ := hsw
    have H := (shEnv_senvOf (gul := gul) hc hen hsr).withMine mi
    have hnot : ¬ HasS l.sure x :=
      sureOfS_read (d := d) hsur (by rw [← hless]; exact hn b nb hnb) (by rw [← hless]; exact hx)
        (by rw [← hless]; exact h1) h2
    have hA := hi b nm hinl
    have hmk := (nomm_agree libT gul T.code hc (hc b nb hnb) hx t r').mpr ⟨m, hr'⟩
    obtain ⟨m', hm'⟩ := (nomm_agree libT gul T.code hc hA hx t r').mp hmk
    rcases runShape_sure H hrun ⟨_, _, hA, hx⟩ hnot hm' with e | ⟨v, e, hl⟩
    · exact e
    · -- the product has the pairs of the shape of the member (the field `rets` of `EnvOK`), so it does not lack
      -- the goal `%done`
      rw [e] at hr'
      exact absurd hl (lacks_done (hen.rets b mi hmi nb hnb x hx m t v hr'))

end Drv
end Formalization.SkaModel.RunSpec
