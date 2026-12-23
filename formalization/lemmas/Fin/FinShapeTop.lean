import lemmas.Fin.FinShapeRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `SureOfSweep T` is a theorem (track FIN, run ten, 2026-12-21)

`SureOfSweep T` (`FinEnvRead.lean`): the `.sur` that a sweep compile of `member` (the modes `%may` and `%must`,
`sweepRes`) puts into `sure.cache` satisfies (SURE-READ).  It was the field `sweep` of `RdHyp T`, a hypothesis of
`env_of_run`.  Here it follows from L1 (`runShape_sure`, at the goal `%done`, `sup` `~`) and the root lemma
`sureOfS_read` (`+sure-of`, `+sure-at`).

What it takes of the table:
* `CodeOK libT T.code`, as every law of the tree;
* (CAPE-NORM): the cape of every bell of the code table is normal (as `RdHyp.norm`);
* (INLINE), `InlAnnot T`: the nomm that `member` compiles, `T.inl b` (the product of `+inlined`, Hoon 3507, which
  the driver model takes as a parameter), is annotated for the formula of the bell on the subjects of the bell.
  `SureOfSweep` compiles `T.inl b` and claims about the nomm of the code table (`FinEnvRead.lean`, the note on
  (INLINE)); the two are tied through `+mink` (`nomm_agree`).  Where `T.inl b` IS the nomm of the code table this
  is `CodeOK` (`inlAnnot_of_eq`).

What it takes of the state (already hypotheses of `SureOfSweep`, given by `st_env` in the induction of
`env_of_run`): `EnvOK` (its fields `pure` and `nolax`) and `SureRead` of the environment. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-- **(INLINE)**: the nomm that `member` compiles for a bell stands for the formula of the bell, on the subjects
of the bell. -/
def InlAnnot (T : Tab) : Prop :=
  ∀ b nm, T.inl b = some nm → Annot libT T.code (SkaModel.Fits b.less) b.fol nm

/-- (INLINE) where nothing is inlined. -/
theorem inlAnnot_of_eq {T : Tab} (hc : CodeOK libT T.code) (h : ∀ b, T.inl b = T.code b) : InlAnnot T :=
  fun b nm e => hc b nm (by rw [← h b]; exact e)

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
  intro scc ml top c b nm must r hinl _ _ hen hsr hsw nb hnb x hx z a h1 h2 m t r' hr'
  unfold sweepRes at hsw
  cases hless : b.less with
  | void => rw [hless] at hsw; cases hsw
  | mk cape d =>
    rw [hless] at hsw
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsw
    obtain ⟨⟨l, st⟩, hrun, col, -, shape, -, sur, hsur, rfl⟩ := hsw
    have H := shEnv_senvOf (gul := gul) hc hen hsr
    have hnot : ¬ HasS l.sure x :=
      sureOfS_read (d := d) hsur (by rw [← hless]; exact hn b nb hnb) (by rw [← hless]; exact hx)
        (by rw [← hless]; exact h1) h2
    have hA := hi b nm hinl
    have hmk := (nomm_agree libT gul T.code hc (hc b nb hnb) hx t r').mpr ⟨m, hr'⟩
    obtain ⟨m', hm'⟩ := (nomm_agree libT gul T.code hc hA hx t r').mp hmk
    rcases runShape_sure H hrun ⟨_, _, hA, hx⟩ (fun s e => by cases e) hnot hm' with e | ⟨v, -, hl⟩
    · exact e
    · exact hl.elim

/-- What the induction of `env_of_run` takes of the table, with (PURE) and `SureOfSweep` proved: `HotOK`,
`CodeOK`, (CAPE-NORM), the flags of the SCC loop, (INLINE), and `SureOfDone`. -/
theorem rdHyp_of_shape {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {l : List (List Bell)}
    (hl : PokeF.sccLoop T.code (fun _ => none) l = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) (hd : SureOfDone (gul := gul) T) : RdHyp (gul := gul) T :=
  rdHyp_of_flags (gul := gul) hT hc hn hl hf hd (sureOfSweep_of hc hn hi)

/-- **`env_of_run` without the hypotheses (PURE) and `SureOfSweep`.** -/
theorem env_of_run_shape {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) (hd : SureOfDone (gul := gul) T) {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache}
    {log : List Ev} (ht : Total.TabOK T) (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2)
    (hmb : ∀ so, so ∈ l → Total.Members T so.2) (hord : Total.ListOrder T l (fun _ => False))
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  env_of_run (gul := gul) (rdHyp_of_shape hT hc hn hl hf hi hd) ht hsame hmb hord h

end Drv
end Formalization.SkaModel.RunSpec
