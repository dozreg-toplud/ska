import proofs.Sound.Compile.FinDetCover
import proofs.Sound.Compile.FinShapeFix
import proofs.Total.MsgKept
import proofs.Total.ColPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET), part (c), the compile: the need of a straight covers the tree of its member

`TreeTab` (`FinDetTree.lean`) is about a table of needs.  This file gives its clauses at ONE final compile of the
driver (`memberDone` at a state `scc`, `ml`, `c` of a table `T`):

* `tree_of_done`: the `%must` sweep compile in the same environment returns (`simAt`, (SHAPE-SIM)), its laze is a
  tree of the simulation (`sweep_cover`), and two subjects that fit the bell and agree at THE NEED OF THE STRAIGHT
  agree at that laze.  The straight's need is the shape of the final compile, which is the shape of the sweep
  compile (`shape_of_sum`), or its meet with the previous shape of `map-local` (`+msg-need-ord-kept`), which is
  above it (`leO_msgOrdKept`).
* `Tr.mono_calls`: a tree depends on the table of needs and on the flags only at the bells that the nomm calls
  (`callsOf`), and upwards: the passage from the needs of the compile's environment to those of a later table.

What is elsewhere: the walk of the driver's log that hands every final compile its statics (`StOK`,
`ShOK`: they are inside `compileAll_rd`, `FinEnvRead.lean`, not stated by event; `compileAll_drv`,
`FinDetDrv.lean`, states them so), the graph of `+inlined` at the
driver's table (`Inl T.code nb nm` from `T.inl b = some nm`: `inl_of_inlinedM`, `FinDetDrv.lean`), and the lift to the ghost table of the pokes
(`ghost_poke_run`, `proofs/Total/GhostKeepsI.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Total

/-! ## 1. A tree reads the table at the called bells -/

theorem callCl_mono {need need' : Bell → Option NeedOrd} {P P' : Bell → Prop} {b : Bell} {g gp : GoalS LS}
    (h : CallCl need P b g gp) (hn : ∀ nd, need b = some nd → need' b = some nd) (hp : P b → P' b) :
    CallCl need' P' b g gp := by
  rcases h with ⟨h1, h2⟩ | h | ⟨ned, h1, h2⟩
  · exact Or.inl ⟨h1, hp h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ned, hn ned h1, h2⟩)

/-- **The constants of `+mean-konst` on a table of the driver, read semantically**: the premise `KonOK` of the walk of
`+run-shape` at the shape environment of every compile on the table (they all read `konS T`). -/
def KonT (T : Tab) : Prop :=
  ∀ b, konS T b = some true →
    ∃ v, ∀ x, SkaModel.Fits b.less x → Mink libT (A 0) [] x b.fol (Tone.zero v)

theorem meanCl_mono {need need' : Bell → Option NeedOrd} {b : Bell} {gp : GoalS LS}
    (h : MeanCl need b gp) (hn : ∀ nd, need b = some nd → need' b = some nd) : MeanCl need' b gp := by
  rcases h with h | ⟨ned, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨ned, hn ned h1, h2⟩

local macro "cm" hn:ident : term => `(fun a ha => $hn a (by simp [callsOf, ha]))

/-- **A tree under a table that has the needs and the flags of the first at the bells the nomm calls.** -/
theorem Tr.mono_calls {need need' : Bell → Option NeedOrd} {P P' : Bell → Prop} {nm : Nomm} {g : GoalS LS}
    {l : Laze LS} (h : Tr need P nm g l) :
    (∀ a ∈ callsOf nm, ∀ nd, need a = some nd → need' a = some nd) → (∀ a ∈ callsOf nm, P a → P' a) →
      Tr need' P' nm g l := by
  induction h with
  | cons hs _ _ t1 t2 ih1 ih2 => intro hn hp; exact Tr.cons hs (ih1 (cm hn) (cm hp)) (ih2 (cm hn) (cm hp)) t1 t2
  | n0 hf => intro _ _; exact Tr.n0 hf
  | n1 => intro _ _; exact Tr.n1
  | two _ _ t1 t2 ih1 ih2 => intro hn hp; exact Tr.two (ih1 (cm hn) (cm hp)) (ih2 (cm hn) (cm hp)) t1 t2
  | callS _ hs t1 hcl ih1 =>
    intro hn hp
    exact Tr.callS (ih1 (cm hn) (cm hp)) hs t1 (callCl_mono hcl (hn _ (by simp [callsOf])) (hp _ (by simp [callsOf])))
  | callQ _ _ t1 t2 hcl ih1 ih2 =>
    intro hn hp
    exact Tr.callQ (ih1 (cm hn) (cm hp)) (ih2 (cm hn) (cm hp)) t1 t2
      (callCl_mono hcl (hn _ (by simp [callsOf])) (hp _ (by simp [callsOf])))
  | three hrel _ t1 ih1 => intro hn hp; exact Tr.three hrel (ih1 (cm hn) (cm hp)) t1
  | four _ t1 ih1 => intro hn hp; exact Tr.four (ih1 (cm hn) (cm hp)) t1
  | five _ _ t1 t2 ih1 ih2 => intro hn hp; exact Tr.five (ih1 (cm hn) (cm hp)) (ih2 (cm hn) (cm hp)) t1 t2
  | six _ _ _ hrel tc t0 t1 ihc ih0 ih1 =>
    intro hn hp
    exact Tr.six (ihc (cm hn) (cm hp)) (ih0 (cm hn) (cm hp)) (ih1 (cm hn) (cm hp)) hrel tc t0 t1
  | seven _ _ ih1 ih2 => intro hn hp; exact Tr.seven (ih1 (cm hn) (cm hp)) (ih2 (cm hn) (cm hp))
  | ten he hs _ _ tD tR ihD ihR =>
    intro hn hp; exact Tr.ten he hs (ihD (cm hn) (cm hp)) (ihR (cm hn) (cm hp)) tD tR
  | hintS _ hrel tq ihq => intro hn hp; exact Tr.hintS (ihq (cm hn) (cm hp)) hrel tq
  | hintDS hsafe hst _ hrel tq ihq => intro hn hp; exact Tr.hintDS hsafe hst (ihq (cm hn) (cm hp)) hrel tq
  | hintD hc _ _ hrel th tq ihh ihq =>
    intro hn hp; exact Tr.hintD hc (ihh (cm hn) (cm hp)) (ihq (cm hn) (cm hp)) hrel th tq
  | mean _ _ hrel tp tq hm ihp ihq =>
    intro hn hp
    exact Tr.mean (ihp (cm hn) (cm hp)) (ihq (cm hn) (cm hp)) hrel tp tq (meanCl_mono hm (hn _ (by simp [callsOf])))
  | twelve _ _ t1 t2 ih1 ih2 => intro hn hp; exact Tr.twelve (ih1 (cm hn) (cm hp)) (ih2 (cm hn) (cm hp)) t1 t2

/-! ## 2. `+msg-need-ord-kept` is above the new shape -/

/-- **The meet of a member's new shape with its previous one is above the new shape.** -/
theorem leO_msgOrdKept : ∀ (new old : NeedOrd) (less : Lore) (np : NeedOrd), SNormO new → SNormO old →
    msgOrdKept new old less = some np → LeO new np := by
  intro new
  induction new with
  | none => intro old less np _ _ _; exact leO_none _
  | lax _ _ _ _ => intro old less np hn; exact hn.elim
  | this =>
    intro old less np hn ho h
    by_cases e : NeedOrd.this = old
    · subst e; rw [msgOrdKept.eq_def, ite_eq_left rfl] at h; cases h; exact leO_refl _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases old with
      | this => exact absurd rfl e
      | lax _ _ => exact ho.elim
      | none => simp only [Option.some.injEq] at h; subst h; exact (leO_msgOrd NeedOrd.this NeedOrd.none less trivial trivial).1
      | pair p q =>
        simp only [Option.some.injEq] at h; subst h
        exact (leO_msgOrd NeedOrd.this (NeedOrd.pair p q) less trivial (snormO_normO _ ho)).1
      | both p q =>
        simp only [Option.some.injEq] at h; subst h
        exact (leO_msgOrd NeedOrd.this (NeedOrd.both p q) less trivial (snormO_normO _ ho)).1
  | both a b _ _ =>
    intro old less np hn ho h
    by_cases e : NeedOrd.both a b = old
    · subst e; rw [msgOrdKept.eq_def, ite_eq_left rfl] at h; cases h; exact leO_refl _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases old with
      | lax _ _ => exact ho.elim
      | this => simp only [Option.some.injEq] at h; subst h; exact leO_this _
      | none =>
        simp only [Option.some.injEq] at h; subst h
        exact (leO_msgOrd _ NeedOrd.none less (snormO_normO _ hn) trivial).1
      | pair p q =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, _, y, _, rfl⟩ := h
        exact leO_both _ _ _
      | both p q =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, _, y, _, rfl⟩ := h
        exact leO_both _ _ _
  | pair a b iha ihb =>
    intro old less np hn ho h
    by_cases e : NeedOrd.pair a b = old
    · subst e; rw [msgOrdKept.eq_def, ite_eq_left rfl] at h; cases h; exact leO_refl _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases old with
      | lax _ _ => exact ho.elim
      | this => simp only [Option.some.injEq] at h; subst h; exact leO_this _
      | none =>
        simp only [Option.some.injEq] at h; subst h
        exact (leO_msgOrd _ NeedOrd.none less (snormO_normO _ hn) trivial).1
      | both p q =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, _, y, _, rfl⟩ := h
        exact leO_both _ _ _
      | pair p q =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        exact leO_pair_cons hn.1 (iha _ _ _ hn.2.1 ho.2.1 hx) (ihb _ _ _ hn.2.2 ho.2.2 hy)

/-! ## 3. One final compile -/

/-- The shape of a sweep compile is strictly normal (it is a product of `+bake-need-ord`). -/
theorem sweepRes_norm {senv : ShapeEnv} {must : Bool} {nm : Nomm} {less : Sock} {rs : SweepRes}
    (h : sweepRes senv must nm less hel fre = some rs) : SNormO rs.shape := by
  cases less with
  | void => cases h
  | mk cape dat =>
    unfold sweepRes at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨l, st1⟩, -, col, -, shape, hshape, sur, -, rfl⟩ := h
    exact bakeNeedOrd_norm _ _ _ hshape

/-- **The shape of a final compile is met, with conses, from the need of its straight**: the need is that shape,
or its meet with the previous shape through `+held-out`.  The meet is above the shape (`leO_msgOrdKept`); behind
`+held-out` a noun that the meet has whole may come as a cell with nothing left out, from which it is consed
(`leH_heldOut`). -/
theorem memberDone_le {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (hprev : ∀ p, prev = some p → SNormO p)
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) :
    ∃ r st, memberRes env snd nm b.less hel fre = some (r, st) ∧ (SNormO r.needNew → LeH r.needNew out.str.need) := by
  cases hl : b.less with
  | void => unfold memberDone at h; rw [hl] at h; cases h
  | mk cape dat =>
    cases prev with
    | some p =>
      obtain ⟨r, st, kp, np, hr, hkp, hnp, hneed, -⟩ := memberDone_need hl h
      rw [hl] at hr
      exact ⟨r, st, hr, fun hn => by
        rw [hneed]; exact leH_heldOut _ _ _ _ hnp (leO_msgOrdKept _ _ _ _ hn (hprev p rfl) hkp)⟩
    | none =>
      unfold memberDone at h
      rw [hl] at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨r, st⟩, hr, s, hf, rfl⟩ := h
      refine ⟨r, st, hr, fun _ => ?_⟩
      show LeH r.needNew s.need
      unfold finishS at hf
      simp only [Option.bind_eq_some_iff] at hf
      obtain ⟨x1, -, g3, -, x3, -, hf⟩ := hf
      unfold finPes at hf
      simp only [Option.map_none] at hf
      have h1 : s.need = needToOrd r.bak.1 := Total.toStraightF_need hf
      rw [h1, memberRes_needNew hr]
      exact leH_of_leO _ _ (leO_refl _)

/-- **(c) at one final compile**: the `%must` sweep compile in the environment of the compile gives a tree of the
member's nomm, and two subjects that fit the bell and agree at the need of the straight agree at its laze. -/
theorem tree_of_done {T : Tab} (hT : HotOK T) (hkon : KonT T) {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache} {b : Bell}
    {nm : Nomm} {keep : Bool} {was : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (hst : StOK scc ml [] c) (hs : Total.ShOK (senvOf T scc ml [] c) nm) (hk : sockNorm b.less = true)
    (hml : ∀ p, get ml b = some p → SNormO p)
    (hm : memberDone (envOf T scc ml [] c) (sndOf T.code) b nm hel fre keep was (get ml b) topB = some out) :
    ∃ lb : Laze LS, Tr (senvOf T scc ml [] c).need (PureE (senvOf T scc ml [] c)) nm GoalS.done lb ∧
      ∀ x y, SkaModel.Fits b.less x → SkaModel.Fits b.less y → agO out.str.need x y → AgrL lb x y := by
  obtain ⟨r, st, hr, hle⟩ := memberDone_le hml hm
  obtain ⟨rs, hrs, hw⟩ := simAt hT hst hs hr
  have hsh : rs.shape = r.needNew := shape_of_sum hrs hr hw
  have hno : SNormO rs.shape := sweepRes_norm hrs
  obtain ⟨htr, hcov⟩ := sweep_cover (env := senvOf T scc ml [] c) hkon hs hk hrs
  refine ⟨rs.l, htr, fun x y hx hy h => hcov x y hx hy ?_⟩
  rw [hsh]
  exact leH_agO _ _ _ _ (hle (hsh ▸ hno)) h

end Drv
end Formalization.SkaModel.RunSpec
