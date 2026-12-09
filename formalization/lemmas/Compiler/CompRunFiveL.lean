import lemmas.Compiler.CompRunStInd

/-!
# `%5` and `%2` of `+run` on lazy goals, with lazy results

`%5` and the indirect call `[2 p q ~]` share their shape: two fresh
registers (`rp`, `rq`; `r-sub`, `r-fol`), a block that reads them (the
comparison of `%5` after its branch over the goal; the `%nok` block of the
call after `+kerf`), then the tail: `q` for the whole value in the second
register, `+past` over `p`, `p` for the first register, `+copy`.  Both parts
may call, so `+past` may park `q`'s need in a bond, and the `+copy` joins
two lazy needs.

* `%5` (`comp_run_n5L`): the branch over a lazy `%next` goal uses
  `+collapse-lazy-atom` on the lazy need (`cr5_brL`, through
  `comp_collapse_lazy_atom_all`), the other goals are fork-free
  (`cr5_br`); the tail is `linkM_fiveTail` (`CompRunStFiveL.lean`: `comp_past`,
  `comp_copy_all`).  Since track M15 `comp_run_n5L` is the instance of
  `linkT_five` (here, after `cr5_brL`; the generic `linkM_five` in
  `CompRunStFiveL.lean`) and `cr5_tailL` is gone.
* `%2` (`comp_run_n2L`): `+simple-next` of any goal, `+kerf` of a lazy
  `next` (`comp_kerf_all`: the walk of the lazy need with `+kern`, a proxy
  at each bond block), the call block, and the tail.  Since track M23
  `comp_run_n2L` is the instance of `linkT_ind` (`CompRunStInd.lean`, which
  now sits under this file) and `cr2_tailL`, `cr2KfML`, `cr2_kfL` are gone.
  Track M28: `comp_run_n2` is `comp_run_n2L` (its statement on fork-free
  goals in `CompRunTwo.lean` is gone).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-! ## `%5` -/

/-- The branch of `%5` over a lazy goal: the block `o` that compares `rp`
with `rq`. -/
noncomputable def cr5BrML (rp rq : Nat) : CGoalL CSet → CM (TreapMap mugF) Nat
  | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
  | CGoalL.done => do
      let (o0, o1) ← doneBlocks
      emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
  | CGoalL.next laz th => do
      let a ← collapseLazyAtomL ⟨laz, th⟩
      match a with
      | Option.none =>
          if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
          else fun _ => Option.none
      | some (r, o) => do
          let (z, o') ← forl r o
          emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩

theorem km_cr5BrML (rp rq : Nat) (goal : CGoalL CSet) : KM (cr5BrML rp rq goal) := by
  cases goal with
  | pick z o => exact KM.emit' _
  | done => exact KM.bind' km_doneBlocks fun _ => KM.emit' _
  | next laz th =>
    refine KM.bind' (km_collapseLazyAtomL _) fun a => ?_
    rcases a with _ | ⟨r, o⟩
    · exact KM.ite' _ (KM.emit' _) KM.fail
    · exact KM.bind' (km_forl _ _) fun _ => KM.emit' _

/-- The model of `%5` against `runLC` on a lazy goal. -/
theorem cr5_modelL (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) :
    (runLC env msup (Nomm.n5 p q) goal region : CM (TreapMap mugF) (NextL CSet)) g = (do
      let o ← cr5BrML g.re (g.re + 1) goal
      let nexF ← runLC env msup q (CGoal.toL (CGoal.next (lazyReg (S := CSet) (g.re + 1)) (jmp0 o))) region
      let nexF ← pastL env.cod nexF p region
      let nexS ← runLC env msup p (CGoal.toL (CGoal.next (lazyReg (S := CSet) g.re) nexF.th)) region
      copyL nexS nexF.laz : CM (TreapMap mugF) (NextL CSet)) { g with re := g.re + 1 + 1 } := by
  cases goal <;> simp [runLC, CGoal.toL, cr5BrML, re, bind, StateT.bind, pure, StateT.pure] <;> rfl

/-- **The branch of `%5` on a lazy `%next` goal**: `+collapse-lazy-atom`
of the lazy need (`comp_collapse_lazy_atom_all`), then the comparison
block, through `+forl` when an atom is wanted. -/
theorem cr5_br_next (h7 : slot? 7 ctx = some compK) (x : GenRest) (hx : x.NoSoft) (sur : Sure CSet)
    (fk : List (Lazy.ForkE CSet)) (bd : List (Nat × Lazy CSet)) (args : List (Option Nat)) (there : Nat)
    (hlok : LAll CrLok (Lazy.mk sur fk bd)) (mono nomm region sup : Noun) (rp rq : Nat) (g : Gen (TreapMap mugF)) :
    nock (C (A rq) (C (A rp) (crSubj mono nomm (CGoalL.next (Lazy.mk sur fk bd) ⟨args, there⟩).toNoun region sup
      (compCore g x ctx)))) cr5Br
      = (cr5BrML rp rq (CGoalL.next (Lazy.mk sur fk bd) ⟨args, there⟩) g).map fun p => C (A p.1) (genNoun p.2 x) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hD1 := comp_re_at
  have hD2 := comp_emit_at
  obtain ⟨hF, hB⟩ := walk_mdP_parts hx hlok
  have hcl := comp_collapse_lazy_atom_all h7 x g sur fk bd ⟨args, there⟩ hlok.1 hF hB (hx there)
    (fun _ g' _ => hx g'.bo)
  have hDc := comp_cla_at
  have hDf := comp_fl_at
  simp only [compCore, Jmp.toNoun] at hcl ⊢
  rcases ecl : collapseLazyAtomL (⟨Lazy.mk sur fk bd, ⟨args, there⟩⟩ : NextL CSet) g with _ | ⟨a, g1⟩
  · rw [ecl] at hcl
    generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
    nock_open cr5Br
    simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, cr5BrML, ecl, bind, StateT.bind, Jmp.toNoun]
  · rw [ecl] at hcl
    rcases a with _ | ⟨r, o⟩
    · cases args with
      | cons a0 rest =>
        simp only [listNoun, unitNoun, Option.map_some] at hcl
        generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
        nock_open cr5Br
        simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, cr5BrML, ecl, bind, StateT.bind, Jmp.toNoun,
          unitNoun, listNoun]
      | nil =>
        simp only [listNoun] at hcl
        have he := cf_emit (x := x) hc g1 ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 there)⟩
        rw [cr_blob_equ] at he
        generalize comp.door = Dr at hDc hD1 hD2 hDf hcl he ⊢
        nock_open cr5Br
        simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, cr5BrML, ecl, bind, StateT.bind, Jmp.toNoun,
          unitNoun, listNoun, hD2, comp_emit_arm, he, cf_emit_g]
    · have hfl := comp_forl (x := x) hc g1 r o
      rw [fl_forl_eq] at hfl
      simp only [cf_emitG_bo, Option.map_some] at hfl
      generalize hg2 : cfEmitG (flB3 (g1.re + 1) g1.bo) (cfEmitG (flB2 g1.re g1.bo)
        (cfEmitG (flB1 r o) { g1 with re := g1.re + 1 + 1 })) = g2 at hfl
      have he := cf_emit (x := x) hc g2 ⟨[], [], Termin.eqq rp rq (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩
      rw [cr_blob_eqq0] at he
      simp only [compCore] at hfl
      have hm : cr5BrML rp rq (CGoalL.next (Lazy.mk sur fk bd) ⟨args, there⟩) g = some (g2.bo,
          cfEmitG ⟨[], [], Termin.eqq rp rq (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩ g2) := by
        rw [← hg2]
        simp [cr5BrML, ecl, fl_forl_eq, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo]
      rw [hm]
      generalize comp.door = Dr at hDc hD1 hD2 hDf hcl he hfl ⊢
      nock_open cr5Br
      simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, unitNoun, hDf, comp_fl_arm, hfl, hD2,
        comp_emit_arm, he]

/-- **The branch of `%5` on every goal with the invariant.** -/
theorem cr5_brL (h7 : slot? 7 ctx = some compK) (x : GenRest) (hx : x.NoSoft) (goal : CGoalL CSet)
    (g0 : Gen (TreapMap mugF)) (hi : GInv g0 goal) (mono nomm region sup : Noun) (rp rq : Nat) (g : Gen (TreapMap mugF)) :
    nock (C (A rq) (C (A rp) (crSubj mono nomm goal.toNoun region sup (compCore g x ctx)))) cr5Br
      = (cr5BrML rp rq goal g).map fun p => C (A p.1) (genNoun p.2 x) := by
  cases goal with
  | next laz th =>
    obtain ⟨sur, fk, bd⟩ := laz
    obtain ⟨args, there⟩ := th
    exact cr5_br_next h7 x hx sur fk bd args there (lall_mono (fun _ hs => hs.1) hi.1.1) mono nomm region sup rp rq g
  | pick z o => exact cr5_br h7 x hx (CGoal.pick z o) trivial mono nomm region sup rp rq g
  | done => exact cr5_br h7 x hx CGoal.done trivial mono nomm region sup rp rq g

/-- **The case `%5` of `+run` on every goal with the invariant, against a model in `CM`** (track
M15): any `R` whose case `%5` is `fiveM MT cd` of its runs of the parts with the head `cr5BrML`
(`hR`, the model equation), from the parts as `PartM`; the head is linked by `cr5_brL` and kept by
`km_cr5BrML`.  Every copy of the case is this lemma at its model. -/
theorem linkT_five {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MT X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p q : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n5 p q) goal region = fiveM MT cd (R p) (R q) cr5BrML p goal region)
    (P : PartM MT (R p) ctx cd X Y p region) (Q : PartM MT (R q) ctx cd X Y q region) (goal : CGoalL CSet)
    (g : Gen (TreapMap mugF)) (hinv : GInv g goal) : LinkM MT R ctx X Y (Nomm.n5 p q) goal region g :=
  linkM_congr (by rw [hR]) (linkM_five MT hYk h7 hcode cd (R p) (R q) cr5BrML p q region P Q goal
    (fun x s g0 hx hi mono nomm region sup rp rq => cr5_brL h7 x hx goal g0 hi mono nomm region sup rp rq s)
    (fun rp rq _ _ _ hd h => km_drop (km_cr5BrML rp rq goal) h hd) g hinv)

/-- **The case `%5` of `+run` on every goal with the invariant**, `p` and
`q` of the plain class (`PartL`): the instance of `linkT_five` at `runLC`. -/
theorem comp_run_n5L (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (P : PartL env msup ctx p region) (Q : PartL env msup ctx q region)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.n5 p q) goal region g :=
  crR_of_linkM <| linkT_five yOkM_eq h7 hcode env.cod (runLC env msup) p q region
    (fun goal => by cases goal <;> simp only [runLC, fiveM, fiveTailM, cr5BrML, lift_T, bind_assoc] <;> rfl)
    (P.partM h7 hcode) (Q.partM h7 hcode) goal g hinv

/-! ## The indirect call `%2` -/

/-- **The case `%2` of `+run` for an indirect call on every goal with the
invariant**, `p` and `q` of the plain class (`PartL`): `+simple-next`,
`+kerf` of the lazy `next`, two registers, the block `[%nok r-sub r-fol
pro]`, `q`, `+past` over `p`, `p`, `+copy`.  The instance of `linkT_ind` at `runLC`
(track M23). -/
theorem comp_run_n2L (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (P : PartL env msup ctx p region) (Q : PartL env msup ctx q region)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.n2 p q Option.none) goal region g :=
  crR_of_linkM <| linkT_ind false yOkM_eq h7 hcode env.cod (runLC env msup) p q region
    (fun goal => by simp only [indNomm, runLC, callL, indM, indKfM, indCallM, fiveTailM, indPole, indRp, indRq, lift_T])
    (P.partM h7 hcode) (Q.partM h7 hcode) goal g hinv

/-- **The case `%2` of `+run` for an indirect call** (`info` `~`) on every goal with the invariant, `p`
and `q` of the plain class: `comp_run_n2L`.  Track M28: the statement in the form of `linkT_ind` (it
was stated in `CompRunTwo.lean` on the fork-free goals with `CrInv`, `p` pure with no `%6`, the parts as
`Cr2Parts`; its one user, `comp_run_all_c`, is now an instance of `comp_run_all_l`). -/
theorem comp_run_n2 (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (P : PartL env msup ctx p region) (Q : PartL env msup ctx q region)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.n2 p q Option.none) goal region g :=
  comp_run_n2L h7 hcode env msup p q P Q goal g hinv

end Compiler
end Formalization
