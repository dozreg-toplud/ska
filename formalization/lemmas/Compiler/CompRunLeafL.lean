import lemmas.Compiler.CompRunResAll
import lemmas.Compiler.CompRunStLeaf

/-!
# The leaves, `%3` and `%4` of `+run` on lazy goals

The cases `%0`, `%1`, `%3`, `%4` of `+run` on every goal with `GInv`.  The
goals `%done` and `%pick` are fork-free, so the old theorems on `CGoal.toL`
give them (`gInv_crInv`).  On `%next laz th` with any lazy need (forks and
bonds to any depth) the proofs are those of `comp_run_n0`, `comp_run_n1`,
`comp_run_n3C`, `comp_run_n4C` with the links on lazy needs in place of the
fork-free ones: `+from` is `cfr_all`, `+mede` is `comp_mede_all`,
`+none-equivalent` is `ne_all`, `+collapse-lazy-atom` is
`comp_collapse_lazy_atom_all`, each given the looks of `GInv` and an empty
`soft` (`crInvL_lok`, `crInvL_mdP`, `walk_mdP_parts`).  The Hoon and the
models were compared again on these branches: `+from` turns the forks and
the bonds with the same gate, `+mede` and `+collapse-lazy-atom` walk them
(`+walk-lazy`), no departure.

Since track M15 `%3` and `%4` are the instances of `linkT_three`, `linkT_four`
(`CompRunStLeaf.lean`) under their model equations, the parts by `linkM_of_crR`, the
link by `crR_of_linkM`; `comp_run_n4_next`, `comp_run_n3_next` and `hp_toL` are gone
(the `%next` branch is in `linkM_four`, `linkM_three`; the `%pick` and `%done`
branches no longer go through `comp_run_n4C`, `comp_run_n3C`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-! ## `GInv` and `CrInv` on fork-free goals -/

theorem gInv_crInv {g : Gen (TreapMap mugF)} {gl : CGoal CSet} (h : GInv g (CGoal.toL gl)) : CrInv g gl := by
  cases gl with
  | next s th =>
    obtain ⟨⟨⟨⟨l, n⟩, -, -⟩, nd, -, -⟩, d, j⟩ := h
    exact ⟨l, d, ⟨n, j⟩, by simp only [GDist]; exact (distinct_iff_nodup _).2 (by simpa [lregs_ofSure] using nd)⟩
  | pick z o => exact ⟨trivial, h.1, ⟨h.2.1, h.2.2⟩, trivial⟩
  | done => exact ⟨trivial, h, trivial, trivial⟩

theorem crInv_gInv {g : Gen (TreapMap mugF)} {gl : CGoal CSet} (h : CrInv g gl) : GInv g (CGoal.toL gl) := by
  obtain ⟨l, d, gi, D⟩ := h
  cases gl with
  | next s th =>
    refine ⟨⟨⟨⟨l, gi.1⟩, trivial, trivial⟩, by simpa [lregs_ofSure] using (distinct_iff_nodup _).1 D,
      lkeys_ofSure _, by simp [llabs_ofSure]⟩, d, gi.2⟩
  | pick z o => exact ⟨d, gi.1, gi.2⟩
  | done => exact d

/-! ## `%0` -/

/-- **The case `%0` of `+run` on a lazy `%next` goal**: `(bomb ..)` on axis
`0`, otherwise the goal itself, then `+from` (`cfr_all`) unless the axis is
`1`. -/
theorem comp_run_n0_next (h7 : slot? 7 ctx = some compK) (ax : Nat) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (g : Gen (TreapMap mugF)) (hlok : WalkP lok0 0 laz) :
    CompRunAny ctx (Nomm.n0 ax) (CGoalL.next laz th) region g := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  intro x mono sup
  simp only [Nomm.toNoun]
  rw [cr_disp_n0]
  by_cases h0 : ax = 0
  · subst h0
    have hD := comp_bomb_at
    simp only [compCore]
    have hb := comp_bomb (S := CSet) x hc g (some th.there)
    simp [compCore, bomb, cd_emit_eq, bind, StateT.bind, pure, StateT.pure, unitNoun, Next.goal,
      CGoal.toNoun, Jmp.toNoun, jmp0, lazyNoun, Sure.toNoun, Sure.bunt, Need.toNoun, HoonSet.toNoun_empty,
      listNoun] at hb
    generalize comp.door = Dr at hb hD ⊢
    nock_open crK0
    simp [nock_exec, crSubj, hD, comp_bomb_arm, CGoalL.toNoun, Jmp.toNoun, unitNoun, hb,
      runL, bombL, cd_emit_eq, NextL.goal, Next.goal, CGoal.toNoun, Lazy.toNoun_ofSure, Functor.map,
      StateT.map, jmp0, lazyNoun, Sure.toNoun, Sure.bunt, Need.toNoun, HoonSet.toNoun_empty, listNoun]
  · have h0' : ¬ (0 = ax) := fun h => h0 h.symm
    have hD2 := comp_from_at
    have hsn := comp_simple_next hc x g (CGoalL.next laz th) mono (C (A 0) (A ax)) (listNoun A region) sup
    have e : simpleNextL (CGoalL.next laz th) g = some (⟨laz, th⟩, g) := rfl
    rw [e] at hsn
    simp only [crSubj, compCore, Option.map_some] at hsn
    have hng : (NextL.goal ⟨laz, th⟩ : CGoalL CSet).toNoun = C (A 0x7478656e) (C laz.toNoun th.toNoun) := rfl
    rw [hng] at hsn
    have hf := cfr_all hc (genNoun g x) ax laz 0 hlok
    simp only [compCore]
    generalize comp.door = Dr at hsn hD2 hf ⊢
    nock_open crK0
    by_cases h1 : ax = 1
    · subst h1
      simp [nock_exec, crSubj, hsn, cr_bat_sn, runL, e, hng, pure, StateT.pure, bind, StateT.bind]
    · have h1' : ¬ (1 = ax) := fun h => h1 h.symm
      cases ef : Lazy.fromL ax laz with
      | none =>
        rw [ef] at hf
        simp [nock_exec, crSubj, h0, h0', h1, h1', hsn, cr_bat_sn, runL, e, hng, pure, StateT.pure, bind,
          StateT.bind, hD2, comp_from_arm, hf, ef, simpleNextL]
      | some laz' =>
        rw [ef] at hf
        simp [nock_exec, crSubj, h0, h0', h1, h1', hsn, cr_bat_sn, runL, e, hng, pure, StateT.pure, bind,
          StateT.bind, hD2, comp_from_arm, hf, ef, simpleNextL]
        simp [NextL.goal, CGoalL.toNoun]

/-- **The case `%0` on every goal at ANY rest** (track K19; the case reads no `soft.gen`), where a
`%next` goal's sure needs look at no axis `0`. -/
theorem comp_run_n0A (h7 : slot? 7 ctx = some compK) (ax : Nat) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hlok : ∀ laz th, goal = CGoalL.next laz th → WalkP lok0 0 laz) :
    CompRunAny ctx (Nomm.n0 ax) goal region g := by
  cases goal with
  | next laz th => exact comp_run_n0_next h7 ax laz th region g (hlok laz th rfl)
  | pick z o => exact comp_run_n0 h7 ax (CGoal.pick z o) region g trivial
  | done => exact comp_run_n0 h7 ax CGoal.done region g trivial

/-- **The case `%0` on every goal with the invariant.** -/
theorem comp_run_n0L (h7 : slot? 7 ctx = some compK) (ax : Nat) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hi : GInv g goal) : CompRunAt ctx (Nomm.n0 ax) goal region g :=
  (comp_run_n0A h7 ax goal region g (fun laz th e => by subst e; exact crInvL_lok (crInvL_of_gInv hi) 0)).at

/-! ## `%1` -/

/-- **The case `%1` of `+run` on a lazy `%next` goal from the product of `+mede`**, at the noun
level (track K19): whatever state the product `R` of `+mede` stands for, the case returns
`[[%next [bunt ~ ~] o ~] gen]`.  The instances: `comp_run_n1_nextF` (the `Gen`) and
`crxts_n1_next` (the soft shape, `CompRunSoftChain2.lean`). -/
theorem comp_run_n1_next_of (k : Noun) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (g : Gen (TreapMap mugF))
    (x : GenRest) (mono sup : Noun) (R : Option (Nat × Noun))
    (hmd : nock (C mdBat (C (C th.toNoun (C k laz.toNoun)) (compCore g x ctx))) mdBat = R.map fun p => C (A p.1) p.2) :
    nock (crSubj mono (Nomm.n1 k).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup (compCore g x ctx)) crDol
      = R.map fun p => C (CGoalL.next (Lazy.ofSure (S := CSet) Sure.bunt) (jmp0 p.1)).toNoun p.2 := by
  simp only [Nomm.toNoun]
  rw [cr_disp_n1]
  have hD := comp_md_at
  simp only [compCore, Jmp.toNoun] at hmd ⊢
  generalize comp.door = Dr at hmd hD ⊢
  nock_open crK1
  cases R with
  | none =>
    simp [nock_exec, crSubj, hD, comp_md_arm, CGoalL.toNoun, Jmp.toNoun, hmd]
  | some r =>
    simp [nock_exec, crSubj, hD, comp_md_arm, CGoalL.toNoun, Jmp.toNoun, hmd, Lazy.toNoun_ofSure, cr_bunt_noun,
      cr_bunt_lazy, jmp0, listNoun]

/-- **The case `%1` on a `%next` goal at any rest** `x` where every block `+mede` visits is not a
key of `soft` or the constant fits the need there (`mdPQ x.SoftOut k`, track K's `mdPF`). -/
theorem comp_run_n1_nextF (h7 : slot? 7 ctx = some compK) (k : Noun) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (g : Gen (TreapMap mugF)) (x : GenRest) (hP : WalkP (mdPQ x.SoftOut k) g.bo laz)
    (mono sup : Noun) :
    nock (crSubj mono (Nomm.n1 k).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup (compCore g x ctx)) crDol
      = (runL (Nomm.n1 k) (CGoalL.next laz th) region g).map fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  have hmd := comp_mede_all hc hl hm x g th k laz hP
  rw [comp_run_n1_next_of k laz th region g x mono sup ((medeL th k laz g).map fun p => (p.1, genNoun p.2 x))
    (by rw [hmd, Option.map_map]; rfl)]
  cases e : medeL th k laz g <;> simp [runL, e, bind, StateT.bind, pure, StateT.pure, NextL.goal]

/-- **The case `%1` of `+run` on a lazy `%next` goal**: `+mede` (`comp_mede_all`). -/
theorem comp_run_n1_next (h7 : slot? 7 ctx = some compK) (k : Noun) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (g : Gen (TreapMap mugF)) (hlok : LAll CrLok laz) :
    CompRunAt ctx (Nomm.n1 k) (CGoalL.next laz th) region g := fun x mono sup hx =>
  comp_run_n1_nextF h7 k laz th region g x (walkP_mono (fun _ _ h => mdPQ_of_mdP h) _ _ (walk_mdP hx g.bo hlok))
    mono sup

/-- **The case `%1` under `%done` / `%pick` at ANY rest** (track K19: `+re`, `+emit`, `+bomb`
read no `soft.gen`). -/
theorem comp_run_n1A (h7 : slot? 7 ctx = some compK) (k : Noun) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) :
    CompRunAny ctx (Nomm.n1 k) goal region g := by
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | pick z o => exact fun x mono sup => comp_run_n1 h7 k (CGoal.pick z o) region g trivial x mono sup (fun _ _ h => by cases h)
  | done => exact fun x mono sup => comp_run_n1 h7 k CGoal.done region g trivial x mono sup (fun _ _ h => by cases h)

/-- **The case `%1` on every goal with the invariant.** -/
theorem comp_run_n1L (h7 : slot? 7 ctx = some compK) (k : Noun) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hi : GInv g goal) : CompRunAt ctx (Nomm.n1 k) goal region g := by
  cases goal with
  | next laz th => exact comp_run_n1_next h7 k laz th region g (lall_mono (fun _ hs => hs.1) hi.1.1)
  | pick z o => exact (comp_run_n1A h7 k (CGoalL.pick z o) region g (fun _ _ h => by cases h)).at
  | done => exact (comp_run_n1A h7 k CGoalL.done region g (fun _ _ h => by cases h)).at

/-! ## `%4` and `%3`: instances of `linkT_four`, `linkT_three` (track M15) -/

/-- **The case `%4` on every goal with the invariant**: the instance of `linkT_four`
(`CompRunStLeaf.lean`) at `runLC`. -/
theorem comp_run_n4L (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p : Nomm)
    (goal : CGoalL CSet) (region : List Nat) (g : Gen (TreapMap mugF)) (hi : GInv g goal)
    (hp : ∀ (goal' : CGoalL CSet) (g1 : Gen (TreapMap mugF)), GInv g1 goal' →
      CompRunAtR (runLC env msup) ctx p goal' region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n4 p) goal region g :=
  crR_of_linkM <| linkT_four yOkM_eq h7 (runLC env msup) p region
    (fun goal => by cases goal <;> simp only [runLC, runLCG, runLCX, fourM, lift_T] <;> rfl)
    (fun goal g hi => linkM_of_crR (hp goal g hi)) goal g hi

/-- **The case `%3` on every goal with the invariant**: the instance of `linkT_three`
(`CompRunStLeaf.lean`) at `runLC`. -/
theorem comp_run_n3L (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p : Nomm)
    (goal : CGoalL CSet) (region : List Nat) (g : Gen (TreapMap mugF)) (hi : GInv g goal)
    (hp : ∀ (goal' : CGoalL CSet) (g1 : Gen (TreapMap mugF)), GInv g1 goal' →
      CompRunAtR (runLC env msup) ctx p goal' region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n3 p) goal region g :=
  crR_of_linkM <| linkT_three yOkM_eq h7 (runLC env msup) p region
    (fun goal => by cases goal <;> simp only [runLC, runLCG, runLCX, threeM, lift_T] <;> rfl)
    (fun goal g hi => linkM_of_crR (hp goal g hi)) goal g hi

/-! ## `%4` and `%3` on fork-free goals with `CrInv` (track M31: instances of `linkM_four`, `linkM_three`)

`linkM_four` and `linkM_three` ask the link of `p` only at the goals `[%next (lazy-from-reg r) ~ o]`,
which are fork-free, so the hypotheses on `CrInv` goals are enough (`gInv_crInv`).  The two proofs
of their own (in `CompRunCall.lean`, 232 lines) went. -/

/-- **The case `%4` of `+run`** on a fork-free goal with `CrInv`: `%done` and `%pick` take two
registers and emit the increment, `%next` runs `+collapse-lazy-atom`, then `p` into the argument
register.  The instance of `linkM_four` at `runLC`. -/
theorem comp_run_n4C (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p : Nomm) (gl : CGoal CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hinv : CrInv g gl)
    (hp : ∀ s th g1, CrInv g1 (CGoal.next s th) → CompRunAtR (runLC env msup) ctx p (CGoal.toL (CGoal.next s th)) region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n4 p) (CGoal.toL gl) region g :=
  crR_of_linkM <| linkM_congr (by cases gl <;> simp only [runLC, runLCG, runLCX, fourM, lift_T, CGoal.toL] <;> rfl)
    (linkM_four MT yOkM_eq h7 collapseLazyAtomL (runLC env msup p) p region (CGoal.toL gl)
      (fun laz th _ => ⟨claT_at h7 laz th, claT_res laz th⟩)
      (fun r o g1 hi => linkM_of_crR (hp _ _ g1 (gInv_crInv (gl := CGoal.next (lazyReg r) (jmp0 o)) hi)))
      g (crInv_gInv hinv))

/-- **The case `%3` of `+run`** on a fork-free goal with `CrInv`: on a `%next` goal whose need is
`+none-equivalent`, `p` with the same goal (`hg`); otherwise a `%clq` block on a fresh register is
the goal of `p`.  The instance of `linkM_three` at `runLC`. -/
theorem comp_run_n3C (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p : Nomm) (gl : CGoal CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hinv : CrInv g gl)
    (hg : CompRunAtR (runLC env msup) ctx p (CGoal.toL gl) region g)
    (hp : ∀ s th g1, CrInv g1 (CGoal.next s th) → CompRunAtR (runLC env msup) ctx p (CGoal.toL (CGoal.next s th)) region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n3 p) (CGoal.toL gl) region g :=
  crR_of_linkM <| linkM_congr (by cases gl <;> simp only [runLC, runLCG, runLCX, threeM, lift_T, CGoal.toL] <;> rfl)
    (linkM_three MT yOkM_eq h7 collapseLazyAtomL (runLC env msup p) p region (CGoal.toL gl)
      (fun laz th _ => ⟨claT_at h7 laz th, claT_res laz th⟩)
      (fun r o g1 hi => linkM_of_crR (hp _ _ g1 (gInv_crInv (gl := CGoal.next (lazyReg r) (jmp0 o)) hi)))
      g (crInv_gInv hinv) fun _ _ _ _ => linkM_of_crR hg)

end Compiler
end Formalization
