import lemmas.Compiler.CompRunSixAll
import lemmas.Compiler.CompRunStTen

/-! # `%6` under `%done` and `%pick` on a run state `M : RunSt` (track K37, 2026-12-05)

The case of `+run` (`desk/lib/nock-compilation.hoon`, lines 4238 to 4282, the branch where the goal
is not `%next`): the run of `r`, the run of `q` (both for the goal of the whole, in the region of
the case), two `%hop` blocks with their tags, `+past-fork` over `p`, the run of `p` for
`[%pick ~^yes ~^nuh]`, and the tail `(lazy-big (soft-less lazy))` / `+lazy-shut` / `+copy`.

It is stated ONCE on `M : RunSt`, as cons and `%10` are (`CompRunStTen.lean`): the model text
`sixM` takes the three run functions and the model `tl` of the tail, the link `linkM_six` takes the
links of the three runs and the link of the tail (`SixTailAt`), the result `res_sixM` takes their
results (`ResAt`, `SixTailRes`).  The tail reads `soft.gen` (`+soft-less`, `+kern`), so its model
is a parameter: at the soft state `MS` it is `sixTailS` (`CompRunStSixSoft.lean`), at `MT` it is
`sixTail` (`CompRunStSixT.lean`).

Track M19 moved this file (and `CompRunStSixNext`, `CompRunStSixFork`, `CompRunStSixAll`) ABOVE the
copies of the case in the towers `R`, `RN`, `T`, `TN`, `TNG`, `TNGR`, `Hint`, `TG` (it imports the
original `CompRunSixAll.lean` and `CompRunStTen.lean` only), so that each copy is an instance
(`linkT_six`, `resT_six`, `CompRunStSixT.lean`); the instance at `MS` moved, unchanged, to
`CompRunStSixSoft.lean`, and `PastForkAt` moved here from `CompRunRSixS.lean`.

* `PastForkAt`: `+past-fork` over a nomm is `Lazy.pastFork cod`;
* `sixM`, `sixHopsM`, `sixCondM`; `SixTailAt`, `SixTailRes`, `ResAt`;
* **`linkM_six`**, **`res_sixM`**. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- **`+past-fork` over `n` is `Lazy.pastFork cod`**, on every lazy need
and state noun. -/
def PastForkAt (ctx : Noun) (cod : Bell → Option Bool) (n : Nomm) : Prop :=
  ∀ (G : Noun) (laz : Lazy CSet), nock (C pfBat (C (C laz.toNoun n.toNoun) (C comp.door (C G ctx)))) pfBat
    = (Lazy.pastFork cod laz n).map Lazy.toNoun

/-! ## The model text on `M` -/

/-- From `+past-fork` on: `+past-fork` over `p`, the run of `p` for `[%pick ~^yes ~^nuh]`, the
tail. -/
noncomputable def sixCondM (M : RunSt) (cd : Bell → Option Bool) (rp : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (p : Nomm) (region : List Nat) (lazy : Lazy CSet)
    (yes nuh : Nat) : M.M (NextL CSet) := do
  let lazy ← M.lift (liftO (Lazy.pastFork cd lazy p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  tl nexCond lazy

/-- From the two runs on: the two `%hop` blocks, their tags, the asserts, then `sixCondM`. -/
noncomputable def sixHopsM (M : RunSt) (cd : Bell → Option Bool) (rp : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (p : Nomm) (region : List Nat) (nex0 nex1 : NextL CSet) :
    M.M (NextL CSet) := do
  let yes ← M.lift (emit ⟨[], [], Termin.hop nex0.th⟩)
  let nuh ← M.lift (emit ⟨[], [], Termin.hop nex1.th⟩)
  M.lift (setTag yes region)
  M.lift (setTag nuh region)
  if nex0.th.args ≠ [] then fun _ => Option.none else
  if nex1.th.args ≠ [] then fun _ => Option.none else
  sixCondM M cd rp tl p region (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) yes nuh

/-- **The case `%6` under `%done` and `%pick` on `M`**: the run of `r`, the run of `q`, the rest. -/
noncomputable def sixM (M : RunSt) (cd : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (p : Nomm) (goal : CGoalL CSet) (region : List Nat) :
    M.M (NextL CSet) := do
  let nex1 ← rr goal region
  let nex0 ← rq goal region
  sixHopsM M cd rp tl p region nex0 nex1

/-- **The link of the tail of `%6`** (`cr6S9`) for a model `tl` on `M`: at every state and rest
with `M.pre`, under the side conditions of `+copy` and no look at axis `0` in `lazy`. -/
def SixTailAt (M : RunSt) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (ctx : Noun) : Prop :=
  ∀ (x : GenRest) (s : M.σ) (nexCond : NextL CSet) (lazy : Lazy CSet) (Yn V6 V5 V4 V3 V2 V1 V0 B1 B2 SAM : Noun),
    M.pre s x → (∀ r ∈ lregs nexCond.laz, r < (M.g s).re) → (∀ r ∈ lregs lazy, r < (M.g s).re) →
    (∀ r ∈ lregs nexCond.laz, r ∉ lregs lazy) → LAll CrLok lazy →
    nock (C nexCond.goal.toNoun (C (C lazy.toNoun Yn) (C V6 (C V5 (C V4 (C V3 (C V2 (C V1 (C V0
      (C B1 (C B2 (C SAM (compCore (M.g s) x ctx))))))))))))) cr6S9
      = (tl nexCond lazy s).map fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x))

/-- **What the tail of `%6` returns** for a model `tl` on `M` (`six_tail_res` at `MT`). -/
def SixTailRes (M : RunSt) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) : Prop :=
  ∀ (s s' : M.σ) (nexCond : NextL CSet) (lazy : Lazy CSet) (nex : NextL CSet),
    LInv (M.g s).re (M.g s).bo nexCond.laz → LInv (M.g s).re (M.g s).bo lazy →
    (lregs nexCond.laz ++ lregs lazy).Nodup → (M.g s).drop = false → tl nexCond lazy s = some (nex, s') →
    (M.g s).re ≤ (M.g s').re ∧ (M.g s).bo ≤ (M.g s').bo ∧ GInv (M.g s') nex.goal ∧
      ∀ y ∈ lregs nex.laz, y ∈ lregs nexCond.laz ++ lregs lazy ∨ (M.g s).re ≤ y

/-- What a run function returns from ONE goal with the invariant (`ResM` is this at every goal).
Track K38: the test of a `%6` runs under `%pick` goals only, so `linkM_six` and `res_sixM` ask the
result of `p` there and no longer at every goal (`ResM`); a test that is linked under `%pick` only
(a `%5`, a `%6`) is then a test. -/
def ResAt (M : RunSt) (r : CGoalL CSet → List Nat → M.M (NextL CSet)) (region : List Nat) (goal : CGoalL CSet) : Prop :=
  ∀ s nex s', GInv (M.g s) goal → r goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex

/-! ## The link on `M` -/

/-- **From `+past-fork` on** (`cr6S7`), on any run state. -/
theorem linkM_sixCond (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet))
    (hT : SixTailAt M tl ctx) (p q r : Nomm) (region : List Nat) (hpn : PastForkAt ctx cd p) (yes nuh : Nat)
    (hP : ∀ s' : M.σ, (M.g s').drop = false →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s')
    (hR : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh)))
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (hd : (M.g s).drop = false)
    (lazy : Lazy CSet) (hlz : ∀ y ∈ lregs lazy, y < (M.g s).re) (hlok : LAll CrLok lazy)
    (mono goalN sup V6 V5 V4 V3 V2 V1 V0 : Noun) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (C lazy.toNoun (C (A yes) (A nuh))) (C V6 (C V5 (C V4 (C V3 (C V2 (C V1 (C V0
      (crSubj mono (Nomm.n6 p q r).toNoun goalN (listNoun A region) sup (compCore (M.g s) x ctx)))))))))) cr6S7
      = (sixCondM M cd rp tl p region lazy yes nuh s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  have hpf := hpn (genNoun (M.g s) x) lazy
  have hD1 := pf_at
  unfold sixCondM
  simp only [compCore] at hpf ⊢
  cases e1 : Lazy.pastFork cd lazy p with
  | none =>
    rw [e1] at hpf
    generalize comp.door = Dr at hpf hD1 ⊢
    unfold cr6S7
    refine ⟨x, hYk.refl x, ?_⟩
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, RunSt.lift_apply, e1]
  | some lazy' =>
    rw [e1] at hpf
    simp only [Option.map_some] at hpf
    obtain ⟨x1, hy1, hq1⟩ := hP (M.up s (M.g s)) (by rw [M.g_up]; exact hd) x mono sup (by rw [M.pre_up]; exact hx) hX
    rw [pick_noun] at hq1
    simp only [crSubj, compCore, M.g_up] at hq1
    cases e2 : rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region (M.up s (M.g s)) with
    | none =>
      rw [e2] at hq1
      generalize comp.door = Dr at hpf hD1 hq1 ⊢
      unfold cr6S7 cr6S8
      refine ⟨x1, hy1, ?_⟩
      simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, RunSt.lift_apply, e1, hq1, e2,
        cr_bat_dol]
    | some rr =>
      obtain ⟨nexCond, s'⟩ := rr
      rw [e2] at hq1
      simp only [Option.map_some] at hq1
      obtain ⟨hx', hX', hY'⟩ := hYk.step s' hx hX hy1
      obtain ⟨l1, -, gi, fr⟩ := hR yes nuh (M.up s (M.g s)) nexCond s'
        (show GInv (M.g (M.up s (M.g s))) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) from by
          rw [M.g_up]; exact ⟨hd, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩) e2
      rw [M.g_up] at l1 fr
      have hf : ∀ y ∈ lregs nexCond.laz, y < (M.g s').re := lnb_regs gi.1.1
      have hs' : ∀ y ∈ lregs lazy', y < (M.g s').re := fun y hy => by
        rw [lregs_pastFork e1] at hy; have := hlz y hy; omega
      have ap : ∀ y ∈ lregs nexCond.laz, y ∉ lregs lazy' := fun y hy hy' => by
        rw [lregs_pastFork e1] at hy'
        have := hlz y hy'
        rcases fr y hy with h | h
        · omega
        · simp [gregs] at h
      have ht := hT (M.out s' x1) s' nexCond lazy' (C (A yes) (A nuh)) V6 V5 V4 V3 V2 V1 V0 crBat crB
        (C mono (C (Nomm.n6 p q r).toNoun (C goalN (C (listNoun A region) sup)))) hx' hf hs' ap
        (lall_pastFork (fun y hy => by simp [Sure.bunt] at hy; exact absurd hy (HoonSet.mem_empty y)) e1 hlok)
      simp only [compCore, Nomm.toNoun] at ht
      generalize comp.door = Dr at hpf hD1 hq1 ht ⊢
      unfold cr6S7 cr6S8
      refine ⟨M.out s' x1, hY', ?_⟩
      simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, RunSt.lift_apply, e1, hq1, e2,
        cr_bat_dol, ht]

/-- **The pair of `%hop` blocks under `%done` and `%pick`** (`cr6S6`, its non-`%next` branch, then
`cr6S7`), on any run state. -/
theorem linkM_sixHops (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet))
    (hT : SixTailAt M tl ctx) (p q r : Nomm) (region : List Nat) (hpn : PastForkAt ctx cd p)
    (hP : ∀ (yes nuh : Nat) (s' : M.σ), (M.g s').drop = false →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s')
    (hR : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh)))
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (hd : (M.g s).drop = false)
    (nex0 nex1 : NextL CSet) (h0 : LAll (LNB (M.g s).re) nex0.laz) (h1 : LAll (LNB (M.g s).re) nex1.laz)
    (mono grest sup cbw cb RB GG LEP : Noun) (tag : Nat) (htag : tag ≠ 0x7478656e) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex0.goal.toNoun (C cbw (C nex1.goal.toNoun (C cb (C RB (C GG (C LEP
      (crSubj mono (Nomm.n6 p q r).toNoun (C (A tag) grest) (listNoun A region) sup
        (compCore (M.g s) x ctx))))))))) cr6S6
      = (sixHopsM M cd rp tl p region nex0 nex1 s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have htag' : ¬ ((0x7478656e : Nat) = tag) := fun h => htag h.symm
  obtain ⟨l0, ⟨a0, t0⟩⟩ := nex0
  obtain ⟨l1, ⟨a1, t1⟩⟩ := nex1
  simp only [NextL.goal, cgl_next_noun6]
  generalize hgs : M.g s = g at *
  have he1 := cf_emit (x := x) hc g ⟨[], [], Termin.hop ⟨a0, t0⟩⟩
  generalize hg1 : cfEmitG ⟨[], [], Termin.hop ⟨a0, t0⟩⟩ g = g1 at he1
  have he2 := cf_emit (x := x) hc g1 ⟨[], [], Termin.hop ⟨a1, t1⟩⟩
  generalize hg2 : cfEmitG ⟨[], [], Termin.hop ⟨a1, t1⟩⟩ g1 = g2 at he2
  have hst1 := comp_set_tag x hc g2 g.bo region
  have hst2 := comp_set_tag x hc (stG g.bo region g2) g1.bo region
  have r1 : g1.re = g.re := by rw [← hg1, cf_emitG_re]
  have r2 : g2.re = g.re := by rw [← hg2, cf_emitG_re, r1]
  have d1 : g1.drop = false := by rw [← hg1, cf_emitG_drop]; exact hd
  have d2 : g2.drop = false := by rw [← hg2, cf_emitG_drop]; exact d1
  simp only [Blob.toNoun, listNoun, Termin.toNoun, Tag.hop, Jmp.toNoun] at he1 he2
  simp only [st_apply, Option.map_some] at hst1 hst2
  have hD1 := comp_emit_at
  have hD2 := comp_set_tag_at
  generalize hg4 : stG g1.bo region (stG g.bo region g2) = g4 at hst2
  have d4 : g4.drop = false := by rw [← hg4, stG_drop, stG_drop]; exact d2
  have r4 : g4.re = g.re := by rw [← hg4, stG_re, stG_re]; exact r2
  have hm : sixHopsM M cd rp tl p region ⟨l0, ⟨a0, t0⟩⟩ ⟨l1, ⟨a1, t1⟩⟩ s
      = (if a0 ≠ [] then Option.none else if a1 ≠ [] then Option.none else
          sixCondM M cd rp tl p region (Lazy.mk Sure.bunt [((g.bo, l0), (g1.bo, l1))] []) g.bo g1.bo (M.up s g4)) := by
    simp only [sixHopsM, bind, StateT.bind, RunSt.lift_apply, hgs, cf_emit_g, Option.map_some, M.g_up, M.up_up,
      st_apply, hg1, hg2, hg4]
    split
    · rfl
    · split
      · rfl
      · simp only [Option.bind_some, M.g_up, M.up_up, hg2, hg4]
  rw [hm]
  rcases a0 with _ | ⟨a0h, a0t⟩
  · rcases a1 with _ | ⟨a1h, a1t⟩
    · simp only [listNoun] at he1 he2
      have hlz : ∀ y ∈ lregs (Lazy.mk Sure.bunt [((g.bo, l0), (g1.bo, l1))] [] : Lazy CSet), y < g4.re := by
        intro y hy
        simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil,
          List.mem_append] at hy
        rw [r4]
        rcases hy with hy | hy
        · exact lnb_regs h0 y hy
        · exact lnb_regs h1 y hy
      have hlok : LAll CrLok (Lazy.mk Sure.bunt [((g.bo, l0), (g1.bo, l1))] [] : Lazy CSet) :=
        ⟨fun y hy => by simp [Sure.bunt] at hy; exact absurd hy (HoonSet.mem_empty y),
          ⟨by rw [walkP_irrel]; exact lall_mono (fun _ h => h.1) h0,
           by rw [walkP_irrel]; exact lall_mono (fun _ h => h.1) h1, trivial⟩, trivial⟩
      obtain ⟨x1, hy1, hpm⟩ := linkM_sixCond M hYk h7 cd rp tl hT p q r region hpn g.bo g1.bo (hP g.bo g1.bo) hR x
        (M.up s g4) (by rw [M.pre_up]; exact hx) (by rw [M.g_up]; exact d4) _ (by rw [M.g_up]; exact hlz) hlok mono
        (C (A tag) grest) sup
        (C (A 0x7478656e) (C l0.toNoun (C (A 0) (A t0)))) cbw
        (C (A 0x7478656e) (C l1.toNoun (C (A 0) (A t1)))) cb RB GG LEP hX
      rw [lyn_lazy_noun] at hpm
      simp only [crSubj, compCore, M.g_up] at hpm hst1 hst2 ⊢
      generalize comp.door = Dr at he1 he2 hst1 hst2 hD1 hD2 hpm ⊢
      unfold cr6S6 cr6SA6
      simp only [Nomm.toNoun, NextL.goal] at hpm
      refine ⟨x1, hy1, ?_⟩
      simp [nock_exec, htag, htag', hD1, comp_emit_arm, he1, he2, hD2, comp_set_tag_arm, hst1, hst2, hpm,
        listNoun, Nomm.toNoun, NextL.goal]
    · simp only [listNoun] at he1 he2
      simp only [crSubj, compCore] at hst1 hst2 ⊢
      generalize comp.door = Dr at he1 he2 hst1 hst2 hD1 hD2 ⊢
      unfold cr6S6 cr6SA6
      refine ⟨x, hYk.refl x, ?_⟩
      simp [nock_exec, htag, htag', hD1, comp_emit_arm, he1, he2, hD2, comp_set_tag_arm, hst1, hst2, listNoun,
        Nomm.toNoun]
  · simp only [listNoun] at he1 he2
    simp only [crSubj, compCore] at hst1 hst2 ⊢
    generalize comp.door = Dr at he1 he2 hst1 hst2 hD1 hD2 ⊢
    unfold cr6S6 cr6SA6
    refine ⟨x, hYk.refl x, ?_⟩
    simp [nock_exec, htag, htag', hD1, comp_emit_arm, he1, he2, hD2, comp_set_tag_arm, hst1, hst2, listNoun,
      Nomm.toNoun]

/-- **The case `%6` of `+run` under `%done` and `%pick`, on any run state** (track K37), from the
links and results of the three runs (`r` and `q` on the goal of the whole, `p` on every `%pick`),
`+past-fork` over `p` and the link of the tail. -/
theorem linkM_six (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet))
    (hT : SixTailAt M tl ctx) (p q r : Nomm) (region : List Nat) (hpn : PastForkAt ctx cd p)
    (goal : CGoalL CSet) (hg : ∀ laz th, goal ≠ CGoalL.next laz th)
    (hP : ∀ (yes nuh : Nat) (s' : M.σ), (M.g s').drop = false →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s')
    (hPr : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh)))
    (hQ : ∀ s', GInv (M.g s') goal → LinkM M (fun _ => rq) ctx X Y q goal region s')
    (hQr : ∀ s nex s', GInv (M.g s) goal → rq goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex)
    (hR : ∀ s', GInv (M.g s') goal → LinkM M (fun _ => rr) ctx X Y r goal region s')
    (hRr : ∀ s nex s', GInv (M.g s) goal → rr goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex)
    (s : M.σ) (hinv : GInv (M.g s) goal) :
    LinkM M (fun _ => sixM M cd rp rq rr tl p) ctx X Y (Nomm.n6 p q r) goal region s := by
  intro x mono sup hx hX
  have hd : (M.g s).drop = false := ginv_drop hinv
  obtain ⟨tag, grest, hgn, htag⟩ : ∃ (tag : Nat) (grest : Noun), goal.toNoun = C (A tag) grest ∧ tag ≠ 0x7478656e := by
    cases goal with
    | next laz th => exact absurd rfl (hg laz th)
    | done => exact ⟨_, _, rfl, by decide⟩
    | pick z o => exact ⟨_, _, rfl, by decide⟩
  have htag' : ¬ ((0x7478656e : Nat) = tag) := fun h => htag h.symm
  obtain ⟨x1, hy1, hr1⟩ := hR s hinv x mono sup hx hX
  simp only [crSubj, compCore, genNoun] at hr1
  rw [Nomm.toNoun, cr_disp_n6, cr6_eq]
  unfold sixM
  cases e1 : rr goal region s with
  | none =>
    rw [e1] at hr1
    rw [hgn] at hr1 ⊢
    simp only [crSubj, compCore, Nomm.toNoun, genNoun] at hr1 ⊢
    generalize comp.door = Dr at hr1 ⊢
    unfold cr6Head cr6NoLep cr6S0 cr6S1 cr6Lep cr6T2 cr6SA0 cr6SA1 cr6S2 cr6S3
    refine ⟨x1, hy1, ?_⟩
    simp [nock_exec, htag', cr_bat_dol, hr1, bind, StateT.bind, e1]
  | some rr1 =>
    obtain ⟨nex1, s1⟩ := rr1
    rw [e1] at hr1
    simp only [Option.map_some] at hr1
    obtain ⟨hx1, hX1, hY1⟩ := hYk.step s1 hx hX hy1
    obtain ⟨l1, b1, gi1, -⟩ := hRr s nex1 s1 hinv e1
    have hi1 : GInv (M.g s1) goal := ginv_mono hinv l1 b1 ((ginv_drop gi1).trans hd.symm)
    obtain ⟨x2, hy2, hq1⟩ := hQ s1 hi1 (M.out s1 x1) mono sup hx1 hX1
    simp only [crSubj, compCore, genNoun] at hq1
    cases e2 : rq goal region s1 with
    | none =>
      rw [e2] at hq1
      rw [hgn] at hr1 hq1 ⊢
      simp only [crSubj, compCore, Nomm.toNoun, genNoun] at hr1 hq1 ⊢
      generalize comp.door = Dr at hr1 hq1 ⊢
      unfold cr6Head cr6NoLep cr6S0 cr6S1 cr6Lep cr6T2 cr6SA0 cr6SA1 cr6S2 cr6S3 cr6S4 cr6S5
      refine ⟨x2, hYk.trans hY1 hy2, ?_⟩
      simp [nock_exec, htag', cr_bat_dol, hr1, hq1, bind, StateT.bind, e1, e2]
    | some rr2 =>
      obtain ⟨nex0, s2⟩ := rr2
      rw [e2] at hq1
      simp only [Option.map_some] at hq1
      obtain ⟨hx2, hX2, hY2⟩ := hYk.step s2 hx1 hX1 hy2
      obtain ⟨l2, b2, gi2, -⟩ := hQr s1 nex0 s2 hi1 e2
      have d2 : (M.g s2).drop = false := ginv_drop gi2
      obtain ⟨x3, hy3, hk⟩ := linkM_sixHops M hYk h7 cd rp tl hT p q r region hpn hP hPr (M.out s2 x2) s2 hx2 d2
        nex0 nex1 gi2.1.1 (lnb_mono l2 0 gi1.1.1) mono grest sup (condN (M.g s1)) (condN (M.g s)) (listNoun A region)
        (C (C (A tag) grest) (C (A tag) grest)) (A 0) tag htag hX2
      rw [hgn] at hr1 hq1 ⊢
      simp only [crSubj, compCore, condN, genNoun, Nomm.toNoun] at hr1 hq1 hk ⊢
      generalize comp.door = Dr at hr1 hq1 hk ⊢
      unfold cr6Head cr6NoLep cr6S0 cr6S1 cr6Lep cr6T2 cr6SA0 cr6SA1 cr6S2 cr6S3 cr6S4 cr6S5
      refine ⟨x3, hYk.trans hY1 (hYk.trans hY2 hy3), ?_⟩
      simp [nock_exec, htag', cr_bat_dol, hr1, hq1, hk, bind, StateT.bind, e1, e2]

/-! ## The result on `M` -/

/-- **What `%6` returns under `%done` and `%pick`, on any run state** (`res_n6_dp` on `M`). -/
theorem res_sixM {M : RunSt} {cd : Bell → Option Bool} {rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {tl : NextL CSet → Lazy CSet → M.M (NextL CSet)} {p : Nomm} {region : List Nat}
    (ihp : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh))) (hT : SixTailRes M tl) (goal : CGoalL CSet)
    (ihq : ∀ s nex s', GInv (M.g s) goal → rq goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex)
    (ihr : ∀ s nex s', GInv (M.g s) goal → rr goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex)
    (hg : ∀ laz th, goal ≠ CGoalL.next laz th) (s s' : M.σ) (nex : NextL CSet)
    (hi : GInv (M.g s) goal) (h : sixM M cd rp rq rr tl p goal region s = some (nex, s')) :
    GRes (M.g s) goal (M.g s') nex := by
  have hgr : gregs goal = [] := by cases goal with
    | next laz th => exact absurd rfl (hg laz th)
    | done => rfl
    | pick z o => rfl
  have hd := ginv_drop hi
  unfold sixM at h
  obtain ⟨nex1, s1, e1, h⟩ := RunSt.bind_some h
  obtain ⟨nex0, s2, e2, h⟩ := RunSt.bind_some h
  obtain ⟨l1, b1, gi1, f1'⟩ := ihr s nex1 s1 hi e1
  have hi1 : GInv (M.g s1) goal := ginv_mono hi l1 b1 ((ginv_drop gi1).trans hd.symm)
  obtain ⟨l2, b2, gi2, f0'⟩ := ihq s1 nex0 s2 hi1 e2
  have d2 : (M.g s2).drop = false := ginv_drop gi2
  unfold sixHopsM at h
  obtain ⟨yes, s3, e3, h⟩ := RunSt.bind_some h
  have e3' := RunSt.lift_some e3
  rw [emit_apply] at e3'
  simp only [Option.some.injEq, Prod.mk.injEq] at e3'
  obtain ⟨rfl, hG3⟩ := e3'
  obtain ⟨nuh, s4, e4, h⟩ := RunSt.bind_some h
  have e4' := RunSt.lift_some e4
  rw [emit_apply] at e4'
  simp only [Option.some.injEq, Prod.mk.injEq] at e4'
  obtain ⟨rfl, hG4⟩ := e4'
  obtain ⟨u5, s5, e5, h⟩ := RunSt.bind_some h
  have e5' := RunSt.lift_some e5
  rw [st_apply] at e5'
  simp only [Option.some.injEq, Prod.mk.injEq] at e5'
  obtain ⟨-, hG5⟩ := e5'
  obtain ⟨u6, s6, e6, h⟩ := RunSt.bind_some h
  have e6' := RunSt.lift_some e6
  rw [st_apply] at e6'
  simp only [Option.some.injEq, Prod.mk.injEq] at e6'
  obtain ⟨-, hG6⟩ := e6'
  split at h
  · cases h
  split at h
  · cases h
  have r3 : (M.g s3).re = (M.g s2).re := by rw [← hG3]; rfl
  have b3 : (M.g s3).bo = (M.g s2).bo + 1 := by rw [← hG3]; rfl
  have d3 : (M.g s3).drop = false := by rw [← hG3]; exact d2
  have r4 : (M.g s4).re = (M.g s2).re := by rw [← hG4, emitted_re, r3]
  have b4 : (M.g s4).bo = (M.g s2).bo + 2 := by rw [← hG4, emitted_bo, b3]
  have d4 : (M.g s4).drop = false := by rw [← hG4, emitted_drop, d3]
  have rG : (M.g s6).re = (M.g s2).re := by rw [← hG6, stG_re, ← hG5, stG_re, r4]
  have bG : (M.g s6).bo = (M.g s2).bo + 2 := by rw [← hG6, stG_bo, ← hG5, stG_bo, b4]
  have dG : (M.g s6).drop = false := by rw [← hG6, stG_drop, ← hG5, stG_drop, d4]
  unfold sixCondM at h
  obtain ⟨lz, s7, e7, h⟩ := RunSt.bind_some h
  have e7' := RunSt.lift_some e7
  simp only [liftO] at e7'
  cases epf : Lazy.pastFork cd (Lazy.mk Sure.bunt [(((M.g s2).bo, nex0.laz), ((M.g s3).bo, nex1.laz))] []) p with
  | none => rw [epf] at e7'; cases e7'
  | some lz' =>
  rw [epf] at e7'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e7'
  obtain ⟨hlz, hG7⟩ := e7'
  subst hlz
  obtain ⟨nexC, s8, e8, h⟩ := RunSt.bind_some h
  have hi7 : GInv (M.g s7) (CGoalL.pick (jmp0 (M.g s2).bo) (jmp0 (M.g s3).bo)) := by
    rw [← hG7]; exact ⟨dG, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩
  obtain ⟨l8, b8, gi8, s8'⟩ := ihp _ _ s7 nexC s8 hi7 e8
  rw [← hG7] at l8 b8 s8'
  have f0 : ∀ y ∈ lregs nex0.laz, (M.g s1).re ≤ y := fun y hy => by
    rcases f0' y hy with e | e
    · exact e
    · simp [hgr] at e
  have f1 : ∀ y ∈ lregs nex1.laz, (M.g s).re ≤ y := fun y hy => by
    rcases f1' y hy with e | e
    · exact e
    · simp [hgr] at e
  have lv0 : LInv (M.g s6).re (M.g s6).bo nex0.laz := linv_mono gi2.1 (by omega) (by omega)
  have lv1 : LInv (M.g s6).re (M.g s6).bo nex1.laz := linv_mono gi1.1 (by omega) (by omega)
  have ap01 : ∀ y ∈ lregs nex0.laz, y ∉ lregs nex1.laz := fun y hy hy' => by
    have := f0 y hy; have := lnb_regs gi1.1.1 y hy'; omega
  have lvF := lyn_linv lv0 lv1 ap01 (yes := (M.g s2).bo) (nuh := (M.g s3).bo) (by omega) (by omega)
  have lvP : LInv (M.g s6).re (M.g s6).bo lz' := linv_pastFork epf lvF
  have hC : LInv (M.g s8).re (M.g s8).bo nexC.laz := gi8.1
  have hP8 : LInv (M.g s8).re (M.g s8).bo lz' := linv_mono lvP l8 b8
  have ap8 : (lregs nexC.laz ++ lregs lz').Nodup := by
    refine List.nodup_append.2 ⟨gi8.1.2.1, lvP.2.1, fun a ha b hb e => ?_⟩
    subst e
    have := lnb_regs lvP.1 a hb
    rcases s8' a ha with e | e
    · omega
    · simp [gregs] at e
  have d8 : (M.g s8).drop = false := ginv_drop gi8
  obtain ⟨l9, b9, gi9, s9⟩ := hT s8 s' nexC lz' nex hC hP8 ap8 d8 h
  refine ⟨by omega, by omega, gi9, fun y hy => Or.inl ?_⟩
  rcases s9 y hy with e | e
  · rcases List.mem_append.1 e with e | e
    · rcases s8' y e with e' | e'
      · omega
      · simp [gregs] at e'
    · rw [lregs_pastFork epf] at e
      simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil,
        List.mem_append] at e
      rcases e with e | e
      · have := f0 y e; omega
      · exact f1 y e
  · omega

end Compiler
end Formalization

#check @Formalization.Compiler.linkM_six
#check @Formalization.Compiler.res_sixM
#print axioms Formalization.Compiler.linkM_six
#print axioms Formalization.Compiler.res_sixM
