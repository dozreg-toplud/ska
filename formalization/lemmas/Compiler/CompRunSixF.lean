import lemmas.Compiler.CompForkLoop
import lemmas.Compiler.CompSixKerf
import lemmas.Compiler.CompForkKeep

/-!
# Phase F of `%6`

Phase F (the branch of `%6` under a `%next` goal whose `+leap` is `~`, whose
need with the bunt sure is not `+none-equivalent`, and whose `+kerf` test
says no) is the chain `cr6F0` ... `cr6F14` of `CompRunSixN.lean`:

    =^  r-cond  gen  re                        :: cr6F0
    =^  [nex-0 nex-1]  gen  (fork nex r-cond)  :: cr6F1
    =^  region-id  gen  id                     :: cr6F2
    =/  region-branch  [region-id region]      :: cr6F3
    =/  cond-before  cond.gen                  :: cr6F4
    =^  nex-1  gen  $(nomm r, goal goal-1, ..) :: cr6F5
    =/  cond-between  cond.gen                 :: cr6F6
    =^  nex-0  gen  $(nomm q, goal goal-0, ..) :: cr6F7
    =^  [lazy yes nuh]  gen  (sect ...)        :: cr6F8
    =.  lazy  (past-fork lazy p.nomm)          :: cr6F9
    =^  o  gen  (emit ~ ~ [%brn r-cond ~^yes ~^nuh])  :: cr6F10
    =^  lazy  gen  (lazy-shut o lazy)          :: cr6F11
    =^  nex-cond  gen  $(nomm p, goal [%next (lazy-from-need this+r-cond) ~ o])  :: cr6F12
    (copy nex-cond lazy)                       :: cr6F13, cr6F14

The model is `sixNextForkC` of `Ska/CompRunLC.lean`, in the same order
(`re`, `forkL`, `idM`, `rid :: region`, `getCond`, the run of `r`, `getCond`,
the run of `q`, `sect`, `pastFork`, `emit` of the `%brn` block, `lazyShut`,
the run of `p` on `[%next [[%this r-cond] ~] ~ ~] ~ o]`, `copyL`).  Compared
push by push: no departure.  Unlike phase S, the Hoon has no assert before
`+sect` here (the goals of `+fork` are `next`s by their type).

`cr6f_s03` (F0-F3: `+re`, `+fork` by `comp_fork_all`, `+id`, the region),
`cr6f_head` (the head on the way to phase F), `lazyShut_inv`, `ginv_rc`,
`six_f_runs_res` (what the two runs return: the branch needs apart, every
register above `r-cond`), and the model texts `sixPF`, `sixLynF`.  What `+fork`
keeps is in `CompForkKeep.lean` (`km_forkL`, `forkL_spec`, `ginv_forkL`).

Since track M23 the rest of the phase is the case stated once on the run state
(`CompRunStSixFork.lean`, `CompRunStSixAll.lean`), and the original lemmas are
its instances at `MT` in `CompRunSixInst.lean`: `cr6f_mid` (F4-F7),
`cr6f_lyn` (F8), `cr6f_p` (F9-F14), **`comp_run_n6_f`**, **`res_n6_f`**.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- The state after `+re`. -/
def reG (g : Gen (TreapMap mugF)) : Gen (TreapMap mugF) := { g with re := g.re + 1 }

theorem re_ap (g : Gen (TreapMap mugF)) : (re : CM (TreapMap mugF) Nat) g = some (g.re, reG g) := rfl

/-- **The head of phase F** (`cr6F0` ... `cr6F3`): `+re` (the register of
the test), `+fork` of the goal on it (`comp_fork_all`), `+id` and the region
`[region-id region]` of the branches, then a continuation `K` from `cr6F4`
on, given its link on every result of `+fork`. -/
theorem cr6f_s03 (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (K : NextL CSet → NextL CSet → Nat → Nat → CM (TreapMap mugF) (NextL CSet))
    (hK : ∀ n0 n1 g3, forkL ⟨laz, th⟩ g.re (reG g) = some ((n0, n1), g3) →
      nock (C (listNoun A (g3.id :: region)) (C (A g3.id) (C (C n0.goal.toNoun n1.goal.toNoun)
          (C (A g.re) (C (A 0)
            (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
              (compCore (idG g3) x ctx))))))) cr6F4
        = (K n0 n1 g.re g3.id (idG g3)).map fun p => C p.1.goal.toNoun (genNoun p.2 x)) :
    nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun
        (listNoun A region) sup (compCore g x ctx))) cr6F0
      = ((do
          let rc ← re
          let (n0, n1) ← forkL ⟨laz, th⟩ rc
          let rid ← idM
          K n0 n1 rc rid : CM (TreapMap mugF) (NextL CSet)) g).map
          fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  have hfk := comp_fork_all h7 x (reG g) laz th g.re
  have hD1 := comp_re_at
  have hD2 := fk_at
  have hD3 := comp_id_at
  have hr := comp_re' ctx x g
  simp only [bind_apply, re_ap, Option.bind_some]
  cases ef : forkL ⟨laz, th⟩ g.re (reG g) with
  | none =>
    rw [ef] at hfk
    simp only [Option.bind_none, Option.map_none]
    simp only [crSubj, compCore, reG] at hfk hr ⊢
    generalize comp.door = Dr at hD1 hD2 hD3 hfk hr ⊢
    unfold cr6F0 cr6F1
    simp [nock_exec, hD1, hr, hD2, fk_arm, hfk]
  | some v =>
    obtain ⟨⟨n0, n1⟩, g3⟩ := v
    rw [ef] at hfk
    have hk := hK n0 n1 g3 ef
    have hi := comp_id' (ctx := ctx) x g3
    simp only [Option.bind_some, Option.map_some, idM_ap] at hfk ⊢
    simp only [listNoun, crSubj, compCore, reG] at hk hfk hr ⊢
    generalize comp.door = Dr at hD1 hD2 hD3 hfk hk hr hi ⊢
    unfold cr6F0 cr6F1 cr6F2 cr6F3
    simp [nock_exec, hD1, hr, hD2, fk_arm, hfk, hD3, hi, hk]

/-! ## From `+past-fork` on: `cr6F9` ... `cr6F14` -/

/-- **`+lazy-shut` keeps `LInv`**; its registers are the old ones or fresh. -/
theorem lazyShut_inv {o : Nat} {laz laz' : Lazy CSet} {g g' : Gen (TreapMap mugF)}
    (hl : LInv g.re g.bo laz) (h : lazyShut o laz g = some (laz', g')) :
    g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ g'.drop = g.drop ∧ LInv g'.re g'.bo laz' ∧
      ∀ y ∈ lregs laz', y ∈ lregs laz ∨ g.re ≤ y := by
  unfold lazyShut at h
  split at h
  · rw [pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, hl, fun y hy => Or.inl hy⟩
  · obtain ⟨r, g1, e1, h⟩ := bind_some h
    rw [pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨er, lr⟩ := kern_reg e1
    obtain ⟨kr, kb, kd⟩ := (km_kern (S := CSet) (Map := TreapMap mugF) _ _).keep _ _ _ e1
    refine ⟨kr, kb, kd, linv_reg (r := r) (by omega), fun y hy => Or.inr ?_⟩
    change y ∈ lregs (Lazy.ofSure (lazyReg r : Sure CSet)) at hy
    rw [lregs_reg, List.mem_singleton] at hy
    omega

/-- Phase F from `+past-fork` on, in the model. -/
noncomputable def sixPF (env : CallEnv) (msup : Option Nomm) (p : Nomm) (region : List Nat) (rc : Nat)
    (lazy : Lazy CSet) (yes nuh : Nat) : CM (TreapMap mugF) (NextL CSet) := do
  let lazy ← liftO (Lazy.pastFork env.cod lazy p)
  let o ← emit ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩
  let lazy ← lazyShut o lazy
  let nexCond ← runLC env msup p (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region
  copyL nexCond lazy

/-- The goal of the test in phase F meets `GInv`. -/
theorem ginv_rc {rc o : Nat} {g : Gen (TreapMap mugF)} (h : rc < g.re) (hd : g.drop = false) :
    GInv g (CGoalL.next (Lazy.ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure CSet)) (jmp0 o)) :=
  ginv_ofSure (fun y hy => absurd hy (HoonSet.mem_empty y)) (fun y hy => by simp only [NMem] at hy; omega) trivial hd

/-! ## `+sect`: `cr6F8` -/

/-- Phase F from the two runs on: `+sect`, then the rest from `+past-fork` on. -/
noncomputable def sixLynF (env : CallEnv) (msup : Option Nomm) (p : Nomm) (region rb : List Nat) (rc o0 o1 : Nat)
    (cb cbw : TreapMap mugF (Nat × List Nat)) (nex0 nex1 : NextL CSet) : CM (TreapMap mugF) (NextL CSet) := do
  let (lazy, yes, nuh) ← sect nex0 nex1 o0 o1 rb cb cbw
  sixPF env msup p region rc lazy yes nuh

/-! ## The head on the way to phase F -/

/-- **The head of `%6` on the way to phase F**: `lep` is `~` (given the
Nock of `+leap`), `?^  lep` fails, `+none-equivalent` of the need with the
bunt sure is `|`, and the test of `+kerf` fails (`cr6tk_eq`): `cr6F0` runs
with `lep` pushed. -/
theorem cr6f_head (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (hLp : nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore g x ctx))) lp6Bat = some (A 0))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false) (hkt : kerfTest q r laz = false) :
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx)) crDol
      = nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
          (compCore g x ctx))) cr6F0 := by
  have hD := lp6_at
  have htk := cr6tk_eq h7 p q r laz th region x hx g mono sup (A 0)
  rw [hkt] at htk
  obtain ⟨s, fk, bd⟩ := laz
  have hn := ne_all (Lazy.mk Sure.bunt fk bd)
  simp only [Lazy.fork, Lazy.bond] at hne
  rw [hne] at hn
  simp only [CGoalL.toNoun, lazy_toNoun_mk] at hn hLp htk ⊢
  simp only [Sure.toNoun, Sure.bunt, Need.toNoun, Tag.none, HoonSet.toNoun_empty] at hn
  rw [Nomm.toNoun, cr_disp_n6, cr6_eq]
  simp only [crSubj, compCore, Nomm.toNoun] at hLp htk ⊢
  generalize comp.door = Dr at hD hLp htk ⊢
  generalize s.toNoun = SN at hLp htk ⊢
  unfold cr6Head cr6NoLep cr6Lep cr6T2 cr6KF
  simp [nock_exec, hD, lp6_arm, hLp, h7, compK_ne, ne_arm, hn, htk, loob]

/-! ## What the two runs of phase F return -/

theorem reG_re (g : Gen (TreapMap mugF)) : (reG g).re = g.re + 1 := rfl
theorem reG_bo (g : Gen (TreapMap mugF)) : (reG g).bo = g.bo := rfl

/-- **What the two runs of phase F return**: the branch needs meet `LInv`,
are apart, and every register of them is above `r-cond` (the registers of
the goals of `+fork` are fresh after `+re`, the rest is fresh after `+fork`). -/
theorem six_f_runs_res {laz : Lazy CSet} {th : Jmp} {g g3 g1 g2 : Gen (TreapMap mugF)} {n0 n1 nex0 nex1 : NextL CSet}
    (hinv : GInv g (CGoalL.next laz th)) (ef : forkL ⟨laz, th⟩ g.re (reG g) = some ((n0, n1), g3))
    (h1 : GRes (idG g3) n1.goal g1 nex1) (h2 : GInv g1 n0.goal → GRes g1 n0.goal g2 nex0) :
    g.re < g2.re ∧ g.bo ≤ g2.bo ∧ g2.drop = false ∧ LInv g2.re g2.bo nex0.laz ∧ LInv g2.re g2.bo nex1.laz ∧
      (∀ y ∈ lregs nex0.laz, y ∉ lregs nex1.laz) ∧ (∀ y ∈ lregs nex0.laz ++ lregs nex1.laz, g.re < y) := by
  have hR : GInv (reG g) (CGoalL.next laz th) := ginv_mono hinv (Nat.le_succ _) (Nat.le_refl _) rfl
  obtain ⟨gi0, gi1⟩ := ginv_forkL hR ef
  have hl : LAll CrLok laz := lall_mono (fun _ h => h.1) hinv.1.1
  obtain ⟨-, -, F, -, -, -⟩ := forkL_spec hl ef
  obtain ⟨k3r, k3b, -⟩ := (km_forkL (Map := TreapMap mugF) (S := CSet) _ _).keep _ _ _ ef
  rw [reG_re] at F k3r
  rw [reG_bo] at k3b
  have gi1' : GInv (idG g3) n1.goal := gi1
  obtain ⟨l1, b1, gj1, s1r⟩ := h1
  have hi0 : GInv g1 n0.goal := ginv_mono gi0 l1 b1 ((ginv_drop gj1).trans (ginv_drop gi1').symm)
  obtain ⟨l2, b2, gj2, s2r⟩ := h2 hi0
  have rI : (idG g3).re = g3.re := rfl
  have bI : (idG g3).bo = g3.bo := rfl
  rw [rI] at l1 s1r
  rw [bI] at b1
  have f0 : ∀ y ∈ lregs nex0.laz, g1.re ≤ y ∨ y ∈ lregs n0.laz := s2r
  have f1 : ∀ y ∈ lregs nex1.laz, g3.re ≤ y ∨ y ∈ lregs n1.laz := s1r
  refine ⟨by omega, by omega, ginv_drop gj2, gj2.1, linv_mono gj1.1 l2 b2, ?_, ?_⟩
  · intro y hy hy'
    have hb1 := lnb_regs gj1.1.1 y hy'
    rcases f0 y hy with e | e
    · omega
    · rcases f1 y hy' with e' | e'
      · have := (F.2 y (List.mem_append_left _ e)).2; omega
      · exact (List.nodup_append.1 F.1).2.2 y e y e' rfl
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · rcases f0 y hy with e | e
      · omega
      · have := (F.2 y (List.mem_append_left _ e)).1; omega
    · rcases f1 y hy with e | e
      · omega
      · have := (F.2 y (List.mem_append_right _ e)).1; omega

end Compiler
end Formalization
