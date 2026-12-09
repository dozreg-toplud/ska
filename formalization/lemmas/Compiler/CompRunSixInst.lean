import lemmas.Compiler.CompRunStSixT

/-! # `%6` of `+run` against `runLC`: the instances of the case stated once (track M23)

Track A proved the case `%6` against `runLC` (`CompRunSix{S,Res,F,All}.lean`); tracks K37, K42 and
M19 stated it once on any run state (`CompRunStSix*.lean`).  Those files sit above the original
because they use its lemmas on the Nock of the arms (`cr6s_head_ne`, `six_f_runs_res`, `cr6S*`,
...), so the original kept its own proofs.  Here the lemmas of the original that only the audit
reads are the generic ones at `MT` and `runLC`, with their names and statements unchanged:

* `pastForkAt_hin`: `+past-fork` over a hinted part is `Lazy.pastFork cd` (`comp_past_fork`,
  `pastFork_cod`); **`runLC_six`**: the case `%6` of `runLC` is `sixT` (the model equation);
  `sixT_dp`: under `%done` and `%pick`, `sixT` is `sixM`;
* under `%done` and `%pick`: `cr6s_lyn_dp` (`linkM_sixHops`), `comp_run_n6_dp` (`linkM_six`),
  `res_n6_dp` (`res_sixM`);
* the fork branch: `cr6f_p` (`linkM_sixForkCond`), `cr6f_lyn` (`linkM_sixForkSect`), `cr6f_mid`
  (`linkM_sixForkMid`);
* the heads: `cr6s_s01_g` (`cr6_s01_step` at a continuation in `CM`), `cr6f_head` (`cr6_head_kf` at
  the test's value `|`);
* under `%next`: `comp_run_n6_next` (`linkM_sixNext`), `res_n6_next` (`res_sixNextM`), `res_n6_nl`
  (`resNext_nl`); the phases `comp_run_n6_ne`, `comp_run_n6_nl`, `comp_run_n6_l_f`,
  `comp_run_n6_l_ne`, `comp_run_n6_f` are `comp_run_n6_next` (their extra hypotheses unused), and
  `res_n6_ne`, `res_n6_f` are `res_n6_nl`;
* on every goal: `comp_run_n6_all` (`linkT_six`), `res_n6_all` (`resT_six`).

The copies against `runLCM env true` (`CompRunRSix{S,F,All}.lean`, `tools/gen/runr.py`) are made
from this text. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-! ## The parts and the model -/

/-- **`+past-fork` over a hinted part** is `Lazy.pastFork cd` when `cd` hints it as `noCode` does. -/
theorem pastForkAt_hin (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {cd : Bell → Option Bool} {n : Nomm} (hpc : hinted cd n = hinted noCode n)
    (hpn : hinted noCode n ≠ Option.none) : PastForkAt ctx cd n := fun G laz => by
  rw [pastFork_cod hpc]
  exact comp_past_fork h7 hcode G laz n hpn

/-- **The case `%6` of `runLC` is `sixT`** (the model equation of `linkT_six`). -/
theorem runLC_six (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat) (goal : CGoalL CSet) :
    (runLC env msup (Nomm.n6 p q r) goal region : CM (TreapMap mugF) (NextL CSet))
      = sixT env.cod (runLC env msup p) (runLC env msup q) (runLC env msup r) p q r goal region := by
  cases goal <;> simp only [runLC, sixT, sixM, sixHopsM, sixCondM, sixTail, lift_T]

/-- Under `%done` and `%pick`, `sixT` is `sixM` at `MT` with the tail `sixTail`. -/
theorem sixT_dp {cd : Bell → Option Bool} {rp rq rr : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)}
    {p q r : Nomm} {goal : CGoalL CSet} (hg : ∀ laz th, goal ≠ CGoalL.next laz th) (region : List Nat) :
    sixT cd rp rq rr p q r goal region = sixM MT cd rp rq rr sixTail p goal region := by
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | done => rfl
  | pick z o => rfl

/-! ## Under `%done` and `%pick` -/

/-- **The pair of `%hop` blocks under `%done` and `%pick`** (`cr6S6`, its
non-`%next` branch, then `cr6S7`): `linkM_sixHops` at `MT`. -/
theorem cr6s_lyn_dp (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (hpc : hinted env.cod p = hinted noCode p) (hpn : hinted noCode p ≠ Option.none)
    (hP : ∀ (yes nuh : Nat) (g' : Gen (TreapMap mugF)), g'.drop = false →
      CompRunAtR (runLC env msup) ctx p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region g')
    (hR : ResFor env msup p region)
    (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (hd : g.drop = false)
    (nex0 nex1 : NextL CSet) (h0 : LAll (LNB g.re) nex0.laz) (h1 : LAll (LNB g.re) nex1.laz)
    (mono grest sup cbw cb RB GG LEP : Noun) (tag : Nat) (htag : tag ≠ 0x7478656e) :
    nock (C nex0.goal.toNoun (C cbw (C nex1.goal.toNoun (C cb (C RB (C GG (C LEP
      (crSubj mono (Nomm.n6 p q r).toNoun (C (A tag) grest) (listNoun A region) sup (compCore g x ctx))))))))) cr6S6
      = (sixLynDP env msup p region nex0 nex1 g).map fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨_, rfl, e⟩ := linkM_sixHops MT (X := fun _ _ _ => True) yOkM_eq h7 env.cod (runLC env msup p) sixTail
    (sixTailT_at h7) p q r region (pastForkAt_hin h7 hcode hpc hpn)
    (fun yes nuh g' hd => linkM_of_crR (hP yes nuh g' hd)) (fun yes nuh s nex s' hi h => hR _ s s' nex hi h)
    x g hx hd nex0 nex1 h0 h1 mono grest sup cbw cb RB GG LEP tag htag trivial
  refine e.trans ?_
  simp only [sixLynDP, sixPM, sixHopsM, sixCondM, lift_T]
  rfl

/-- **The case `%6` of `+run` under `%done` and `%pick`**, on every state with
the invariant, given the links and results of the parts (`SixParts`) in the
region of the case (under `%done` and `%pick` the branches are compiled in
the case's own region): `linkM_six` at `MT`. -/
theorem comp_run_n6_dp (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : SixParts env msup ctx q region) (R : SixParts env msup ctx r region)
    (goal : CGoalL CSet) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) goal region g :=
  crR_of_linkM <| linkM_congr (by rw [runLC_six, sixT_dp hg])
    (linkM_six MT yOkM_eq h7 env.cod (runLC env msup p) (runLC env msup q) (runLC env msup r) sixTail
      (sixTailT_at h7) p q r region (pastForkAt_hin h7 hcode P.cod P.hin) goal hg
      (fun yes nuh g' hd => linkM_of_crR (P.link _ g' ⟨hd, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩))
      (fun yes nuh s nex s' hi h => P.res _ s s' nex hi h) (fun g hi => linkM_of_crR (Q.link goal g hi))
      (fun s nex s' hi h => Q.res goal s s' nex hi h) (fun g hi => linkM_of_crR (R.link goal g hi))
      (fun s nex s' hi h => R.res goal s s' nex hi h) g hinv)

/-- **What `%6` returns under `%done` and `%pick`**: `res_sixM` at `MT`. -/
theorem res_n6_dp {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ResFor env msup q region) (ihr : ResFor env msup r region)
    (goal : CGoalL CSet) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) (g g' : Gen (TreapMap mugF))
    (nex : NextL CSet) (hi : GInv g goal) (h : runLC env msup (Nomm.n6 p q r) goal region g = some (nex, g')) :
    GRes g goal g' nex := by
  rw [runLC_six, sixT_dp hg] at h
  exact res_sixM (fun yes nuh s nex s' hi h => ihp _ s s' nex hi h) sixTailT_res goal
    (fun s nex s' hi h => ihq goal s s' nex hi h) (fun s nex s' hi h => ihr goal s s' nex hi h) hg g g' nex hi h

/-! ## The fork branch -/

/-- **Phase F from `+past-fork` on** (`cr6F9` ... `cr6F14`): `+past-fork`
over `p`, the `%brn` block on `r-cond` by `+emit`, `+lazy-shut` at it, the
run of `p` on `[%next (lazy-from-need this+r-cond) ~ o]`, and `+copy`, given
the link of `p` on that goal and what its runs return, `LInv` of `lazy`,
`r-cond` below the counter and not in `lazy`: `linkM_sixForkCond` at `MT`. -/
theorem cr6f_p (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (hpc : hinted env.cod p = hinted noCode p) (hpn : hinted noCode p ≠ Option.none) (rc yes nuh : Nat)
    (hP : ∀ (o : Nat) (g' : Gen (TreapMap mugF)),
      GInv g' (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) →
      CompRunAtR (runLC env msup) ctx p (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region g')
    (hR : ResFor env msup p region)
    (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (hd : g.drop = false) (hrc : rc < g.re)
    (lazy : Lazy CSet) (hl : LInv g.re g.bo lazy) (hap : rc ∉ lregs lazy)
    (mono goalN sup V8 V7 V6 V5 V4 V3 V2 V1 : Noun) :
    nock (C (C lazy.toNoun (C (A yes) (A nuh))) (C V8 (C V7 (C V6 (C V5 (C V4 (C V3 (C V2 (C (A rc) (C V1
      (crSubj mono (Nomm.n6 p q r).toNoun goalN (listNoun A region) sup (compCore g x ctx)))))))))))) cr6F9
      = (sixPF env msup p region rc lazy yes nuh g).map fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨_, rfl, e⟩ := linkM_sixForkCond MT (X := fun _ _ _ => True) yOkM_eq h7 env.cod (runLC env msup p)
    lazyShut (lazyShutT_at h7) lazyShutT_res p q r region (pastForkAt_hin h7 hcode hpc hpn) rc yes nuh
    (fun o g' hi => linkM_of_crR (hP o g' hi)) (fun o s nex s' hi h => hR _ s s' nex hi h)
    x g hx hd hrc lazy hl hap mono goalN sup V8 V7 V6 V5 V4 V3 V2 V1 trivial
  refine e.trans ?_
  simp only [sixPF, sixForkCondM, lift_T]
  rfl

/-- **`+sect` in phase F** (`cr6F8`, no asserts before it), then the rest
from `+past-fork` on (`cr6f_p`), given the links of `p`, `LInv` of the two
branch needs, apart, and `r-cond` below the counter and in neither:
`linkM_sixForkSect` at `MT`. -/
theorem cr6f_lyn (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region rb : List Nat)
    (hpc : hinted env.cod p = hinted noCode p) (hpn : hinted noCode p ≠ Option.none) (rc : Nat)
    (hP : ∀ (o : Nat) (g' : Gen (TreapMap mugF)),
      GInv g' (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) →
      CompRunAtR (runLC env msup) ctx p (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region g')
    (hR : ResFor env msup p region)
    (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (hd : g.drop = false) (hrc : rc < g.re)
    (nex0 nex1 : NextL CSet) (h0 : LInv g.re g.bo nex0.laz) (h1 : LInv g.re g.bo nex1.laz)
    (ap01 : ∀ y ∈ lregs nex0.laz, y ∉ lregs nex1.laz) (a0 : rc ∉ lregs nex0.laz) (a1 : rc ∉ lregs nex1.laz)
    (l0 l1 : Lazy CSet) (o0 o1 rid : Nat) (cb cbw : TreapMap mugF (Nat × List Nat)) (mono goalN sup : Noun) :
    nock (C nex0.goal.toNoun (C (HoonMap.toNoun condValNoun cbw) (C nex1.goal.toNoun
      (C (HoonMap.toNoun condValNoun cb) (C (listNoun A rb) (C (A rid)
      (C (C (CGoalL.next l0 (jmp0 o0)).toNoun (CGoalL.next l1 (jmp0 o1)).toNoun) (C (A rc) (C (A 0)
      (crSubj mono (Nomm.n6 p q r).toNoun goalN (listNoun A region) sup (compCore g x ctx))))))))))) cr6F8
      = (sixLynF env msup p region rb rc o0 o1 cb cbw nex0 nex1 g).map
          fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨_, rfl, e⟩ := linkM_sixForkSect MT (X := fun _ _ _ => True) yOkM_eq h7 env.cod (runLC env msup p)
    lazyShut (lazyShutT_at h7) lazyShutT_res p q r region rb (pastForkAt_hin h7 hcode hpc hpn) rc
    (fun o g' hi => linkM_of_crR (hP o g' hi)) (fun o s nex s' hi h => hR _ s s' nex hi h)
    x g hx hd hrc nex0 nex1 h0 h1 ap01 a0 a1 l0 l1 o0 o1 rid cb cbw mono goalN sup trivial
  refine e.trans ?_
  simp only [sixLynF, sixPF, sixForkSectM, sixForkCondM, lift_T]
  rfl

/-- **The two runs of the branches in phase F** (`cr6F4` to `cr6F7`):
`cond-before`, the run of `r` for `goal-1` in `region-branch`,
`cond-between`, the run of `q` for `goal-0`, then a continuation `K` from
`cr6F8` on, given the links of the two runs: `linkM_sixForkMid` at `MT`, the
rest pinned to `x`. -/
theorem cr6f_mid (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (rb : List Nat)
    (goal0 goal1 : CGoalL CSet) (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF))
    (mono goalN regionN sup LEP : Noun) (rid rc : Nat)
    (K : TreapMap mugF (Nat × List Nat) → TreapMap mugF (Nat × List Nat) → NextL CSet → NextL CSet →
      CM (TreapMap mugF) (NextL CSet))
    (hr : CompRunAtR (runLC env msup) ctx r goal1 rb g)
    (hq : ∀ nex1 g1, runLC env msup r goal1 rb g = some (nex1, g1) → CompRunAtR (runLC env msup) ctx q goal0 rb g1)
    (hK : ∀ nex1 g1 nex0 g2, runLC env msup r goal1 rb g = some (nex1, g1) →
      runLC env msup q goal0 rb g1 = some (nex0, g2) →
      nock (C nex0.goal.toNoun (C (condN g1) (C nex1.goal.toNoun (C (condN g) (C (listNoun A rb) (C (A rid)
        (C (C goal0.toNoun goal1.toNoun) (C (A rc) (C LEP
          (crSubj mono (Nomm.n6 p q r).toNoun goalN regionN sup (compCore g2 x ctx))))))))))) cr6F8
        = (K g.cond g1.cond nex0 nex1 g2).map fun p => C p.1.goal.toNoun (genNoun p.2 x)) :
    nock (C (listNoun A rb) (C (A rid) (C (C goal0.toNoun goal1.toNoun) (C (A rc) (C LEP
      (crSubj mono (Nomm.n6 p q r).toNoun goalN regionN sup (compCore g x ctx))))))) cr6F4
      = ((do
          let cb ← getCond
          let nex1 ← runLC env msup r goal1 rb
          let cbw ← getCond
          let nex0 ← runLC env msup q goal0 rb
          K cb cbw nex0 nex1 : CM (TreapMap mugF) (NextL CSet)) g).map
          fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨_, rfl, e⟩ := linkM_sixForkMid MT (X := fun x' _ _ => x' = x) yOkM_eq (runLC env msup q)
    (runLC env msup r) p q r rb goal0 goal1 x g hx mono goalN regionN sup LEP rid rc rfl K
    (fun x' _ _ hx' _ => ⟨x', rfl, hr x' _ _ hx'⟩)
    (fun nex1 g1 e1 x' _ _ hx' _ => ⟨x', rfl, hq nex1 g1 e1 x' _ _ hx'⟩)
    (fun nex1 g1 nex0 g2 e1 e2 x2 _ hx2 => by subst hx2; exact ⟨_, rfl, hK nex1 g1 nex0 g2 e1 e2⟩)
  refine e.trans ?_
  simp only [sixRunsM, lift_T]
  rfl

/-! ## Under `%next` -/

/-- **`cr6s_s01` on any lazy need**: `+oo` twice, `+fork-sure` of the goal's
sure need (the forks and bonds are dropped), the goals, `+id`, the region,
then a continuation `K` from `cr6S2` on: `cr6_s01_step` at the continuation `K`. -/
theorem cr6s_s01_g (hc : CompIn ctx) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat)
    (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (K : Sure CSet → Sure CSet → Nat → Nat → Nat → CM (TreapMap mugF) (NextL CSet))
    (hK : ∀ s0 s1 g3, forkSure laz.sure th.there g.bo (g.bo + 1) (ooG (ooG g)) = some ((s0, s1), g3) →
      nock (C (listNoun A (g3.id :: region)) (C (C (CGoalL.next (Lazy.ofSure s0) (jmp0 g.bo)).toNoun
          (CGoalL.next (Lazy.ofSure s1) (jmp0 (g.bo + 1))).toNoun) (C (A 0)
          (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
            (compCore (idG g3) x ctx))))) cr6S2
        = (K s0 s1 g.bo (g.bo + 1) g3.id (idG g3)).map fun p => C p.1.goal.toNoun (genNoun p.2 x)) :
    nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun
        (listNoun A region) sup (compCore g x ctx))) cr6S0
      = ((do
          let o0 ← oo
          let o1 ← oo
          let (s0, s1) ← forkSure laz.sure th.there o0 o1
          let rid ← idM
          K s0 s1 o0 o1 rid : CM (TreapMap mugF) (NextL CSet)) g).map
          fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  rw [cr6_s01_step hc p q r laz th region x g mono sup _ hK]
  simp only [bind_apply, oo_ap, Option.bind_some, ooG_bo]
  cases forkSure laz.sure th.there g.bo (g.bo + 1) (ooG (ooG g)) with
  | none => rfl
  | some v => simp only [Option.bind_some, idM_ap]

/-- **The head of `%6` on the way to phase F**: `lep` is `~` (given the
Nock of `+leap`), `?^  lep` fails, `+none-equivalent` of the need with the
bunt sure is `|`, and the test of `+kerf` fails (`cr6tk_eq`): `cr6F0` runs
with `lep` pushed (`cr6_head_kf` at the test's value `|`). -/
theorem cr6f_head (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (hLp : nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore g x ctx))) lp6Bat = some (A 0))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false) (hkt : kerfTest q r laz = false) :
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx)) crDol
      = nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
          (compCore g x ctx))) cr6F0 := by
  have htk := cr6tk_eq h7 p q r laz th region x hx g mono sup (A 0)
  rw [hkt] at htk
  exact cr6_head_kf h7 p q r laz th region x g mono sup hLp hne false htk

/-- **The case `%6` of `+run` under every `%next` goal with `GInv`**, given
the parts (`SixParts`) and `Bake.NoAx0` of the branches: `linkM_sixNext` at
`MT` (`+leap` crashes, gives `~`: phases S, K, F, or gives a rest: phase L
re-entering the case on the rest). -/
theorem comp_run_n6_next (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region)) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th)) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g :=
  crR_of_linkM fun x mono sup hx hX => by
    rw [runLC_six, sixT, sixNextLC_eqT]
    exact (linkM_sixNext (M := MT) ⟨yOkM_eq, h7, sixTailT_at h7, sixTailT_res, kerfTestT_at h7 p q r, kerfT_at h7,
      kerfT_res, lazyShutT_at h7, lazyShutT_res, pastForkAt_hin h7 hcode P.cod P.hin, hq, hr,
      fun goal g hi => linkM_of_crR (P.link goal g hi), fun goal s nex s' hi h => P.res goal s s' nex hi h,
      fun rid goal g hi => linkM_of_crR ((Q rid).link goal g hi),
      fun rid goal s nex s' hi h => (Q rid).res goal s s' nex hi h,
      fun rid goal g hi => linkM_of_crR ((R rid).link goal g hi),
      fun rid goal s nex s' hi h => (R rid).res goal s s' nex hi h⟩ 0 laz th g hinv).1 x mono sup hx hX

/-- **The case `%6` of `+run` in phase S on a goal whose forks and bonds ask
nothing** (`comp_run_n6_next`). -/
theorem comp_run_n6_ne (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th))
    (hlp : leap laz q r = some Option.none) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = true) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g :=
  comp_run_n6_next h7 hcode env msup p q r region P Q R hq hr laz th g hinv

/-- **The case `%6` under a `%next` goal whose `+leap` is `~`** (`comp_run_n6_next`). -/
theorem comp_run_n6_nl (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region)) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th))
    (hlp : leap laz q r = some Option.none) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g :=
  comp_run_n6_next h7 hcode env msup p q r region P Q R hq hr laz th g hinv

/-- **Phase L, then phase F** on the rest (`comp_run_n6_next`). -/
theorem comp_run_n6_l_f (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region)) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th))
    (rest : Lazy CSet) (bys : List (Lazy CSet)) (hlp : leap laz q r = some (some (rest, bys)))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt rest.fork rest.bond) = false)
    (hkt : kerfTest q r rest = false) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g :=
  comp_run_n6_next h7 hcode env msup p q r region P Q R hq hr laz th g hinv

/-- **Phase L, then phase S** on a rest whose forks and bonds ask nothing
(`comp_run_n6_next`). -/
theorem comp_run_n6_l_ne (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region)) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th))
    (rest : Lazy CSet) (bys : List (Lazy CSet)) (hlp : leap laz q r = some (some (rest, bys)))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt rest.fork rest.bond) = true) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g :=
  comp_run_n6_next h7 hcode env msup p q r region P Q R hq hr laz th g hinv

/-- **The case `%6` of `+run` in phase F**: under a `%next` goal with
`GInv` whose `+leap` is `~`, whose need with the bunt sure is not
`+none-equivalent` and whose `+kerf` test fails (`comp_run_n6_next`). -/
theorem comp_run_n6_f (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th))
    (hlp : leap laz q r = some Option.none) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false)
    (hkt : kerfTest q r laz = false) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g :=
  comp_run_n6_next h7 hcode env msup p q r region P Q R hq hr laz th g hinv

/-- **What `%6` returns under every `%next` goal with `GInv`**: `res_sixNextM` at `MT`. -/
theorem res_n6_next {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ∀ rid, ResFor env msup q (rid :: region))
    (ihr : ∀ rid, ResFor env msup r (rid :: region)) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (laz : Lazy CSet) (th : Jmp) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet)
    (hi : GInv g (CGoalL.next laz th))
    (h : runLC env msup (Nomm.n6 p q r) (CGoalL.next laz th) region g = some (nex, g')) :
    GRes g (CGoalL.next laz th) g' nex := by
  rw [runLC_six, sixT, sixNextLC_eqT] at h
  exact res_sixNextM (M := MT) sixTailT_res kerfT_res lazyShutT_res hq hr
    (fun goal s nex s' hi h => ihp goal s s' nex hi h) (fun rid goal s nex s' hi h => ihq rid goal s s' nex hi h)
    (fun rid goal s nex s' hi h => ihr rid goal s s' nex hi h) 0 laz th g hi nex g' h

/-- **What `%6` returns under a `%next` goal whose `+leap` is `~`**: `resNext_nl` at `MT`, twice
(on the goal of the register of `+kerf`, `+leap` is `~` and the need with the bunt sure is
`+none-equivalent`). -/
theorem res_n6_nl {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ∀ rid, ResFor env msup q (rid :: region))
    (ihr : ∀ rid, ResFor env msup r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet)
    (hi : GInv g (CGoalL.next laz th)) (hlp : leap laz q r = some Option.none)
    (h : runLC env msup (Nomm.n6 p q r) (CGoalL.next laz th) region g = some (nex, g')) :
    GRes g (CGoalL.next laz th) g' nex := by
  rw [runLC_six, sixT, sixNextLC_eqT] at h
  have hP : ∀ goal, ResAt MT (runLC env msup p) region goal := fun goal s nex s' hi h => ihp goal s s' nex hi h
  have hQ : ∀ rid goal, ResAt MT (runLC env msup q) (rid :: region) goal :=
    fun rid goal s nex s' hi h => ihq rid goal s s' nex hi h
  have hR : ∀ rid goal, ResAt MT (runLC env msup r) (rid :: region) goal :=
    fun rid goal s nex s' hi h => ihr rid goal s s' nex hi h
  refine resNext_nl sixTailT_res kerfT_res lazyShutT_res hP hQ hR 2 laz th g hi hlp
    (fun _ pro out s1 hi1 => resNext_nl sixTailT_res kerfT_res lazyShutT_res hP hQ hR 1 _ _ s1 hi1
      (by simp [leap, Lazy.ofSure]) fun hne => ?_) nex g' h
  rw [show Lazy.noneEquivalentL (Lazy.mk Sure.bunt
    (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)).fork
    (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)).bond) = true from noneEquivalentL_bunt] at hne
  cases hne

/-- **What `%6` returns in phase S on a goal whose forks and bonds ask nothing** (`res_n6_nl`). -/
theorem res_n6_ne {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ∀ rid, ResFor env msup q (rid :: region))
    (ihr : ∀ rid, ResFor env msup r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet)
    (hi : GInv g (CGoalL.next laz th)) (hlp : leap laz q r = some Option.none)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = true)
    (h : runLC env msup (Nomm.n6 p q r) (CGoalL.next laz th) region g = some (nex, g')) :
    GRes g (CGoalL.next laz th) g' nex :=
  res_n6_nl ihp ihq ihr laz th g g' nex hi hlp h

/-- **What `%6` returns in phase F** (`res_n6_nl`). -/
theorem res_n6_f {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ∀ rid, ResFor env msup q (rid :: region))
    (ihr : ∀ rid, ResFor env msup r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet)
    (hi : GInv g (CGoalL.next laz th)) (hlp : leap laz q r = some Option.none)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false)
    (hkt : kerfTest q r laz = false)
    (h : runLC env msup (Nomm.n6 p q r) (CGoalL.next laz th) region g = some (nex, g')) :
    GRes g (CGoalL.next laz th) g' nex :=
  res_n6_nl ihp ihq ihr laz th g g' nex hi hlp h

/-! ## On every goal -/

/-- **The case `%6` of `+run` on every goal with `GInv`**: `linkT_six` at `runLC`. -/
theorem comp_run_n6_all (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q0 : SixParts env msup ctx q region)
    (R0 : SixParts env msup ctx r region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region)) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) goal region g :=
  crR_of_linkM <| linkT_six yOkM_eq h7 env.cod (runLC env msup) p q r region (runLC_six env msup p q r region)
    (pastForkAt_hin h7 hcode P.cod P.hin) hq hr (fun goal g hi => linkM_of_crR (P.link goal g hi)) P.res
    (fun goal g hi => linkM_of_crR (Q0.link goal g hi)) Q0.res (fun goal g hi => linkM_of_crR (R0.link goal g hi)) R0.res
    (fun rid goal g hi => linkM_of_crR ((Q rid).link goal g hi)) (fun rid => (Q rid).res)
    (fun rid goal g hi => linkM_of_crR ((R rid).link goal g hi)) (fun rid => (R rid).res) goal g hinv

/-- **What `%6` returns on every goal with `GInv`**: `resT_six` at `runLC`. -/
theorem res_n6_all {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq0 : ResFor env msup q region) (ihr0 : ResFor env msup r region)
    (ihq : ∀ rid, ResFor env msup q (rid :: region)) (ihr : ∀ rid, ResFor env msup r (rid :: region))
    (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r) : ResFor env msup (Nomm.n6 p q r) region :=
  resT_six env.cod (runLC env msup) p q r region (runLC_six env msup p q r region) hq hr ihp ihq0 ihr0 ihq ihr

end Compiler
end Formalization
