import lemmas.Compiler.CompRunSoftChain
import lemmas.Compiler.CompRunHintKP
import lemmas.Compiler.CompRunSoftLift2
import lemmas.Ska.SccLoopSoft2

/-! # THE TABLE (track K14, 2026-12-04): every case of the pill's n-ary `+run` against its link to `runLCS2`

Taken from the Hoon (`desk/lib/nock-compilation.hoon`, `+run` in `+comp`, the cases in the order
of the source) and from the Lean of this directory, not from reports.  "S link" is a lemma that
concludes `CompRunAtXTS (runLCS2 env snd msup) ..` (the pill's `$` of `+run` at a rest whose
`soft` is the noun of ANY model soft map gives the noun of the model's product, `Gen` and soft
map).  "T link" is the weaker shape `CompRunAtXT` (the rest has no soft key and the run adds
none), which reaches `runLCS2` only through a model equation `runLCS2 .. (ofGen g) = (R ..).map
embS` and `crxts_of_xtE` (`CompSccOfSoft.lean`), from an EMPTY soft map and for a run with no
soft event.  The n-ary mode is `mono` `|` (the rest predicate `XN`).  MISSING means: no lemma
of that shape exists.

| case of `+run`                                   | S link (`runLCS2`, any soft map)          | T link at `mono` `|` (no soft event) |
|--------------------------------------------------|-------------------------------------------|--------------------------------------|
| cons, `%done` / `%next` / `%pick`                | `crxts_softFree2` when BOTH sub-runs are `SoftFree` (under `LeafQ`, `MedeAllAt`, `GInv`), else MISSING | `comp_run_dirTNG` |
| `%0`                                             | `crxts_softFree2`, the leaf itself is the HYPOTHESIS `LeafQ` (no proof at a non-empty soft map: `+kern` walks `soft.gen`) | `comp_run_dirTNG` |
| `%1`, `%done` / `%pick` / `%next` (`+mede`)       | the same (`LeafQ`, and `MedeAllAt`: `+crash-need`'s `+soft-ask` not asked) | `comp_run_dirTNG` |
| `%2` indirect                                    | MISSING                                   | `comp_run_dirTNG` |
| `%2` direct, pure call dropped                   | MISSING                                   | `comp_run_dirTNG` (`crd_dropRT`) |
| `%2` direct, no memo key (`callee-need`), `sof` false, `%done` and other goals | MISSING | `comp_run_dirTNG` under `CallOkTNG` |
| `%2` direct, memo key an atom or a cell (`this+~`) | MISSING                                 | `comp_run_dirTNG` under `CallOkTNG` |
| `%2` direct through a ring (`rin`)               | MISSING                                   | `comp_run_dirTNG` (`CompRunDirectRingN.lean`) |
| `%2` direct, soft call, `%done` (`jump-op`, `soft-new %tail`, `soft-bond`) | `comp_run_softChain2` for the formula `[%0 1] [%1 f]` with no key only (`SoftCallOk`) | (a soft event) |
| `%2` direct, soft call, other goals (`+kerf`, `call-op`, `soft-new %call`) | MISSING | (a soft event) |
| `%3`, `%4`                                       | MISSING                                   | `comp_run_dirTNG` |
| `%5` (`collapse-lazy-atom`)                      | MISSING                                   | `comp_run_dirTNG` |
| `%6`, every form (`+leap`, `whole`, `this-only`, `soft-fork`, `fork`, `sect`, `past-fork`, `lazy-shut`, the simple form) | MISSING | `comp_run_dirTNG` |
| `%7`                                             | `comp_run_n7TS2` (every goal, the sub-runs may change the soft map) | `comp_run_dirTNG` |
| `%10`                                            | `crxts_softFree2` when both sub-runs are `SoftFree`, else MISSING | `comp_run_dirTNG` |
| `%11` atom tag, not kept (`hint-static` no)      | **`crxts_n11s_drop`** (K14; every goal, every soft map, from the link of `q`); in the induction `comp_run_softChain2` | `partH_n11s`, now at either `mono` |
| `%11` atom tag, kept (`%hse` / `%hsp`)           | **`crxts_n11s_kept`** (K14; from `SoundAt` and the link of `q` at its `%next` goal, `q` free to change the soft map); NOT in the induction (no S link of a non-`SoftFree` `q` under `%next`) | `partH_n11s_kept`, now at either `mono` |
| `%11` cell tag, not kept, clue `safe-nomm`       | **`crxts_n11d_drop`** (K14); in the induction `comp_run_softChain2` | `partH_n11d_nd`, now at either `mono` |
| `%11` cell tag, not kept, clue not safe          | **`crxts_n11d_drop`** (K14; from the links of `q` and of the clue, `+past`, `+copy`); not in the induction | `partH_n11d_nd`, now at either `mono` |
| `%11` cell tag, kept (`%hde` / `%hdp`, `toke`)   | MISSING (`cd_p7`, `cd_p4`, `cd_p1` are still stated on `CompRunAtXT`; the edit is the one made to `ck_p3`, `ck_p1`) | `partH_n11d_kept`, now at either `mono` |
| `%mean`, constant (`%hcp` / `%hce`)              | MISSING (`cm_*` still on `CompRunAtXT`)    | MISSING at `mono` `|` (`partH_mean_no` is at `&`; the pill takes the same branch at `|`) |
| `%mean`, deferred, `+sound` yes                  | MISSING                                   | MISSING (the model `runLCHR` at `mono` `|` is `none` there) |
| `%mean`, deferred, `+sound` no (`soft-new %mean` with `aux`, `soft-bond`) | MISSING (`comp_soft_new` holds at any `aux` and `comp_soft_bond` exists, the case that calls them does not) | (a soft event) |
| `%12` (`+kerf`, `%spy`)                          | MISSING (`+kerf` has no link at a non-empty soft map) | `partH_n12`, now at either `mono` |

State of the T column at `mono` `|` after K14: the tower `CompRunHint{Res,Leaf,Cons,Five,Ten,Six*}`
(written by `runhintr.py`) and the hint parts above are against `runLCHR env snd mo msup` with
`mo` a variable, one text for both values.  There is still no CLASS theorem at `mono` `|` with
hints: `comp_run_hintM` is at `XM`, and the direct call at `mono` `|` (`PartRTNR`,
`CompRunDirectRingN.lean`) is fixed at `runLCMR env false`, not yet at any `R`.

The helper arms under the S column, at ANY model soft map (state after track K15, 2026-12-04;
"link" is the pill's gate, cited by Hoon path, against the model's operation on `GenSf`):

| helper arm                         | link at any soft map                         | how it is stated once |
|------------------------------------|----------------------------------------------|-----------------------|
| `+has:by` on `soft.gen`            | **`crn_hasS`** (K15: any map, any block; it was "at the key just put") | generalized in place |
| `+soft-new`, every kind (`%call`, `%tail`, `%mean`) | `comp_soft_new` (it held at any `kin` and any map already; `snEntry_eq` gives the entry of kind `%call`) | as found |
| `+soft-bond`                       | `comp_soft_bond`                             | as found |
| `+soft-ask`                        | `sask_gate` (`CompSccLoopSoftCoerce.lean`: at a key of the map, or dropping; a missing key is `+jab:by`'s crash, never reached because `+kern` and `+crash-need` test `has` first) | as found |
| `+walk-lazy`                       | **`comp_walk_lazy_all`** (K15: any state type `σ` with its noun `N`, any walk that meets `WalkEqs`; `walkEqs_T`, `walkEqs_S`) | generalized in place |
| the gate of `+kern`                | **`kern_gate`**, **`kern_gate_all`** (K15: at any answer of `soft.gen`, `KernSoft`; the soft branch runs `+soft-ask`, arm `s6/comp/$/soft-ask`) | generalized in place; `KernSoft.out` is the old hypothesis, `kernSoft_S` the soft map |
| `+kern`                            | **`comp_kernS`** (`CompKernSoft.lean`, against `kernS`) | instance of `comp_kern_walk`, as is `comp_kern_all` |
| `+kerf`                            | **`comp_kerfS`** (`CompKernSoft.lean`, against `kerfS`) | instance of `comp_kerf_of`, as is `comp_kerf_all` |
| `+crash-need`                      | **`comp_crash_need`** (K15: at any answer of `soft.gen`, `KernSoft`; the soft branch is `+soft-ask`, for an immediate after `[%imm n r]`), **`comp_crashNeedS`** (`CompKernSoft.lean`, against `crashNeedS`) | generalized in place; the six callers pass `KernSoft.out` |
| `+mede`, `+collapse-lazy-atom`     | MISSING at a soft block (`md_loop`, `md_loopF`, `cla_gate` call `comp_crash_need` at `KernSoft.out`; `medeLS`, `collapseLazyAtomLS` have no link) | next: give those loops the `KernSoft` of each block, as `kern_gate_all` |
| `+soft-less`                       | MISSING (`sl_all` is at `x.NoSoft`: the identity) | next: `sl_all` over `sf` with `crn_hasS` |
| `+soft-fork`                       | MISSING at a soft map                         | |
| `+lazy-shut`                       | MISSING (`comp_lazy_shut` is at `x.NoSoft`); it is `+soft-less`, `+lazy-big` and `+kern`, so it follows from the row of `+soft-less` and `comp_kernS` | |

No case of `+run` was added to the S column by K15: the rows of the first table are as K14 left
them.  The `%0` / `%1` leaves at a soft map are still the hypothesis `LeafQ`.  CORRECTION to
the `%0` row above (K15, from the Hoon, lines 3889 to 3893): the case `%0` calls `+bomb`,
`+simple-next` and `+from` only, and `%1` under `%done` / `%pick` calls `+re`, `+emit`, `+bomb`
only; none of them reads `soft.gen` (`+kern` is not called there).  So those leaves need no
helper, only the existing proofs with the `NoSoft` binder dropped (`comp_run_n0_nextS` is that
for `%0` under `%next`).  The one leaf that reads `soft.gen` is `%1` under `%next` (`+mede`,
`+crash-need`): it needs the row of `+mede`. -/

/-! # The corpus's soft chains on the fixed soft model `runLCS2` (track K, README Gaps 19 (g), 21.20)

`comp_run_softChain` (`CompRunSoftChain.lean`) links the chains `[7 p1 .. [7 pk [2 [0 1] [1 f]
[~ b ~]]]]` against `runLCS`.  On track I's `runLCS2` the same chain is linked here when every
`%1` constant of each soft-free `pi` fits every node `+mede` walks at the soft map the run of the
rest left (`MedeAllAt`, so `+crash-need`'s `+soft-ask` is not asked there; the case where it is
asked needs the pill link of that branch, not done).

* `callLS_congr_q`: a direct call with a `safeFolFol` formula never runs `rq`;
* `runLCS2_softTail_eq`: on the soft tail call, `runLCS2` is `runLCS`;
* `crxts_congr`: the link depends on the model only at its state;
* `comp_run_n7TS2`: the `%7` link on `runLCS2` (the proof of `comp_run_n7TS`);
* `SoftChainOk2`: `SoftChainOk` with the result invariant on `runLCS2` and `MedeAllAt`;
* **`comp_run_softChain2`**: the chain in the soft shape `CompRunAtXTS (runLCS2 env snd msup)`;
* (K14) `MS`, `linkM_S`, `yOkM_S`: the soft shape as a run state of `CompRunSt.lean`;
  **`crxts_n11s_drop`**, **`crxts_n11s_kept`**, **`crxts_n11d_drop`**: three hint cases on
  `runLCS2`, each the instance at `MS` of the lemma that also gives the `CompRunAtXT` case. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-! ## The soft shape as a run state (`CompRunSt.lean`), and the hint cases on `runLCS2` -/

/-- The state of `CompRunAtXTS`: the `Gen` and the soft map, a rest whose `soft` is the noun of
the map, the rest with the noun of the final map. -/
abbrev MS : RunSt := ⟨GenSf (TreapMap mugF), fun s => s.g, fun s g => ⟨g, s.soft⟩,
  fun s x => x.soft = softMapNoun s.soft, fun s x => { x with soft := softMapNoun s.soft },
  fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem linkM_S {R : Nomm → CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {gs : GenSf (TreapMap mugF)} :
    LinkM MS R ctx X Y n goal region gs ↔ CompRunAtXTS R ctx X Y n goal region gs := Iff.rfl

theorem lift_S {α : Type} (n : CM (TreapMap mugF) α) : MS.lift n = liftS n := rfl

theorem yOkM_S {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkS X Y) : YOkM MS X Y :=
  ⟨h.refl, h.trans, h.pres, fun _ _ _ => rfl, fun _ hy => h.softY _ hy, fun _ hX => h.softX _ hX⟩

/-- **`%11` with an atom tag that is not `hint-static`, on `runLCS2`**, every goal, every soft
map: the link of `q` (`comp_run_n11s_ns` at `MS`). -/
theorem crxts_n11s_drop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm)
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {tag : Nat} (hs : hintStatic tag = false)
    (q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hq : CompRunAtXTS (runLCS2 env snd msup) ctx X Y q goal region gs) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11s tag q body) goal region gs :=
  comp_run_n11s_ns MS hs q body goal region gs (by simp only [runLCS2, hs, Bool.not_false, if_true]) hq

/-- **`%11` with a kept atom tag (`%bout`, `%xray`: `%hse` / `%hsp`) on `runLCS2`**, every goal,
every soft map, the run of `q` free to change the soft map: from `SoundAt` of `q` and the link of
`q` at the goal it gets (`comp_run_n11s_kept` at `MS`). -/
theorem crxts_n11s_kept (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x)
    {tag : Nat} (hst : hintStatic tag = true) (q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF)) (hs : SoundAt ctx snd q)
    (hq : ∀ nex0 g1 nex1 g2, simpleNextL goal gs.g = some (nex0, g1) → pastIfL snd nex0 q region g1 = some (nex1, g2) →
      CompRunAtXTS (runLCS2 env snd msup) ctx X Y q (CGoalL.next nex1.laz (jmp0 g2.bo)) region
        ⟨cfEmitG (ckEpil tag body nex1.th) g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11s tag q body) goal region gs :=
  comp_run_n11s_kept MS h7 snd hYr hst q body goal region gs
    (by simp only [runLCS2, hst, Bool.not_true, Bool.false_eq_true, if_false]; rfl) hs hq

/-- **`%11` with a cell tag that is not `hint-dynamic`, on `runLCS2`**, every goal, every soft
map, both sub-runs free to change the soft map: the link of `q`, and, when the clue `h` is not
`safe-nomm`, `+past` over `h`, the link of `h` and the `+copy` of its need
(`comp_run_n11d_nd` at `MS`). -/
theorem crxts_n11d_drop (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    {tag : Nat} (hdy : hintDynamic tag = false) (h q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF))
    (hq : CompRunAtXTS (runLCS2 env snd msup) ctx X Y q goal region gs)
    (hpa : safeNomm h = false → PastAt ctx env.cod h)
    (hh : safeNomm h = false → ∀ n1 (gs1 : GenSf (TreapMap mugF)) n2 g2,
      runLCS2 env snd msup q goal region gs = some (n1, gs1) → pastL env.cod n1 h region gs1.g = some (n2, g2) →
      CompRunAtXTS (runLCS2 env snd msup) ctx X Y h (CGoalL.next (Lazy.ofSure Sure.bunt) n2.th) region ⟨g2, gs1.soft⟩)
    (hcp : safeNomm h = false → ∀ n1 (gs1 : GenSf (TreapMap mugF)) n2 g2 n3 (gs3 : GenSf (TreapMap mugF)),
      runLCS2 env snd msup q goal region gs = some (n1, gs1) → pastL env.cod n1 h region gs1.g = some (n2, g2) →
      runLCS2 env snd msup h (CGoalL.next (Lazy.ofSure Sure.bunt) n2.th) region ⟨g2, gs1.soft⟩ = some (n3, gs3) →
      CopyH gs3.g.re n3.laz n2.laz) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11d tag h q body) goal region gs :=
  comp_run_n11d_nd MS h7 (yOkM_S hYk) hdy h q body goal region gs
    (by simp only [runLCS2, hdy, Bool.not_false, if_true]; rfl) hq hpa hh hcp

/-- **A direct call whose formula is `safeFolFol` never runs `rq`.** -/
theorem callLS_congr_q {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] (env : CallEnv)
    (rp rq rq' : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) (hq : safeFolFol q = true) :
    callLS env rp rq p q (some (b, key)) sup goal region = callLS env rp rq' p q (some (b, key)) sup goal region := by
  simp only [callLS, hq, if_true]

/-- **On the soft tail call `runLCS2` is `runLCS`**: `%0` is lifted in both, and the formula
`%1 f` is `safeFolFol`, never run. -/
theorem runLCS2_softTail_eq (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun)
    (b : Bell) (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)))
        goal region
      = runLCS env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) goal region := by
  have h0 : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n0 1)
      = runLCS env snd msup (Nomm.n0 1) := by
    funext g r; simp only [runLCS2, runLCS]
  simp only [runLCS2, runLCS, h0]
  exact callLS_congr_q env _ _ _ _ _ b Option.none msup goal region rfl

/-- The link depends on the model only at its state. -/
theorem crxts_congr {R R' : Nomm → CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {gs : GenSf (TreapMap mugF)} (he : R n goal region gs = R' n goal region gs)
    (h : CompRunAtXTS R ctx X Y n goal region gs) : CompRunAtXTS R' ctx X Y n goal region gs := by
  intro x mono sup hs hX
  obtain ⟨x', hy, hr⟩ := h x mono sup hs hX
  exact ⟨x', hy, by rw [hr, he]⟩

/-- **The `%7` link on `runLCS2`** (the proof of `comp_run_n7TS`). -/
theorem comp_run_n7TS2 {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (gs : GenSf (TreapMap mugF)) {Xq : GenRest → Noun → Noun → Prop}
    (hq : CompRunAtXTS (runLCS2 env snd (some p)) ctx Xq Y q goal region gs)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex gs1, runLCS2 env snd (some p) q goal region gs = some (nex, gs1) →
      CompRunAtXTS (runLCS2 env snd msup) ctx X Y p nex.goal region gs1) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n7 p q) goal region gs := by
  intro x mono sup hs hX
  obtain ⟨x1, hy1, h1⟩ := hq x mono (C (A 0) p.toNoun) hs (hXq x mono sup hX)
  simp only [crSubj, compCore] at h1
  simp only [Nomm.toNoun]
  rw [cr_disp_n7]
  cases e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd (some p) q goal region gs with
  | none =>
    rw [e] at h1
    refine ⟨x1, hy1, ?_⟩
    simp only [compCore]
    generalize comp.door = Dr at h1 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, runLCS2, e, bind, StateT.bind]
  | some r =>
    obtain ⟨nex, gs1⟩ := r
    rw [e] at h1
    obtain ⟨x2, hy2, h2⟩ := hp nex gs1 e { x1 with soft := softMapNoun gs1.soft } mono sup rfl
      (hYk.softX _ (hYk.pres hX hy1))
    refine ⟨x2, hYk.trans (hYk.softY _ hy1) hy2, ?_⟩
    simp only [crSubj, compCore] at h2 h1
    simp only [compCore]
    generalize comp.door = Dr at h1 h2 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, h2, runLCS2, e, bind, StateT.bind]

/-- **The chain on `runLCS2`**: `SoftChainOk` with, at each `%7`, the `GInv` of the goal the run
of `q` returns on `runLCS2` and `MedeAllAt` of the subject `p` at the soft map it leaves; and
(track K14) at any depth a `%11` whose atom tag is not `hint-static`, or whose cell tag is not
`hint-dynamic` with a `safe-nomm` clue (the two hints the pill drops without running anything). -/
def SoftChainOk2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (cod ctx : Noun) (E : GenRest → Prop)
    (region : List Nat) : Option Nomm → Nomm → Prop
  | msup, Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)) => SoftCallOk env cod ctx E msup f b
  | _, Nomm.n7 p q => SoftFree p = true ∧ SoftChainOk2 env snd cod ctx E region (some p) q ∧
      ∀ gs nex gs1, runLCS2 (S := CSet) (Map := TreapMap mugF) env snd (some p) q CGoalL.done region gs
        = some (nex, gs1) → GInv gs1.g nex.goal ∧ MedeAllAt gs1.soft p
  | msup, Nomm.n11s tag q _ => hintStatic tag = false ∧ SoftChainOk2 env snd cod ctx E region msup q
  | msup, Nomm.n11d tag h q _ => hintDynamic tag = false ∧ safeNomm h = true ∧
      SoftChainOk2 env snd cod ctx E region msup q
  | _, _ => False

/-- **The corpus's soft members on the fixed model**: a `SoftChainOk2` nomm under `%done` at every
soft map, against `runLCS2 env snd msup`, as `comp_run_softChain`. -/
theorem comp_run_softChain2 (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (hYS : ∀ msup, YOkS (XN E msup) Y)
    (L : ∀ sm : TreapMap mugF SoftCall,
      LeafQ (fun x => x.soft = softMapNoun sm) env ctx (XN E) (fun a c => Y a c ∧ c.soft = a.soft))
    (region : List Nat) :
    ∀ (n : Nomm) (msup : Option Nomm), SoftChainOk2 env snd cod ctx E region msup n →
      ∀ gs, CompRunAtXTS (runLCS2 env snd msup) ctx (XN E msup) Y n CGoalL.done region gs
  | Nomm.n7 p q, msup, ⟨hp, hq, hres⟩, gs => by
    have IH := comp_run_softChain2 h7 hcode env snd E Y hYS L region q (some p) hq
    exact comp_run_n7TS2 (hYS msup) env snd msup p q CGoalL.done region gs (IH gs)
      (fun x mono sup hX => ⟨hX.1, hX.2.1, rfl⟩)
      (fun nex gs1 e => crxts_softFree2 h7 hcode env snd (XN E) Y gs1 (fun ms => yOkQ_of_S (hYS ms) _)
        (fun ms p' x mono sup hX => ⟨hX.1, hX.2.1, rfl⟩) (L gs1.soft) p hp (hres gs nex gs1 e).2 msup region
        nex.goal (hres gs nex gs1 e).1)
  | Nomm.n11s tag q body, msup, ⟨hs, hq⟩, gs =>
    crxts_n11s_drop env snd msup hs q body CGoalL.done region gs
      (comp_run_softChain2 h7 hcode env snd E Y hYS L region q msup hq gs)
  | Nomm.n11d tag h q body, msup, ⟨hdy, hsafe, hq⟩, gs =>
    crxts_n11d_drop h7 env snd msup (hYS msup) hdy h q body CGoalL.done region gs
      (comp_run_softChain2 h7 hcode env snd E Y hYS L region q msup hq gs)
      (fun hf => by rw [hsafe] at hf; cases hf) (fun hf => by rw [hsafe] at hf; cases hf)
      (fun hf => by rw [hsafe] at hf; cases hf)
  | Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)), msup, hok, gs => by
    have h1 := comp_run_softChain h7 hcode env snd E Y hYS L region
      (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) msup hok gs
    exact crxts_congr (by rw [runLCS2_softTail_eq]) h1

end Compiler
end Formalization
