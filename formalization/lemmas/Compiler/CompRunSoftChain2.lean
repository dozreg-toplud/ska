import lemmas.Compiler.CompRunSoftChain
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
| `%11` atom tag, not kept (`hint-static` no)      | MISSING at the head of this track         | MISSING at `mono` `|` (`partH_n11s` is at `mono` `&`) |
| `%11` atom tag, kept (`%hse` / `%hsp`)           | MISSING                                   | MISSING (`partH_n11s_kept` at `&`) |
| `%11` cell tag, not kept, clue safe / unsafe     | MISSING                                   | MISSING (`partH_n11d_nd` at `&`) |
| `%11` cell tag, kept (`%hde` / `%hdp`, `toke`)   | MISSING                                   | MISSING (`partH_n11d_kept` at `&`) |
| `%mean`, constant (`%hcp` / `%hce`)              | MISSING                                   | MISSING (`partH_mean_no` at `&`) |
| `%mean`, deferred, `+sound` yes                  | MISSING                                   | MISSING (the model `runLCHR` at `mono` `|` is `none` there) |
| `%mean`, deferred, `+sound` no (`soft-new %mean` with `aux`, `soft-bond`) | MISSING | (a soft event) |
| `%12` (`+kerf`, `%spy`)                          | MISSING                                   | MISSING (`partH_n12` at `&`) |

What the S column rests on that is NOT proved anywhere: the pill links at a non-empty
`soft.gen` of `+kern` / `+kerf` (`kernS`, `kerfS`), of `+crash-need`'s `+soft-ask`, of
`+soft-fork`, `+soft-less`, `+lazy-shut` (`lazyShutS`), and of `+soft-new` of kind `%call`.
The `%0` / `%1` leaves at a soft map are the hypothesis `LeafQ`.  The final state of this
table, with the cases this track adds, is at the end of the header of this file. -/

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
* **`comp_run_softChain2`**: the chain in the soft shape `CompRunAtXTS (runLCS2 env snd msup)`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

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
of `q` returns on `runLCS2` and `MedeAllAt` of the subject `p` at the soft map it leaves. -/
def SoftChainOk2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (cod ctx : Noun) (E : GenRest → Prop)
    (region : List Nat) : Option Nomm → Nomm → Prop
  | msup, Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)) => SoftCallOk env cod ctx E msup f b
  | _, Nomm.n7 p q => SoftFree p = true ∧ SoftChainOk2 env snd cod ctx E region (some p) q ∧
      ∀ gs nex gs1, runLCS2 (S := CSet) (Map := TreapMap mugF) env snd (some p) q CGoalL.done region gs
        = some (nex, gs1) → GInv gs1.g nex.goal ∧ MedeAllAt gs1.soft p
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
  | Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)), msup, hok, gs => by
    have h1 := comp_run_softChain h7 hcode env snd E Y hYS L region
      (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) msup hok gs
    exact crxts_congr (by rw [runLCS2_softTail_eq]) h1

end Compiler
end Formalization
