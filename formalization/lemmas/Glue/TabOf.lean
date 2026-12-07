import lemmas.Glue.Instance17
import lemmas.Ska.TabModel
import lemmas.Ska.MsgKeptAbs
import lemmas.Ska.RunShapeCongr
import lemmas.Ska.CollapseRun

/-!
# `tabOf`: the final table of the SCC loop, on the pill's sets (track M, 2026-12-01)

`full17_inst T F ..` (`Glue/Instance17.lean`) is stated for every table `T : FinTab` that meets
`FinTabOK`.  Here is a DEFINED table: `tabOf`, the model `tabAt` of `Ska/TabModel.lean` at the
source `tabSrc L` read off a code table `L`:

| piece | here | the Hoon |
|---|---|---|
| the SCC of `b` | `sccL L b`: `+tap:in` of the set noun of `sccSet L.code b` | `~(tap in scc)`, 3630, 3654 |
| `kids` | `kidsT L b m`: `+tap:in` of the members of the SCC among `calls` of `m` | 3466 to 3469 |
| `order` | `dfsOrder` (`Ska/SccLoopDfs.lean`) of them | 3651 to 3672 |
| `done` | `doneT L b`: the SCC is `b` alone and `b` is not among its own `calls` | 3473 |
| the nomm of a member | `inlOf L (fun _ => false)`: `+inlined` with no hot jet | 3492 |
| `less.b` | the bell's sock | 3519, 3529 |
| the member compile | `cfgRealSS2`: `+run-shape`, `+laze-collapse` / `+laze-may`, `+bake-need-ord` in the sweeps; `runLCS2`, `+shape-collapse`, `+bake-need` on `%done` | 3525 to 3545 |
| `+sound` | `snP L` | `+sound-far` at depth 3 |
| the test `sof` of the final pass | `sofT L b`: `sofMask` (`sofTest` on the part of the table `b` reaches) at what the members read first thing after the sweeps (`cfgSof`) | 3976 to 3983 |
| a callee outside the SCC | the table at a bell below (`envBelow`) | 4621 to 4629, 4601 to 4604 |
| the start | no entry of `map-local`, no entry of `sure.cache` at the members (`St.empty`) | 3463; see below |

The table has no parameter (track W3; it had the fuel `cf` of `+inter2-collapse` in
`MemInfo.fuel`): the collapses of the member compiles run to their fixed point, as the Hoon does
(`shapeColT`, `lazeCollapseT`: `Ska/ShapeColTot.lean`, the loop at `fixFuel` of its own tree, which
answers on normal trees, `Compiler.shapeColT_some`).  Where a model's compile does not answer,
`compRealS2` reads `[%none ~]`, so a statement that links `tabOf` to the pill asks that it answers
(as the gates of tracks I and K do).  The fuel of the sweep loop is not a parameter either:
`loopFuel` is a fuel at which the loop answers when one exists, and every such fuel gives the same
(`compileSccIn_fuel`).

WHAT THE TABLE DOES NOT TAKE: the jets noun and `jets-hot`.  It is the table at `jets-hot = ~` (no
callee is a hot jet: `hot` of `+inlined` and `jet` of `+run-shape` are `|`), and it gives the model no
ring (`COLE = ~`).  The fields of `FinTabOK` are asked at `jets-hot = ~`.  That the needs do not
depend on the rings is checked on the compiler at 3 keys (`Ska/TabModelCheck.lean`) and not proved
here.

WHY `St.empty` IS THE START.  `member` reads `sure.cache` at the member itself (`was`, 3548) and at
its callees (`+callee-sure`).  An entry of `sure.cache` at a member is written by `member` only, and
`nary.cache` gets the whole SCC at the end of the same `+compile-scc-in` (3629); `%fast` empties
both or neither (9686 to 9689) and `%jets` deletes the same bells from both (9647 to 9653).  So
where the SCC misses in `nary.cache`, its members miss in `sure.cache`.  This is `hsuS` in the proof
of `calleeCompiled_scc` (`Compiler/CompSccOfAny.lean`), from K's invariant `AgreeIP`.  RUN ON THE
COMPILER: `tools/hoon/tabdump.py --hist`, two histories of compiles per table give the same
`nary.cache` needs, `sure.cache`, `inl.cache` and `%done` data at all 241 keys.

## What is proved here (all at the model; no statement of another file is changed)

* `tabOf_run`: the table's state at `b` is the loop on `b`'s SCC at the table below `b`
  (`tabAt_eq`), at ANY fuel where the loop answers.
* `tabAt_scc`: the members of one SCC have the same state.
* **`tabOf_agree`**: the clause `henv` of K's `SccLoopAt` / `SccLoopData` (`env` reads the model's
  final need and sure need at every member of the SCC) holds for `tabOf` BY DEFINITION, at the
  configuration `tabCfg L b` whose outside environment is the table's at the bells below.
* `tabOf_below`: that environment IS the table's at every bell below `b`.
* `tabOf_frame_of`: the fields `need`, `sure`, `pes` of `FrameTab` at `tabOf`, from the frame of
  the loop on one SCC (`tabAt_congr`).

`FrameTab.sof` AND THE MASK (M2, 2026-12-01).  Track M1 took the table's test to be `sofTest` on
the whole table and found `FrameTab.sof` false at it: the field asks `T.sof L' h b = T.sof L h b`
as functions, and at a `made` nomm that calls a bell the poke adds, `+sound-far` has no entry on `L`
and one on `L'` (the two `#guard`s on `madeW` in `Ska/TabModelCheck.lean`).  No compile of `b`
passes such an argument.  So the table's test of `b` is now masked to the bells `b` reaches (`sofT`:
`sofMask`; `envD` masks `need`, `sure`, `pure`, `cod` the same way), the model of the final pass
uses that test, and the check evaluates it (the compiler's data at every key, as before).  With the
mask the field holds AS STATED: `tabOf_frame_sof`.  `Glue/Instance17.lean` is not edited.

## Track M2 (2026-12-01)

* **`tabOf_sof`** (L2): the test of the environment of the final pass (`envSofT`) is `T.sof` at
  every callee of `b` (`CalleeOf`: a member of a loop SCC, or a bell below), on every argument.  From
  `tabOf_sureIn`: the two runs of `cfgSof` leave the same sure needs (`compileSccIn_sure_congr`; the
  sweeps do not read the test, `cfgT_sweeps`).
* `FinalStillT` (L1 at the table, a NAMED HYPOTHESIS): the final pass moves no entry.
  `finalStillT_of`: it follows from `Hyp.kidsOnly` on `%must` (`cfgT_kidsOnly`, from
  `Comp.runShape_congr`, given that the calls of the inlined nomm inside the SCC are `kids`) and the
  shape equation at the views of the state the sweeps left; the laws of the join are proved
  (`Comp.kept_self`, `Comp.kept_abs`).
* **`tabOf_views`**, `envFinT_at`: under L1 the views of `b`'s `%done` compile are `T.need` /
  `T.sure` at the members, and its environment is the table's at every callee.
* **`tabOf_fix`**: the field `fix` of `FinTabOK` at `tabOf` with `F := finT` (the model's
  final data, with the state's rings), from L1.
* **`tabOf_frame_sof`**: `FrameTab.sof` at `tabOf`.
NOT proved: L1 itself (its open part is `CollapseAgree`, `Ska/ShapeDone.lean`), that the table
answers, `CalleeOf` at the calls of the nomm of `+inlined`, and the hypothesis `hrun` of
`tabOf_frame_of` (the frame of `need`, `sure`, `pes`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## The pieces of the source -/

open Classical in
/-- The bell of a noun. -/
noncomputable def bellN (k : Noun) : Option Bell :=
  if h : ∃ b : Bell, TKey.enc b = k then some (Classical.choose h) else none

theorem bellN_toNoun (b : Bell) : bellN b.toNoun = some b := by
  have h : ∃ b' : Bell, TKey.enc b' = b.toNoun := ⟨b, rfl⟩
  unfold bellN
  rw [dif_pos h]
  exact congrArg some (TKey.enc_inj _ _ (Classical.choose_spec h))

/-- **`~(tap in scc)`** of the SCC of `b`. -/
noncomputable def sccL (L : LongB FinMap) (b : Bell) : List Noun := tapList (FinMap.setNoun (sccSet L.code b))

open Classical in
/-- The members of the SCC of `b` among `calls` of `m`: `(~(int in (~(gut by calls) m ~)) scc)`. -/
noncomputable def kidSet (L : LongB FinMap) (b m : Bell) : FinMap Bell Unit :=
  ⟨fun c => if InScc L.code b c ∧ callsP L m c = true then some () else none, by
    obtain ⟨l, hl⟩ := L.code.2
    refine ⟨l, fun k hk => hl k ?_⟩
    by_cases h : InScc L.code b k ∧ callsP L m k = true
    · obtain ⟨⟨⟨e, he⟩, -⟩, -⟩ := h
      intro h0
      have : FinMap.get L.code k = none := h0
      rw [this] at he; cases he
    · simp [h] at hk⟩

/-- **`kids`** of a member, as a list in `+tap:in` order. -/
noncomputable def kidsT (L : LongB FinMap) (b : Bell) (k : Noun) : List Noun :=
  match bellN k with
  | some m => tapList (FinMap.setNoun (kidSet L b m))
  | none => []

/-- **What the compile reads of a member**: the nomm of `+inlined` with no hot jet and `less`
(the field `fuel` is `0`: no model reads it since track W3).  (A bell with the sock `%void` crashes `member`, line 3490; the
model has `[0 0]` there.) -/
noncomputable def infoT (L : LongB FinMap) (k : Noun) : MemInfo :=
  match bellN k with
  | some ⟨Sock.mk cape data, fol⟩ =>
    ⟨(inlOf L (fun _ => false) ⟨Sock.mk cape data, fol⟩).getD (Nomm.n0 0), cape, data, 0⟩
  | _ => ⟨Nomm.n0 0, Cape.no, A 0, 0⟩

/-- What `+run-shape` reads beside the environment: no hot jet, the nomms of the table. -/
noncomputable def xT (L : LongB FinMap) : ShapeX := ⟨fun _ => false, realOf L.code⟩

/-- **The configuration of the loop on the SCC of `b`** at an environment: `cfgRealSS2`. -/
noncomputable def cfgT (L : LongB FinMap) (b : Bell) (e : Comp.CallEnv) : Cfg Noun NeedOrd :=
  cfgRealSS2 ⟨sccL L b, infoT L, e, lazeReal (xT L)⟩ (xT L) (snP L) (dfsOrder (kidsT L b) (sccL L b)) (kidsT L b)

/-- **`done`** (line 3473): the SCC is `b` alone and `b` does not call itself. -/
noncomputable def doneT (L : LongB FinMap) (b : Bell) : Bool := decide (sccL L b = [b.toNoun]) && !(callsP L b b)

open Classical in
/-- **A fuel at which the loop answers**, when there is one. -/
noncomputable def loopFuel (c : Cfg Noun NeedOrd) (done : Bool) : Nat :=
  if h : ∃ n, (compileSccIn c done n St.empty).isSome = true then Classical.choose h else 0

/-- The loop answers at `loopFuel` what it answers at any fuel. -/
theorem loopFuel_spec {c : Cfg Noun NeedOrd} {done : Bool} {n : Nat} {s : St Noun NeedOrd}
    (h : compileSccIn c done n St.empty = some s) : compileSccIn c done (loopFuel c done) St.empty = some s := by
  have hx : ∃ n, (compileSccIn c done n St.empty).isSome = true := ⟨n, by rw [h]; rfl⟩
  unfold loopFuel
  rw [dif_pos hx]
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (Classical.choose_spec hx)
  rw [hs', compileSccIn_fuel c done St.empty hs' h]

open Classical in
/-- `b` reaches `c` through `calls`. -/
noncomputable def reachB (L : LongB FinMap) (b c : Bell) : Bool := decide (Compiler.Reach L.code b c)

/-- **The test `sof` of the compiles of `b`**, at the callees' sure needs `sure`: `sofMask` on the
part of the table `b` reaches (`+sound-far` on the nomms of the code noun, as `snP`; `+hinted` on
its flags). -/
noncomputable def sofT (L : LongB FinMap) (b : Bell) (sure : Bell → NeedOrd) : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool :=
  sofMask (reachB L b) (Compiler.nommOf (codeNoun flagsOf L.code)) (Compiler.codeOf (codeNoun flagsOf L.code)) sure

/-- The environment of the first run of `cfgSof`: the test at the environment's sure needs. -/
noncomputable def env1 (L : LongB FinMap) (b : Bell) (env : Comp.CallEnv) : Comp.CallEnv :=
  { env with sof := sofT L b env.sure }

/-- The fuel of the first run of `cfgSof`. -/
noncomputable def fuel1 (L : LongB FinMap) (b : Bell) (env : Comp.CallEnv) : Nat :=
  loopFuel (cfgT L b (env1 L b env)) (doneT L b)

/-- **The configuration of the SCC of `b`**, with the test `sof` of the final pass. -/
noncomputable def tabCfg (L : LongB FinMap) (b : Bell) (env : Comp.CallEnv) : Cfg Noun NeedOrd :=
  cfgSof (sccL L b) (sofT L b) (cfgT L b) (doneT L b) (fuel1 L b env) env

open Classical in
/-- **The source of the table of `L`.**  `base` is the environment of the state's code noun with no
ring; `below b c`: `b` reaches `c` through `calls` and `c` does not reach `b`. -/
noncomputable def tabSrc (L : LongB FinMap) : TabSrc where
  cfg := tabCfg L
  done := doneT L
  fuel b env := loopFuel (tabCfg L b env) (doneT L b)
  base := envOf (codeNoun flagsOf L.code) (A 0) (fun _ => none) (fun _ => NeedOrd.none) (fun _ _ _ _ _ => false)
  below b c := decide (Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b)

/-- The rank: how many keys a bell reaches (P's `reachCnt`). -/
noncomputable def rkT (L : LongB FinMap) : Bell → Nat := reachCnt L.code (FinMap.supp L.code)

open Classical in
theorem tabSrc_rk (L : LongB FinMap) : (tabSrc L).Rk (rkT L) := by
  intro b c h
  have h' : Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b := of_decide_eq_true h
  refine reachCnt_lt _ h'.1 h'.2 ?_
  cases h'.1 with
  | refl => exact absurd (Compiler.Reach.refl b) h'.2
  | step he _ =>
    obtain ⟨e, he, -⟩ := he
    exact FinMap.mem_supp _ (by rw [show L.code.1 b = some e from he]; simp)

/-! ## The table -/

/-- The final state of the loop on the SCC of `b`. -/
noncomputable def tabSt (L : LongB FinMap) (b : Bell) : Option (St Noun NeedOrd) :=
  tabAt (tabSrc L) (rkT L) b

/-- The environment of the callees outside the SCC of `b`: the table at the bells below `b`. -/
noncomputable def tabEnv (L : LongB FinMap) (b : Bell) : Comp.CallEnv := envT (tabSrc L) (rkT L) b

/-- **The environment of the final pass on the SCC of `b`, outside the views**: the table below,
the test `sof` at what the members read first thing after the sweeps. -/
noncomputable def envSofT (L : LongB FinMap) (b : Bell) : Comp.CallEnv :=
  envSof (sccL L b) (sofT L b) (cfgT L b) (doneT L b) (fuel1 L b (tabEnv L b)) (tabEnv L b)

/-- **The environment of the `%done` compile of `b`**: the views it read at the members, the table
below, the test `sof` of the final pass. -/
noncomputable def envFinT (L : LongB FinMap) (b : Bell) : Option Comp.CallEnv :=
  ((tabSrc L).views (rkT L) b).map fun v => envView (envSofT L b) (sccL L b) v.1 v.2

/-- **The shape of `+shape-collapse` in the `%done` compile of `b`** (`[%none ~]` where the model
does not answer). -/
noncomputable def ordT (L : LongB FinMap) (b : Bell) : NeedOrd :=
  ((envFinT L b).bind fun envb =>
    match b.less with
    | Sock.mk cape _ => (inlOf L (fun _ => false) b).bind fun nm =>
        (Comp.runLCS2 (S := CSet) (Map := TreapMap mugF) envb (snP L) Option.none nm Comp.CGoalL.done []
          (Comp.GenSf.ofGen Comp.gen0)).bind fun r => Comp.shapeColT r.1.laz cape
    | Sock.void => Option.none).getD NeedOrd.none

/-- **THE TABLE**: the need of the `nary.cache` entry, the `sure.cache` entry, the test `sof` at
the table's sure needs, the shape and the pessimized need of the `%done` compile. -/
noncomputable def tabOf : FinTab where
  need L _ c := (tabSrc L).need (rkT L) c
  sure L _ c := (tabSrc L).sure (rkT L) c
  sof L _ b := sofT L b ((tabSrc L).sure (rkT L))
  ord L _ b := ordT L b
  pes L _ b := (tabSrc L).pes (rkT L) b

/-! ## The fixed point, on the pill's sets -/

/-- **The table's state at `b` is the loop on the SCC of `b` at the table below `b`**, at any
fuel where the loop answers. -/
theorem tabOf_run (L : LongB FinMap) (b : Bell) {n : Nat} {s : St Noun NeedOrd}
    (h : compileSccIn (tabCfg L b (tabEnv L b)) (doneT L b) n St.empty = some s) : tabSt L b = some s := by
  have e := tabAt_eq (tabSrc L) (tabSrc_rk L) b
  exact e.trans (loopFuel_spec h)

/-- Where the table has a state, it is the loop's at `loopFuel`. -/
theorem tabOf_run_iff (L : LongB FinMap) (b : Bell) :
    tabSt L b = compileSccIn (tabCfg L b (tabEnv L b)) (doneT L b)
      (loopFuel (tabCfg L b (tabEnv L b)) (doneT L b)) St.empty :=
  tabAt_eq (tabSrc L) (tabSrc_rk L) b

open Classical in
/-- **The environment below is the table**: at a bell `c` that `b` reaches and that does not reach
`b`, `tabEnv L b` reads the table's need and sure need. -/
theorem tabOf_below (L : LongB FinMap) (h : Noun) {b c : Bell} (hr : Compiler.Reach L.code b c)
    (hn : ¬ Compiler.Reach L.code c b) :
    (tabEnv L b).need c = tabOf.need L h c ∧ (tabEnv L b).sure c = tabOf.sure L h c :=
  envT_need (tabSrc L) (rkT L) b c (decide_eq_true ⟨hr, hn⟩)

/-! ## The members of one SCC -/

theorem inScc_iff {T : FinMap Bell (VarEntry FinMap)} {b b' : Bell} (h : InScc T b b') (c : Bell) :
    InScc T b' c ↔ InScc T b c :=
  ⟨fun hc => ⟨hc.1, h.2.1.trans hc.2.1, hc.2.2.trans h.2.2⟩,
   fun hc => ⟨hc.1, h.2.2.trans hc.2.1, hc.2.2.trans h.2.1⟩⟩

open Classical in
theorem sccSet_eq {T : FinMap Bell (VarEntry FinMap)} {b b' : Bell} (h : InScc T b b') : sccSet T b' = sccSet T b := by
  apply Subtype.ext
  funext c
  show (if InScc T b' c then some () else none) = (if InScc T b c then some () else none)
  by_cases hc : InScc T b c
  · rw [if_pos hc, if_pos ((inScc_iff h c).2 hc)]
  · rw [if_neg hc, if_neg fun h' => hc ((inScc_iff h c).1 h')]

open Classical in
theorem kidSet_eq {L : LongB FinMap} {b b' : Bell} (h : InScc L.code b b') (m : Bell) : kidSet L b' m = kidSet L b m := by
  apply Subtype.ext
  funext c
  show (if InScc L.code b' c ∧ callsP L m c = true then some () else none) =
    (if InScc L.code b c ∧ callsP L m c = true then some () else none)
  by_cases hc : InScc L.code b c ∧ callsP L m c = true
  · rw [if_pos hc, if_pos ⟨(inScc_iff h c).2 hc.1, hc.2⟩]
  · rw [if_neg hc, if_neg fun h' => hc ⟨(inScc_iff h c).1 h'.1, h'.2⟩]

/-- A member of the list `sccL L b` is a bell of the SCC of `b`. -/
theorem mem_sccL {L : LongB FinMap} {b b' : Bell} : b'.toNoun ∈ sccL L b ↔ InScc L.code b b' := by
  unfold sccL
  constructor
  · intro hm
    obtain ⟨c, hc, he⟩ := (FinMap.has_setNoun _ _).1 ((mem_tapList_set (FinMap.isSet_setNoun _) _).1 hm)
    have e : b' = c := TKey.enc_inj _ _ he
    subst e
    exact sccSet_get.1 hc
  · intro h
    exact (mem_tapList_set (FinMap.isSet_setNoun _) _).2 ((FinMap.has_setNoun _ _).2 ⟨b', sccSet_get.2 h, rfl⟩)

/-- A bell with a member in its SCC is in its own SCC (it is a key). -/
theorem inScc_self {T : FinMap Bell (VarEntry FinMap)} {b b' : Bell} (h : InScc T b b') : InScc T b b := by
  refine ⟨?_, Compiler.Reach.refl b, Compiler.Reach.refl b⟩
  cases h.2.1 with
  | refl => exact h.1
  | step he _ => obtain ⟨e, he, -⟩ := he; exact ⟨e, he⟩

open Classical in
/-- **The members of one SCC have the same source**: the same configuration at every environment,
the same `done`, the same bells below; so (track L4) the same list `sccL` and the same environment
`envSofT` of the final pass. -/
theorem tabSrc_scc (L : LongB FinMap) {b b' : Bell} (h : InScc L.code b b') :
    (tabSrc L).cfg b' = (tabSrc L).cfg b ∧ (tabSrc L).done b' = (tabSrc L).done b ∧
      (tabSrc L).fuel b' = (tabSrc L).fuel b ∧ (tabSrc L).below b' = (tabSrc L).below b ∧
      sccL L b' = sccL L b ∧ envSofT L b' = envSofT L b := by
  have hs : sccL L b' = sccL L b := by unfold sccL; rw [sccSet_eq h]
  have hk : kidsT L b' = kidsT L b := by
    funext k
    unfold kidsT
    cases bellN k with
    | none => rfl
    | some m => show tapList (FinMap.setNoun (kidSet L b' m)) = _; rw [kidSet_eq h m]
  have hc : cfgT L b' = cfgT L b := by funext e; unfold cfgT; rw [hs, hk]
  have hd : doneT L b' = doneT L b := by
    unfold doneT
    rw [hs]
    by_cases h1 : sccL L b = [b.toNoun]
    · have hm : b'.toNoun ∈ sccL L b := mem_sccL.2 h
      rw [h1] at hm
      obtain rfl : b' = b := TKey.enc_inj _ _ (List.mem_singleton.1 hm)
      rfl
    · have h2 : sccL L b ≠ [b'.toNoun] := by
        intro h2
        have hm : b.toNoun ∈ sccL L b := mem_sccL.2 (inScc_self h)
        rw [h2] at hm
        obtain rfl : b = b' := TKey.enc_inj _ _ (List.mem_singleton.1 hm)
        exact h1 h2
      simp [h1, h2]
  have hso : sofT L b' = sofT L b := by
    have hr : reachB L b' = reachB L b := by
      funext c
      exact decide_eq_decide.2 ⟨fun x => h.2.1.trans x, fun x => h.2.2.trans x⟩
    unfold sofT
    rw [hr]
  have hf1 : fuel1 L b' = fuel1 L b := by funext env; unfold fuel1 env1; rw [hc, hd, hso]
  have ht : tabCfg L b' = tabCfg L b := by funext env; unfold tabCfg; rw [hs, hc, hd, hf1, hso]
  have hb : (tabSrc L).below b' = (tabSrc L).below b := by
    funext c
    show decide (Compiler.Reach L.code b' c ∧ ¬ Compiler.Reach L.code c b') =
      decide (Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b)
    have : (Compiler.Reach L.code b' c ∧ ¬ Compiler.Reach L.code c b') ↔
        (Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b) :=
      ⟨fun x => ⟨h.2.1.trans x.1, fun y => x.2 (y.trans h.2.1)⟩,
       fun x => ⟨h.2.2.trans x.1, fun y => x.2 (y.trans h.2.2)⟩⟩
    simp only [this]
  have he : tabEnv L b' = tabEnv L b := by
    show envBelow (tabSrc L) b' (tabAt (tabSrc L) (rkT L)) = envBelow (tabSrc L) b (tabAt (tabSrc L) (rkT L))
    unfold envBelow
    rw [hb]
  refine ⟨ht, hd, ?_, hb, hs, ?_⟩
  · funext env
    show loopFuel (tabCfg L b' env) (doneT L b') = loopFuel (tabCfg L b env) (doneT L b)
    rw [ht, hd]
  · unfold envSofT
    rw [hs, hso, hc, hd, he, hf1]

/-- **The members of one SCC have the same state.** -/
theorem tabAt_scc (L : LongB FinMap) {b b' : Bell} (h : InScc L.code b b') : tabSt L b' = tabSt L b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := tabSrc_scc L h
  unfold tabSt
  rw [tabAt_eq (tabSrc L) (tabSrc_rk L) b', tabAt_eq (tabSrc L) (tabSrc_rk L) b]
  have he : envBelow (tabSrc L) b' (tabAt (tabSrc L) (rkT L)) =
      envBelow (tabSrc L) b (tabAt (tabSrc L) (rkT L)) := by
    unfold envBelow
    rw [h4]
  unfold sccRun
  rw [he, h1, h2, h3]

/-- **The clause `henv` of K's loop data holds for `tabOf` by definition**: where the loop on the
SCC of `b`, at the table below `b`, answers `s` (at any fuel), every member `b'` of that SCC reads in
the table the model's final need, and its final sure need. -/
theorem tabOf_agree (L : LongB FinMap) (h : Noun) (b : Bell) {n : Nat} {s : St Noun NeedOrd}
    (hs : compileSccIn (tabCfg L b (tabEnv L b)) (doneT L b) n St.empty = some s) (b' : Bell)
    (hb : b'.toNoun ∈ sccL L b) :
    tabOf.need L h b' = s.ml b'.toNoun ∧ ∀ v, s.sure b'.toNoun = some v → tabOf.sure L h b' = v := by
  have e : tabAt (tabSrc L) (rkT L) b' = some s := (tabAt_scc L (mem_sccL.1 hb)).trans (tabOf_run L b hs)
  refine ⟨?_, fun v hv => ?_⟩
  · show ((tabAt (tabSrc L) (rkT L) b').bind fun x => x.ml b'.toNoun) = _
    rw [e]; rfl
  · show (((tabAt (tabSrc L) (rkT L) b').bind fun x => x.sure b'.toNoun).getD NeedOrd.none) = v
    rw [e]; simp [hv]

/-! ## The frame of the table, reduced to the frame of one SCC's run -/

open Classical in
/-- **The table at the bells an old bell `b` reaches is kept from `L` to `L'`** (the fields `need`,
`sure` and `pes` of `FrameTab`) **when the loop on each of their SCCs is**: for every bell `c` that
`b` reaches, the loop on the SCC of `c` gives the same on the two tables, at environments that agree
at the bells below `c`.  (`tabAt_congr`.  What is left, the hypothesis `hrun`, is the congruence of
the member compile in the code table: Gaps 35 (d), F1 to F3.) -/
theorem tabOf_frame_of {L L' : LongB FinMap} (b : Bell)
    (hrun : ∀ c, Compiler.Reach L.code b c → ∀ run run' : Bell → Option (St Noun NeedOrd),
      (∀ x, (tabSrc L).below c x = true → run x = run' x) →
      sccRun (tabSrc L) c (envBelow (tabSrc L) c run) =
        sccRun (tabSrc L') c (envBelow (tabSrc L') c run'))
    (h : Noun) (c : Bell) (hc : Compiler.Reach L.code b c) :
    tabOf.need L' h c = tabOf.need L h c ∧ tabOf.sure L' h c = tabOf.sure L h c ∧
      tabOf.pes L' h c = tabOf.pes L h c := by
  have e : tabAt (tabSrc L) (rkT L) c = tabAt (tabSrc L') (rkT L') c :=
    tabAt_congr (tabSrc L) (tabSrc L') (tabSrc_rk L) (tabSrc_rk L')
      (fun x => Compiler.Reach L.code b x)
      (fun x y hx hy => hx.trans (of_decide_eq_true (p := Compiler.Reach L.code x y ∧ ¬ Compiler.Reach L.code y x) hy).1)
      hrun c hc
  refine ⟨?_, ?_, ?_⟩
  · show ((tabAt (tabSrc L') (rkT L') c).bind fun x => x.ml c.toNoun) = ((tabAt (tabSrc L) (rkT L) c).bind _)
    rw [e]
  · show (((tabAt (tabSrc L') (rkT L') c).bind fun x => x.sure c.toNoun).getD NeedOrd.none) =
      (((tabAt (tabSrc L) (rkT L) c).bind _).getD NeedOrd.none)
    rw [e]
  · show ((tabAt (tabSrc L') (rkT L') c).bind fun x => finPes x c.toNoun) = ((tabAt (tabSrc L) (rkT L) c).bind _)
    rw [e]

/-! ## L2: the test of the final pass is the table's (track M2) -/

open Classical in
/-- The `kids` of a member are members. -/
theorem mem_kidsT {L : LongB FinMap} {b : Bell} {m k : Noun} (hk : k ∈ kidsT L b m) : k ∈ sccL L b := by
  unfold kidsT at hk
  cases hm : bellN m with
  | none => rw [hm] at hk; cases hk
  | some m' =>
    rw [hm] at hk
    obtain ⟨c, hc, he⟩ := (FinMap.has_setNoun _ _).1 ((mem_tapList_set (FinMap.isSet_setNoun _) _).1 hk)
    have hc' : (if InScc L.code b c ∧ callsP L m' c = true then some () else none) = some () := hc
    have hi : InScc L.code b c := by
      by_cases h : InScc L.code b c ∧ callsP L m' c = true
      · exact h.1
      · rw [if_neg h] at hc'; cases hc'
    exact he ▸ mem_sccL.2 hi

/-- Every member is in the order of the sweeps. -/
theorem scc_sub_order (L : LongB FinMap) (b : Bell) (e : Comp.CallEnv) :
    ∀ k ∈ (cfgT L b e).scc, k ∈ (cfgT L b e).order :=
  dfsOrder_cover (kidsT L b) (sccL L b) (fun _ _ _ hk => mem_kidsT hk)

/-- **The sweeps do not read the test `sof` of the environment**: two environments that differ in
`sof` give configurations that agree on `%may` and `%must` (`+run-shape` has its own test). -/
theorem cfgT_sweeps (L : LongB FinMap) (b : Bell) (e : Comp.CallEnv)
    (f g : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) :
    CfgAgree (fun m => m ≠ Mode.done) (cfgT L b { e with sof := f }) (cfgT L b { e with sof := g }) where
  scc := rfl
  order := rfl
  none := rfl
  kids := fun _ _ => rfl
  msg := fun _ _ => rfl
  meet := rfl
  comp := fun k mode hm _ => by
    cases mode with
    | done => exact absurd rfl hm
    | must => rfl
    | may => rfl

/-- The first run of `cfgSof` on the SCC of `b`. -/
noncomputable def run1 (L : LongB FinMap) (b : Bell) : Option (St Noun NeedOrd) :=
  compileSccIn (cfgT L b (env1 L b (tabEnv L b))) (doneT L b) (fuel1 L b (tabEnv L b)) St.empty

theorem envSofT_eq (L : LongB FinMap) (b : Bell) :
    envSofT L b = { tabEnv L b with sof := sofT L b (sureIn (sccL L b) (tabEnv L b) (run1 L b)) } := rfl

theorem tabCfg_eq (L : LongB FinMap) (b : Bell) : tabCfg L b (tabEnv L b) = cfgT L b (envSofT L b) := rfl

/-- **The two runs of `cfgSof` leave the same sure needs at the members** (an SCC that goes through
the loop): what the first run finds the members to read first thing is the table's sure need. -/
theorem tabOf_sureIn (L : LongB FinMap) (h : Noun) (b : Bell) {s : St Noun NeedOrd}
    (hs : tabSt L b = some s) (hd : doneT L b = false) {c : Bell} (hc : c.toNoun ∈ sccL L b) :
    sureIn (sccL L b) (tabEnv L b) (run1 L b) c = tabOf.sure L h c := by
  have hs2 : compileSccIn (cfgT L b (envSofT L b)) false
      (loopFuel (tabCfg L b (tabEnv L b)) false) St.empty = some s := by
    have := hs
    rw [tabOf_run_iff, hd] at this
    exact this
  obtain ⟨⟨s1, h1⟩, hall⟩ := compileSccIn_sure_congr
    (cfgT_sweeps L b (tabEnv L b) (sofT L b (tabEnv L b).sure)
      (sofT L b (sureIn (sccL L b) (tabEnv L b) (run1 L b))))
    (by simp) (by simp) (scc_sub_order L b _) hs2
  have h1' : run1 L b = some s1 := by
    show compileSccIn (cfgT L b (env1 L b (tabEnv L b))) (doneT L b)
      (loopFuel (cfgT L b (env1 L b (tabEnv L b))) (doneT L b)) St.empty = some s1
    rw [hd]
    exact loopFuel_spec h1
  have hsu := hall _ s1 h1 c.toNoun
  have e : tabAt (tabSrc L) (rkT L) c = some s := (tabAt_scc L (mem_sccL.1 hc)).trans hs
  show (if c.toNoun ∈ sccL L b then ((run1 L b).bind fun x => x.sure c.toNoun).getD NeedOrd.none
      else (tabEnv L b).sure c) = ((tabAt (tabSrc L) (rkT L) c).bind fun x => x.sure c.toNoun).getD NeedOrd.none
  rw [if_pos hc, h1', e]
  show (s1.sure c.toNoun).getD NeedOrd.none = (s.sure c.toNoun).getD NeedOrd.none
  rw [hsu]

open Classical in
/-- A bell below `b` is not in the SCC of `b`. -/
theorem below_not_mem {L : LongB FinMap} {b c : Bell} (hc : (tabSrc L).below b c = true) :
    c.toNoun ∉ sccL L b := fun hm =>
  (of_decide_eq_true (p := Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b) hc).2 (mem_sccL.1 hm).2.2

/-- **Where a compile of `b` may call**: a member of the SCC of `b` when the SCC goes through the
loop, or a bell below `b`.  (Every direct call and every trap of the nomm of `+inlined` is one:
it is reached from `b` through `calls`, `reach_inl`, and is a key; a bell alone in its SCC that
does not call itself does not reach itself.  Not proved here: it is a fact on `+inlined` and the
table, not on the loop.) -/
def CalleeOf (L : LongB FinMap) (b c : Bell) : Prop :=
  (c.toNoun ∈ sccL L b ∧ doneT L b = false) ∨ (tabSrc L).below b c = true

/-- **L2 (`tabOf_sof`): the test of the final pass is `T.sof`** at every callee of `b`, on every
argument: the test `sof` of the environment of the final pass on the SCC of `b` (`envSofT`) is the
table's.  (The two differ only in the sure need they give the callee: at a member, what the first
run found against the table's, `tabOf_sureIn`; below, the table's by definition.) -/
theorem tabOf_sof (L : LongB FinMap) (h : Noun) (b : Bell) {s : St Noun NeedOrd}
    (hs : tabSt L b = some s) {c : Bell} (hc : CalleeOf L b c) (x p q : Nomm) (nd : NeedOrd) :
    (envSofT L b).sof x p q c nd = tabOf.sof L h b x p q c nd := by
  show sofT L b (sureIn (sccL L b) (tabEnv L b) (run1 L b)) x p q c nd =
    sofT L b ((tabSrc L).sure (rkT L)) x p q c nd
  refine sofMask_at _ _ _ ?_ x p q nd
  rcases hc with ⟨hm, hd⟩ | hb
  · exact tabOf_sureIn L h b hs hd hm
  · show (if c.toNoun ∈ sccL L b then _ else (tabEnv L b).sure c) = _
    rw [if_neg (below_not_mem hb)]
    exact (envT_need (tabSrc L) (rkT L) b c hb).2

/-! ## The frame of the test `sof` (the field `FrameTab.sof`, as stated in `Glue/Instance17.lean`) -/

open Classical in
/-- **`FrameTab.sof` at `tabOf`**, from the frame of the bells `b` reaches: where `b` reaches the
same bells on the two tables (`reach_frame`), and the nomms and flags of the code noun (the poke
only adds entries) and the table's sure needs (`FrameTab.sure`) are the same at those bells, the
table's test of `b` is the SAME FUNCTION on the two tables.  The field needs no restatement: the
test of the table is masked to what `b` reaches (`sofT`), as `envD` masks the rest of the
environment. -/
theorem tabOf_frame_sof {L L' : LongB FinMap} (h : Noun) (b : Bell)
    (hR : ∀ c, Compiler.Reach L'.code b c ↔ Compiler.Reach L.code b c)
    (hnom : ∀ c, Compiler.Reach L.code b c →
      Compiler.nommOf (codeNoun flagsOf L'.code) c = Compiler.nommOf (codeNoun flagsOf L.code) c)
    (hcod : ∀ c, Compiler.Reach L.code b c →
      Compiler.codeOf (codeNoun flagsOf L'.code) c = Compiler.codeOf (codeNoun flagsOf L.code) c)
    (hsure : ∀ c, Compiler.Reach L.code b c → tabOf.sure L' h c = tabOf.sure L h c) :
    tabOf.sof L' h b = tabOf.sof L h b := by
  have hr : reachB L' b = reachB L b := funext fun c => decide_eq_decide.2 (hR c)
  exact sofMask_congr hr (fun c hc => hnom c (of_decide_eq_true hc)) (fun c hc => hcod c (of_decide_eq_true hc))
    (fun c hc => hsure c (of_decide_eq_true hc))

/-! ## Under L1: the views of the final pass are the table, and the field `fix` (track M2) -/

/-- **L1 at the table: the final pass on the SCC of `b` moves no entry** (`FinalStill` at the
state the sweeps leave).  A NAMED HYPOTHESIS: it follows from `Hyp` of the configuration
(`final_member`), whose clause `shape` is the compiler's own debug assert; on the compiler the
assert `%shape-moved` (lines 3603 to 3610) is this statement, and it fired nowhere on the corpus
(`tools/hoon/tabdump.py`, the runs with `lib-assert.hoon`).  Track L8: a THEOREM at every SCC that
goes through the loop of a code table with the invariants of a reached state (`finalStillT_tab`,
`Glue/LeftModel.lean`). -/
def FinalStillT (L : LongB FinMap) (b : Bell) : Prop :=
  ∀ n sl, sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl →
    FinalStill (tabCfg L b (tabEnv L b)) sl

/-- **L1 at the table, from the two facts on the member compile that are open**: the `%must`
compile reads the views at the `kids` only (`hk`: F1, the congruence of `+run-shape` in its
environment, and that the calls of the nomm of `+inlined` inside the SCC are `kids`), and, at the
views of the state the sweeps left, the `%done` compile finds the `need-new` of the `%must` compile
(`hsh`: the compiler's assert `%shape-mismatch`, lines 3552 to 3561).  The two facts on the join are
proved for `+msg-need-ord-kept` (`Comp.kept_self`, `Comp.kept_abs`). -/
theorem finalStillT_of (L : LongB FinMap) (b : Bell)
    (hk : ∀ k ∈ sccL L b, ∀ vn vs vn' vs', (∀ x ∈ kidsT L b k, vn x = vn' x ∧ vs x = vs' x) →
      (tabCfg L b (tabEnv L b)).comp k Mode.must vn vs = (tabCfg L b (tabEnv L b)).comp k Mode.must vn' vs')
    (hsh : ∀ n sl, sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl → ∀ k ∈ sccL L b,
      ((tabCfg L b (tabEnv L b)).comp k Mode.done (viewN (fun _ => NeedOrd.none) sl)
          (viewS (tabCfg L b (tabEnv L b)) sl)).nn =
        ((tabCfg L b (tabEnv L b)).comp k Mode.must (viewN (fun _ => NeedOrd.none) sl)
          (viewS (tabCfg L b (tabEnv L b)) sl)).nn) : FinalStillT L b :=
  fun n sl h => finalStill_of (tabCfg L b (tabEnv L b)) h (scc_sub_order L b (envSofT L b))
    (fun _ k hk' => scc_sub_order L b (envSofT L b) k (mem_kidsT hk')) hk (hsh n sl h)
    (fun _ n => Comp.kept_self n _) (fun _ n p => Comp.kept_abs n p _)

/-- **`Hyp.kidsOnly` on `%must` for the configuration of the table** (F1, the half in `need` and
`sure`): the sweeps' compile of a member `k` reads the views at the `kids` of `k` only, where every
direct call and trap of the nomm of `+inlined` that is in the SCC is among those `kids` (`hin`: a
fact on `+inlined` and the table, not proved here).  From `Comp.runShape_congr`. -/
theorem cfgT_kidsOnly (L : LongB FinMap) (b : Bell) (e : Comp.CallEnv) (k : Noun)
    (hin : ∀ c : Bell, ((∃ key, (c, key) ∈ Comp.callInfos (infoT L k).nm) ∨ c ∈ Comp.trapBells (infoT L k).nm) →
      c.toNoun ∈ sccL L b → c.toNoun ∈ kidsT L b k)
    (vn vs vn' vs' : Noun → NeedOrd) (h : ∀ x ∈ kidsT L b k, vn x = vn' x ∧ vs x = vs' x) :
    (cfgT L b e).comp k Mode.must vn vs = (cfgT L b e).comp k Mode.must vn' vs' := by
  have hat : ∀ c : Bell, ((∃ key, (c, key) ∈ Comp.callInfos (infoT L k).nm) ∨ c ∈ Comp.trapBells (infoT L k).nm) →
      (envView e (sccL L b) vn vs).need c = (envView e (sccL L b) vn' vs').need c ∧
      (envView e (sccL L b) vn vs).sure c = (envView e (sccL L b) vn' vs').sure c := by
    intro c hc
    show (if c.toNoun ∈ sccL L b then some (vn c.toNoun) else e.need c) =
        (if c.toNoun ∈ sccL L b then some (vn' c.toNoun) else e.need c) ∧
      (if c.toNoun ∈ sccL L b then vs c.toNoun else e.sure c) = (if c.toNoun ∈ sccL L b then vs' c.toNoun else e.sure c)
    by_cases hm : c.toNoun ∈ sccL L b
    · obtain ⟨h1, h2⟩ := h _ (hin c hc hm)
      rw [if_pos hm, if_pos hm, if_pos hm, if_pos hm, h1, h2]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hm, if_neg hm, if_neg hm, if_neg hm]
      exact ⟨rfl, rfl⟩
  have hrun : Comp.runShape (S := CSet) (shapeEnvOf (xT L) (envView e (sccL L b) vn vs)) Option.none (infoT L k).nm =
      Comp.runShape (shapeEnvOf (xT L) (envView e (sccL L b) vn' vs')) Option.none (infoT L k).nm :=
    Comp.runShape_congr (shapeEnvOf (xT L) (envView e (sccL L b) vn vs)) (shapeEnvOf (xT L) (envView e (sccL L b) vn' vs'))
      (fun _ => True) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ _
      (fun i hi => ⟨trivial, hat i.1 (Or.inl ⟨i.2, hi⟩)⟩) (fun c hc => ⟨trivial, (hat c (Or.inr hc)).1⟩) Option.none
      fun _ h => by cases h
  show compRealS2 ⟨sccL L b, infoT L, e, lazeReal (xT L)⟩ (snP L) k Mode.must vn vs =
    compRealS2 ⟨sccL L b, infoT L, e, lazeReal (xT L)⟩ (snP L) k Mode.must vn' vs'
  simp only [compRealS2, sweepM, lazeReal, lazeRealG, hrun]

/-- **Under L1 the views of `b`'s `%done` compile are `T.need` / `T.sure` at the members** (an SCC
that goes through the loop). -/
theorem tabOf_views (L : LongB FinMap) (h : Noun) (b : Bell) (hL1 : FinalStillT L b)
    (hd : doneT L b = false) {s : St Noun NeedOrd} (hs : tabSt L b = some s) (hb : b.toNoun ∈ sccL L b) :
    ∃ vn vs, (tabSrc L).views (rkT L) b = some (vn, vs) ∧ ∀ c : Bell, c.toNoun ∈ sccL L b →
      some (vn c.toNoun) = tabOf.need L h c ∧ vs c.toNoun = tabOf.sure L h c := by
  have hrun : compileSccIn (tabCfg L b (tabEnv L b)) false
      (loopFuel (tabCfg L b (tabEnv L b)) false) St.empty = some s := by
    have := hs
    rw [tabOf_run_iff, hd] at this
    exact this
  rw [compileSccIn_sweeps, Option.map_eq_some_iff] at hrun
  obtain ⟨sl, hsl, rfl⟩ := hrun
  have hF := hL1 _ sl hsl
  have hent := sweepsOf_entries (tabCfg L b (tabEnv L b)) hsl (scc_sub_order L b (envSofT L b))
  obtain ⟨f1, f2, f3⟩ := final_still _ sl hF (fun k hk => (hent k hk).2)
  refine ⟨viewN (fun _ => NeedOrd.none) sl, viewS (tabCfg L b (tabEnv L b)) sl, ?_, fun c hc => ?_⟩
  · show ((tabAt (tabSrc L) (rkT L) b).bind fun x => (x.rd b.toNoun).map fun r => (r.1, r.2.1)) = _
    rw [show tabAt (tabSrc L) (rkT L) b = some (final (tabCfg L b (tabEnv L b)) true sl) from hs,
      Option.bind_some, (f3 b.toNoun hb).1]
    rfl
  · have e : tabAt (tabSrc L) (rkT L) c = some (final (tabCfg L b (tabEnv L b)) true sl) :=
      (tabAt_scc L (mem_sccL.1 hc)).trans hs
    obtain ⟨p, hp, -⟩ := hF c.toNoun hc
    constructor
    · show some ((sl.ml c.toNoun).getD NeedOrd.none) = ((tabAt (tabSrc L) (rkT L) c).bind fun x => x.ml c.toNoun)
      rw [e, Option.bind_some, f1, hp]
      rfl
    · show (sl.sure c.toNoun).getD NeedOrd.none =
        ((tabAt (tabSrc L) (rkT L) c).bind fun x => x.sure c.toNoun).getD NeedOrd.none
      rw [e, Option.bind_some, f2]

/-- **The environment of `b`'s `%done` compile is the table's at every callee of `b`**, under L1
WHERE THE SCC GOES THROUGH THE LOOP: the need, the sure need and the test `sof`; its `pure` and
`cod` are the code noun's.  L1 (`FinalStillT`) speaks of the state the sweeps leave, and at a bell
alone in its SCC with no self call (`doneT`) the table runs no sweep: `tabRun` is `sccRun`, which is
`compileSccIn (cfg b env) (doneT L b) ..`, and at `done = true` that is `final c false St.empty`
(the path `done` of `+compile-scc-in`, line 3473).  There the members have no callee inside the SCC
(`CalleeOf`), so nothing is asked of the views and L1 is not needed (track N11, 2026-12-04; N7's
4.2: until then the hypothesis was asked at every bell, and was the leaf `still` of the gate
record). -/
theorem envFinT_at (L : LongB FinMap) (h : Noun) (b : Bell) {s : St Noun NeedOrd}
    (hs : tabSt L b = some s) (hb : b.toNoun ∈ sccL L b) (hL1 : doneT L b = false → FinalStillT L b) :
    ∃ e, envFinT L b = some e ∧ e.pure = (tabEnv L b).pure ∧ e.cod = (tabEnv L b).cod ∧
      ∀ c, CalleeOf L b c → e.need c = tabOf.need L h c ∧ e.sure c = tabOf.sure L h c ∧
        ∀ x p q nd, e.sof x p q c nd = tabOf.sof L h b x p q c nd := by
  -- at a bell below, whatever the views
  have hbel : ∀ (vn vs : Noun → NeedOrd) (c : Bell), (tabSrc L).below b c = true →
      (envView (envSofT L b) (sccL L b) vn vs).need c = tabOf.need L h c ∧
      (envView (envSofT L b) (sccL L b) vn vs).sure c = tabOf.sure L h c := by
    intro vn vs c hc
    have hn := below_not_mem hc
    have e := envT_need (tabSrc L) (rkT L) b c hc
    constructor
    · show (if c.toNoun ∈ sccL L b then some (vn c.toNoun) else (tabEnv L b).need c) = _
      rw [if_neg hn]; exact e.1
    · show (if c.toNoun ∈ sccL L b then vs c.toNoun else (tabEnv L b).sure c) = _
      rw [if_neg hn]; exact e.2
  cases hd : doneT L b with
  | false =>
    obtain ⟨vn, vs, hv, hm⟩ := tabOf_views L h b (hL1 hd) hd hs hb
    refine ⟨envView (envSofT L b) (sccL L b) vn vs, by unfold envFinT; rw [hv]; rfl, rfl, rfl, fun c hc => ?_⟩
    refine ⟨?_, ?_, fun x p q nd => tabOf_sof L h b hs hc x p q nd⟩
    · rcases hc with ⟨hc, -⟩ | hc
      · show (if c.toNoun ∈ sccL L b then some (vn c.toNoun) else (tabEnv L b).need c) = _
        rw [if_pos hc]; exact (hm c hc).1
      · exact (hbel vn vs c hc).1
    · rcases hc with ⟨hc, -⟩ | hc
      · show (if c.toNoun ∈ sccL L b then vs c.toNoun else (tabEnv L b).sure c) = _
        rw [if_pos hc]; exact (hm c hc).2
      · exact (hbel vn vs c hc).2
  | true =>
    have hrun : compileSccIn (tabCfg L b (tabEnv L b)) true
        (loopFuel (tabCfg L b (tabEnv L b)) true) St.empty = some s := by
      have := hs
      rw [tabOf_run_iff, hd] at this
      exact this
    have hfin : s = final (tabCfg L b (tabEnv L b)) false St.empty := by
      simp only [compileSccIn, if_true, Option.some.injEq] at hrun
      exact hrun.symm
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1
      (final_rd (tabCfg L b (tabEnv L b)) false St.empty (b := b.toNoun) hb)
    have hv : (tabSrc L).views (rkT L) b = some (r.1, r.2.1) := by
      show ((tabAt (tabSrc L) (rkT L) b).bind fun x => (x.rd b.toNoun).map fun r => (r.1, r.2.1)) = _
      rw [show tabAt (tabSrc L) (rkT L) b = some s from hs, hfin, Option.bind_some, hr]
      rfl
    refine ⟨envView (envSofT L b) (sccL L b) r.1 r.2.1, by unfold envFinT; rw [hv]; rfl, rfl, rfl, fun c hc => ?_⟩
    rcases hc with ⟨-, hc⟩ | hc
    · rw [hd] at hc; cases hc
    · exact ⟨(hbel _ _ c hc).1, (hbel _ _ c hc).2, fun x p q nd => tabOf_sof L h b hs (Or.inr hc) x p q nd⟩

/-- **The table at a bell alone in its SCC with no self call (`doneT`), unfolded** (track N11,
2026-12-04; N6's note 1, N7's 4.2).  There `tabRun` is `sccRun` at `done = true`, which is the
final pass alone from the empty state (`compileSccIn c true = some (final c false St.empty)`, the
path `done` of `+compile-scc-in`, line 3473): ONE `%done` compile of `b`, at the views of the empty
state (`[%none ~]` at the member).  So
* the table ALWAYS has a state at `b` (`tabSt`), and `envFinT` is the environment below with those
  views;
* the table's need and sure need of `b` are the `need-new` and `sur` of the model's `%done` compile
  `memDoneMS2` at that environment (NO RING: `tabSrc.base`), and `[%none ~]` both where that
  compile does not answer (`compRealS2` reads a failed compile so).
"The table has a state at `b`" therefore says nothing of the compile: what the leaf `ans` of the
gate record asks beyond this lemma is that the compile ANSWERS, at the rings of `call.cole`, with
the same need and sure need, and that the finisher answers. -/
theorem tabOf_done (L : LongB FinMap) (h : Noun) {b : Bell} (hd : doneT L b = true) :
    tabSt L b = some (final (tabCfg L b (tabEnv L b)) false St.empty) ∧
    envFinT L b = some (envView (envSofT L b) (sccL L b) (fun _ => NeedOrd.none) (fun _ => NeedOrd.none)) ∧
    tabOf.need L h b = some ((memDoneMS2 (envView (envSofT L b) (sccL L b) (fun _ => NeedOrd.none)
        (fun _ => NeedOrd.none)) (snP L) (infoT L b.toNoun)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn ∧
    tabOf.sure L h b = ((memDoneMS2 (envView (envSofT L b) (sccL L b) (fun _ => NeedOrd.none)
        (fun _ => NeedOrd.none)) (snP L) (infoT L b.toNoun)).getD ⟨NeedOrd.none, NeedOrd.none⟩).sur := by
  have hscc : sccL L b = [b.toNoun] := by
    have hd' := hd
    unfold doneT at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    exact hd'.1
  have hst : tabSt L b = some (final (tabCfg L b (tabEnv L b)) false St.empty) := by
    rw [tabOf_run_iff, hd]
    simp only [compileSccIn, if_true]
  have hfin : final (tabCfg L b (tabEnv L b)) false St.empty =
      (member (tabCfg L b (tabEnv L b)) (fun _ => NeedOrd.none) b.toNoun Mode.done false St.empty).2 := by
    show ((sccL L b).foldl (fun st k => (member (tabCfg L b (tabEnv L b)) (fun _ => NeedOrd.none) k Mode.done false st).2)
      St.empty) = _
    rw [hscc]
    rfl
  have hat : tabAt (tabSrc L) (rkT L) b = some
      (member (tabCfg L b (tabEnv L b)) (fun _ => NeedOrd.none) b.toNoun Mode.done false St.empty).2 :=
    hst.trans (congrArg some hfin)
  refine ⟨hst, ?_, ?_, ?_⟩
  · show (((tabAt (tabSrc L) (rkT L) b).bind fun x => (x.rd b.toNoun).map fun r => (r.1, r.2.1)).map
      fun v => envView (envSofT L b) (sccL L b) v.1 v.2) = _
    rw [hat, Option.bind_some, member_rd, upd_same]
    rfl
  · show ((tabAt (tabSrc L) (rkT L) b).bind fun x => x.ml b.toNoun) = _
    rw [hat, Option.bind_some]
    simp only [member, St.empty, upd_same]
    rfl
  · show ((tabAt (tabSrc L) (rkT L) b).bind fun x => x.sure b.toNoun).getD NeedOrd.none = _
    rw [hat, Option.bind_some]
    simp only [member, St.empty, upd_same, keptSur_false, Option.getD_some]
    rfl

/-- **The data of the model's final pass** (track I's `FinData`, the `F` of `FinTabOK`): the
environment of the `%done` compile (`envFinT`) with the state's rings, the nomm of `+inlined`, the
shape `ordT` and the table's pessimized need. -/
def finT : FinData := fun st b env nm ord pes =>
  ∃ e, envFinT st.long b = some e ∧ env = { e with ring := ringOf (coleP st.jets) } ∧
    inlP st.long st.jets st.hot b = some nm ∧ ord = ordT st.long b ∧ pes = tabOf.pes st.long st.hot b

/-! ## `+sound` of the run and of `+run-shape` read one code table (track M3) -/

/-- **The nomm `nommOf` reads off the noun of `code.long-ska` is the entry's nomm**: `ShapeEnv.cod`
of the sweeps (`xT L`: `realOf L.code`) and the code table `snP L` asks (`sfSnd` on `codeNoun`,
through `Compiler.nommOf`) are one function. -/
theorem nommOf_codeNoun (fl : Flags) (code : FinMap Bell (VarEntry FinMap)) :
    Compiler.nommOf (codeNoun fl code) = realOf code := by
  funext b
  have hg := codeNoun_getF fl code b
  show _ = (code.get b).map (·.nomm)
  cases e : code.get b with
  | none =>
    rw [e] at hg
    cases h : Compiler.nommOf (codeNoun fl code) b with
    | none => rfl
    | some m =>
      obtain ⟨V, hV, -⟩ := Compiler.nommOf_entry h
      rw [show b.toNoun = TKey.enc b from rfl, hg] at hV
      cases hV
  | some en =>
    rw [e] at hg
    have h2 : slot? 2 (C en.nomm.toNoun (fl code b)) = some en.nomm.toNoun := by simp [nock_exec]
    exact Compiler.nommOf_eq hg h2

/-- `+sound` as the run asks it (`snP L`) is `+sound` as `+run-shape` asks it (`soundS` at the
`ShapeEnv` of the sweeps, `xT L`), a crash read as `|`. -/
theorem snP_soundS (L : LongB FinMap) (env : Comp.CallEnv) (nom : Nomm) (ned : NeedOrd) :
    snP L nom ned = (Comp.soundS (shapeEnvOf (xT L) env) nom ned).getD false := by
  show (Comp.soundFar (Compiler.nommOf (codeNoun flagsOf L.code)) 3 nom ned).getD false = _
  rw [nommOf_codeNoun]
  rfl

/-- **THE MASK changes nothing where the bell's compiles ask** (model level): the table's test
`sofT L b` is the unmasked test (`sofTest` with `snP L` and the flags of the whole code noun) at
every argument whose direct calls `b` reaches: the nomm `m` that `+sound` is asked about, the two
formulas of the call, and the callee.  `hcl`: what `b` reaches is closed under the direct calls of
the nomms of the code table (the `calls` of an entry hold the direct calls of its nomm). -/
theorem sofT_eq (L : LongB FinMap) (b : Bell) (sure : Bell → NeedOrd)
    (hcl : ∀ c n, reachB L b c = true → Compiler.nommOf (codeNoun flagsOf L.code) c = some n →
      ∀ c' ∈ Comp.callBells n, reachB L b c' = true) {m p q : Nomm} {c : Bell}
    (hm : ∀ c ∈ Comp.callBells m, reachB L b c = true) (hp : ∀ c ∈ Comp.callBells p, reachB L b c = true)
    (hq : ∀ c ∈ Comp.callBells q, reachB L b c = true) (hc : reachB L b c = true) (nd : NeedOrd) :
    sofT L b sure m p q c nd = sofTest (snP L) (Compiler.codeOf (codeNoun flagsOf L.code)) sure m p q c nd :=
  sofMask_eq _ _ _ sure hcl hm hp hq hc nd

/-! ## The two facts on `+inlined` (track M5)

`+inlined` (lines 3312 to 3401) puts, in place of a direct call `[%2 p q [~ c ~]]` whose callee `c`
is alone in its SCC, the inlined nomm of `c`.  So a direct call (or the trap of a `%mean`) of the
inlined nomm of `b` is one of the nomm of `b`, or one of the nomm of a bell reached from `b`
through a chain of such callees (`InlCh`), and every bell of that chain other than `b` is BELOW `b`
(`inlCh_below`: a callee alone in its SCC that reaches `b` back is `b`).  From it (`inl_calls`):
(a) every direct call and trap of the inlined nomm of `b` is a callee of `b` in the table's sense
(`calleeOf_inl`: a member of the SCC of `b`, which then goes through the loop, or a bell below `b`),
and has a code entry; (b) those inside the SCC of a member are among `calls` of that member, its
`kids` (`inl_kids`). -/

/-- **`TrapCalls`** (a named hypothesis until track N8; now a clause of the poke invariant,
`trapCalls_of_sites`): the bell of the trap of every `%mean` of an entry is among
the entry's `calls`.  (`+fol-loop` finds that bell by scanning the call `[%2 [%0 1] %0 2]` of the
trap, line 2718, READ: a call of the scan, registered as any other.  The invariant `InfoCalls` of
the poke track says it of the `%2` infos only.) -/
def TrapCalls (T : FinMap Bell (VarEntry FinMap)) : Prop :=
  ∀ b e, FinMap.get T b = some e → ∀ c ∈ Comp.trapBells e.nomm, FinMap.get e.calls c = some ()

/-- The trap bells of a nomm are among its site bells (`Bake.siteBells`). -/
theorem trapBells_sub_sites : ∀ (n : Nomm) (c : Bell), c ∈ Comp.trapBells n → c ∈ siteBells n := by
  intro n
  induction n with
  | n0 _ | n1 _ => intro c h; simp [Comp.trapBells] at h
  | n3 p ih | n4 p ih | n11s _ p _ ih =>
    intro c h
    simp only [Comp.trapBells, siteBells] at h ⊢
    exact ih c h
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq
      | n12 p q ihp ihq =>
    intro c h
    simp only [Comp.trapBells, siteBells, List.mem_append] at h ⊢
    exact h.imp (ihp c) (ihq c)
  | n2 p q info ihp ihq =>
    intro c h
    simp only [Comp.trapBells, siteBells, List.mem_append] at h ⊢
    exact Or.inl (h.imp (ihp c) (ihq c))
  | n6 p q r ihp ihq ihr =>
    intro c h
    simp only [Comp.trapBells, siteBells, List.mem_append] at h ⊢
    exact h.imp (fun h => h.imp (ihp c) (ihq c)) (ihr c)
  | mean p b q _ _ ihp ihq =>
    intro c h
    simp only [Comp.trapBells, siteBells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (ihp c h))
    · exact Or.inr (ihq c h)

/-- **`TrapCalls` is a clause of the poke invariant** (track N8): it follows from `SiteCalls`
(`PGood4.sites`, kept by `siteCalls_addCode`). -/
theorem trapCalls_of_sites {T : FinMap Bell (VarEntry FinMap)} (h : SiteCalls T) : TrapCalls T :=
  fun b e hb c hc => h b e hb c (trapBells_sub_sites _ c hc)

/-- A chain of callees that `+inlined` enters: each is a direct callee of the nomm of the one
before, alone in its SCC. -/
inductive InlCh (L : LongB FinMap) : Bell → Bell → Prop
  | refl (b : Bell) : InlCh L b b
  | step {b b' : Bell} {c : Bell × Option Noun} {e : VarEntry FinMap} : FinMap.get L.code b = some e →
      c ∈ Comp.callInfos e.nomm → singleP L c.1 = true → InlCh L c.1 b' → InlCh L b b'

/-- What the walk of `+inlined` takes from the callee of one of the calls `l` it replaces. -/
def InlVia (single : Bell → Bool) (go : Bell → Option Nomm) (l : List (Bell × Option Noun)) (P : Nomm → Prop) : Prop :=
  ∃ c0 ∈ l, single c0.1 = true ∧ ∃ m0, go c0.1 = some m0 ∧ P m0

theorem InlVia.or_mono {single : Bell → Bool} {go : Bell → Option Nomm} {l l' : List (Bell × Option Noun)}
    {P : Nomm → Prop} {A A' : Prop} (hA : A → A') (hl : ∀ x ∈ l, x ∈ l') (h : A ∨ InlVia single go l P) :
    A' ∨ InlVia single go l' P :=
  h.imp hA fun ⟨c0, h0, hs, m0, hg, hp⟩ => ⟨c0, hl c0 h0, hs, m0, hg, hp⟩

/-- A case of `inlWalk_from` with two parts. -/
local macro "inlf_bin " ihp:ident ihq:ident : tactic => `(tactic| (
    intro m h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, hm⟩ := h
    subst hm
    refine ⟨fun c hc => ?_, fun t ht => ?_⟩
    · simp only [Comp.callInfos, List.mem_append] at hc
      rcases hc with hc | hc
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          (($ihp a ha).1 c hc)
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          (($ihq d hd).1 c hc)
    · simp only [Comp.trapBells, List.mem_append] at ht
      rcases ht with ht | ht
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          (($ihp a ha).2 t ht)
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          (($ihq d hd).2 t ht)))

/-- A case with one part. -/
local macro "inlf_un " ihp:ident : tactic => `(tactic| (
    intro m h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, hm⟩ := h
    subst hm
    refine ⟨fun c hc => ?_, fun t ht => ?_⟩
    · simp only [Comp.callInfos] at hc
      exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
        (($ihp a ha).1 c hc)
    · simp only [Comp.trapBells] at ht
      exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
        (($ihp a ha).2 t ht)))

/-- **The direct calls and the traps of what the walk of `+inlined` gives**: those of the nomm, and
those of the nomms it puts in place of a call whose callee is alone in its SCC.  (`inlWalk_calls` of
`Glue/Instance17.lean` is the first half without `single`; that file is not this track's to edit.) -/
theorem inlWalk_from {calls : Bell → Bell → Bool} {hot single : Bell → Bool} {go : Bell → Option Nomm} :
    ∀ (nm m : Nomm), inlWalk calls hot single go nm = some m →
      (∀ c ∈ Comp.callInfos m, c ∈ Comp.callInfos nm ∨
        InlVia single go (Comp.callInfos nm) (fun m0 => c ∈ Comp.callInfos m0)) ∧
      (∀ t ∈ Comp.trapBells m, t ∈ Comp.trapBells nm ∨
        InlVia single go (Comp.callInfos nm) (fun m0 => t ∈ Comp.trapBells m0)) := by
  intro nm
  induction nm with
  | n0 _ =>
    intro m h; simp only [inlWalk, Option.some.injEq] at h; subst h
    exact ⟨fun c hc => by simp [Comp.callInfos] at hc, fun t ht => by simp [Comp.trapBells] at ht⟩
  | n1 _ =>
    intro m h; simp only [inlWalk, Option.some.injEq] at h; subst h
    exact ⟨fun c hc => by simp [Comp.callInfos] at hc, fun t ht => by simp [Comp.trapBells] at ht⟩
  | n3 p ihp => inlf_un ihp
  | n4 p ihp => inlf_un ihp
  | n11s _ q _ ihq => inlf_un ihq
  | cons p q ihp ihq => inlf_bin ihp ihq
  | n5 p q ihp ihq => inlf_bin ihp ihq
  | n7 p q ihp ihq => inlf_bin ihp ihq
  | n10 _ p q ihp ihq => inlf_bin ihp ihq
  | n11d _ p q _ ihp ihq => inlf_bin ihp ihq
  | n12 p q ihp ihq => inlf_bin ihp ihq
  | mean p tb q _ _ ihp ihq =>
    intro m h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, hm⟩ := h
    subst hm
    refine ⟨fun c hc => ?_, fun t ht => ?_⟩
    · simp only [Comp.callInfos, List.mem_append] at hc
      rcases hc with hc | hc
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihp a ha).1 c hc)
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihq d hd).1 c hc)
    · simp only [Comp.trapBells, List.mem_cons, List.mem_append] at ht
      rcases ht with ht | ht | ht
      · exact Or.inl (by simp [Comp.trapBells, ht])
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihp a ha).2 t ht)
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihq d hd).2 t ht)
  | n6 p q r ihp ihq ihr =>
    intro m h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    refine ⟨fun c hc => ?_, fun t ht => ?_⟩
    · simp only [Comp.callInfos, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihp a ha).1 c hc)
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihq d hd).1 c hc)
      · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihr e he).1 c hc)
    · simp only [Comp.trapBells, List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihp a ha).2 t ht)
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihq d hd).2 t ht)
      · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
          ((ihr e he).2 t ht)
  | n2 p q info ihp ihq =>
    intro m h
    rcases info with _ | ⟨c0, k⟩
    · simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, d, hd, rfl⟩ := h
      refine ⟨fun c hc => ?_, fun t ht => ?_⟩
      · simp only [Comp.callInfos, List.mem_append, List.nil_append] at hc
        rcases hc with hc | hc
        · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihp a ha).1 c hc)
        · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihq d hd).1 c hc)
      · simp only [Comp.trapBells, List.mem_append] at ht
        rcases ht with ht | ht
        · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihp a ha).2 t ht)
        · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihq d hd).2 t ht)
    · simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      -- the call that is kept
      have keyC : ∀ c, c ∈ Comp.callInfos (Nomm.n2 a d (some (c0, k))) →
          c ∈ Comp.callInfos (Nomm.n2 p q (some (c0, k))) ∨
            InlVia single go (Comp.callInfos (Nomm.n2 p q (some (c0, k)))) (fun m0 => c ∈ Comp.callInfos m0) := by
        intro c hc
        simp only [Comp.callInfos, List.mem_append, List.mem_singleton] at hc
        rcases hc with (hc | hc) | hc
        · exact Or.inl (by simp [Comp.callInfos, hc])
        · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihp a ha).1 c hc)
        · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihq d hd).1 c hc)
      have keyT : ∀ t, t ∈ Comp.trapBells (Nomm.n2 a d (some (c0, k))) →
          t ∈ Comp.trapBells (Nomm.n2 p q (some (c0, k))) ∨
            InlVia single go (Comp.callInfos (Nomm.n2 p q (some (c0, k)))) (fun m0 => t ∈ Comp.trapBells m0) := by
        intro t ht
        simp only [Comp.trapBells, List.mem_append] at ht
        rcases ht with ht | ht
        · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihp a ha).2 t ht)
        · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
            ((ihq d hd).2 t ht)
      split at h
      · rename_i hok
        have hsg : single c0 = true := by
          simp only [inlOK, Bool.and_eq_true] at hok
          exact hok.1.2
        obtain ⟨m0, hg, h⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl := Option.some.inj h
        split
        · exact ⟨keyC, keyT⟩
        · refine ⟨fun c hc => ?_, fun t ht => ?_⟩
          · simp only [Comp.callInfos, List.mem_append] at hc
            rcases hc with hc | hc
            · exact InlVia.or_mono (fun h => by simp [Comp.callInfos, h]) (fun x hx => by simp [Comp.callInfos, hx])
                ((ihp a ha).1 c hc)
            · exact Or.inr ⟨(c0, k), by simp [Comp.callInfos], hsg, m0, hg, hc⟩
          · simp only [Comp.trapBells, List.mem_append] at ht
            rcases ht with ht | ht
            · exact InlVia.or_mono (fun h => by simp [Comp.trapBells, h]) (fun x hx => by simp [Comp.callInfos, hx])
                ((ihp a ha).2 t ht)
            · exact Or.inr ⟨(c0, k), by simp [Comp.callInfos], hsg, m0, hg, ht⟩
      · obtain rfl := Option.some.inj h
        exact ⟨keyC, keyT⟩

/-- A nomm of the chain of `+inlined` from `b` has the property `P`. -/
def InlAt (L : LongB FinMap) (b : Bell) (P : Nomm → Prop) : Prop :=
  ∃ b' e', InlCh L b b' ∧ FinMap.get L.code b' = some e' ∧ P e'.nomm

/-- **Every direct call and every trap of the nomm `+inlined` gives for `b` is one of the nomm of a
bell of the chain from `b`.** -/
theorem inlinedM_from {L : LongB FinMap} {hot : Bell → Bool} :
    ∀ (fuel : Nat) (b : Bell) (m : Nomm), inlinedM (realOf L.code) (callsP L) hot (singleP L) fuel b = some m →
      (∀ c ∈ Comp.callInfos m, InlAt L b (fun n => c ∈ Comp.callInfos n)) ∧
      (∀ t ∈ Comp.trapBells m, InlAt L b (fun n => t ∈ Comp.trapBells n)) := by
  intro fuel
  induction fuel with
  | zero => intro b m h; simp [inlinedM] at h
  | succ f ih =>
    intro b m h
    simp only [inlinedM, Option.bind_eq_some_iff] at h
    obtain ⟨nb, hnb, hw⟩ := h
    have hnb' : (Treap.get L.code b).map (·.nomm) = some nb := hnb
    obtain ⟨e, he', rfl⟩ := Option.map_eq_some_iff.1 hnb'
    have he : FinMap.get L.code b = some e := he'
    obtain ⟨w1, w2⟩ := inlWalk_from _ _ hw
    refine ⟨fun c hc => ?_, fun t ht => ?_⟩
    · rcases w1 c hc with h1 | ⟨c0, h0, hs, m0, hg, hm⟩
      · exact ⟨b, e, InlCh.refl b, he, h1⟩
      · obtain ⟨b', e', ch, he1, hc1⟩ := (ih c0.1 m0 hg).1 c hm
        exact ⟨b', e', InlCh.step he h0 hs ch, he1, hc1⟩
    · rcases w2 t ht with h1 | ⟨c0, h0, hs, m0, hg, hm⟩
      · exact ⟨b, e, InlCh.refl b, he, h1⟩
      · obtain ⟨b', e', ch, he1, hc1⟩ := (ih c0.1 m0 hg).2 t hm
        exact ⟨b', e', InlCh.step he h0 hs ch, he1, hc1⟩

open Classical in
/-- **A bell of the chain of `+inlined` from `b` is `b` or is below `b`**: a callee alone in its
SCC that reaches `b` back is `b`. -/
theorem inlCh_below {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) {b b' : Bell}
    (h : InlCh L b b') : b' = b ∨ (Compiler.Reach L.code b b' ∧ ¬ Compiler.Reach L.code b' b) := by
  induction h with
  | refl b => exact Or.inl rfl
  | @step b b' c e he hc hs ch ih =>
    have hi := callInfos_sub_infos _ _ hc
    have hed : Compiler.Edge L.code b c.1 := ⟨e, he, hI b e he c.1 hi, (hC b e he).2 c.1 hi⟩
    have hbc : Compiler.Reach L.code b c.1 := Compiler.Reach.step hed (Compiler.Reach.refl _)
    have hsg : ∀ d, InScc L.code c.1 d → d = c.1 := of_decide_eq_true hs
    by_cases hr : Compiler.Reach L.code b' b
    · rcases ih with e1 | ⟨r1, r2⟩
      · left
        rw [e1] at hr ⊢
        exact (hsg b ⟨⟨e, he⟩, hr, hbc⟩).symm
      · exact absurd (hr.trans hbc) r2
    · right
      refine ⟨?_, hr⟩
      rcases ih with e1 | ⟨r1, -⟩
      · rw [e1]; exact hbc
      · exact hbc.trans r1

/-- **The first fact on `+inlined`, in the form both uses take**: a direct call or a trap of the
inlined nomm of `b` is among `calls` of `b`, or of a bell below `b`. -/
theorem inl_calls {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    {hot : Bell → Bool} {b : Bell} {nm : Nomm} (hn : inlOf L hot b = some nm) {c : Bell}
    (hc : (∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) :
    ∃ b', (b' = b ∨ (Compiler.Reach L.code b b' ∧ ¬ Compiler.Reach L.code b' b)) ∧ Compiler.Edge L.code b' c := by
  have hm : ∃ fuel, inlinedM (realOf L.code) (callsP L) hot (singleP L) fuel b = some nm := by
    unfold inlOf at hn
    split at hn
    · exact ⟨_, hn⟩
    · cases hn
  obtain ⟨fuel, hm⟩ := hm
  obtain ⟨w1, w2⟩ := inlinedM_from fuel b nm hm
  rcases hc with ⟨key, hc⟩ | hc
  · obtain ⟨b', e', ch, he', hc'⟩ := w1 _ hc
    have hi := callInfos_sub_infos _ _ hc'
    exact ⟨b', inlCh_below hC hI ch, e', he', hI b' e' he' c hi, (hC b' e' he').2 c hi⟩
  · obtain ⟨b', e', ch, he', hc'⟩ := w2 _ hc
    exact ⟨b', inlCh_below hC hI ch, e', he', hT b' e' he' c hc', (hC b' e' he').1 c (hT b' e' he' c hc')⟩

theorem callsP_edge {L : LongB FinMap} {b c : Bell} (h : Compiler.Edge L.code b c) : callsP L b c = true := by
  obtain ⟨e, he, hc, -⟩ := h
  simp only [callsP, he, hc, Option.isSome_some]

open Classical in
/-- **(a) Every direct call and every trap of the inlined nomm of `b` is a callee of `b`**
(`CalleeOf`: a member of the SCC of `b`, which then goes through the loop, or a bell below `b`),
and is a key of the code table. -/
theorem calleeOf_inl {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) {hot : Bell → Bool} {b : Bell} {nm : Nomm} (hn : inlOf L hot b = some nm) {c : Bell}
    (hc : (∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) :
    CalleeOf L b c ∧ ∃ e, FinMap.get L.code c = some e := by
  obtain ⟨b', hb', hed⟩ := inl_calls hC hI hT hn hc
  have hkey : ∃ e, FinMap.get L.code c = some e := by
    obtain ⟨_, _, _, h⟩ := hed
    exact h
  have hbc' : Compiler.Reach L.code b' c := Compiler.Reach.step hed (Compiler.Reach.refl _)
  have hr : Compiler.Reach L.code b c := by
    rcases hb' with e1 | ⟨r, -⟩
    · rw [← e1]; exact hbc'
    · exact r.trans hbc'
  refine ⟨?_, hkey⟩
  by_cases hcb : Compiler.Reach L.code c b
  · have e1 : b' = b := by
      rcases hb' with e1 | ⟨-, nr⟩
      · exact e1
      · exact absurd (hbc'.trans hcb) nr
    subst e1
    refine Or.inl ⟨mem_sccL.2 ⟨hkey, hr, hcb⟩, ?_⟩
    unfold doneT
    by_cases h1 : sccL L b' = [b'.toNoun]
    · have hm : c.toNoun ∈ sccL L b' := mem_sccL.2 ⟨hkey, hr, hcb⟩
      rw [h1] at hm
      obtain rfl : c = b' := TKey.enc_inj _ _ (List.mem_singleton.1 hm)
      simp [callsP_edge hed]
    · simp [h1]
  · exact Or.inr (decide_eq_true ⟨hr, hcb⟩)

/-- The nomm the compile reads of a bell is `[0 0]` or the nomm of `+inlined`. -/
theorem infoT_inl (L : LongB FinMap) (m : Bell) :
    (infoT L m.toNoun).nm = Nomm.n0 0 ∨ inlOf L (fun _ => false) m = some (infoT L m.toNoun).nm := by
  unfold infoT
  rw [bellN_toNoun]
  obtain ⟨less, fol⟩ := m
  cases less with
  | void => exact Or.inl rfl
  | mk cape data =>
    cases h : inlOf L (fun _ => false) ⟨Sock.mk cape data, fol⟩ with
    | none => left; simp only [h]; rfl
    | some nm => right; simp only [h]; rfl

/-- A member of the list `sccL L b` is the noun of a bell. -/
theorem sccL_bell {L : LongB FinMap} {b : Bell} {k : Noun} (hk : k ∈ sccL L b) : ∃ m : Bell, k = m.toNoun := by
  obtain ⟨m, -, he⟩ := (FinMap.has_setNoun _ _).1 ((mem_tapList_set (FinMap.isSet_setNoun _) _).1 hk)
  exact ⟨m, he⟩

open Classical in
/-- **(b) The direct calls and the traps of the inlined nomm of a member that are inside the SCC
are its `kids`** (`hin` of `cfgT_kidsOnly`): one that came from a callee below the member is not in
the SCC. -/
theorem inl_kids {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (b : Bell) {k : Noun} (hk : k ∈ sccL L b) (c : Bell)
    (hc : (∃ key, (c, key) ∈ Comp.callInfos (infoT L k).nm) ∨ c ∈ Comp.trapBells (infoT L k).nm)
    (hm : c.toNoun ∈ sccL L b) : c.toNoun ∈ kidsT L b k := by
  obtain ⟨m, rfl⟩ := sccL_bell hk
  have hmS : InScc L.code b m := mem_sccL.1 hk
  have hcS : InScc L.code b c := mem_sccL.1 hm
  rcases infoT_inl L m with h0 | hn
  · rw [h0] at hc
    simp [Comp.callInfos, Comp.trapBells] at hc
  · obtain ⟨b', hb', hed⟩ := inl_calls hC hI hT hn hc
    have e1 : b' = m := by
      rcases hb' with e1 | ⟨-, nr⟩
      · exact e1
      · exact absurd ((Compiler.Reach.step hed (Compiler.Reach.refl _)).trans (hcS.2.2.trans hmS.2.1)) nr
    subst e1
    unfold kidsT
    rw [bellN_toNoun]
    refine (mem_tapList_set (FinMap.isSet_setNoun _) _).2 ((FinMap.has_setNoun _ _).2 ⟨c, ?_, rfl⟩)
    show (if InScc L.code b c ∧ callsP L b' c = true then some () else none) = some ()
    rw [if_pos ⟨hcS, callsP_edge hed⟩]

/-- **The flag of a key of the code table** (`codeOf` of the code noun), where the flags of every
key start with a loobean (`FlagsLoob`). -/
theorem codeOf_key {L : LongB FinMap} (hFL : FlagsLoob flagsOf L.code) {c : Bell}
    (hk : ∃ e, FinMap.get L.code c = some e) : ∃ v, Compiler.codeOf (codeNoun flagsOf L.code) c = some v := by
  obtain ⟨e, he⟩ := hk
  obtain ⟨v, hv⟩ := hFL c e he
  have hg : getF mugF c.toNoun (codeNoun flagsOf L.code) = some (C (A 0) (C e.nomm.toNoun (flagsOf L.code c))) := by
    have h := codeNoun_getF flagsOf L.code c
    rw [he] at h
    exact h
  have key : ∀ fv : Noun, (slot? 2 fv).bind unLoob = some v → (slot? 6 (C e.nomm.toNoun fv)).bind unLoob = some v :=
    fun fv h => by simpa [nock_exec] using h
  refine ⟨v, ?_⟩
  unfold Compiler.codeOf
  rw [hg]
  exact key _ hv

/-- **`CodPure` at the table**: a key of the code table has its flag in the environment of every
compile of the table, where the flags of every key start with a loobean (`FlagsLoob`: P's
`flagsLoob_flagsOf`). -/
theorem codPure_key {L : LongB FinMap} (hFL : FlagsLoob flagsOf L.code) {c : Bell}
    (hk : ∃ e, FinMap.get L.code c = some e) {env : Comp.CallEnv}
    (hcod : env.cod = Compiler.codeOf (codeNoun flagsOf L.code))
    (hpu : env.pure = fun b => (Compiler.codeOf (codeNoun flagsOf L.code) b).getD false) : Comp.CodPure env c := by
  obtain ⟨v, hcv⟩ := codeOf_key hFL hk
  show env.cod c = some (env.pure c)
  rw [hcod, hpu]
  show Compiler.codeOf (codeNoun flagsOf L.code) c = some ((Compiler.codeOf (codeNoun flagsOf L.code) c).getD false)
  rw [hcv]
  rfl

open Classical in
/-- The bells of the direct calls are the callees of `callInfos`. -/
theorem callBells_infos : ∀ (n : Nomm) (c : Bell), c ∈ Comp.callBells n → ∃ k, (c, k) ∈ Comp.callInfos n := by
  intro n
  induction n with
  | n0 _ => intro c h; simp [Comp.callBells] at h
  | n1 _ => intro c h; simp [Comp.callBells] at h
  | n3 p ihp => intro c h; exact ihp c h
  | n4 p ihp => intro c h; exact ihp c h
  | n11s _ q _ ihq => intro c h; exact ihq c h
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq
  | n12 p q ihp ihq | mean p _ q _ _ ihp ihq =>
    intro c h
    simp only [Comp.callBells, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨k, hk⟩ := ihp c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
    · obtain ⟨k, hk⟩ := ihq c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
  | n6 p q r ihp ihq ihr =>
    intro c h
    simp only [Comp.callBells, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨k, hk⟩ := ihp c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
    · obtain ⟨k, hk⟩ := ihq c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
    · obtain ⟨k, hk⟩ := ihr c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
  | n2 p q info ihp ihq =>
    intro c h
    rcases info with _ | ⟨c0, k0⟩
    · simp only [Comp.callBells, List.mem_append, List.nil_append] at h
      rcases h with h | h
      · obtain ⟨k, hk⟩ := ihp c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
      · obtain ⟨k, hk⟩ := ihq c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
    · simp only [Comp.callBells, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact ⟨k0, by simp [Comp.callInfos, h]⟩
      · obtain ⟨k, hk⟩ := ihp c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩
      · obtain ⟨k, hk⟩ := ihq c h; exact ⟨k, by simp [Comp.callInfos, hk]⟩

open Classical in
/-- **The hypothesis `hcl` of `sofT_eq`**: what `b` reaches is closed under the direct calls of the
nomms of the code table. -/
theorem reachB_closed {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (b : Bell) :
    ∀ c n, reachB L b c = true → Compiler.nommOf (codeNoun flagsOf L.code) c = some n →
      ∀ c' ∈ Comp.callBells n, reachB L b c' = true := by
  intro c n hr hn c' hc'
  obtain ⟨k, hi⟩ := callBells_infos n c' hc'
  rw [nommOf_codeNoun] at hn
  have hn' : (Treap.get L.code c).map (·.nomm) = some n := hn
  obtain ⟨e, he', rfl⟩ := Option.map_eq_some_iff.1 hn'
  have he : FinMap.get L.code c = some e := he'
  exact decide_eq_true ((of_decide_eq_true hr : Compiler.Reach L.code b c).trans (reach_callee (c := (c', k)) hC hI he hi))

/-- **Under L1 an environment that is the table at the callees of `b` agrees with the table's
`%done` environment `envFinT` where the run of a nomm whose calls and traps are callees of `b` reads
it** (track L7: the one statement under the field `fix`, `tabOf_fix`, at the gate's `envOf`, and under
`envOn_envD`, at the reference's `envD`): `EnvOn false` at every call and trap, from `envFinT_at`.
`R` is the ring both sides give the callees. -/
theorem envOn_finT {L : LongB FinMap} (h : Noun) {b : Bell} {s : St Noun NeedOrd} (hs : tabSt L b = some s)
    (hb : b.toNoun ∈ sccL L b) (hL1 : doneT L b = false → FinalStillT L b) {nm : Nomm}
    (hcal : ∀ c : Bell, ((∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) → CalleeOf L b c)
    (R : Bell → Option Noun) (E : Comp.CallEnv)
    (hE : ∀ c, CalleeOf L b c → E.need c = tabOf.need L h c ∧ E.sure c = tabOf.sure L h c ∧
      E.pure c = (tabEnv L b).pure c ∧ E.cod c = (tabEnv L b).cod c ∧ E.ring c = R c ∧
      ∀ x p q nd, E.sof x p q c nd = tabOf.sof L h b x p q c nd) :
    ∃ e, envFinT L b = some e ∧ Comp.EnvOn false { e with ring := R } E nm := by
  obtain ⟨e, he, hpu, hco, hat⟩ := envFinT_at L h b hs hb hL1
  have hat' : ∀ c key, ((∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) →
      Comp.EnvAt false { e with ring := R } E c key := by
    intro c key hc
    obtain ⟨hn, hsu, hso⟩ := hat c (hcal c hc)
    obtain ⟨En, Esu, Epu, Eco, Eri, Eso⟩ := hE c (hcal c hc)
    refine ⟨?_, ?_, Eri.symm, ?_, fun _ _ => ⟨?_, fun x p q nd => ?_⟩⟩
    · show Comp.memoNeed key (e.need c) = Comp.memoNeed key (E.need c)
      rw [hn, En]
    · show e.pure c = E.pure c
      rw [Epu, hpu]
    · show e.cod c = E.cod c
      rw [Eco, hco]
    · show e.sure c = E.sure c
      rw [hsu, Esu]
    · show e.sof x p q c nd = E.sof x p q c nd
      rw [hso, Eso]
  exact ⟨e, he, fun i hi => hat' i.1 i.2 (Or.inl ⟨i.2, hi⟩),
    fun c hc => (hat' c Option.none (Or.inr (Comp.meanBells_sub_trap nm c hc))).pure,
    fun _ c hc => (hat' c Option.none (Or.inr hc)).need⟩

open Classical in
/-- **The field `fix` of `FinTabOK` at `tabOf`, with `F` the model's final data `finT`, FROM
L1**: where the table answers at `b` (a key: it is in its own SCC), the final pass on its SCC
moves no entry (`FinalStillT`, asked only where the SCC goes through the loop: N11), the final pass's data is the table's at the calls of the nomm of
`+inlined` (`Comp.EnvOn`).  That every direct call and trap of that nomm is a callee of `b`
(`CalleeOf`) is `calleeOf_inl` (track M5), from `CodeClosed`, `InfoCalls` and the named hypothesis
`TrapCalls`.  What is NOT proved: L1, and that the table answers. -/
theorem tabOf_fix (st : PSt) (b : Bell) {s : St Noun NeedOrd} (hs : tabSt st.long b = some s)
    (hb : b.toNoun ∈ sccL st.long b) (hL1 : doneT st.long b = false → FinalStillT st.long b)
    (env : Comp.CallEnv) (nm : Nomm) (ord : NeedOrd)
    (pes : Option NeedOrd) (hF : finT st b env nm ord pes)
    (hC : CodeClosed st.long.code) (hI : InfoCalls st.long.code) (hT : TrapCalls st.long.code) :
    inlP st.long st.jets st.hot b = some nm ∧ tabOf.ord st.long st.hot b = ord ∧
    tabOf.pes st.long st.hot b = pes ∧ (pes ≠ none → env.ring b = ringOf (coleP st.jets) b) ∧
    Comp.EnvOn false env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
      (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) nm ∧
    ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c := by
  obtain ⟨e, he, rfl, hinl, rfl, rfl⟩ := hF
  have htrap : ∀ c ∈ Comp.trapBells nm, CalleeOf st.long b c := fun c hc =>
    (calleeOf_inl hC hI hT hinl (Or.inr hc)).1
  have hreach : ∀ c, CalleeOf st.long b c → Compiler.Reach st.long.code b c := by
    intro c hc
    rcases hc with ⟨hc, -⟩ | hc
    · exact (mem_sccL.1 hc).2.1
    · exact (of_decide_eq_true (p := Compiler.Reach st.long.code b c ∧ ¬ Compiler.Reach st.long.code c b) hc).1
  obtain ⟨e', he', hon⟩ := envOn_finT st.hot hs hb hL1 (fun c hc => (calleeOf_inl hC hI hT hinl hc).1)
    (ringOf (coleP st.jets)) (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
      (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) (fun c _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩)
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  exact ⟨hinl, rfl, rfl, fun _ => rfl, hon, fun c hc => hreach c (htrap c hc)⟩

/-- **`MeanOK` at the table** (track M7, the hypothesis of `%mean` in `sim_run`): `+sound` as the run
reads it is `snP L`, which is `soundS` at `xT L` with a crash read as `|` (`snP_soundS`); the flag
`pure` of the environment is `(cod b).getD |` by definition (as in `codPure_key`). -/
theorem meanOK_tab (L : LongB FinMap) (b : Bell) (vn vs : Noun → NeedOrd) :
    Comp.MeanOK (xT L) (envView (envSofT L b) (sccL L b) vn vs) (snP L) :=
  ⟨fun nom ned v h => by rw [snP_soundS L _ nom ned, h]; rfl, fun c v h => by
    show (Compiler.codeOf (codeNoun flagsOf L.code) c).getD false = v
    rw [show Compiler.codeOf (codeNoun flagsOf L.code) c = some v from h]
    rfl⟩

/-- **L1 at the table** (tracks M4, M5; every nomm since track L7): the final
pass on the SCC of `b` moves no entry (`FinalStillT`), from `finalStillT_of`, `cfgT_kidsOnly` and
the shape equation on the fragment (`compRealS2_shape_frag`).  The facts on `+inlined` are PROVED
(`inl_kids`: `hin`) from the invariants of the code table `CodeClosed`, `InfoCalls` and the NAMED
HYPOTHESIS `TrapCalls` (until track M8 also `CodPure`, by `calleeOf_inl`, `codPure_key` and
`FlagsLoob`: `CallsOK` no longer asks it, so `FlagsLoob` is no longer a premise).  Until track L7 also
`hfr` (every member's nomm is in `simFrag false`: since track M6 the dropped hints `%fast` are in it,
since track M7 `%mean`, with `MeanOK`, which holds here by definition, `meanOK_tab`); track L7 put the
kept hints and the memo-keyed call in, so every nomm is (`simFrag_true`) and `hfr` is gone.  NAMED
HYPOTHESES left: `hso` (at the views the sweeps left
the two soft tests AGREE at every direct call: `SofAgreeAt`, since track M6, which proves the soft
call; tracks M4, M5 asked both tests false); `hans` (at those views the `%done` compile and
the `%must` compile of every member answer).  Both are THEOREMS at the table since track L8 (`tabSof`
where the SCC goes through the loop, `tabAns`; `Glue/LeftModel.lean`), so `finalStillT_tab`. -/
theorem finalStillT_frag (L : LongB FinMap) (b : Bell)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hso : ∀ n sl, sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl → ∀ k ∈ sccL L b,
      Comp.CallsAll (Comp.SofAgreeAt (xT L) (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
        (viewS (tabCfg L b (tabEnv L b)) sl))) Option.none (infoT L k).nm)
    (hans : ∀ n sl, sweepsOf (tabCfg L b (tabEnv L b)) n St.empty = some sl → ∀ k ∈ sccL L b,
      ∃ od om, memDoneMS2 (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
          (viewS (tabCfg L b (tabEnv L b)) sl)) (snP L) (infoT L k) = some od ∧
        sweepM ⟨sccL L b, infoT L, envSofT L b, lazeReal (xT L)⟩ Mode.must
          (envView (envSofT L b) (sccL L b) (viewN (fun _ => NeedOrd.none) sl)
            (viewS (tabCfg L b (tabEnv L b)) sl)) (infoT L k) = some om) :
    FinalStillT L b := by
  refine finalStillT_of L b
    (fun k hk vn vs vn' vs' h => cfgT_kidsOnly L b _ k (fun c hc hm => inl_kids hC hI hT b hk c hc hm) vn vs vn' vs' h) ?_
  intro n sl h k hk
  obtain ⟨od, om, hd, hm⟩ := hans n sl h k hk
  refine compRealS2_shape_frag ⟨sccL L b, infoT L, envSofT L b, lazeReal (xT L)⟩ (xT L) (snP L) k _ _
    (Comp.callsOK_of_soft (hso n sl h k hk)) (meanOK_tab L b _ _) hd hm

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.meanOK_tab
#check @Formalization.SkaModel.Glue.envOn_finT
#print axioms Formalization.SkaModel.Glue.envOn_finT
#check @Formalization.SkaModel.Glue.tabOf_fix
#print axioms Formalization.SkaModel.Glue.meanOK_tab
#print axioms Formalization.SkaModel.Glue.finalStillT_frag
#check @Formalization.SkaModel.Glue.tabOf_done
#check @Formalization.SkaModel.Glue.envFinT_at
#print axioms Formalization.SkaModel.Glue.tabOf_done
