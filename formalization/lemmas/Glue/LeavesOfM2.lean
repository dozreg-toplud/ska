import lemmas.Glue.ClassStatic
import lemmas.Compiler.CompRunShapeNorm
import lemmas.Glue.SweepNormal
import lemmas.Compiler.CompRunShapeTot
import lemmas.Ska.RunTotalSoft
import lemmas.Compiler.CompCovNode

/-! # The leaves of the gate record from the model's totality (track K55, aim 3)

K54's M2 list as NAMED statements, and the leaves under `hT.env` that follow from them and from
state facts.  Nothing here is used by `Glue.full17_top`: these are theorems BESIDE the top.  No
statement of this file is a hypothesis of anything; the M2 statements are `def`s of kind `Prop`,
NOT PROVED (the totality track's work list).

* `LoopAnswers` (M2.1), `DoneRunTotal` (M2.2), `SweepRunTotal` (M2.3); M2.4 is `OneAnsT`
  (`Glue/GateTableLeaves.lean`, the leaf `TableLeaves.ans` itself); M2.5 (`Ranked`) is a THEOREM
  since track W1: `ranked_real` (`Ska/SccLoopRanked.lean`), and `LoopOwn` has no field `ranked`;
  M2.1 is a THEOREM since track W2: `loopAnswers` (from `tabSt_some`), and `FinRest` has no field
  `answers`; M2.3 is a THEOREM since track W7, at EVERY loop state: `sweepRunTotal_of_cls` (the
  totality induction `Compiler.runShape_tot`), and `LoopLeft` has no fields `may`, `must`;
* `CalleeNeedTotal`: what the member classes read of M2.1 (a need of the callers' environment at
  every callee of a member outside the SCC); `calleeNeedTotal_tab`: it holds at the table's
  environment (`tabNeed_inl`);
* `oneOut_of_m2`: the leaf `TableLeaves.oneOut` (its premise `¬ OneCls` is false:
  `oneCls_of_states`);
* `doneRun_some` (track W12): the `%done` run of a member answers at every state of the final
  pass (`runLCS2_done_some`: `RunPre` is `runPre_of_hint` from the hinted class, the traps' needs
  and the callees' are there and in the author's normal form, `envDoneS2_need_alloc`);
* `nestOwn_of_m2`: the leaf `NestLoopLeaves.own` (so `LoopOwn.sweepMay`, `sweepMust`, `doneCall`)
  at any configuration from state facts, `CalleeNeedTotal`, the callee needs of the environment in
  the author's normal form (`halloc`, track W12: a theorem at the table, `envTab_need_alloc`; it
  was `Canon`, `hcan`, W6),
  and `FDataOK` (the field `fdata`: not M2, not looked at); `SweepRunTotal` is
  `sweepRunTotal_of_cls` from the same state facts (track W7), `DoneRunTotal` is
  `doneRunTotal_of_items` from them (track W28);
* `nestOwn_tab`: the same at the table's environment, code noun, `+inlined` and domain, from
  the table's invariants (`codeOf_inl_tab`, `nestLow_tab`, `inlSt_noAx0`);
* `nestLoopLeaves_tab`: the whole record `NestLoopLeaves` at the table (what the leaf
  `TableLeaves.loop` asks) from the M2 statements, `FDataOK`, `LoopEnvIs` (the field `henv`), state
  facts and choices.
The field `low` at the table is `nestLow_tab` (track K54). -/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## The M2 statements -/

/-- **M2.1: THE MODEL'S LOOP ANSWERS AT EVERY KEY THAT IS NOT `doneT`.**  Model function: the
table `tabSt L c`, that is `tabAt (tabSrc L) (rkT L) c`: `compileSccIn` on the configuration
`tabCfg L c` of the SCC of `c`, at the table below `c`.  Fuel: `loopFuel` (a fuel at which the
loop answers, if there is one: so the statement is "there is a fuel").  States: the loop starts at
`St.empty`.  Asked at EVERY key of the code table whose SCC goes through the loop, also at one the
pill never compiles (K54's 1.1: a dropped call, a cell memo key). -/
def LoopAnswers (L : LongB FinMap) : Prop :=
  ∀ c, (∃ e, FinMap.get L.code c = some e) → doneT L c = false → ∃ s, tabSt L c = some s

/-- **M2.1 IS A THEOREM** (track W2): at every table, from `tabSt_some` (the table's
loop configuration is `Ranked`, `ranked_real`).  No statement takes `LoopAnswers` as a premise any
more: the field `FinRest.answers` and the premises `hst` that only fed it are gone. -/
theorem loopAnswers (L : LongB FinMap) : LoopAnswers L :=
  fun c _ _ => tabSt_some L c

/-- **WHAT THE MEMBER CLASSES READ OF M2.1**: the callers' environment has a need at every direct
callee and trap of a member's nomm that is not a member.  At the table: `calleeNeedTotal_tab`. -/
def CalleeNeedTotal (env : Comp.CallEnv) (r : RealCfg) : Prop :=
  ∀ b ∈ r.scc, ∀ c, (c ∈ Comp.callBells (r.info b).nm ∨ c ∈ Comp.trapBells (r.info b).nm) → c.toNoun ∉ r.scc →
    ∃ nb, env.need c = some nb

open Comp in
/-- **M2.2: THE FINISH OF THE `%done` RUN OF A MEMBER, AT EVERY STATE OF THE FINAL PASS.**
Model functions: `runLCS2` (the soft `+run` on the fixed model) of the member's nomm at the goal
`%done`, on the environment `envDoneS2` of the state, and `MemFinS2` (at the collapse's `ord`:
`needOrdAllocRegs`, `finishLFCS2`, and the finish of the second compile where the need changed;
"no argument left" is the theorem `Comp.runLCS2_done_args` since track W8).  Fuel: none (track W3).  The COLLAPSE PART IS NOT ASKED since track W4: that
`shapeColT` (the collapse to its fixed point) and `sureOf` answer is `Compiler.memFinS2_full`, from
the run (`l2i_allN_s2`: every sure need normal, at every nomm) and `GInv` of its result (no look at
`0`; the `GRes` half of `comp_run_softChain2`, at the soft chain class the link reads).
Track W12: restated WEAKER in place: THE RUN PART IS NOT ASKED.  That the run answers is
`doneRun_some` (`runLCS2_ret`, the soft run's totality, at `RunPre` of the hinted class and the
needs of the traps, all in the author's normal form at the states of the final pass:
`entInv_finalSt`, `entKeep_alloc`, `envTab_need_alloc`); what is asked is `MemFinS2` at its answer.
States: `FinalSt`: the state after ANY prefix of the final pass of the loop from `st0`, from the
state the sweeps left.  NOTE: asked for EVERY member at every such state, not only the member the
pass is at (the leaf `LoopOwn.doneCall` is: the gate's predicate of the states,
`Compiler.MemGateAt`, does not see the bell). -/
def DoneRunTotal (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) (st0 : St Noun NeedOrd) : Prop :=
  ∀ s, FinalSt (cfgRealSS2 r xs snd order kids) st0 s → ∀ b ∈ r.scc,
    ∀ (nm : Nomm) (cape : Cape) (DATA FOL : Noun),
      b = C (C cape.toNoun DATA) FOL → (r.info b).nm = nm → (r.info b).cape = cape → (r.info b).data = DATA →
      ∀ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
        runLCS2 (envDoneS2 { r with laze := lazeReal xs } snd order kids s) snd Option.none nm
          (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) →
        MemFinS2 { r with laze := lazeReal xs } snd order kids s b cape DATA FOL nm nex g1

open Comp in
/-- The old form of `DoneRunTotal` (the run answers, and `MemFinS2` at its answer) gives the
restated one (track W12: the restatement is weaker; `runLCS2` is a function). -/
theorem doneRunTotal_of_old {r : RealCfg} {xs : ShapeX} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} {st0 : St Noun NeedOrd}
    (h : ∀ s, FinalSt (cfgRealSS2 r xs snd order kids) st0 s → ∀ b ∈ r.scc,
      ∀ (nm : Nomm) (cape : Cape) (DATA FOL : Noun),
        b = C (C cape.toNoun DATA) FOL → (r.info b).nm = nm → (r.info b).cape = cape → (r.info b).data = DATA →
        ∃ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
          runLCS2 (envDoneS2 { r with laze := lazeReal xs } snd order kids s) snd Option.none nm
            (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
          MemFinS2 { r with laze := lazeReal xs } snd order kids s b cape DATA FOL nm nex g1) :
    DoneRunTotal r xs snd order kids st0 := by
  intro s hs b hb nm cape DATA FOL hbe hn hc hd nex g1 e
  obtain ⟨nex', g1', e', hf⟩ := h s hs b hb nm cape DATA FOL hbe hn hc hd
  rw [e] at e'
  cases e'
  exact hf

open Comp in
/-- **THE CONTEXT OF A `%done` RUN AT ANY ENVIRONMENT** (track L7: the one statement under
`doneRun_pre` and `refRun_pre`, which differ only in the environment): `RunPre` and `SoftCases` from
the hinted class of the nomm (`NoAx0`, a code entry at every call and trap, whose sock is not void by
`CodeAna`), a `cod` of the environment at the hinted bells, and a need of the environment in the
author's normal form (`OrdAlloc`) at every call and trap. -/
theorem runPre_of_env {env : CallEnv} {CODE : Noun} {nm : Nomm} (hana : CodeAna CODE) (hn : NoAx0 nm)
    (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hcod : ∀ c ∈ hintBells nm, (env.cod c).isSome = true)
    (hN : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → ∃ nb, env.need c = some nb ∧ OrdAlloc nb) :
    RunPre env (sfSnd CODE) true Option.none nm ∧ SoftCases env nm := by
  refine ⟨runPre_of_hint (sfSnd_none _) nm Option.none (hintOkM_of_noAx0 nm hn) hcod
      (fun c hc => hN c (Or.inl (hintBells_sub nm c (hintKeyBells_sub nm c hc)))),
    fun c hc => hN c (Or.inr hc), fun c hc => ?_⟩
  obtain ⟨v, hv⟩ := hcode c hc
  unfold Compiler.codeOf at hv
  split at hv
  · rename_i V hg
    obtain ⟨-, -, -, -, hl⟩ := hana c V hg
    exact hl
  · cases hv

open Comp in
/-- **THE CONTEXT OF THE `%done` RUN OF A MEMBER** (track W12; split off `doneRun_some` by track
W16): `RunPre` and `SoftCases` on the `%done` environment `envDoneS2` of a state whose entries of `map-local` are in the author's normal form (`OrdAlloc`; at every state of
the final pass: `entInv_finalSt`, `entKeep_alloc`), from the hinted class of the nomm (`NoAx0`, the
code entries of its callees and traps), a need of the outside environment at every callee and trap
that is not a member (`CalleeNeedTotal`), and the outside needs in the author's normal form (at the
table: `envTab_need_alloc`).  `RunPre` is `runPre_of_hint` (`hintOkM_of_noAx0`, `hintBells_sub`,
`hintKeyBells_sub`, `codePure_of`); the needs of the traps (`SoftCases`) are the members' entries or
the outside needs.  Track W22: the socks of the callees and traps are not void (`SoftCases`), by
`CodeAna`'s last conjunct at their code entries. -/
theorem doneRun_pre {r : RealCfg} {CODE COLE : Noun} {order : List Noun} {kids : Noun → List Noun}
    {s : St Noun NeedOrd} {nm : Nomm} (hana : CodeAna CODE) (hef : EnvFrom r.env CODE COLE)
    (henv : ∀ c n, r.env.need c = some n → OrdAlloc n) (hs : EntInv (fun _ p => OrdAlloc p) s)
    (hn : NoAx0 nm) (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hneed : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → c.toNoun ∉ r.scc → ∃ nb, r.env.need c = some nb) :
    RunPre (envDoneS2 r (sfSnd CODE) order kids s) (sfSnd CODE) true Option.none nm ∧
      SoftCases (envDoneS2 r (sfSnd CODE) order kids s) nm := by
  have hA := envDoneS2_need_alloc (snd := sfSnd CODE) (order := order) (kids := kids) henv hs
  have hN : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) →
      ∃ nb, (envDoneS2 r (sfSnd CODE) order kids s).need c = some nb ∧ OrdAlloc nb := by
    intro c hc
    have : ∃ nb, (envDoneS2 r (sfSnd CODE) order kids s).need c = some nb := by
      by_cases hm : c.toNoun ∈ r.scc
      · exact ⟨_, (envDoneS2_mem hm).1⟩
      · obtain ⟨nb, e⟩ := hneed c hc hm
        refine ⟨nb, ?_⟩
        have e2 : (envDoneS2 r (sfSnd CODE) order kids s).need c = r.env.need c := by
          simp [envDoneS2, envView, hm]
        rw [e2, e]
    obtain ⟨nb, e⟩ := this
    exact ⟨nb, e, hA c nb e⟩
  exact runPre_of_env hana hn hcode
    (fun c hc => by
      obtain ⟨v, hv⟩ := hcode c (Or.inl (hintBells_sub nm c hc))
      have e := (codePure_of hef hv).2
      show (r.env.cod c).isSome = true
      rw [e]; rfl) hN

open Comp in
/-- **THE `%done` RUN OF A MEMBER ANSWERS** (track W12): `runLCS2_done_some` at `doneRun_pre`
(track W16: the context facts `RunPre`, `SoftCases` split off, `memFinS2_of` reads them too). -/
theorem doneRun_some {r : RealCfg} {CODE COLE : Noun} {order : List Noun} {kids : Noun → List Noun}
    {s : St Noun NeedOrd} {nm : Nomm} (hana : CodeAna CODE) (hef : EnvFrom r.env CODE COLE)
    (henv : ∀ c n, r.env.need c = some n → OrdAlloc n) (hs : EntInv (fun _ p => OrdAlloc p) s)
    (hn : NoAx0 nm) (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hneed : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → c.toNoun ∉ r.scc → ∃ nb, r.env.need c = some nb) :
    ∃ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
      runLCS2 (envDoneS2 r (sfSnd CODE) order kids s) (sfSnd CODE) Option.none nm (CGoalL.done : CGoalL CSet) []
        (GenSf.ofGen gen0) = some (nex, g1) :=
  have h := doneRun_pre (order := order) (kids := kids) hana hef henv hs hn hcode hneed
  runLCS2_done_some h.1 h.2

open Comp in
/-- **`DoneRunTotal` FROM THE ITEMS OF THE FINISH** (track W16; BESIDE `DoneRunTotal`, which is
unchanged): at every state of the final pass and every member whose nomm is in the hinted class
(`NoAx0`, the code entries and the outside needs of its callees and traps, as `htie` / `hneed` of
the consumer `loopOwn_of_m2` give them), `MemFinS2` at the run's answer is `Compiler.memFinS2_of`,
its context facts discharged: `RunPre`, `SoftCases` by `doneRun_pre`, `EntInv` by `entInv_finalSt`.
Nothing else is asked (track W28: `Compiler.DoneItems` is `Compiler.doneItems_of_run`; track W21:
the run's entry is `Comp.runLCS2_done_noInto`;
track W20: `CovNode` is `Compiler.covNode_of_run`, through `Compiler.memFinS2_of_items`). -/
theorem doneRunTotal_of_items {r : RealCfg} {xs : ShapeX} {CODE COLE : Noun} {order : List Noun}
    {kids : Noun → List Noun} {st0 : St Noun NeedOrd} (hana : CodeAna CODE) (hef : EnvFrom r.env CODE COLE)
    (henv : ∀ c n, r.env.need c = some n → OrdAlloc n)
    (hcls : ∀ b ∈ r.scc, NoAx0 (r.info b).nm ∧
      (∀ c, c ∈ callBells (r.info b).nm ∨ c ∈ trapBells (r.info b).nm → ∃ v, Compiler.codeOf CODE c = some v) ∧
      ∀ c, (c ∈ callBells (r.info b).nm ∨ c ∈ trapBells (r.info b).nm) → c.toNoun ∉ r.scc →
        ∃ nb, r.env.need c = some nb) :
    DoneRunTotal r xs (sfSnd CODE) order kids st0 := by
  intro s hs b hb nm cape DATA FOL hbe hn hc hd nex g1 e
  obtain ⟨hn0, hcode, hneed⟩ := hcls b hb
  rw [hn] at hn0 hcode hneed
  have hS := entInv_finalSt (entKeep_alloc { r with laze := lazeReal xs } (sfSnd CODE) order kids) hs
  obtain ⟨hpre, hT⟩ := doneRun_pre (r := { r with laze := lazeReal xs }) (order := order) (kids := kids)
    hana hef henv hS hn0 hcode hneed
  exact Compiler.memFinS2_of_items e hpre hT hS

open Comp in
/-- **M2.3: THE MODEL'S `+run-shape` ANSWERS IN A SWEEP.**  Model function: `lazeReal xs mode` on
the sweep's environment `envSw r xs order kids top s` and the member's data `r.info b` (`%must`:
`lazeCollapseT`, the collapse to its fixed point, no fuel since track W3).  The leaves read it at `mode := %may`, `top := fun _ => NeedOrd.none` and at
`mode := %must`, `top := topOf c (maySweep c st0)`.  States: the states of a predicate `D`.  Track
K56: the leaves `LoopOwn.sweepMay` / `sweepMust` are asked at the states of the sweeps only, so `D`
is `Compiler.MaySt c st0` (after a prefix of `order` in the `%may` sweep) for `%may` and
`Compiler.MustSt c st0` (after a prefix of `order` in a sweep the loop starts) for `%must`; until
then it was every state, where the statement cannot be expected to hold (`fixLoop`'s fuel on a need
no sweep makes).  The member `b` is any member, not only the one the sweep compiles at `s`.

Track W5: restated WEAKER in place.  The `laze` `+run-shape` returns looks at no axis `0` and its
sure needs are normal where the environment's callee needs are (`runShape_nz_all`,
`runShape_normal_all`), so `+laze-may`, `sureOfS` and (under `NeedNormal`) `+laze-collapse` answer
on it (`lazeReal_some`).

Track W6: restated WEAKER in place again.  `NeedNormal` of the sweep's environment is a THEOREM at
the states the leaves ask (`needNormal_maySt`, `needNormal_mustSt`, `Glue/SweepNormal.lean`: the
entries of `map-local` and the table's needs are `+bake-need-ord` outputs or kept joins of them), so
the statement asks ONLY that `+run-shape` answers (the crash-freedom of the model's `+run-shape`
itself), at both sweeps; the mode is gone from it.  `sweepRunTotal_lazeReal` rebuilds the old form
from it and `NeedNormal` at the states on `%must`, `sweepRunTotal_of_lazeReal` shows the old form
gives this one.  Track W7: a THEOREM at every state and `top`, `sweepRunTotal_of_cls`. -/
def SweepRunTotal (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
    (top : Noun → NeedOrd) (D : St Noun NeedOrd → Prop) : Prop :=
  ∀ (s : St Noun NeedOrd), D s → ∀ b ∈ r.scc,
    (runShape (S := CSet) (shapeEnvOf xs (envSw r xs order kids top s)) Option.none (r.info b).nm
        GoalS.done rsSt0).isSome = true

/-- **The old form of `SweepRunTotal`** from the restated one and, on `%must`, `NeedNormal` at the
states (`lazeReal_some`). -/
theorem sweepRunTotal_lazeReal {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {mode : Mode} {top : Noun → NeedOrd} {D : St Noun NeedOrd → Prop}
    (h : SweepRunTotal r xs order kids top D)
    (hN : mode = Mode.must → ∀ s, D s → NeedNormal (shapeEnvOf xs (envSw r xs order kids top s)))
    (s : St Noun NeedOrd) (hd : D s) (b : Noun)
    (hb : b ∈ r.scc) : (lazeReal xs mode (envSw r xs order kids top s) (r.info b)).isSome = true :=
  lazeReal_some (h s hd b hb) (fun hm => Or.inl (hN hm s hd))

/-- The old form of `SweepRunTotal` gives the restated one (the restatement is weaker). -/
theorem sweepRunTotal_of_lazeReal {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {mode : Mode} {top : Noun → NeedOrd} {D : St Noun NeedOrd → Prop}
    (h : ∀ (s : St Noun NeedOrd), D s → ∀ b ∈ r.scc,
      (lazeReal xs mode (envSw r xs order kids top s) (r.info b)).isSome = true) :
    SweepRunTotal r xs order kids top D :=
  fun s hd b hb => lazeReal_runShape (h s hd b hb)

open Comp in
/-- **M2.3 IS A THEOREM** (track W7): the model's `+run-shape` answers at every member of the SCC, at
EVERY loop state and `top` (so at the states of both sweeps, `D` any), from the state facts that
`sweepCls_of_states` reads (`runShape_done_some`, the totality induction `runShape_tot`): the class
facts `RsClsF`, `CallCode` and the per-call `ShapeOKQT`, whose callee clause gives the need the run
reads (the view at a member, `env.need` outside). -/
theorem sweepRunTotal_of_cls {env : Comp.CallEnv} {CODE COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {P Pf : Noun → Prop} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun}
    (hana : CodeAna CODE) (hre : r.env = env) (hef : EnvFrom env CODE COLE)
    (hxc : xs.cod = nommOf CODE) (hjet : ∀ c, xs.jet c = false) (hab : Above ht h P Pf)
    (htie : ∀ k ∈ r.scc, ∃ (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      k = C (C cape.toNoun DATA) FOL ∧ inl k = some nm ∧ r.info k = ⟨nm, cape, DATA, fuel⟩ ∧ NoAx0 nm ∧
      ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hlow : ∀ b ∈ r.scc, ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none (r.info b).nm)
    (hneed : CalleeNeedTotal env r) (top : Noun → NeedOrd) (Dst : St Noun NeedOrd → Prop) :
    SweepRunTotal r xs order kids top Dst := by
  intro s _ b hb
  obtain ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, hn, hcode⟩ := htie b hb
  have hl' := hlow b hb
  have hnd := hneed b hb
  rw [hinfo] at hl' hnd ⊢
  obtain ⟨h1, h2, h3⟩ := sweepCls_of_states (top := top) (s := s) (order := order) (kids := kids)
    hana hre hef hxc hjet hab hn hcode hl' hnd
  subst hre
  refine Compiler.runShape_done_some _ CODE ?_ ?_ h1 h2 h3 hn
  · rintro p q c k sup ⟨hc, -, hk⟩
    refine ⟨?_, fun e => hk e⟩
    simp only [shapeEnvOf, envSw, envView]
    split
    · rcases k with _ | (_ | ⟨_, _⟩) <;> simp [memoNeed]
    · rename_i hm
      rcases hc with hc | ⟨-, nb, hnb⟩
      · exact absurd hc hm
      · rw [hnb]; exact Option.some_ne_none _
  · rintro c k hc e
    simp only [shapeEnvOf, envSw, envView]
    split
    · exact Option.some_ne_none _
    · rename_i hm
      rcases hc e with hc | ⟨-, nb, hnb⟩
      · exact absurd hc hm
      · rw [hnb]; exact Option.some_ne_none _

/-- **The field `fdata` of `LoopOwn`, named** (NOT M2, not looked at by track K55): the `F` the
prover picks admits the data of a member's `%done` compile at the states of the final pass
(`FinS2 D` is the smallest such `F`), and the bell is a key of `code`.  Track L3: at an environment
that agrees with the pass's where the final pass reads it (`Comp.FinOn`). -/
def FDataOK (F : FinData) (st : PSt) (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
    (st0 : St Noun NeedOrd) : Prop :=
  ∀ (n : Nat) (sw : St Noun NeedOrd) (pre post : List Noun) (cape : Cape) (DATA FOL : Noun) (nm : Nomm)
    (ord : NeedOrd) (pes : Option NeedOrd),
    sweepsOf (cfgRealSS2 r xs (snP st.long) order kids) n st0 = some sw →
    r.scc = pre ++ C (C cape.toNoun DATA) FOL :: post →
    FinAt { r with laze := lazeReal xs } (snP st.long) order kids
      (pre.foldl (doneStep r xs (snP st.long) order kids) sw) (C (C cape.toNoun DATA) FOL) cape DATA nm ord pes →
    (∃ env', F st ⟨Sock.mk cape DATA, FOL⟩ env' nm ord pes ∧
      Comp.FinOn (envDoneS2 { r with laze := lazeReal xs } (snP st.long) order kids
        (pre.foldl (doneStep r xs (snP st.long) order kids) sw)) env' nm ⟨Sock.mk cape DATA, FOL⟩ pes) ∧
      (realOf st.long.code ⟨Sock.mk cape DATA, FOL⟩).isSome

/-! ## The leaves -/

/-- **`CalleeNeedTotal` AT THE TABLE FROM M2.1** (`tabNeed_inl` at every member): the members are
keys of the code table and the configuration's nomms are those of `+inlined` (`htie`). -/
theorem calleeNeedTotal_tab {L : LongB FinMap} {COLE h : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {r : RealCfg}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (htie : ∀ k ∈ r.scc, ∃ b' : Bell, b'.toNoun = k ∧ (∃ e, FinMap.get L.code b' = some e) ∧
      Compiler.inlSt L.code k = some (r.info k).nm)
    : CalleeNeedTotal (envTab L COLE h sof) r := by
  intro k hk c hc _
  obtain ⟨b', rfl, hbk, hn⟩ := htie k hk
  exact tabNeed_inl (h := h) hC hI hT hbk hn c (hc.imp (callBells_infos _ c) id)

/-- **THE LEAF `TableLeaves.oneOut` FROM M2.1** (K53's F.3): under the loop's totality every key of
the code table is in the class `OneCls` (`oneCls_of_states`), so the leaf, asked under `¬ OneCls`,
is asked at no bell.  `hkey`: a bell of `sccs.cache` is a key of the code table (a state fact). -/
theorem oneOut_of_m2 {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {μ : Type} [NestKind μ]
    {JETS COLE h : Noun} {MO0 : μ}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hkey : ∀ b, InSc sc b → ∃ e, FinMap.get L.code b = some e) :
    ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
      ∀ b, InSc sc b → doneT L b = true → ¬ OneCls L COLE h b →
        OneCalleeS (envTab L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
          (Compiler.inlSt L.code) ht (InSc sc) b :=
  fun _ _ _ b hb _ hn => absurd (oneCls_of_states hC hI hT hax (hkey b hb)) hn

open Comp in
/-- **THE LEAF `NestLoopLeaves.own` FROM THE M2 STATEMENTS** (so the fields `sweepMay`, `sweepMust`,
and `doneCall` of `LoopOwn`): at any configuration, from
* STATE FACTS AND CHOICES, each a theorem at a reached state or a field of `NestLoopLeaves` (the
  list is `memDoneStat_of_states`'s and `sweepStat_of_states`'s): `hgate`, `hana`, `hsnd`, `hrs`,
  `hre`, `hef`, `hring`, `hhot`, `hsof`, `hxc`, `hjet`, `hab`, the tie `htie` of the
  configuration's data to `+inlined` with `NoAx0` and the code entries of the callees, `hlow`;
* THE MODEL'S TOTALITY: `CalleeNeedTotal` (M2.1); `DoneRunTotal` (M2.2) is `doneRunTotal_of_items`
  from the facts above (track W28); `SweepRunTotal` at the two sweeps (M2.3) is
  `sweepRunTotal_of_cls` from the facts above (track W7);
* `FDataOK` (the field `fdata`).
`sweepMay` / `sweepMust`: the theorem of the sweeps the leaf takes (`sweepLeftT_nest`) at
`sweepStat_of_states`.  `doneCall`: the theorem of the `%done` run (`memDoneCallS2_nest`) at
`memDoneStat_of_states`, whose `hsure` is the leaf's premise and whose `hrun` is `DoneRunTotal` at
the leaf's premise `FinalSt`. -/
theorem nestOwn_of_m2 {F : FinData} {st : PSt} {env : Comp.CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {S : Noun} {P Pf : Noun → Prop} {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun}
    {kids : Noun → List Noun} {nout : Noun → NeedOrd}
    (hgate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
      InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl)
    (hana : CodeAna CODE) (hsnd : snP st.long = sfSnd CODE)
    (hrs : r.scc = tapList S) (hre : r.env = env) (hef : EnvFrom env CODE COLE)
    (hring : env.ring = ringOf COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u JH = some (A 0))
    (hsof : ∀ ms p q c nb, SofIsTest env CODE ms p q c nb)
    (hxc : xs.cod = nommOf CODE) (hjet : ∀ c, xs.jet c = false) (hab : Above ht h P Pf)
    (htie : ∀ k ∈ r.scc, ∃ (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      k = C (C cape.toNoun DATA) FOL ∧ inl k = some nm ∧ r.info k = ⟨nm, cape, DATA, fuel⟩ ∧ NoAx0 nm ∧
      ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hlow : ∀ b ∈ r.scc, ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none (r.info b).nm)
    (hneed : CalleeNeedTotal env r) (halloc : ∀ c n, env.need c = some n → OrdAlloc n)
    (hfd : FDataOK F st r xs order kids St.empty) :
    CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h →
    (∀ (s : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
      LoopR r.scc (fun _ => []) nout (QK env (Compiler.RKD SC0 MO0 inl Pf) P S x) s.ml s.sure ML CACHE →
      MemDoneStat st env SC0 CODE JETS CALLS JH inl ht D h S r xs order kids s b →
      MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout env
        (Compiler.RKD SC0 MO0 inl Pf) P S x s keep (A 1) (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR)) (A 0) csiBody
        S CODE (C JETS CALLS) JH (C NR CR) b ML CACHE) →
    (∀ (mode : Mode) (top : Noun → NeedOrd) (TOP : Noun) (s : St Noun NeedOrd) (b ML CACHE : Noun), b ∈ r.scc →
      QK env (Compiler.RKD SC0 MO0 inl Pf) P S x CACHE →
      SweepStat env SC0 CODE JETS CALLS JH inl P r xs order kids mode top s b →
      SweepLeftT r xs order kids inl env (fun _ => False) P S x mode top TOP s S CODE (C JETS CALLS) JH b ML CACHE) →
    LoopOwn F st S CODE JETS CALLS JH NR CR r xs order kids nout env inl (fun _ => False)
      (Compiler.RKD SC0 MO0 inl Pf) P x (St.empty : St Noun NeedOrd) := by
  intro _ hdn hsw
  have hrun : DoneRunTotal r xs (snP st.long) order kids St.empty := by
    rw [hsnd]
    refine doneRunTotal_of_items hana (hre ▸ hef) (fun c n h => halloc c n (hre ▸ h)) fun b hb => ?_
    obtain ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, hn, hcode⟩ := htie b hb
    refine ⟨by rw [hinfo]; exact hn, by rw [hinfo]; exact hcode, fun c hc hm => ?_⟩
    rw [hre]
    exact hneed b hb c hc hm
  have hsrt : ∀ top Dst, SweepRunTotal r xs order kids top Dst := fun top Dst =>
    sweepRunTotal_of_cls (inl := inl) hana hre hef hxc hjet hab htie hlow hneed top Dst
  have hst : ∀ (mode : Mode) (top : Noun → NeedOrd) (s : St Noun NeedOrd) (b : Noun), b ∈ r.scc →
      (lazeReal xs mode (envSw r xs order kids top s) (r.info b)).isSome = true →
      SweepStat env SC0 CODE JETS CALLS JH inl P r xs order kids mode top s b := by
    intro mode top s b hb hl
    obtain ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, hn, hcode⟩ := htie b hb
    have hl' := hlow b hb
    have hnd := hneed b hb
    rw [hinfo] at hl' hnd hl
    exact sweepStat_of_states hgate hana hre hef hxc hjet hab hbe hinl hinfo hn hcode hl' hnd hl
  exact
    { sweepMay := fun s b ML CACHE hb hd hR =>
        hsw Mode.may _ (A 0) s b ML CACHE hb hR.1.2.2.2
          (hst _ _ s b hb (sweepRunTotal_lazeReal (hsrt _ _) (fun h => by cases h) s hd b hb))
      doneCall := fun s keep b ML CACHE hb hfs hsu hR => by
        refine hdn s keep b ML CACHE hb hR ?_
        obtain ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, hn, hcode⟩ := htie b hb
        have hl' := hlow b hb
        have hnd := hneed b hb
        have hr := hrun s hfs b hb nm cape DATA FOL hbe (by rw [hinfo]) (by rw [hinfo]) (by rw [hinfo])
        rw [hinfo] at hl' hnd
        rw [hsnd] at hr
        have hs := entInv_finalSt (entKeep_alloc { r with laze := lazeReal xs } (snP st.long) order kids) hfs
        obtain ⟨nex, g1, e⟩ := doneRun_some (r := { r with laze := lazeReal xs }) (order := order) (kids := kids)
          hana (hre ▸ hef) (fun c n h => halloc c n (hre ▸ h)) hs hn hcode (fun c hc hm => hre ▸ hnd c hc hm)
        exact memDoneStat_of_states hgate hana hsnd hrs hre hef hring hhot hsof hbe hinl hinfo hn hcode hl'
          (fun c hc _ => hsu c hc) hnd ⟨nex, g1, e, hr nex g1 e⟩
      sweepMust := fun TOP _ s b ML CACHE hb hd hR =>
        hsw Mode.must _ TOP s b ML CACHE hb hR.1.2.2.2 (hst _ _ s b hb (sweepRunTotal_lazeReal (hsrt _ _)
          (fun _ _ hd' => needNormal_mustSt (fun c n h => canon_of_ordAlloc (halloc c n (hre ▸ h))) hd') s hd b hb))
      fdata := hfd }

open Comp in
/-- **THE LEAF `NestLoopLeaves.own` AT THE TABLE FROM THE M2 STATEMENTS**: `nestOwn_of_m2` at the
table's environment `envTab`, its code noun, `+inlined` of the model's code table, the domain
`InSc sc`, the SCC of `b` and its height.  The need at the callees is `calleeNeedTotal_tab` (M2.1),
the code entries `codeOf_inl_tab`, `NoAx0` is `inlSt_noAx0`, the field `low` is `nestLow_tab`.
What stays a premise beside the M2 statements and `FDataOK`: the invariants of the table
(`CodeClosed`, `InfoCalls`, `TrapCalls`, `FlagsLoob`, `NoAx0` of the entries, `SccsIs`,
`SccsClosedM`, the heights), the state facts `hgate`, `hana`, `hef`, `hhot`, the choices of the
configuration (`hsnd`, `hrs`, `hre`, `hxc`, `hjet`, `hsof`: `sofIsTest_envOf` at the gate's choice of
`sof`) and its tie to `+inlined` (`htie`). -/
theorem nestOwn_tab {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {F : FinData} {st : PSt}
    {μ : Type} [NestKind μ] {MO0 : μ} {JETS COLE hh : Noun} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    {ht : Noun → Nat} {b : Bell} {P Pf : Noun → Prop} {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {nout : Noun → NeedOrd}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    (hbs : ∃ S, FinMap.get sc b = some S)
    (hgate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
      InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
        (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code)) (hsnd : snP st.long = sfSnd (codeNoun flagsOf L.code))
    (hrs : r.scc = sccL L b) (hre : r.env = envTab L COLE hh sof)
    (hef : EnvFrom (envTab L COLE hh sof) (codeNoun flagsOf L.code) COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u (A 0) = some (A 0))
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE hh sof) (codeNoun flagsOf L.code) ms p q c nb)
    (hxc : xs.cod = nommOf (codeNoun flagsOf L.code)) (hjet : ∀ c, xs.jet c = false)
    (hab : Above ht (ht b.toNoun) P Pf)
    (htie : ∀ k ∈ r.scc, ∃ (b' : Bell) (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      b'.toNoun = k ∧ k = C (C cape.toNoun DATA) FOL ∧ Compiler.inlSt L.code k = some nm ∧
      r.info k = ⟨nm, cape, DATA, fuel⟩)
    (hfd : FDataOK F st r xs order kids St.empty) :
    CCBelowD (envTab L COLE hh sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
      (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) →
    (∀ (s : St Noun NeedOrd) (keep : Bool) (k ML CACHE : Noun), k ∈ r.scc →
      LoopR r.scc (fun _ => []) nout (QK (envTab L COLE hh sof)
        (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P (FinMap.setNoun (sccSet L.code b)) x)
        s.ml s.sure ML CACHE →
      MemDoneStat st (envTab L COLE hh sof) (sccsNoun sc) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) (FinMap.setNoun (sccSet L.code b)) r xs order kids s k →
      MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout
        (envTab L COLE hh sof) (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P
        (FinMap.setNoun (sccSet L.code b)) x s keep (A 1)
        (kidsOf (FinMap.setNoun (sccSet L.code b)) (C (codeNoun flagsOf L.code) (C JETS (callsNoun L))) (A 0) (C NR CR))
        (A 0) csiBody (FinMap.setNoun (sccSet L.code b)) (codeNoun flagsOf L.code) (C JETS (callsNoun L)) (A 0)
        (C NR CR) k ML CACHE) →
    (∀ (mode : Mode) (top : Noun → NeedOrd) (TOP : Noun) (s : St Noun NeedOrd) (k ML CACHE : Noun), k ∈ r.scc →
      QK (envTab L COLE hh sof) (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P
        (FinMap.setNoun (sccSet L.code b)) x CACHE →
      SweepStat (envTab L COLE hh sof) (sccsNoun sc) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) P r xs order kids mode top s k →
      SweepLeftT r xs order kids (Compiler.inlSt L.code) (envTab L COLE hh sof) (fun _ => False) P
        (FinMap.setNoun (sccSet L.code b)) x mode top TOP s (FinMap.setNoun (sccSet L.code b))
        (codeNoun flagsOf L.code) (C JETS (callsNoun L)) (A 0) k ML CACHE) →
    LoopOwn F st (FinMap.setNoun (sccSet L.code b)) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0) NR CR r xs
      order kids nout (envTab L COLE hh sof) (Compiler.inlSt L.code) (fun _ => False)
      (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P x (St.empty : St Noun NeedOrd) := by
  have hkey : ∀ k ∈ r.scc, ∀ b' : Bell, b'.toNoun = k → ∃ e, FinMap.get L.code b' = some e := by
    intro k hk b' e
    subst e
    rw [hrs] at hk
    exact (mem_sccL.1 hk).1
  refine nestOwn_of_m2 (COLE := COLE) hgate hana hsnd hrs hre hef rfl hhot hsof hxc hjet hab ?_ ?_ ?_
    (envTab_need_alloc L COLE hh sof) hfd
  · intro k hk
    obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
    exact ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, Compiler.inlSt_noAx0 hax hinl,
      codeOf_inl_tab hC hI hT hFL (hkey k hk b' hb') (hb' ▸ hinl)⟩
  · exact nestLow_tab hC hI hT hsi hcl hR hS hbs hrs (fun k hk => by
      obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
      exact ⟨b', hb', by rw [hinfo]; exact hinl⟩)
  · exact calleeNeedTotal_tab hC hI hT (fun k hk => by
      obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
      exact ⟨b', hb', hkey k hk b' hb', by rw [hinfo]; exact hinl⟩)

open Comp in
/-- **THE LEAVES OF A LOOP AT THE TABLE FROM THE M2 STATEMENTS** (the record `NestLoopLeaves` the
leaf `TableLeaves.loop` asks at a rest of the loop of the SCC of `b`): `own` is `nestOwn_tab`, `low`
is `nestLow_tab`, `ring` holds by definition of `envTab`; the other fields are the premises named
after them: the CHOICES `hrs`, `hkd`, `hord`, `hxc`, `hre`, the STATE FACTS `hco`, `hcm`, `hrin`,
`hhot`, and `henv` (`LoopEnvIs`: the table's environment reads at the members what the model's loop
ends with; a model fact that is NOT one of the M2 statements).  So, at the table, what this record
asks beyond state facts, invariants of the table and choices is exactly:
`FDataOK` and `LoopEnvIs` (`SweepRunTotal` is a theorem since track W7, `DoneRunTotal` since track W28). -/
theorem nestLoopLeaves_tab {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {F : FinData}
    {st : PSt} {μ : Type} [NestKind μ] {MO0 : μ} {JETS COLE hh : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {ht : Noun → Nat} {b : Bell} {P Pf : Noun → Prop}
    {x : GenRest} {NR CR : Noun} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {nout : Noun → NeedOrd}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    (hbs : ∃ S, FinMap.get sc b = some S)
    (hgate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
      InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
        (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code)) (hsnd : snP st.long = sfSnd (codeNoun flagsOf L.code))
    (hrs : r.scc = sccL L b) (hre : r.env = envTab L COLE hh sof)
    (hkd : kids = kidsL (kidsOf (FinMap.setNoun (sccSet L.code b)) (C (codeNoun flagsOf L.code) (C JETS (callsNoun L)))
      (A 0) (C NR CR)))
    (hord : order = dfsOrder kids r.scc)
    (hco : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hrin : ∀ b, RinOk (ringOf COLE b))
    (hef : EnvFrom (envTab L COLE hh sof) (codeNoun flagsOf L.code) COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u (A 0) = some (A 0))
    (hsof : ∀ ms p q c nb, SofIsTest (envTab L COLE hh sof) (codeNoun flagsOf L.code) ms p q c nb)
    (hxc : xs.cod = nommOf (codeNoun flagsOf L.code)) (hjet : ∀ c, xs.jet c = false)
    (hab : Above ht (ht b.toNoun) P Pf)
    (htie : ∀ k ∈ r.scc, ∃ (b' : Bell) (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      b'.toNoun = k ∧ k = C (C cape.toNoun DATA) FOL ∧ Compiler.inlSt L.code k = some nm ∧
      r.info k = ⟨nm, cape, DATA, fuel⟩)
    (henv : LoopEnvIs (envTab L COLE hh sof) (snP st.long) r xs order kids St.empty)
    (hfd : FDataOK F st r xs order kids St.empty) :
    NestLoopLeaves F st (envTab L COLE hh sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
      (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) (FinMap.setNoun (sccSet L.code b)) P Pf x NR CR
      r xs order kids nout COLE :=
  { sccEq := hrs
    kidsEq := hkd
    ordEq := hord
    codEq := hxc
    envEq := hre
    cole := hco
    coleMap := hcm
    ring := rfl
    rinOk := hrin
    hot := hhot
    low := nestLow_tab hC hI hT hsi hcl hR hS hbs hrs (fun k hk => by
      obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
      exact ⟨b', hb', by rw [hinfo]; exact hinl⟩)
    own := nestOwn_tab hC hI hT hFL hax hsi hcl hR hS hbs hgate hana hsnd hrs hre hef hhot hsof hxc hjet hab htie
      hfd
    henv := henv }

/-! ## The two leaves at a reached state (track K56, aim 2) -/

/-- **The configuration the leaf `TableLeaves.loop` is answered with**, for the SCC of `b`: the
members `sccL L b`, the data `infoT L` (the nomm of `+inlined` with no hot jet, `less`) and the laze `lazeReal (xT L)` of the table's own configuration `cfgT`, at THE GATE'S
ENVIRONMENT `envTab L COLE ~ sof`.  It is NOT `tabCfg L b (tabEnv L b)`: that one is
`cfgRealSS2 ⟨sccL L b, infoT L, envSofT L b, lazeReal (xT L)⟩ (xT L) (snP L) ..` up to
unfolding (`cfgSof`, `cfgT`), the same in every component but the environment: `envSofT` has no
ring, the table below `b` only, and the masked test `sofT`, where the record `NestLoopLeaves` fixes
(`envEq`, `ring`) the environment of the callers: the rings of `call.cole`, the table at every bell,
the gate's `sof`. -/
noncomputable def rTab (L : LongB FinMap) (COLE : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (b : Bell) : RealCfg :=
  ⟨sccL L b, infoT L, envTab L COLE (A 0) sof, lazeReal (xT L)⟩

/-- **`single` of the code table is a singleton test** (`Compiler.SingleScc` at `singleOf`): a set
noun `[x ~ ~]` lists one bell, so a key whose SCC noun passes the test is its SCC's only member. -/
theorem singleScc_of (L : LongB FinMap) : Compiler.SingleScc L.code (Compiler.singleOf L.code) := by
  intro c hs hc d hd
  have hcm : c.toNoun ∈ sccL L c := mem_sccL.2 ⟨hc, Compiler.Reach.refl c, Compiler.Reach.refl c⟩
  have hdm : d.toNoun ∈ sccL L c := mem_sccL.2 hd
  unfold Compiler.singleOf at hs
  unfold sccL at hcm hdm
  generalize FinMap.setNoun (sccSet L.code c) = N at hs hcm hdm
  match N, hs with
  | Noun.cell x (Noun.cell (Noun.atom 0) (Noun.atom 0)), _ =>
    simp only [tapList, List.nil_append, List.mem_singleton] at hcm hdm
    exact Compiler.inl_bell_inj (hdm.trans hcm.symm)

/-- **THE MODEL OF `+inlined` ANSWERS AT EVERY KEY OF A CLOSED TABLE** (track W2: the field
`LoopLeft.inl` is a theorem): `inlinedM_returns_ex` at the table's `calls` (`callsOf_of`) and SCC
test (`singleScc_of`), then `inlOf_C`.  Its premises are invariants of the reached states
(`PGood2.closed`, `PGood4.info`). -/
theorem inlSt_some {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) {b : Bell}
    (hb : ∃ e, FinMap.get L.code b = some e) : ∃ nm, Compiler.inlSt L.code b.toNoun = some nm := by
  obtain ⟨e, he⟩ := hb
  obtain ⟨f, m, hm⟩ := Compiler.inlinedM_returns_ex (hot := fun _ => false) hC hI (Compiler.callsOf_of _)
    (singleScc_of L) b e he
  exact ⟨m, Compiler.inlOf_C hm⟩

open Comp in
/-- **WHAT IS HONESTLY LEFT OF THE LEAF `TableLeaves.loop` AT A REACHED STATE** (track K56), for the
SCC of `b` and the pill's `kids` (`kids`), at the configuration `rTab`, `xT`, the DFS order of
`kids`.  Each field is a statement of the Lean models alone; none speaks of the pill's run. -/
structure LoopLeft (F : FinData) (st : PSt) (COLE : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (b : Bell) (kids : Noun → List Noun) : Prop where
  /-- MODEL FACT (`LoopEnvIs`, the field `henv`): the table reads at the members what the loop at
  `rTab` ends with.  `tabOf_agree` gives this for the loop at the table's OWN configuration
  (environment `envSofT`); missing is the congruence that carries it to `rTab`: the loop's final
  state does not read the rings of the environment (track M's L3) nor the environment outside what
  the SCC reaches, and the gate's `sof` agrees with the masked `sofT` at the calls of the members
  (a `CfgAgree` for `compileSccIn_congr`). -/
  envIs : LoopEnvIs (envTab st.long COLE (A 0) sof) (snP st.long) (rTab st.long COLE sof b) (xT st.long)
    (dfsOrder kids (sccL st.long b)) kids St.empty
  /-- The field `LoopOwn.fdata` (not M2). -/
  fdata : FDataOK F st (rTab st.long COLE sof b) (xT st.long) (dfsOrder kids (sccL st.long b)) kids St.empty

open Comp in
/-- **THE LEAVES `TableLeaves.oneOut` AND `TableLeaves.loop` AT A REACHED STATE** (track K56, aim 2;
a theorem BESIDE the top): at a `PGood6` state with `jets-hot = ~`, at the state's table, `sccs`,
`jets`, `mono.cache` and `call.cole`, both fields follow from
* `hFL` (`FlagsLoob`: a hypothesis as in `gateRestAt_of_leaves`; a theorem at `OptTotal`),
* `hsof` (the gate's choice of `sof`: `sofIsTest_envOf`, `rfl` at `sofTest`),
* `LoopLeft` at every SCC that goes through the loop, at the pill's `kids` of each rest's cache
  (its fields: `envIs`, `fdata`; `ranked` is a theorem, `ranked_real`, `inl` is one,
  `inlSt_some`, and so are `may` / `must` since track W7, `sweepRunTotal_of_cls`, and `run` since
  track W28, `doneRunTotal_of_items`).
Everything else `nestLoopLeaves_tab` asks is discharged here: the invariants of the table and the
state facts from `PGood6` (as `gateRestAt_of_leaves` reads them; `NoAx0` and "no member has the sock
`%void`" from `InvB`), the choices by `rfl` (`hsnd`: `snP` IS `sfSnd` of the code noun; `hkd`: the
configuration takes the pill's `kids`, so the table's `kidsT` is not needed; `hxc`:
`nommOf_codeNoun`), `hef` by `envOf_from`, the tie `htie` from `infoT`, `inlSt_inlOf` and
`inlSt_some` (track W2; it was the field `LoopLeft.inl`).
Track K57: AT ANY KIND `MO0` (it was the kind `Noun`, the state's `mono.cache`; nothing in the proof
read it), and the loop's leaves are at the given `F` and the state itself (they were under an `∃`
that this proof filled with exactly these): the two statements are the fields `oneOut` and `loop` of
`TableLeaves F st0 st.long st.cache.sccs st.jets COLE MO0 ~ sof`.  The state `st0` of the loops'
leaves (it names `F st0` and the `+sound` test `snP st0.long`) need only have the table of the gate's
state `st` (`hL`): `SccFinal` asks the pairs of `FinW F st0` at the state BEFORE `+scc-of`, while
the gate runs at the state after it (`Glue.sccFinal_of_m2`). -/
theorem tableLeaves_of_m2 {Cls : Straight (TreapMap mugF) → Prop} {st0 st : PSt} {COLE : Noun} (F : FinData)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) {μ : Type} [NestKind μ] (MO0 : μ)
    (hL : st0.long = st.long) (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hsof : ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb)
    (hleft : ∀ b, InSc st.cache.sccs b → doneT st.long b = false → ∀ NR CR : Noun,
      LoopLeft F st0 COLE sof b (kidsL (kidsOf (FinMap.setNoun (sccSet st.long.code b))
        (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) (A 0) (C NR CR)))) :
    (∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b, InSc st.cache.sccs b → doneT st.long b = true → ¬ OneCls st.long COLE (A 0) b →
        OneCalleeS (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) MO0
          (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht
          (InSc st.cache.sccs) b) ∧
    (∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b, InSc st.cache.sccs b → doneT st.long b = false → ∀ (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun),
        Above ht (ht b.toNoun) P Pf →
        LoopRest (envTab st.long COLE (A 0) sof)
          (Compiler.RKD (sccsNoun st.cache.sccs) MO0
            (Compiler.inlSt st.long.code) Pf) P (FinMap.setNoun (sccSet st.long.code b)) x NR CR →
        ∃ (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
          (nout : Noun → NeedOrd),
          NestLoopLeaves F st0 (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs)
            MO0 (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) (A 0)
            (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) (ht b.toNoun)
            (FinMap.setNoun (sccSet st.long.code b)) P Pf x NR CR r xs order kids nout COLE) := by
  obtain ⟨L0, j0, h0, c0⟩ := st0
  obtain rfl : L0 = st.long := hL
  have hg5 := hg6.good5
  have hC := hg5.good4.good3.good2.closed
  have hI := hg5.good4.info
  have hT : TrapCalls st.long.code := trapCalls_of_sites hg5.good4.sites
  obtain ⟨lib, hib⟩ := hg5.invB
  have hax := invB_noAx0 hib
  have hkey : ∀ b, InSc st.cache.sccs b → ∃ e, FinMap.get st.long.code b = some e := by
    rintro b ⟨S, hS⟩
    have hself := (hg5.good4.good3.good2.cache.sccs b S hS).1
    rw [hg5.sccsIs b S hS] at hself
    exact (sccSet_get.1 hself).1
  refine ⟨oneOut_of_m2 hC hI hT hax hkey, ?_⟩
  intro ht hR hS b hb hd P Pf x NR CR hab _
  have lf := hleft b hb hd NR CR
  obtain ⟨CALL, hcm0, -, -⟩ := hg5.good4.good3.good2.good.jets.1
  have G : InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun flagsOf st.long.code)
      st.jets (callsNoun st.long) CALL st.hot (sccsNoun st.cache.sccs) (Compiler.inlSt st.long.code) := by
    have h := inlGateSt_good hg5 flagsOf hcm0 (JH := st.hot) (by rw [hh]; exact IsMap.nil)
    rw [show hotOf CALL st.hot = fun _ => false by rw [hh, hotOf_nil]] at h
    exact h
  rw [hh] at G
  obtain ⟨-, -, -, -, -, ca, -, -, hca, h190⟩ := gateCole_of_good hg6
  have hcm : IsMap mugF COLE := by
    have hce : COLE = ca := Option.some.inj (hcole.symm.trans h190)
    rw [hce]
    exact hca
  have htie : ∀ k ∈ sccL st.long b, ∃ (b' : Bell) (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      b'.toNoun = k ∧ k = C (C cape.toNoun DATA) FOL ∧ Compiler.inlSt st.long.code k = some nm ∧
      infoT st.long k = ⟨nm, cape, DATA, fuel⟩ := by
    intro k hk
    obtain ⟨m, rfl⟩ := sccL_bell hk
    obtain ⟨e, he⟩ := (mem_sccL.1 hk).1
    obtain ⟨nm, hnm⟩ := inlSt_some hC hI ⟨e, he⟩
    have hio := inlSt_inlOf hC ⟨e, he⟩ hnm
    have hv := hib.bellNV m e.nomm (by simp [realOf, tget_fin, he])
    obtain ⟨less, fol⟩ := m
    cases less with
    | void => exact absurd rfl hv
    | mk cape data =>
      refine ⟨_, nm, cape, data, fol, 0, rfl, rfl, hnm, ?_⟩
      unfold infoT
      rw [bellN_toNoun]
      simp only [hio]
      rfl
  exact ⟨rTab st.long COLE sof b, xT st.long, _, _, fun _ => NeedOrd.none,
    nestLoopLeaves_tab (r := rTab st.long COLE sof b) (xs := xT st.long) hC hI hT hFL hax hg5.sccsIs
      hg5.sccsClosed hR hS hb ⟨_, _, _, CALL, G⟩ (codeAna_of_good hg5) rfl rfl rfl rfl rfl hcole hcm
      (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) (envOf_from _ _ _ _ _)
      (fun c u hu => by have h := (ringAtG_of_good hg6 hh hcole c).2.2 u hu; rw [hh] at h; exact h)
      hsof (nommOf_codeNoun flagsOf st.long.code).symm (fun _ => rfl) hab htie lf.envIs lf.fdata⟩

#check @LoopAnswers
#check @loopAnswers
#print axioms loopAnswers
#check @CalleeNeedTotal
#check @DoneRunTotal
#check @doneRunTotal_of_old
#check @doneRun_pre
#check @doneRun_some
#check @doneRunTotal_of_items
#print axioms doneRunTotal_of_items
#check @SweepRunTotal
#check @sweepRunTotal_lazeReal
#check @sweepRunTotal_of_lazeReal
#check @sweepRunTotal_of_cls
#print axioms sweepRunTotal_of_cls
#check @FDataOK
#check @calleeNeedTotal_tab
#check @oneOut_of_m2
#check @nestOwn_of_m2
#check @nestOwn_tab
#check @nestLoopLeaves_tab
#check @rTab
#check @LoopLeft
#check @singleScc_of
#check @inlSt_some
#print axioms inlSt_some
#check @tableLeaves_of_m2
#print axioms calleeNeedTotal_tab
#print axioms oneOut_of_m2
#print axioms nestOwn_of_m2
#print axioms nestOwn_tab
#print axioms nestLoopLeaves_tab
#print axioms tableLeaves_of_m2
#check @runPre_of_env
#print axioms runPre_of_env
#check @doneRun_pre

end Glue
end SkaModel
end Formalization
