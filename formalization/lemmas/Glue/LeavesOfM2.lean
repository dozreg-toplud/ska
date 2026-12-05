import lemmas.Glue.ClassStatic

/-! # The leaves of the gate record from the model's totality (track K55, aim 3)

K54's M2 list as NAMED statements, and the leaves under `hT.env` that follow from them and from
state facts.  Nothing here is used by `Glue.full17_top`: these are theorems BESIDE the top.  No
statement of this file is a hypothesis of anything; the M2 statements are `def`s of kind `Prop`,
NOT PROVED (the totality track's work list).

* `LoopAnswers` (M2.1), `DoneRunTotal` (M2.2), `SweepRunTotal` (M2.3); M2.4 is `OneAnsT`
  (`Glue/GateTableLeaves.lean`, the leaf `TableLeaves.ans` itself) and M2.5 is
  `Nonempty (Ranked (cfgRealSS2 ..))` (the field `LoopOwn.ranked` itself);
* `CalleeNeedTotal`: what the member classes read of M2.1 (a need of the callers' environment at
  every callee of a member outside the SCC); `calleeNeedTotal_tab`: it follows from `LoopAnswers`
  at the table's environment;
* `oneOut_of_m2`: the leaf `TableLeaves.oneOut` from `LoopAnswers` (its premise `¬ OneCls` is
  false: `oneCls_of_states`);
* `nestOwn_of_m2`: the leaf `NestLoopLeaves.own` (so `LoopOwn.sweepMay`, `sweepMust`, `doneCall`,
  `ranked`) at any configuration from state facts, `CalleeNeedTotal`, `DoneRunTotal`,
  `SweepRunTotal`, `Ranked`, and `FDataOK` (the field `fdata`: not M2, not looked at);
* `nestOwn_tab`: the same at the table's environment, code noun, `+inlined` and domain, from
  `LoopAnswers` and the table's invariants (`codeOf_inl_tab`, `nestLow_tab`, `inlSt_noAx0`);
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
table `tabSt cf L c`, that is `tabAt (tabSrc cf L) (rkT L) c`: `compileSccIn` on the configuration
`tabCfg cf L c` of the SCC of `c`, at the table below `c`.  Fuel: `loopFuel` (a fuel at which the
loop answers, if there is one: so the statement is "there is a fuel").  States: the loop starts at
`St.empty`.  Asked at EVERY key of the code table whose SCC goes through the loop, also at one the
pill never compiles (K54's 1.1: a dropped call, a cell memo key). -/
def LoopAnswers (cf : Nat) (L : LongB FinMap) : Prop :=
  ∀ c, (∃ e, FinMap.get L.code c = some e) → doneT L c = false → ∃ s, tabSt cf L c = some s

/-- **WHAT THE MEMBER CLASSES READ OF M2.1**: the callers' environment has a need at every direct
callee and trap of a member's nomm that is not a member.  At the table: `calleeNeedTotal_tab`. -/
def CalleeNeedTotal (env : Comp.CallEnv) (r : RealCfg) : Prop :=
  ∀ b ∈ r.scc, ∀ c, (c ∈ Comp.callBells (r.info b).nm ∨ c ∈ Comp.trapBells (r.info b).nm) → c.toNoun ∉ r.scc →
    ∃ nb, env.need c = some nb

open Comp in
/-- **M2.2: THE `%done` RUN OF A MEMBER ANSWERS, AND ITS FINISH, AT EVERY STATE OF THE FINAL PASS.**
Model functions: `runLCS2` (the soft `+run` on the fixed model) of the member's nomm at the goal
`%done`, on the environment `envDoneS2` of the state, and `MemFinS2` (`shapeCol` at the member's
fuel `(r.info b).fuel`, `needOrdAllocRegs`, `sureOf`, `finishLFCS2`, and the finish of the second
compile where the need changed).  Fuel: `runLCS2` has none; `shapeCol` takes the member's.  States:
`FinalSt`: the state after ANY prefix of the final pass of the loop from `st0`, from the state the
sweeps left.  NOTE: asked for EVERY member at every such state, not only the member the pass is at
(the leaf `LoopOwn.doneCall` is: the gate's predicate of the states, `Compiler.MemGateAt`, does not
see the bell). -/
def DoneRunTotal (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) (st0 : St Noun NeedOrd) : Prop :=
  ∀ s, FinalSt (cfgRealSS2 r xs snd order kids) st0 s → ∀ b ∈ r.scc,
    ∀ (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      b = C (C cape.toNoun DATA) FOL → r.info b = ⟨nm, cape, DATA, fuel⟩ →
      ∃ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
        runLCS2 (envDoneS2 { r with laze := lazeReal xs } snd order kids s) snd Option.none nm
          (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
        MemFinS2 { r with laze := lazeReal xs } snd order kids s b cape DATA FOL nm fuel nex g1

/-- **M2.3: THE MODEL'S `+run-shape` ANSWERS IN A SWEEP.**  Model function: `lazeReal xs mode` on
the sweep's environment `envSw r xs order kids top s` and the member's data `r.info b` (its fuel
`(r.info b).fuel`).  The leaves read it at `mode := %may`, `top := fun _ => NeedOrd.none` and at
`mode := %must`, `top := topOf c (maySweep c st0)`.  States: EVERY state `s`: the leaves
`LoopOwn.sweepMay` / `sweepMust` are asked at every state with `LoopRS`, which says nothing of the
state's content (to ask them at the states of the sweeps only is aim 1's generalization for the
sweeps' gates; not done). -/
def SweepRunTotal (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun) (mode : Mode)
    (top : Noun → NeedOrd) : Prop :=
  ∀ (s : St Noun NeedOrd), ∀ b ∈ r.scc,
    (lazeReal xs mode (envSw r xs order kids top s) (r.info b)).isSome = true

/-- **The field `fdata` of `LoopOwn`, named** (NOT M2, not looked at by track K55): the `F` the
prover picks admits the data of a member's `%done` compile at the states of the final pass
(`FinS2 D` is the smallest such `F`), and the bell is a key of `code`. -/
def FDataOK (F : FinData) (st : PSt) (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
    (st0 : St Noun NeedOrd) : Prop :=
  ∀ (n : Nat) (sw : St Noun NeedOrd) (pre post : List Noun) (cape : Cape) (DATA FOL : Noun) (nm : Nomm)
    (ord : NeedOrd) (pes : Option NeedOrd),
    sweepsOf (cfgRealSS2 r xs (snP st.long) order kids) n st0 = some sw →
    r.scc = pre ++ C (C cape.toNoun DATA) FOL :: post →
    FinAt { r with laze := lazeReal xs } (snP st.long) order kids
      (pre.foldl (doneStep r xs (snP st.long) order kids) sw) (C (C cape.toNoun DATA) FOL) cape DATA nm ord pes →
    F st ⟨Sock.mk cape DATA, FOL⟩ (envDoneS2 { r with laze := lazeReal xs } (snP st.long) order kids
        (pre.foldl (doneStep r xs (snP st.long) order kids) sw)) nm ord pes ∧
      (realOf st.long.code ⟨Sock.mk cape DATA, FOL⟩).isSome

/-! ## The leaves -/

/-- **`CalleeNeedTotal` AT THE TABLE FROM M2.1** (`tabNeed_inl` at every member): the members are
keys of the code table and the configuration's nomms are those of `+inlined` (`htie`). -/
theorem calleeNeedTotal_tab (cf : Nat) {L : LongB FinMap} {COLE h : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {r : RealCfg}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (htie : ∀ k ∈ r.scc, ∃ b' : Bell, b'.toNoun = k ∧ (∃ e, FinMap.get L.code b' = some e) ∧
      Compiler.inlSt L.code k = some (r.info k).nm)
    (hst : LoopAnswers cf L) : CalleeNeedTotal (envTab cf L COLE h sof) r := by
  intro k hk c hc _
  obtain ⟨b', rfl, hbk, hn⟩ := htie k hk
  exact tabNeed_inl cf (h := h) hC hI hT hbk hn hst c (hc.imp (callBells_infos _ c) id)

/-- **THE LEAF `TableLeaves.oneOut` FROM M2.1** (K53's F.3): under the loop's totality every key of
the code table is in the class `OneCls` (`oneCls_of_states`), so the leaf, asked under `¬ OneCls`,
is asked at no bell.  `hkey`: a bell of `sccs.cache` is a key of the code table (a state fact). -/
theorem oneOut_of_m2 (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {JETS COLE MO0 h : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hkey : ∀ b, InSc sc b → ∃ e, FinMap.get L.code b = some e)
    (hst : LoopAnswers cf L) :
    ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
      ∀ b, InSc sc b → doneT L b = true → ¬ OneCls cf L COLE h b →
        OneCalleeS (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
          (Compiler.inlSt L.code) ht (InSc sc) b :=
  fun _ _ _ b hb _ hn => absurd (oneCls_of_states cf hC hI hT hax (hkey b hb) hst) hn

open Comp in
/-- **THE LEAF `NestLoopLeaves.own` FROM THE M2 STATEMENTS** (so the fields `sweepMay`, `sweepMust`,
`doneCall` and `ranked` of `LoopOwn`): at any configuration, from
* STATE FACTS AND CHOICES, each a theorem at a reached state or a field of `NestLoopLeaves` (the
  list is `memDoneStat_of_states`'s and `sweepStat_of_states`'s): `hgate`, `hana`, `hsnd`, `hrs`,
  `hre`, `hef`, `hring`, `hhot`, `hsof`, `hxc`, `hjet`, `hab`, the tie `htie` of the
  configuration's data to `+inlined` with `NoAx0` and the code entries of the callees, `hlow`;
* THE MODEL'S TOTALITY: `CalleeNeedTotal` (M2.1), `DoneRunTotal` (M2.2), `SweepRunTotal` at the
  two sweeps (M2.3), `Ranked` (M2.5);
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
    (hneed : CalleeNeedTotal env r)
    (hrun : DoneRunTotal r xs (snP st.long) order kids St.empty)
    (hmay : SweepRunTotal r xs order kids Mode.may (fun _ => NeedOrd.none))
    (hmust : SweepRunTotal r xs order kids Mode.must
      (topOf (cfgRealSS2 r xs (snP st.long) order kids) (maySweep (cfgRealSS2 r xs (snP st.long) order kids) St.empty)))
    (hrk : Nonempty (Ranked (cfgRealSS2 r xs (snP st.long) order kids)))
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
    { ranked := hrk
      sweepMay := fun s b ML CACHE hb hR =>
        hsw Mode.may _ (A 0) s b ML CACHE hb hR.1.2.2.2 (hst _ _ s b hb (hmay s b hb))
      doneCall := fun s keep b ML CACHE hb hfs hsu hR => by
        refine hdn s keep b ML CACHE hb hR ?_
        obtain ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, hn, hcode⟩ := htie b hb
        have hl' := hlow b hb
        have hnd := hneed b hb
        have hr := hrun s hfs b hb nm cape DATA FOL fuel hbe hinfo
        rw [hinfo] at hl' hnd
        rw [hsnd] at hr
        exact memDoneStat_of_states hgate hana hsnd hrs hre hef hring hhot hsof hbe hinl hinfo hn hcode hl'
          (fun c hc _ => hsu c hc) hnd hr
      sweepMust := fun TOP _ s b ML CACHE hb hR =>
        hsw Mode.must _ TOP s b ML CACHE hb hR.1.2.2.2 (hst _ _ s b hb (hmust s b hb))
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
theorem nestOwn_tab (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {F : FinData} {st : PSt}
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
    (hrs : r.scc = sccL L b) (hre : r.env = envTab cf L COLE hh sof)
    (hef : EnvFrom (envTab cf L COLE hh sof) (codeNoun flagsOf L.code) COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u (A 0) = some (A 0))
    (hsof : ∀ ms p q c nb, SofIsTest (envTab cf L COLE hh sof) (codeNoun flagsOf L.code) ms p q c nb)
    (hxc : xs.cod = nommOf (codeNoun flagsOf L.code)) (hjet : ∀ c, xs.jet c = false)
    (hab : Above ht (ht b.toNoun) P Pf)
    (htie : ∀ k ∈ r.scc, ∃ (b' : Bell) (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      b'.toNoun = k ∧ k = C (C cape.toNoun DATA) FOL ∧ Compiler.inlSt L.code k = some nm ∧
      r.info k = ⟨nm, cape, DATA, fuel⟩)
    (hst : LoopAnswers cf L)
    (hrun : DoneRunTotal r xs (snP st.long) order kids St.empty)
    (hmay : SweepRunTotal r xs order kids Mode.may (fun _ => NeedOrd.none))
    (hmust : SweepRunTotal r xs order kids Mode.must
      (topOf (cfgRealSS2 r xs (snP st.long) order kids) (maySweep (cfgRealSS2 r xs (snP st.long) order kids) St.empty)))
    (hrk : Nonempty (Ranked (cfgRealSS2 r xs (snP st.long) order kids)))
    (hfd : FDataOK F st r xs order kids St.empty) :
    CCBelowD (envTab cf L COLE hh sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
      (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) →
    (∀ (s : St Noun NeedOrd) (keep : Bool) (k ML CACHE : Noun), k ∈ r.scc →
      LoopR r.scc (fun _ => []) nout (QK (envTab cf L COLE hh sof)
        (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P (FinMap.setNoun (sccSet L.code b)) x)
        s.ml s.sure ML CACHE →
      MemDoneStat st (envTab cf L COLE hh sof) (sccsNoun sc) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) (FinMap.setNoun (sccSet L.code b)) r xs order kids s k →
      MemDoneCallS2 { r with laze := lazeReal xs } (snP st.long) order kids (fun _ => []) nout
        (envTab cf L COLE hh sof) (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P
        (FinMap.setNoun (sccSet L.code b)) x s keep (A 1)
        (kidsOf (FinMap.setNoun (sccSet L.code b)) (C (codeNoun flagsOf L.code) (C JETS (callsNoun L))) (A 0) (C NR CR))
        (A 0) csiBody (FinMap.setNoun (sccSet L.code b)) (codeNoun flagsOf L.code) (C JETS (callsNoun L)) (A 0)
        (C NR CR) k ML CACHE) →
    (∀ (mode : Mode) (top : Noun → NeedOrd) (TOP : Noun) (s : St Noun NeedOrd) (k ML CACHE : Noun), k ∈ r.scc →
      QK (envTab cf L COLE hh sof) (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P
        (FinMap.setNoun (sccSet L.code b)) x CACHE →
      SweepStat (envTab cf L COLE hh sof) (sccsNoun sc) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) P r xs order kids mode top s k →
      SweepLeftT r xs order kids (Compiler.inlSt L.code) (envTab cf L COLE hh sof) (fun _ => False) P
        (FinMap.setNoun (sccSet L.code b)) x mode top TOP s (FinMap.setNoun (sccSet L.code b))
        (codeNoun flagsOf L.code) (C JETS (callsNoun L)) (A 0) k ML CACHE) →
    LoopOwn F st (FinMap.setNoun (sccSet L.code b)) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0) NR CR r xs
      order kids nout (envTab cf L COLE hh sof) (Compiler.inlSt L.code) (fun _ => False)
      (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P x (St.empty : St Noun NeedOrd) := by
  have hkey : ∀ k ∈ r.scc, ∀ b' : Bell, b'.toNoun = k → ∃ e, FinMap.get L.code b' = some e := by
    intro k hk b' e
    subst e
    rw [hrs] at hk
    exact (mem_sccL.1 hk).1
  refine nestOwn_of_m2 (COLE := COLE) hgate hana hsnd hrs hre hef rfl hhot hsof hxc hjet hab ?_ ?_ ?_ hrun hmay hmust
    hrk hfd
  · intro k hk
    obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
    exact ⟨nm, cape, DATA, FOL, fuel, hbe, hinl, hinfo, Compiler.inlSt_noAx0 hax hinl,
      codeOf_inl_tab cf hC hI hT hFL (hkey k hk b' hb') (hb' ▸ hinl)⟩
  · exact nestLow_tab cf hC hI hT hsi hcl hR hS hbs hrs (fun k hk => by
      obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
      exact ⟨b', hb', by rw [hinfo]; exact hinl⟩)
  · exact calleeNeedTotal_tab cf hC hI hT (fun k hk => by
      obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
      exact ⟨b', hb', hkey k hk b' hb', by rw [hinfo]; exact hinl⟩) hst

open Comp in
/-- **THE LEAVES OF A LOOP AT THE TABLE FROM THE M2 STATEMENTS** (the record `NestLoopLeaves` the
leaf `TableLeaves.loop` asks at a rest of the loop of the SCC of `b`): `own` is `nestOwn_tab`, `low`
is `nestLow_tab`, `ring` holds by definition of `envTab`; the other fields are the premises named
after them: the CHOICES `hrs`, `hkd`, `hord`, `hxc`, `hre`, the STATE FACTS `hco`, `hcm`, `hrin`,
`hhot`, and `henv` (`LoopEnvIs`: the table's environment reads at the members what the model's loop
ends with; a model fact that is NOT one of the M2 statements).  So, at the table, what this record
asks beyond state facts, invariants of the table and choices is exactly: `LoopAnswers`,
`DoneRunTotal`, `SweepRunTotal` at the two sweeps, `Ranked`, `FDataOK` and `LoopEnvIs`. -/
theorem nestLoopLeaves_tab (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {F : FinData}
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
    (hrs : r.scc = sccL L b) (hre : r.env = envTab cf L COLE hh sof)
    (hkd : kids = kidsL (kidsOf (FinMap.setNoun (sccSet L.code b)) (C (codeNoun flagsOf L.code) (C JETS (callsNoun L)))
      (A 0) (C NR CR)))
    (hord : order = dfsOrder kids r.scc)
    (hco : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hrin : ∀ b, RinOk (ringOf COLE b))
    (hef : EnvFrom (envTab cf L COLE hh sof) (codeNoun flagsOf L.code) COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u (A 0) = some (A 0))
    (hsof : ∀ ms p q c nb, SofIsTest (envTab cf L COLE hh sof) (codeNoun flagsOf L.code) ms p q c nb)
    (hxc : xs.cod = nommOf (codeNoun flagsOf L.code)) (hjet : ∀ c, xs.jet c = false)
    (hab : Above ht (ht b.toNoun) P Pf)
    (htie : ∀ k ∈ r.scc, ∃ (b' : Bell) (nm : Nomm) (cape : Cape) (DATA FOL : Noun) (fuel : Nat),
      b'.toNoun = k ∧ k = C (C cape.toNoun DATA) FOL ∧ Compiler.inlSt L.code k = some nm ∧
      r.info k = ⟨nm, cape, DATA, fuel⟩)
    (henv : LoopEnvIs (envTab cf L COLE hh sof) (snP st.long) r xs order kids St.empty)
    (hst : LoopAnswers cf L)
    (hrun : DoneRunTotal r xs (snP st.long) order kids St.empty)
    (hmay : SweepRunTotal r xs order kids Mode.may (fun _ => NeedOrd.none))
    (hmust : SweepRunTotal r xs order kids Mode.must
      (topOf (cfgRealSS2 r xs (snP st.long) order kids) (maySweep (cfgRealSS2 r xs (snP st.long) order kids) St.empty)))
    (hrk : Nonempty (Ranked (cfgRealSS2 r xs (snP st.long) order kids)))
    (hfd : FDataOK F st r xs order kids St.empty) :
    NestLoopLeaves F st (envTab cf L COLE hh sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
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
    low := nestLow_tab cf hC hI hT hsi hcl hR hS hbs hrs (fun k hk => by
      obtain ⟨b', nm, cape, DATA, FOL, fuel, hb', hbe, hinl, hinfo⟩ := htie k hk
      exact ⟨b', hb', by rw [hinfo]; exact hinl⟩)
    own := nestOwn_tab cf hC hI hT hFL hax hsi hcl hR hS hbs hgate hana hsnd hrs hre hef hhot hsof hxc hjet hab htie
      hst hrun hmay hmust hrk hfd
    henv := henv }

#check @LoopAnswers
#check @CalleeNeedTotal
#check @DoneRunTotal
#check @SweepRunTotal
#check @FDataOK
#check @calleeNeedTotal_tab
#check @oneOut_of_m2
#check @nestOwn_of_m2
#check @nestOwn_tab
#check @nestLoopLeaves_tab
#print axioms calleeNeedTotal_tab
#print axioms oneOut_of_m2
#print axioms nestOwn_of_m2
#print axioms nestOwn_tab
#print axioms nestLoopLeaves_tab

end Glue
end SkaModel
end Formalization
