import lemmas.Glue.OneStatTab
import lemmas.Glue.UnaryGate8
import lemmas.Compiler.InlGateState
import lemmas.Glue.SccNestCallee
import lemmas.Compiler.CompOneRunGInv

/-!
# The field `table` of the gate records AT THE TABLE'S WITNESSES, from named leaves (track N6, 2026-12-04)

`hG : GateRest8All flagsOf OptTotal (UnaryRun ArP)` (`Glue/UnaryGate8.lean`; the class `UnaryRun ArP`
since N7) is a hypothesis of `full17_top` that is
to be PROVED, and whoever proves its `∃` chooses the witnesses.  Here the field `table` of
`GateRest8` and of `GateRestH`,

    ∀ ht, HtRank .. ht → HtScc .. ht → ∀ b', D b' → CalleeHSDSw env SC0 MO0 CODE JETS CALLS JH inl ht D b'

is a THEOREM at the witnesses of the table model `T := tabOf` (`Glue/TabOf.lean`):
`env := envTab L COLE h sof` (the needs `T.need L h` and sure needs `T.sure L h`, any `sof`),
`inl := inlSt L.code` (`gateRestAt_inlSt`), `D := InSc sc` (a bell with an `sccs.cache` entry: N5's
choice), `JH := ~`, from a record of NAMED LEAVES, as I17 did for `SccFinal` (`LoopLeaves`).

* `InSc`, `envTab`: the witnesses.
* `OneCls`: the class of a one-bell callee, `OneTabCls` (N5) at the table's own `envFinT` and nomm
  of `+inlined`.  It is not a leaf: `table_of_leaves` splits on it.
* `OneAnsT`: the model's compile of a one-bell callee ANSWERS at the table's environment, with the
  table's need and sure need (the hypotheses `hst` .. `hneed` of `oneCalleeS_tab`).
* Track N11 (2026-12-04): the leaf `still` is gone; `OneAnsT` asks no state of the table
  (`tabOf_done`); the leaf `loop` is `NestLoopLeaves` at every rest of the loop, and the loop gate's
  conclusion is proved from it (`sccLoopOut_nest`, at the kind `Noun`).
* `TableLeaves`: the record of leaves, one per disjunct of `CalleeHSDSw` and per kind that the
  executed count found (`tools/hoon/gatetab.py`, `gatetab.txt`: of 1,195 pairs (gate, bell of
  `sccs.cache`) 557 take the loop disjunct, 610 the one-bell disjunct in the class, 28 the one-bell
  disjunct OUTSIDE the class, none anything else).
* **`table_of_leaves`**: the field `table`, word for word, at those witnesses.  The one-bell
  disjunct in the class is `oneCalleeS_tab`; the SCC entry and the shape of the loop disjunct
  (more than one bell, or a self call) are `SccsIs` and `doneT`.
* `GateLeaves`, **`gateRestAt_of_leaves`**: the whole record `GateRestAt` (both halves) at a key of
  a `PGood6` state with `jets-hot = ~` at those witnesses, from a record of leaves; `inlIs` holds by
  reflexivity, the state facts are the invariant's.
* `GateLeavesAll`, **`gateRest8All_of_leaves`** (N7): `GateRest8All flagsOf Cls W` from the leaves at
  every pair of the class `W`; `gateRest8All_top` is it at `hG` of `full17_top`.
* **`gateRest8All_of_finTab`** (N7): at the class `UnaryRun ArP`, `hG` follows from `hT.env`.
* Track I24: three leaves of `GateLeaves` are THEOREMS of the reached state and gone from the record:
  `inl0` (`inlEnt_of_run`, `Glue/PokeDireReach.lean`: the keeper `reachInl_of` asks the gate record
  only at the pairs that have the clause, so `gateRest8All_top` is no circle), `cls`
  (`cls_of_noAx0`: the class of the key's nomm is `NoAx0`, `invB_noAx0`) and the conjunct `InSc` of
  `callees` (`keyBells_inSc`: `SccsClosedM` and `InfoCalls`).

The table model at the callees of the one-bell compiles is the compiler's on the corpus
(`Glue/GateTabCheck.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **The domain of the table at the witnesses**: the bells with an entry in `sccs.cache` (the
model's map; `Compiler.InSccs` on the noun). -/
def InSc (sc : FinMap Bell (FinMap Bell Unit)) (c : Bell) : Prop := ∃ S, FinMap.get sc c = some S

/-- **The callers' environment at the table's witnesses**: the code noun, the rings of `call.cole`,
the table's needs and sure needs, any test `sof`. -/
@[reducible] noncomputable def envTab (L : LongB FinMap) (COLE h : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Comp.CallEnv :=
  envOf (codeNoun flagsOf L.code) COLE (tabOf.need L h) (tabOf.sure L h) sof

/-- **The class of a one-bell callee, on the table**: `OneTabCls` (N5) at the table's own
environment `envFinT L b` and the nomm of `+inlined`.  Executed: `tools/hoon/gatetab.txt`
(610 of 638 one-bell pairs), `Glue/GateTabCheck.lean`. -/
def OneCls (L : LongB FinMap) (COLE h : Noun) (b : Bell) : Prop :=
  ∀ e nm, envFinT L b = some e → Compiler.inlSt L.code b.toNoun = some nm → OneTabCls L COLE h b e nm

open Comp in
/-- **The model's compile of a one-bell callee answers at the table's environment**: the table has
an environment of the bell's `%done` compile and a nomm of `+inlined`, and at that
environment with the rings of `call.cole` the soft run, `+shape-collapse`, the registers of the
need and the finisher answer, with no argument left, the table's sure need of `b` and a straight
whose need is the table's need of `b`.
"The table has a state at `b`" is NOT asked (it was until N11): at a `doneT` bell it always has one
(`tabOf_done`), and that state holds `[%none ~]` where the model's compile fails.  What this asks
and `tabOf_done` does not give: (1) the model's `%done` compile ANSWERS; (2) the table's compile
runs with NO ring (`tabSrc.base`) and this one with the rings of `call.cole`, and no lemma says
that a ring changes no need or sure need (`Comp.EnvOn` asks equal rings at the direct callees;
executed: `Ska/TabModelRegCheck.lean`, 40 ringed keys of 105); (3) the finisher `finishLFCS2`
answers (the table does not run it; `finishLFCS2_need` gives its need once it does).
Track W5: restated WEAKER in place, as `MemFinS2` was: the collapse `shapeColT` is no longer asked
to answer (at the class `OneCls` it does: `oneRun_shapeColT`, from `GInv` of the run's result,
`oneRun_ginv`); what follows it is asked at every `ord` it returns.  The equation of `+sure-of`
with the table's sure need is kept (a table fact).
Track W8: restated WEAKER in place: `nex.th.args = []` is no longer asked, it is the theorem
`Comp.runLCS2_done_args`.
Track W9: restated WEAKER in place: that `+need-ord-alloc-regs` answers at the collapse's `ord` is
no longer asked (`Compiler.allocRegs_s2`: the `ord` is in the author's normal form). -/
def OneAnsT (L : LongB FinMap) (COLE h : Noun) (b : Bell) : Prop :=
  ∃ (cape : Cape) (DATA FOL : Noun) (e : CallEnv) (nm : Nomm) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)),
    b = ⟨Sock.mk cape DATA, FOL⟩ ∧ envFinT L b = some e ∧
    Compiler.inlSt L.code b.toNoun = some nm ∧
    runLCS2 ({ e with ring := ringOf COLE } : CallEnv) (sfSnd (codeNoun flagsOf L.code)) Option.none nm
      (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
    sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some (tabOf.sure L h b) ∧
    ∀ ord, shapeColT nex.laz cape = some ord →
      ∃ (st : Straight (TreapMap mugF)),
        finishLFCS2 (S := CSet) (Map := TreapMap mugF) ({ e with ring := ringOf COLE } : CallEnv)
          (sfSnd (codeNoun flagsOf L.code)) TreapMap.tap nm ord cape (fun n => bakeNeed n (Sock.mk cape DATA)) = some st ∧
        tabOf.need L h b = some st.need

open Comp in
/-- The form of `OneAnsT` before track W5 gives the restated one (the restatement is weaker). -/
theorem oneAnsT_of_old {L : LongB FinMap} {COLE h : Noun} {b : Bell}
    (hold : ∃ (cape : Cape) (DATA FOL : Noun) (e : CallEnv) (nm : Nomm) (nex : NextL CSet)
      (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd) (nedF : Comp.Need) (g2 : Comp.Gen (TreapMap mugF))
      (st : Straight (TreapMap mugF)),
      b = ⟨Sock.mk cape DATA, FOL⟩ ∧ envFinT L b = some e ∧
      Compiler.inlSt L.code b.toNoun = some nm ∧
      runLCS2 ({ e with ring := ringOf COLE } : CallEnv) (sfSnd (codeNoun flagsOf L.code)) Option.none nm
        (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
      shapeColT nex.laz cape = some ord ∧ nex.th.args = [] ∧
      needOrdAllocRegs ord g1.g = some (nedF, g2) ∧
      sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some (tabOf.sure L h b) ∧
      finishLFCS2 (S := CSet) (Map := TreapMap mugF) ({ e with ring := ringOf COLE } : CallEnv)
        (sfSnd (codeNoun flagsOf L.code)) TreapMap.tap nm ord cape (fun n => bakeNeed n (Sock.mk cape DATA)) = some st ∧
      tabOf.need L h b = some st.need) :
    OneAnsT L COLE h b := by
  obtain ⟨cape, DATA, FOL, e, nm, nex, g1, ord, nedF, g2, st, hb, he, hn, hr, hcol, ha, hal, hsur, hfin, hneed⟩ := hold
  refine ⟨cape, DATA, FOL, e, nm, nex, g1, hb, he, hn, hr, hsur, fun ord' h' => ?_⟩
  rw [hcol] at h'
  cases h'
  exact ⟨st, hfin, hneed⟩

/-- **The leaves of the field `table` at the table's witnesses**, one per disjunct of
`CalleeHSDSw` and per kind of bell that the executed count found (`tools/hoon/gatetab.txt`).
Track K57: THE KIND IS A PARAMETER (`MO0 : μ` of a `NestKind`; it was the kind `Noun`, the
`mono.cache` noun of the gate record), and so are `F` and `st` of the loop's leaves (they were
picked per rest under the `∃` of the field `loop`; the one prover, `tableLeaves_of_m2`, picked the
same `F` and the state at every rest).  So ONE record serves the gate record of `+compile-unary`
(`gateRestAt_of_leaves`: the kind `Noun`, the field `table` of `GateLeaves` picks `F` and `st`) and
`SccFinal` (`Glue.sccGate_of_leaves`: the kind `nestKindOf F st NARY MONO` of `RNest`, whose
pairs are `FinW F st`). -/
structure TableLeaves (F : FinData) (st : PSt) (L : LongB FinMap) (sc : FinMap Bell (FinMap Bell Unit))
    {μ : Type} [NestKind μ] (JETS COLE : Noun) (MO0 : μ) (h : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop where
  /-- The model's compile of a one-bell callee of the class answers at the table's environment
  (`OneAnsT`).  A FACT OF THE TABLE MODEL ("the table answers": tracks M and K; the pill's own
  compile returning does not give it, the link runs from the model to the pill).  It does NOT
  reduce to "the table has a state at `b`" (N11; the three things it asks beyond `tabOf_done` are
  in the docstring of `OneAnsT`). -/
  ans : ∀ b, InSc sc b → doneT L b = true → OneCls L COLE h b → OneAnsT L COLE h b
  /-- A one-bell callee OUTSIDE the class: the disjunct `OneCalleeS` itself.  A PILL LINK, REACHED
  AT NO EXECUTED PAIR since track K36: the 28 of 638 one-bell pairs that `gatetab.txt` counted
  outside (the two bells of `hs1`, a soft call under a kept `%spot`) were counted with the shape
  before K30; with the clause of the kept dynamic hint that `softForm true` (the shape `OneTabCls`
  asks) has had since K30, both bells are in the soft class and their test is `&`
  (`gatetab.py --kept`: 0 outside of 245 and 432 one-bell pairs, section K36 of `gatetab.txt`).
  K36 also dropped from the soft disjunct of `OneTabCls` two conjuncts that `oneStat_tab` did not
  read (no ring, a callee not `pure`), so the class is wider and this leaf weaker.  The field stays:
  `¬ OneCls` cannot be refuted for an arbitrary nomm of the code table (a one-bell bell whose nomm
  is in neither shape: e.g. a soft call that is not in tail position of the chain). -/
  oneOut : ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
    ∀ b, InSc sc b → doneT L b = true → ¬ OneCls L COLE h b →
      OneCalleeS (envTab L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) ht (InSc sc) b
  /-- An SCC that goes through the loop (more than one bell, or a bell that calls itself): THE
  LEAVES OF ITS LOOP (`NestLoopLeaves`, track K35, a docstring per field there) at every rest where
  the tower runs `+compile-scc-in` on it (`LoopRest`), with the bells `(P, Pf)` in progress above
  the SCC, for a configuration the prover picks.  Until track N11 this field asked the loop gate's
  CONCLUSION (`SccLoopGate` under the induction hypothesis `CCBelowD` at the bell's height);
  `table_of_leaves` now proves that conclusion by `sccLoopOut_nest`.  `F` and `st` are picked too:
  the conclusion reads neither (`st` names the model's `+sound` test `snP st.long` of the
  configuration, `F` bounds the field `fdata` of `LoopOwn`, which the kind `Noun` of the gate
  record does not need).  What is asked that is no choice and no state fact: `low` (call graph and
  heights), `own` (`LoopOwn`: the sweeps' static part, `doneCall`, `fdata`) and `henv`
  (the table's need and sure need at the members are the model loop's; LEDGER 10.3 F8). -/
  loop : ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
    ∀ b, InSc sc b → doneT L b = false → ∀ (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun),
      Above ht (ht b.toNoun) P Pf →
      LoopRest (envTab L COLE h sof) (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P
        (FinMap.setNoun (sccSet L.code b)) x NR CR →
      ∃ (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
        (nout : Noun → NeedOrd),
        NestLoopLeaves F st (envTab L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
          (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) (FinMap.setNoun (sccSet L.code b)) P Pf x NR CR
          r xs order kids nout COLE

/-- **An SCC that is one bell** (track I24: cut out of the proof of `table_of_leaves`): the bell is
the key, the list of the SCC is the key alone, and if the key calls itself in the model's table it
does in the noun `calls`. -/
theorem one_self {L : LongB FinMap} {b : Bell} {n : Noun}
    (hn : FinMap.setNoun (sccSet L.code b) = C n (C (A 0) (A 0))) :
    b.toNoun = n ∧ sccL L b = [b.toNoun] ∧ (callsP L b b = true → CalleeIn (callsNoun L) n n) := by
  have hl : sccL L b = [n] := by
    show tapList (FinMap.setNoun (sccSet L.code b)) = [n]
    rw [hn]
    exact tapList_setOne n
  obtain ⟨m, hm⟩ := sccL_bell (L := L) (b := b) (k := n) (by rw [hl]; exact List.mem_singleton.2 rfl)
  have hmm : m.toNoun ∈ sccL L b := by rw [hl, hm]; exact List.mem_singleton.2 rfl
  have hself := inScc_self (mem_sccL.1 hmm)
  have hbn : b.toNoun = n := by
    have h1 := mem_sccL.2 hself
    rw [hl] at h1
    exact List.mem_singleton.1 h1
  subst hbn
  refine ⟨rfl, hl, fun hcp => ?_⟩
  obtain ⟨eb, hbk⟩ := hself.1
  have hcx : FinMap.get eb.calls b = some () := by
    cases hg : FinMap.get eb.calls b with
    | none => simp [callsP, hbk, hg] at hcp
    | some u => cases u; rfl
  exact ⟨FinMap.setNoun eb.calls, (FinMap.get_toNoun _ _ _ _).2 ⟨b, eb, hbk, rfl, rfl⟩,
    (FinMap.has_setNoun _ _).2 ⟨b, hcx, rfl⟩⟩

/-- **An SCC of one bell that does not call itself is a `doneT` bell** (track I24): the premises of
the one-bell case of the gate (`SccCase.one`) on the model's table (`one_self`; a self call in the
model is one in the noun, which `NoSelfCall` excludes). -/
theorem doneT_of_one {L : LongB FinMap} {b : Bell} {n : Noun}
    (hn : FinMap.setNoun (sccSet L.code b) = setOne n) (hself : NoSelfCall n (callsNoun L)) :
    b.toNoun = n ∧ doneT L b = true := by
  obtain ⟨hbn, hl, hcall⟩ := one_self (L := L) (b := b) (n := n) hn
  refine ⟨hbn, ?_⟩
  cases hcp : callsP L b b with
  | false => simp [doneT, hl, hcp]
  | true =>
    exfalso
    obtain ⟨v, hG, hH⟩ := hcall hcp
    have hgf := getF_some (pgoodK_calls L).1 hG
    rcases hself with h0 | ⟨CB, h1, -, hno⟩
    · rw [hgf] at h0; cases h0
    · rw [hgf] at h1
      simp only [Option.some.injEq, Noun.cell.injEq, true_and] at h1
      exact hno (h1 ▸ hH)

/-- **A bell that is not `doneT` has an SCC that goes through the loop** (cut out of the proof of
`table_of_leaves` by track I25, which needs it at the gate's own loop case too): the SCC noun is
not one bell, or it is one bell that calls itself in the noun `calls` (`one_self`). -/
theorem loopShape_of_notDone {L : LongB FinMap} {b : Bell} (hd : doneT L b = false) :
    (∀ n, FinMap.setNoun (sccSet L.code b) ≠ C n (C (A 0) (A 0))) ∨
      ∃ n, FinMap.setNoun (sccSet L.code b) = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun L) n n := by
  by_cases hx : ∃ n, FinMap.setNoun (sccSet L.code b) = C n (C (A 0) (A 0))
  · obtain ⟨n, hn⟩ := hx
    obtain ⟨-, hl, hcall⟩ := one_self (L := L) (b := b) (n := n) hn
    refine Or.inr ⟨n, hn, hcall ?_⟩
    have hd' := hd
    unfold doneT at hd'
    rw [hl] at hd'
    simpa using hd'
  · exact Or.inl fun n hn => hx ⟨n, hn⟩

/-- A tree with no node is `~`. -/
theorem tree_tap_nil {S : Noun} (h : Tree S) (ht : tapList S = []) : S = A 0 := by
  cases h with
  | nil => rfl
  | node hl hr => simp [tapList] at ht

/-- **A tree with one node is the set of that node** (track I25). -/
theorem tree_tap_one {S k : Noun} (h : Tree S) (ht : tapList S = [k]) : S = setOne k := by
  cases h with
  | nil => simp [tapList] at ht
  | @node n l r hl hr =>
    simp only [tapList] at ht
    have hr0 : tapList r = [] := by
      cases e : tapList r with
      | nil => rfl
      | cons a t => rw [e] at ht; cases t <;> simp at ht
    rw [hr0] at ht
    simp only [List.nil_append, List.cons.injEq] at ht
    rw [tree_tap_nil hl ht.2, tree_tap_nil hr hr0, ht.1]
    rfl

/-- **The SCC of a `doneT` bell is the set of the bell alone** (track I25: the premise `hone` of the
gate's one-bell case, `sccRet_of_oneCalleeS`, read off `doneT`; the converse of `doneT_of_one`). -/
theorem setOne_of_done {L : LongB FinMap} {b : Bell} (hd : doneT L b = true) :
    FinMap.setNoun (sccSet L.code b) = setOne b.toNoun := by
  have hd' := hd
  unfold doneT at hd'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
  exact tree_tap_one (Tree.of_isSet (FinMap.isSet_setNoun _)) hd'.1

open Classical in
/-- **K's record `OneCalleeS` of a `doneT` bell with an `sccs.cache` entry, from the leaves** (track
I24: the one-bell half of `table_of_leaves`, cut out so that the gate's own one-bell case reads the
same record, `sccRet_of_oneCalleeS`): in the class `OneCls` by `oneCalleeS_tab` (N5) from the leaf
`ans`, outside it the leaf `oneOut`. -/
theorem oneCalleeS_of_leaves {F : FinData} {st0 : PSt} {L : LongB FinMap}
    {sc : FinMap Bell (FinMap Bell Unit)} {μ : Type} [NestKind μ]
    {JETS CALL COLE h : Noun} {MO0 : μ} {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    (G : InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
      (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (htrap : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (lv : TableLeaves F st0 L sc JETS COLE MO0 h sof) {ht : Noun → Nat}
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht) {b' : Bell} (hb' : InSc sc b')
    (hd : doneT L b' = true) :
    OneCalleeS (envTab L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
      (Compiler.inlSt L.code) ht (InSc sc) b' := by
  obtain ⟨S, hbs⟩ := hb'
  by_cases hc : OneCls L COLE h b'
  · obtain ⟨cape, DATA, FOL, e, nm, nex, g1, hb, he, hn, hrunL, hsur, hfinA⟩ :=
      lv.ans b' ⟨S, hbs⟩ hd hc
    have hargs := Comp.runLCS2_done_args hrunL
    have hst := (tabOf_done L h hd).1
    have hd1 : sccL L b' = [b'.toNoun] := by
      have hd' := hd
      unfold doneT at hd'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
      exact hd'.1
    obtain ⟨eb, hbk⟩ := (mem_sccL.1 (show b'.toNoun ∈ sccL L b' by rw [hd1]; exact List.mem_singleton.2 rfl)).1
    -- track W5: the collapse answers at the class (`oneRun_shapeColT`)
    obtain ⟨-, -, hcole, hstat⟩ := oneTab_facts (D := InSc sc) hcm sof hC hI htrap hFL hsi hcl hR hS (fun c hc => hc)
      hbs hbk hd hst he hn (hc e nm he hn)
    obtain ⟨ord, hcol⟩ := oneRun_shapeColT hana hring hcs hcole hstat hrunL cape
    obtain ⟨st, hfin, hneed⟩ := hfinA ord hcol
    obtain ⟨nedF, g2, hnoar⟩ := Compiler.allocRegs_s2 hrunL hcol g1.g
    exact oneCalleeS_tab G hana hcs hcm hring sof hC hI htrap hFL hsi hcl hR hS (fun c hc => hc) hb hbs hbk hd
      hst he hn nex g1 ord nedF g2 st hrunL hcol hargs hnoar hsur hfin hneed
      (hc e nm he hn)
  · exact lv.oneOut ht hR hS b' ⟨S, hbs⟩ hd hc

open Classical in
/-- **The field `table` of `GateRest8` and of `GateRestH` at the table's witnesses, from the
leaves**: at `env := envTab L COLE h sof`, `inl := inlSt L.code`, `D := InSc sc` and
`jets-hot = ~`, every bell with an `sccs.cache` entry has `CalleeHSDSw`.  The hypotheses beside
the leaves are state facts of a `PGood9` state (`InlGateSt`: `inlGateSt_reached`; `CodeAna`;
`call.cole` a map of ring nouns; `CodeClosed`, `InfoCalls`, `FlagsLoob`, `SccsIs`, `SccsClosedM`).
A bell alone in its SCC with no self call (`doneT`) takes the disjunct `OneCalleeS`: in the class
`OneCls` by `oneCalleeS_tab` (N5) from the leaf `ans` (and `TrapCalls`, a state fact since N8; the leaf
`still`, L1 at a one-bell callee, is gone since N11: the table runs no sweep there, `envFinT_at`), outside it by the leaf
`oneOut`.  Any other bell takes the loop disjunct: its SCC entry is `sccSet` (`SccsIs`), the
entry is not a single bell without a self call (`doneT` is false), and the sweep data is the leaf
`loop` (the leaves of the loop, `NestLoopLeaves`: the loop gate's conclusion is `sccLoopOut_nest`,
track N11).  The disjunct `OneCalleeA` is not used. -/
theorem table_of_leaves {F : FinData} {st0 : PSt} {L : LongB FinMap}
    {sc : FinMap Bell (FinMap Bell Unit)} {μ : Type} [NestKind μ]
    {JETS CALL COLE h : Noun} {MO0 : μ} {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    (G : InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
      (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (htrap : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc) (hsg : SccsGood (sccsNoun sc))
    (lv : TableLeaves F st0 L sc JETS COLE MO0 h sof) :
    ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht → ∀ b', InSc sc b' →
      CalleeHSDSw (envTab L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) ht (InSc sc) b' := by
  intro ht hR hS b' hb'
  obtain ⟨S, hbs⟩ := hb'
  cases hd : doneT L b' with
  | true =>
    exact Or.inl (Or.inr (oneCalleeS_of_leaves G hana hcs hcm hring sof hC hI htrap hFL hsi hcl lv hR hS
      ⟨S, hbs⟩ hd))
  | false =>
    have hSeq := hsi _ S hbs
    subst hSeq
    have hnd := loopShape_of_notDone hd
    refine Or.inr ⟨_, sccs_getF hbs, hnd, fun P Pf hab hIH x NR CR hLR => ?_⟩
    obtain ⟨r, xs, order, kids, nout, NL⟩ := lv.loop ht hR hS b' ⟨_, hbs⟩ hd P Pf x NR CR hab hLR
    exact sccLoopOut_nest NL hIH hab (hS _ _ (sccs_getF hbs)) hsg (pgoodK_calls L) (sccs_getF hbs) hnd hLR

/-! ## `CodeAna` is a fact of the invariant (track N9) -/

/-- **`CodeAna` of the code noun of a `PGood5` state** (track N9, 2026-12-04; LEDGER 10.3 F10: until
then the leaf `ana` of `GateLeaves`).  Per entry `[b e]`: the nomm has no `%10` at axis `0`
(`invB_noAx0`, from `InvB.codeOK`), every callee on its product path is an info bell
(`sfBells_hint`, `hintBells_sub_infos`) and so a key (`CodeClosed`), and `b.less` is not `%void`
(`InvB.bellNV`, kept by `skaPokeB_keys`).  `CodeAna` asked `FolMade` of the nomm until N9, which
is false of the entries (N8); with `NoAx0` in its place the record's field holds of every state
of the invariant. -/
theorem codeAna_of_good {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg5 : PGood5 Cls st) :
    CodeAna (codeNoun flagsOf st.long.code) := by
  obtain ⟨lib, hI⟩ := hg5.invB
  have hget : ∀ c e, FinMap.get st.long.code c = some e →
      getF mugF c.toNoun (codeNoun flagsOf st.long.code)
        = some (C (A 0) (C e.nomm.toNoun (flagsOf st.long.code c))) := by
    intro c e he
    have h := codeNoun_getF flagsOf st.long.code c
    rw [he] at h
    exact h
  intro b V hg
  cases he : FinMap.get st.long.code b with
  | none =>
    have h := codeNoun_getF flagsOf st.long.code b
    rw [he] at h
    have h' : getF mugF b.toNoun (codeNoun flagsOf st.long.code) = some (A 0) := h
    rw [h'] at hg
    cases hg
  | some e =>
    rw [hget b e he] at hg
    have hV : C e.nomm.toNoun (flagsOf st.long.code b) = V := by
      have h2 := Option.some.inj hg
      injection h2
    subst hV
    refine ⟨e.nomm, by simp [nock_exec], invB_noAx0 hI b e he, fun b' hb' => ?_,
      hI.bellNV b e.nomm (by simp [realOf, tget_fin, he])⟩
    obtain ⟨e', he'⟩ := (hg5.good4.good3.good2.closed b e he).2 b'
      (hintBells_sub_infos _ b' (sfBells_hint _ b' hb'))
    exact ⟨_, hget b' e' he'⟩

/-! ## The whole record at the table's witnesses -/

/-- **What the gate fact says of the run inside `+compile-unary`** (track I22): the call of
`+compile-scc-in` in the trap of `+compile-unary` is the gate on `+.args` (`cu_csi_eq`), so where it
returns `[NM CA]` the gate fact `SccGate` at the state's cache gives `SccOut` of `NM`, `CA`. -/
theorem sccOut_of_csi {F : FinData} {st : PSt} {b : Bell} {NM CA : Noun}
    (hG : SccGate F st (sccSet st.long.code b) st.cache)
    (hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA)) :
    SccOut F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun) NM CA := by
  rw [cu_csi_eq] at hcsi
  exact hG NM CA hcsi

/-- **`CacheDec` from `SccOut`** (track I22): `mono.cache` after the gate is the old one because
`SccOut` says so, and the new `nary.cache` is the noun of a map of straights (`maps_of_out`). -/
theorem cacheDec_of_out {F : FinData} {st : PSt} {nary : FinMap Bell (Straight (TreapMap mugF))} {MONO M CA : Noun}
    (h : SccOut F st (nary.toNoun Straight.toNoun) MONO M CA) : CacheDec MONO CA := by
  have hn := (maps_of_out h).1
  obtain ⟨NARYU, REST, rfl, -⟩ := h
  exact ⟨by simp [nock_exec], hn⟩

/-- **FINDING (track I22): `TopDecSh` is FALSE at a hit of an SCC of two bells.**  When every
member of the SCC has a `nary.cache` entry, `+compile-scc-in` returns the map of all their entries
(`csi_hit_at`).  `TopDecSh` is a disjunction: its loop case (`TopLoopSh`) asks a member with NO
entry, and its other case (`TopOneS`) says the returned map has ONE entry.  So with two members
both are false.  WHAT WAS FALSE (LEDGER 10.3 F11): until track I23 the gate records `GateRest8` /
`GateRestH` (and `GateRest5Sw`; `GateRest5`, `UnaryGateAtS`, `UnaryGateAtStr` with `TopDec`) had the
field `top : TopDecSh ..` at `sc := sccSet st.long.code b`, `c0 := st.cache`, whatever the witnesses,
so the hypotheses `hG` and `hT.env` of `full17_top` were false if the pokes reach a `UnaryRun` pair
whose SCC has two members that all have a `nary.cache` entry (a pair is ANY key of a reached state
after `+scc-of`, and a `%dire` poke runs `+compile-unary` at any key with no `mono.cache` entry).
One `%full` poke of a formula that calls two mutually recursive gates reaches such a pair (executed:
`tools/hoon/hitscc.hoon`, `hitscc.txt`).  THE REPAIR (I23): every reader of the field used it to
decode the returned map only (`nmDec_of_top`), so the field is now that decode,
`nmDec : ∃ m, NM = m.toNoun Straight.toNoun`, which `maps_of_out` proves from the gate fact `SccOut`
in all three cases of `SccCase` (hit, loop, one bell): `gateRestAt_of_leaves`.  The theorem that
stated the falsity of `hG` (`gateRest8All_false_of_hit`) is gone with the field. -/
theorem topDecSh_hit_false {st : PSt} {sc : FinMap Bell Unit} {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hhit : ∀ c, sc.1 c = some () → (c0.nary.1 c).isSome) {b1 b2 : Bell} (h1 : sc.1 b1 = some ())
    (h2 : sc.1 b2 = some ()) (hne : b1 ≠ b2) :
    ¬ TopDecSh (FinMap.setNoun sc) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
      (cacheNoun c0) := by
  rintro (⟨NARY, CR, hc, H⟩ | H)
  · obtain ⟨r, xs, order, kids, rk, nout, env, SC0, inl, P, x, -, ⟨k, hk, hk0⟩, -⟩ := H
    simp only [cacheNoun, Noun.cell.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    obtain ⟨c, hc', rfl⟩ := (FinMap.has_setNoun sc k).1 ((mem_tapList_set (FinMap.isSet_setNoun sc) k).1 hk)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hhit c hc')
    have hg := getF_some (FinMap.isMap_toNoun _ _) ((get_strNoun c0.nary c s).2 hs)
    have h3 := hg.symm.trans hk0
    simp at h3
  · obtain ⟨OUT, hh, -, -, hin⟩ := csi_hit_at st sc c0 hhit
    obtain ⟨B, s, hM⟩ := H OUT _ hh
    obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.1 (hhit b1 h1)
    obtain ⟨s2, hs2⟩ := Option.isSome_iff_exists.1 (hhit b2 h2)
    have g1 := hin b1 s1 h1 hs1
    have g2 := hin b2 s2 h2 hs2
    rw [hM] at g1 g2
    rcases Get_node.1 g1 with ⟨e1, -⟩ | h | h
    · rcases Get_node.1 g2 with ⟨e2, -⟩ | h | h
      · exact hne (bell_toNoun_inj (e1.trans e2.symm))
      · exact Get_atom h
      · exact Get_atom h
    · exact Get_atom h
    · exact Get_atom h

/-- **THE FIRST CASE OF `AnyCalleeH` FROM THE CACHE THE GATE RETURNS** (track I23; the pill-link
half of the field `callees` of the gate record): a callee `b'` with an entry `u` in the `nary.cache`
`N` of the cache `CA` the gate returned is READABLE by `+callee-need` of `+compile-unary`, whose
context holds the returned map `NM` as `map-local`.  The returned cache agrees with `env` (`hA`,
derived: `sccRet_of_case`), so the entry holds `env.need b'` and `sure.cache` holds `env.sure b'`.
If `b'` is a member of the SCC, the returned map holds it (`hall`) with the same entry (`hsub`: the
pairs of `NM` are pairs of `N`), which is the read `NeedRead.loc`; if not, it is the read
`NeedRead.nary` of `N`. -/
theorem anyCalleeH_read {env : Comp.CallEnv} {FUNC SCC CODE LSR JH NM CA N u : Noun} {D : Bell → Prop} {b' : Bell}
    (hS : IsSet mugF SCC) (hA : AgreeE env (cuRest CA)) (hNM : IsMap mugF NM)
    (hsub : ∀ k v, Get NM k v → Get N k v) (hall : ∀ k ∈ tapList SCC, KIn NM k)
    (hN : slot? 2 CA = some N) (hu : getF mugF b'.toNoun N = some (C (A 0) u)) :
    AnyCalleeH env SCC D (cuCtx FUNC SCC CODE LSR JH NM) (cuRest CA) b' := by
  obtain ⟨-, NR, MO, SC, INL, SU, hc, hNR, hSU, h1, h2⟩ := hA
  have hc' : CA = cacheN NR MO SC INL SU := hc
  subst hc'
  rw [cacheN_slot2] at hN
  obtain rfl : NR = N := Option.some.inj hN
  obtain ⟨⟨nb, hnb, h2u⟩, v, hv⟩ := h1 b' u hu
  have hsv := (h2 b' v hv).1
  refine Or.inl ⟨nb, hnb, ?_, ⟨SU, cacheN_slot31 _ _ _ _ _, Or.inl (by rw [← hsv]; exact hv)⟩⟩
  obtain ⟨t, ht, htt⟩ := hasInF_spec mugF SCC b'.toNoun hS
  cases t with
  | true =>
    obtain ⟨u', hu'⟩ := hall _ ((mem_tapList_set hS _).2 (htt.1 rfl))
    have e : u' = u := by
      have h3 := (getF_some hNR (hsub _ _ hu')).symm.trans hu
      simpa using h3
    subst e
    exact NeedRead.loc (by simp [cuCtx, nock_exec]) ht (by simp [cuCtx, nock_exec]) (getF_some hNM hu') h2u
  | false => exact NeedRead.nary (by simp [cuCtx, nock_exec]) ht (cacheN_slot2 _ _ _ _ _) hu h2u

/-- **After `+scc-of` the key has an `sccs.cache` entry** (track I22): at a `UnaryRun` pair, by the
two cases of `sccOfP` (`sccOfP_hit`, `sccOfP_miss`). -/
theorem inSc_of_run {st : PSt} {b : Bell} (h : UnaryRun ArP st b) : InSc st.cache.sccs b := by
  obtain ⟨st1, q, -, hq, rfl⟩ := h
  have hq' : sccOfP b st1.long st1.cache.sccs = some q := hq
  cases e : st1.cache.sccs.get b with
  | some v =>
    rw [sccOfP_hit e, Option.some.injEq] at hq'
    subst hq'
    exact ⟨v, e⟩
  | none => exact ⟨q.1, (sccOfP_miss e hq').1⟩

/-! ## The state facts of the gate record (track I24) -/

/-- **A nomm with no `%10` at axis `0` is in the class of the hinted run** (track I24): `HintOkM`
has a case for every constructor and asks nothing but the axis of a `%10`. -/
theorem hintOkM_of_noAx0 : ∀ n : Nomm, NoAx0 n → HintOkM n = true := by
  intro n
  induction n with
  | n0 _ | n1 _ => intro _; rfl
  | n3 p ih | n4 p ih | n11s _ p _ ih => intro h; simpa only [HintOkM] using ih h
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n11d _ p q _ ihp ihq | n12 p q ihp ihq
      | mean p _ q _ _ ihp ihq =>
    intro h; simp only [NoAx0] at h; simp [HintOkM, ihp h.1, ihq h.2]
  | n2 p q info ihp ihq => intro h; simp only [NoAx0] at h; cases info <;> simp [HintOkM, ihp h.1, ihq h.2]
  | n6 p q r ihp ihq ihr => intro h; simp only [NoAx0] at h; simp [HintOkM, ihp h.1, ihq h.2.1, ihr h.2.2]
  | n10 a v q ihv ihq => intro h; simp only [NoAx0] at h; simp [HintOkM, h.1, ihv h.2.1, ihq h.2.2]

/-- **A hint-free nomm with no `%10` at axis `0` is in the plain class** (track I24): `DirOk` is
`noHint` and the axis of a `%10`. -/
theorem dirOk_of_noAx0 : ∀ n : Nomm, NoAx0 n → n.noHint = true → DirOk n = true := by
  intro n
  induction n with
  | n0 _ | n1 _ => intro _ _; rfl
  | n3 p ih | n4 p ih => intro h hn; simpa only [DirOk] using ih h hn
  | n11s _ p _ ih => intro _ hn; simp [Nomm.noHint] at hn
  | n11d _ p q _ ihp ihq | n12 p q ihp ihq | mean p _ q _ _ ihp ihq => intro _ hn; simp [Nomm.noHint] at hn
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n2 p q info ihp ihq =>
    intro h hn; simp only [NoAx0] at h; simp only [Nomm.noHint, Bool.and_eq_true] at hn
    simp [DirOk, ihp h.1 hn.1, ihq h.2 hn.2]
  | n6 p q r ihp ihq ihr =>
    intro h hn; simp only [NoAx0] at h; simp only [Nomm.noHint, Bool.and_eq_true] at hn
    simp [DirOk, ihp h.1 hn.1.1, ihq h.2.1 hn.1.2, ihr h.2.2 hn.2]
  | n10 a v q ihv ihq =>
    intro h hn; simp only [NoAx0] at h; simp only [Nomm.noHint, Bool.and_eq_true] at hn
    simp [DirOk, h.1, ihv h.2.1 hn.1, ihq h.2.2 hn.2]

/-- **THE CLASS OF A KEY'S NOMM** (track I24; the leaf `cls` of `GateLeaves` until then, the fields
`dir` of `GateRest8` and `hint` of `GateRestH`): `DirOk` at a hint-free nomm, `HintOkM` at a hinted
one, from `NoAx0` alone.  At an entry of a `PGood5` state `NoAx0` is `invB_noAx0` (`InvB.codeOK`). -/
theorem cls_of_noAx0 {n : Nomm} (h : NoAx0 n) : cond n.noHint (DirOk n) (HintOkM n) = true := by
  cases hd : n.noHint with
  | true => exact dirOk_of_noAx0 n h hd
  | false => exact hintOkM_of_noAx0 n h

/-- **EVERY CALLEE WHOSE NEED THE MONO RUN READS HAS AN `sccs.cache` ENTRY** (track I24; a conjunct
of the leaf `callees` of `GateLeaves` until then), at a key `b` of a `PGood5` state that has an
entry itself (`inSc_of_run` at a `UnaryRun` pair): such a callee is an info bell of the key's nomm
(`hintKeyBells_sub`, `hintBells_sub_infos`; at a hint-free nomm `keyBells` is `hintKeyBells`,
`dirOk_hint`), so a callee of the entry (`InfoCalls`, `PGood4.info`), and `sccs.cache` is closed
under the calls of a key with an entry (`SccsClosedM`, `PGood5.sccsClosed`). -/
theorem keyBells_inSc {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {b : Bell} {e : VarEntry FinMap}
    (hg5 : PGood5 Cls st) (he : FinMap.get st.long.code b = some e)
    (hin : ∃ S, FinMap.get st.cache.sccs b = some S) :
    ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm), ∃ S', FinMap.get st.cache.sccs b' = some S' := by
  obtain ⟨lib, hI⟩ := hg5.invB
  obtain ⟨S, hS⟩ := hin
  intro b' hb'
  have hk : b' ∈ hintKeyBells e.nomm := by
    cases hd : e.nomm.noHint with
    | true =>
      rw [hd] at hb'
      rw [(dirOk_hint _ (dirOk_of_noAx0 _ (invB_noAx0 hI b e he) hd)).2]
      exact hb'
    | false => rw [hd] at hb'; exact hb'
  exact hg5.sccsClosed b S e b' hS he
    (hg5.good4.info b e he b' (hintBells_sub_infos _ b' (hintKeyBells_sub _ b' hk)))

open Comp in
/-- **THE VALUE OF THE GATE ON A ONE-BELL SCC, FROM THE RUN LINK AT EXPLICIT WITNESSES** (track K57:
cut out of `sccRet_of_oneCalleeS`, at ANY bells `(P, Pf)` in progress and any kind): at a rest with
the tower's rest predicate where the bell misses, K's run link `OneRunS` of the bell at the model's
own environment `envb` and `+sound` test `snd` gives the gate `+inlined` and the threaded run to a
cache `[C1 C2 SC0 C4 SURE]` with `QK`, and `csi_gate_one_soft` is then the value of
`+compile-scc-in`: the model's finisher at `envb`, put at the bell into `C1`.  Used by the gate's
own one-bell case (`sccRet_of_oneCalleeS`, no bell in progress) and by the kind's leaf of a one-bell
callee (`kindLeafAt_oneRun`). -/
theorem oneS_csi {μ : Type} [NestKind μ] {env envb : CallEnv} {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {snd : Nomm → NeedOrd → Bool} {cape : Cape} {DATA FOL : Noun} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)} {ord : NeedOrd} {nedF : Comp.Need} {g2 : Comp.Gen (TreapMap mugF)}
    {sur : NeedOrd} {P Pf : Noun → Prop} {COLE : Noun}
    (hcalls : NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS)
    (hrunL : runLCS2 envb snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (hcol : shapeColT nex.laz cape = some ord) (hargs : nex.th.args = [])
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hlink : OneRunS env SC0 MO0 CODE JETS CALLS JH inl ⟨Sock.mk cape DATA, FOL⟩ nm envb snd P Pf)
    {x : GenRest} {NR CR : Noun} (hA : AgreeIP env P x) (hR : Compiler.RKD SC0 MO0 inl Pf x) (hc : x.cache = C NR CR)
    (h0 : getF mugF (C (C cape.toNoun DATA) FOL) NR = some (A 0)) :
    ∃ C1 C2 C4 SURE SUU, QK env (Compiler.RKD SC0 MO0 inl Pf) P (setOne (C (C cape.toNoun DATA) FOL)) x
        (cacheN C1 C2 SC0 C4 SURE) ∧ IsMap mugF C1 ∧
      putF mugF (C (C cape.toNoun DATA) FOL) sur.toNoun SURE = some SUU ∧
      nock (C csiBody (C (csiSam (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (C NR CR)) compK))
          csiBody
        = (finishLFCS2 (S := CSet) (Map := TreapMap mugF) envb snd TreapMap.tap nm ord cape
            (fun n => bakeNeed n (Sock.mk cape DATA))).bind fun st =>
            (putF mugF (C (C cape.toNoun DATA) FOL) st.toNoun C1).map fun NARYU =>
              C (C (C (C (C cape.toNoun DATA) FOL) st.toNoun) (C (A 0) (A 0))) (cacheN NARYU C2 SC0 C4 SUU) := by
  obtain ⟨CA1, hinlG, X, Y, hXT, hX, hY⟩ := hlink x NR CR hA hR hc h0
  obtain ⟨x1, hY1, heq⟩ := hXT (cuRest CA1) (A 1) (A 0) (softMapNoun_empty).symm hX
  have hge : (genEntry : Comp.Gen (TreapMap mugF)) = Comp.gen0 := rfl
  rw [hge, hrunL] at heq
  obtain ⟨C1, C2, C4, SURE, hx1, hQ, hs0⟩ := hY x1 hY1
  have hmaps : IsMap mugF C1 ∧ IsMap mugF SURE := by
    obtain ⟨-, NRa, MOa, SCa, INLa, SUa, hca, hnr, hsu, -, -⟩ := hQ.1
    simp only [cacheN, Noun.cell.injEq] at hca
    obtain ⟨e1, -, -, -, e5⟩ := hca
    subst e1 e5
    exact ⟨hnr, hsu⟩
  obtain ⟨SUU, hps, -, -⟩ := putF_spec mugF SURE (C (C cape.toNoun DATA) FOL) sur.toNoun hmaps.2
  have hfg : ∀ pes : Option NeedOrd, FinGateS2 envb snd
      (memDCtx (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (A 0) (A 0) (C (C cape.toNoun DATA) FOL))
      (pes.map fun np => ((⟨Sock.mk cape DATA, FOL⟩ : Bell), np)) := fun pes =>
    finGateS2_cole envb snd hring hcs hcole (setOne (C (C cape.toNoun DATA) FOL)) CODE JH (A 0)
      ⟨Sock.mk cape DATA, FOL⟩ pes
  exact ⟨C1, C2, C4, SURE, SUU, hQ, hmaps.1, hps,
    csi_gate_one_soft cape DATA FOL CODE JETS CALLS JH NR CR h0 hcalls nm CA1 hinlG envb snd nex g1 hrunL
      { x1 with soft := softMapNoun g1.soft } heq C1 C2 SC0 C4 SURE hx1 rfl ord (sc_gate _ _ _ _ hcol) hargs nedF g2
      hnoar (hfg Option.none) (fun np => hfg (some np)) sur hsur hs0 hmaps.1 SUU hps⟩

open Comp in
/-- **THE KIND'S LEAF OF A ONE-BELL CALLEE IS A THEOREM WHERE THE RUN LINK IS KNOWN AT EXPLICIT
WITNESSES** (track K57: the tie of `F` to the finisher that the docstring of `NestCalleeLeaves` said
was missing): at a kind of pairs `m`, for a bell alone in its SCC with no self call, from the model's
compile of the bell at `envb`, `snd` (the run, `+shape-collapse`, the registers, `+sure-of`, the
finisher's straight `st`), the run link `OneRunS` at every `(P, Pf)` of the class `Ab`, and `hw`:
THE KIND ADMITS THE PAIR OF THE BELL AND THAT STRAIGHT.  The map a nested `+compile-scc-in` returns
on the bell's SCC is that one pair (`oneS_csi`).  No statement about what the pill returns is left:
`hw` speaks of the model's straight. -/
theorem kindLeafAt_oneRun {m : NestPairs} {env envb : CallEnv} {SC0 CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {snd : Nomm → NeedOrd → Bool} {cape : Cape} {DATA FOL : Noun} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)} {ord : NeedOrd} {nedF : Comp.Need} {g2 : Comp.Gen (TreapMap mugF)}
    {sur : NeedOrd} {st : Straight (TreapMap mugF)} {COLE : Noun} {Ab : (Noun → Prop) → (Noun → Prop) → Prop}
    (hsc : getF mugF (C (C cape.toNoun DATA) FOL) SC0 = some (C (A 0) (setOne (C (C cape.toNoun DATA) FOL))))
    (hcalls : NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS)
    (hrunL : runLCS2 envb snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (hcol : shapeColT nex.laz cape = some ord) (hargs : nex.th.args = [])
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (hfin : finishLFCS2 (S := CSet) (Map := TreapMap mugF) envb snd TreapMap.tap nm ord cape
      (fun n => bakeNeed n (Sock.mk cape DATA)) = some st)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hrun : ∀ P Pf, Ab P Pf → OneRunS env SC0 m CODE JETS CALLS JH inl ⟨Sock.mk cape DATA, FOL⟩ nm envb snd P Pf)
    (hw : m.W (C (C cape.toNoun DATA) FOL) st.toNoun) :
    KindLeafAt m env SC0 CODE JETS CALLS JH inl Ab ⟨Sock.mk cape DATA, FOL⟩ :=
  kindLeafAt_pairs fun S P Pf hab x NR CR hsc' hLR M T hn k v hg => by
    have eS : S = setOne (C (C cape.toNoun DATA) FOL) := by
      have e := hsc'.symm.trans hsc
      simpa using e
    subst eS
    obtain ⟨hA, hR, hc, hmiss⟩ := hLR
    obtain ⟨C1, C2, C4, SURE, SUU, -, hm1, -, hcsi⟩ := oneS_csi (cape := cape) (DATA := DATA) (FOL := FOL) hcalls hrunL hcol hargs hnoar hsur hring hcs hcole
      (hrun P Pf hab) hA hR hc (hmiss _ (by rw [tapList_setOne]; exact List.mem_singleton.2 rfl))
    obtain ⟨out, hput, -, -⟩ := putF_spec mugF C1 (C (C cape.toNoun DATA) FOL) st.toNoun hm1
    rw [hfin] at hcsi
    simp only [Option.bind_some, hput, Option.map_some] at hcsi
    have e : (some (C M T) : Option Noun) = some _ := hn.symm.trans hcsi
    simp only [Option.some.injEq, Noun.cell.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rcases Get_node.1 hg with ⟨rfl, rfl⟩ | h | h
    · exact hw
    · exact absurd h Get_atom
    · exact absurd h Get_atom

open Comp in
/-- **THE ONE-BELL CASE OF THE GATE FROM K'S RECORD OF THE BELL** (track I24, aim 2; what the leaf
`one` of `GateLeaves` asked until then): on an SCC of one bell `b` with no self call that misses in
`nary.cache`, `+compile-scc-in` at the state's cache RETURNS, and the cache it returns keeps `RK`
and agrees with the environment (`SccRet`), from the record `OneCalleeS` of `b` (the same record the
field `table` holds of a one-bell CALLEE) under the induction hypothesis of its height (`CCBelowD`,
a theorem from the field `table`: `cCBelowD_of_tableDS`).  THE PILL LINKS are K's, at NO bell in
progress (`above_empty`): the run link `OneRunS` gives the gate `+inlined` and the threaded run
`CompRunAtXTS` of the member from the state's cache (which agrees with the environment, has `RK`
and decodes: `hagr`, `hrk`, `hdec`, state facts) to a cache with `QK`, which is `hrk` of
`sccRet_one` (THE MEMBER'S RUN KEEPS `RK`), its `hag` (the agreement with the bell in progress) and
the bell's miss in `sure.cache`; `csi_gate_one_soft` is then the value `hgate`.  THE MODEL FACTS are
the record's own (the model's run, shape, registers, `+sure-of` and the finish `finishLFCS2` answer:
`hfin`; the environment reads the need of that straight and that sure need): at the table's
witnesses the leaf `ans` (`OneAnsT`).  Executed first: `tools/hoon/hitone.hoon`, `hitone.txt` (the
parts of `RK` on the cache the gate returns, at 54 one-bell misses of reached pairs of the
registered corpus and 4 of the two pokes of `hitscc.hoon`).
Track I25: the returned cache has the tower's rest predicate `RKD SC0 MO0 inl ∅` at the kind `Noun`
(`RK` and `CacheDec MO0`: K's run link gives `RKD` of the cache the member's run leaves, and
`sccRet_one` is over the kind), so the gate record needs no other fact of the one-bell case.
Track K57: THE KIND IS A PARAMETER here too (`hdec` is `NestKind.dec MO0` of the state's cache), with
`hW`: the kind admits the one pair the gate writes, asked of the VALUE of the gate (so it names no
witness of the record): `fun s _ _ => ⟨b, s, rfl, rfl⟩` at the kind `Noun`, the kind's leaf
`KindLeafAt` of the bell at no bell in progress at any other kind (`sccRet_of_leaves`).  The gate's
value is `oneS_csi`. -/
theorem sccRet_of_oneCalleeS {μ : Type} [NestKind μ] {envT : Comp.CallEnv} {SC0 JH : Noun} {MO0 : μ}
    {inl : Noun → Option Nomm} {ht : Noun → Nat}
    {D : Bell → Prop} {st : PSt} {sc : FinMap Bell Unit} {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)} {b : Bell}
    (hJ : st.hot = JH)
    (H : OneCalleeS envT SC0 MO0 (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) JH inl ht D b)
    (hbelow : CCBelowD envT SC0 MO0 (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) JH inl ht D
      (ht b.toNoun))
    (hone : FinMap.setNoun sc = setOne b.toNoun)
    (hagr : AgreeE envT (cuRest (cacheNoun c0)))
    (hrk : Compiler.RK SC0 inl (cuRest (cacheNoun c0)))
    (hdec : NestKind.dec MO0 (cacheNoun c0))
    (hmiss : getF mugF b.toNoun (c0.nary.toNoun Straight.toNoun) = some (A 0))
    (hW : ∀ (s : Straight (TreapMap mugF)) (T : Noun),
      nock (C csiBody (C (csiSam (setOne b.toNoun) (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long)))
        st.hot (cacheNoun c0)) compK)) csiBody = some (C (C (C b.toNoun s.toNoun) (C (A 0) (A 0))) T) →
      NestKind.wOk MO0 b.toNoun s.toNoun) :
    SccRet (Compiler.RKD SC0 MO0 inl (fun _ => False)) envT st sc c0 := by
  subst hJ
  obtain ⟨cape, DATA, FOL, nm, envb, snd, nex, g1, ord, nedF, g2, s, rfl, hsc, hinl, hcalls, hrunL, hcol, hargs,
    hnoar, hsur, hfin, hneed, hring, ⟨COLE, hcs, hcole⟩, hrun⟩ := H
  have hlink := hrun (fun _ => False) (fun _ => False) (above_empty ht _) hbelow
  obtain ⟨C1, C2, C4, SURE, SUU, hQ, hm1, hps, hcsi⟩ := oneS_csi (cape := cape) (DATA := DATA) (FOL := FOL)
    (env := envT) (envb := envb) (snd := snd) (nm := nm) (x := cuRest (cacheNoun c0))
    (NR := c0.nary.toNoun Straight.toNoun)
    (CR := C (c0.mono.toNoun Straight.toNoun) (C (c0.sccs.toNoun FinMap.setNoun) (C c0.rest.1 c0.rest.2)))
    hcalls hrunL hcol hargs hnoar hsur hring hcs hcole hlink
    (agreeIP_of_E _ hagr) ⟨⟨hrk, fun _ _ _ h => h.elim⟩, hdec⟩ rfl hmiss
  obtain ⟨hA1, hE1, hR1, NR1, REST1, hc1, hmiss1⟩ := hQ
  exact sccRet_one cape DATA FOL hone nm envb snd ord C1 C2 SC0 C4 SURE SUU hcsi hm1 (by rw [hfin]; rfl) hR1
    (fun s' hs' => by
      obtain ⟨out, hput, -, -⟩ := putF_spec mugF C1 (C (C cape.toNoun DATA) FOL) s'.toNoun hm1
      have h := hcsi
      rw [hs'] at h
      simp only [Option.bind_some, hput, Option.map_some] at h
      exact hW s' _ h) hsc
    (agreeIP_mono (fun k h => h.elim False.elim fun hk => by
      rw [tapList_setOne] at hk; exact List.mem_singleton.1 hk) hA1)
    (envT.sure ⟨Sock.mk cape DATA, FOL⟩) hps (fun s' hs' => by rw [hfin] at hs'; cases hs'; exact hneed) rfl

/-- **The state facts of the gate at a `PGood6` state with `jets-hot = ~`** (track K57: cut out of
`gateRestAt_of_leaves`): `InlGateSt` at the state's own code table, jets, `sccs.cache` and
`Compiler.inlSt` (`inlGateSt_good`; the gate `hot` is constantly false), and `call.cole` is a map
(`gateCole_of_good`). -/
theorem gateSt_good {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {COLE : Noun} (hg6 : PGood6 Cls st)
    (hh : st.hot = A 0) (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) :
    (∃ CALL, InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code)
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) CALL (A 0) (sccsNoun st.cache.sccs)
      (Compiler.inlSt st.long.code)) ∧ IsMap mugF COLE := by
  have hg5 := hg6.good5
  obtain ⟨CALL, hcm0, -, -⟩ := hg5.good4.good3.good2.good.jets.1
  have G : InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun flagsOf st.long.code)
      st.jets (callsNoun st.long) CALL st.hot (sccsNoun st.cache.sccs) (Compiler.inlSt st.long.code) := by
    have h := inlGateSt_good hg5 flagsOf hcm0 (JH := st.hot) (by rw [hh]; exact IsMap.nil)
    rw [show hotOf CALL st.hot = fun _ => false by rw [hh, hotOf_nil]] at h
    exact h
  rw [hh] at G
  obtain ⟨-, -, -, -, -, ca, -, -, hca, h190⟩ := gateCole_of_good hg6
  refine ⟨⟨CALL, G⟩, ?_⟩
  have hce : COLE = ca := Option.some.inj (hcole.symm.trans h190)
  rw [hce]
  exact hca

open Comp in
/-- **THE KIND'S LEAF OF A ONE-BELL CALLEE OF THE CLASS, AT THE TABLE** (track K57): for a `doneT`
bell of `sccs.cache` in the class `OneCls` whose model compile answers (`OneAnsT`, the leaf `ans`),
under the induction hypothesis of its height, the leaf `KindLeafAt` at a kind of pairs `m` holds as
soon as `m` ADMITS THE PAIR OF THE BELL AND THE STRAIGHT OF THE TABLE'S FINISHER (`hw`, a statement
about the model's straight at the table's environment `envFinT` with the rings of `call.cole`).
`kindLeafAt_oneRun` at the witnesses of `OneAnsT`, the run link by `oneRunS_of_calls` on
`oneTab_facts` (the same link `oneCalleeS_tab` packs into the record). -/
theorem kindLeafAt_tabOne {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {m : NestPairs}
    {JETS CALL COLE h : Noun} {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    (G : InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
      (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (htrap : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc) {ht : Noun → Nat}
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht) {b' : Bell} (hb' : InSc sc b')
    (hd : doneT L b' = true) (hc : OneCls L COLE h b') (hans : OneAnsT L COLE h b')
    (hIH : CCBelowD (envTab L COLE h sof) (sccsNoun sc) m (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
      (Compiler.inlSt L.code) ht (InSc sc) (ht b'.toNoun))
    (hw : ∀ (cape : Cape) (DATA FOL : Noun) (e : CallEnv) (nm : Nomm) (nex : NextL CSet)
      (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd) (s : Straight (TreapMap mugF)),
      b' = ⟨Sock.mk cape DATA, FOL⟩ → envFinT L b' = some e → Compiler.inlSt L.code b'.toNoun = some nm →
      runLCS2 ({ e with ring := ringOf COLE } : CallEnv) (sfSnd (codeNoun flagsOf L.code)) Option.none nm
        (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) →
      shapeColT nex.laz cape = some ord →
      finishLFCS2 (S := CSet) (Map := TreapMap mugF) ({ e with ring := ringOf COLE } : CallEnv)
        (sfSnd (codeNoun flagsOf L.code)) TreapMap.tap nm ord cape (fun n => bakeNeed n (Sock.mk cape DATA)) = some s →
      m.W b'.toNoun s.toNoun) :
    KindLeafAt m (envTab L COLE h sof) (sccsNoun sc) (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
      (Compiler.inlSt L.code) (Above ht (ht b'.toNoun)) b' := by
  obtain ⟨S, hbs⟩ := hb'
  obtain ⟨cape, DATA, FOL, e, nm, nex, g1, hb, he, hn, hrunL, hsur, hfinA⟩ := hans
  have hargs := Comp.runLCS2_done_args hrunL
  have hst := (tabOf_done L h hd).1
  have hd1 : sccL L b' = [b'.toNoun] := by
    have hd' := hd
    unfold doneT at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    exact hd'.1
  obtain ⟨eb, hbk⟩ := (mem_sccL.1 (show b'.toNoun ∈ sccL L b' by rw [hd1]; exact List.mem_singleton.2 rfl)).1
  obtain ⟨hsc, hself, hcole, hstat⟩ := oneTab_facts hcm sof hC hI htrap hFL hsi hcl hR hS (fun c hc => hc) hbs hbk
    hd hst he hn (hc e nm he hn)
  -- track W5: the collapse answers at the class (`oneRun_shapeColT`)
  obtain ⟨ord, hcol⟩ := oneRun_shapeColT hana hring hcs hcole hstat hrunL cape
  obtain ⟨s, hfin, hneed⟩ := hfinA ord hcol
  obtain ⟨nedF, g2, hnoar⟩ := Compiler.allocRegs_s2 hrunL hcol g1.g
  subst hb
  exact kindLeafAt_oneRun hsc hself hrunL hcol hargs hnoar hsur hfin hring hcs hcole
    (fun P Pf hab => oneRunS_of_calls G _ _ _ nm P Pf hab hIH ⟨_, hsc⟩ hn hana hring hcs hcole hstat)
    (hw cape DATA FOL e nm nex g1 ord s rfl he hn hrunL hcol hfin)

/-- **THE TOWER AT ANY KIND, FROM THE LEAVES OF THE TABLE** (track K58: cut out of
`sccRet_of_leaves`, for the mono run of `+compile-unary` too): at heights `ht` of a `PGood6` state
with `jets-hot = ~`, the table of callees `CalleeHSDSw` at the kind (`table_of_leaves`), the
induction of the tower at EVERY height (`cCBelowD_of_tableDS`), and so the kind's leaf `KindLeafAt`
of every callee with no hypothesis on its height: of a one-bell callee it is `hkl` under the
tower below it, of a loop callee `finW_nest` with `hwF`, `huF`. -/
theorem tower_of_leaves {Cls : Straight (TreapMap mugF) → Prop} {F : FinData} {st0 st : PSt}
    {COLE : Noun} {μ : Type} [NestKind μ] {MO0 : μ} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (lv : TableLeaves F st0 st.long st.cache.sccs st.jets COLE MO0 (A 0) sof)
    (hkl : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true →
      CCBelowD (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) MO0 (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) (ht b'.toNoun) →
      KindLeafAt MO0 (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b')
    (hwF : ∀ k v, FinW F st0 k v → NestKind.wOk MO0 k v)
    (huF : ∀ M, IsMap mugF M → (∀ k v, Get M k v → FinW F st0 k v) → NestKind.uOk MO0 M)
    {ht : Noun → Nat} (hR : HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht)
    (hS : HtScc (sccsNoun st.cache.sccs) ht) :
    (∀ b', InSc st.cache.sccs b' → CalleeHSDSw (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) MO0
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht
      (InSc st.cache.sccs) b') ∧
    (∀ n, CCBelowD (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) MO0 (codeNoun flagsOf st.long.code)
      st.jets (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) n) ∧
    ∀ b', InSc st.cache.sccs b' → KindLeafAt MO0 (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs)
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code)
      (Above ht (ht b'.toNoun)) b' := by
  have hg5 := hg6.good5
  have hana : CodeAna (codeNoun flagsOf st.long.code) := codeAna_of_good hg5
  have htrap : TrapCalls st.long.code := trapCalls_of_sites hg5.good4.sites
  obtain ⟨⟨CALL, G⟩, hcm⟩ := gateSt_good hg6 hh hcole
  have htab := table_of_leaves G hana hcole hcm (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) sof
    hg5.good4.good3.good2.closed hg5.good4.info htrap hFL hg5.sccsIs hg5.sccsClosed
    (pgoodK_sccs hg5.good4.good3.good2.cache.sccs) lv
  obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg5.good4.good3
  have hleaf : ∀ b', InSc st.cache.sccs b' →
      CCBelowD (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) MO0 (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) (ht b'.toNoun) →
      KindLeafAt MO0 (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b' := by
    intro b' hD' hIH
    cases hd : doneT st.long b' with
    | true => exact hkl ht hR hS b' hD' hd hIH
    | false =>
      obtain ⟨S, hbs⟩ := hD'
      have hSeq := hg5.sccsIs _ S hbs
      subst hSeq
      have hnd := loopShape_of_notDone hd
      intro S' P Pf hab x NR CR hsc' hLR M T hn
      have e := (sccs_getF hbs).symm.trans hsc'
      simp only [Option.some.injEq, Noun.cell.injEq, true_and] at e
      subst e
      obtain ⟨r, xs, order, kids, nout, NL⟩ := lv.loop ht hR hS b' ⟨_, hbs⟩ hd P Pf x NR CR hab hLR
      have hf := finW_nest NL hIH hab (hS _ _ (sccs_getF hbs)) hsg hcj (sccs_getF hbs) hnd hLR hn
      exact ⟨fun c s e => hwF _ _ (hf _ _ (e ▸ Get.here)), fun ⟨m', hm'⟩ =>
        huF M (hm' ▸ FinMap.isMap_toNoun _ _) hf⟩
  have hbel := fun n => cCBelowD_of_tableDS (K := (· = MO0)) hsg hcj hS
    (fun m hm b' hD => by obtain rfl : m = _ := hm; exact htab ht hR hS b' hD)
    (fun m hm b' hD' hIH => by
      obtain rfl : m = _ := hm
      exact hleaf b' hD' (hIH _ rfl)) n _ rfl
  exact ⟨htab ht hR hS, hbel, fun b' hD' => hleaf b' hD' (hbel _)⟩

open Classical in
/-- **THE THREE CASES OF THE GATE `+compile-scc-in` AT A KEY, FROM THE LEAVES OF THE TABLE, AT ANY
KIND** (track K57: cut out of `gateRestAt_of_leaves`, where it was at the kind `Noun`): at a
`PGood6` state with `jets-hot = ~` whose key `b` has its `sccs.cache` entry, with `agree0` (the
state's cache agrees with the table), the gate returns and `SccRet` holds at the tower's rest
predicate `RKD .. ∅` of the kind `MO0`.  The hit is `csi_hit_at`; one bell is `sccRet_of_oneCalleeS`
on the record `oneCalleeS_of_leaves` gives; the loop is `sccRet_nest` on the leaf `loop` at no bell
in progress.  WHAT THE KIND ASKS (nothing at the kind `Noun`): `hdec0` (the kind holds of the
state's cache), `hkl` (the kind's leaf `KindLeafAt` of every one-bell callee, under the induction
hypothesis of its height; of a loop callee it is `finW_nest`), `hwF` and `huF` (the kind admits a
`FinW` pair and a map of `FinW`s).  The same `hkl`, at no bell in progress, is what the gate's own
one-bell case asks of the pair it writes.  So the gate record of `+compile-unary` (kind `Noun`) and
`SccFinal` (kind `nestKindOf F st NARY MONO`, `sccGate_of_leaves`) read ONE record of leaves. -/
theorem sccRet_of_leaves {Cls : Straight (TreapMap mugF) → Prop} {F : FinData} {st0 st : PSt} {b : Bell}
    {COLE : Noun} {μ : Type} [NestKind μ] {MO0 : μ} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hin : InSc st.cache.sccs b)
    (hinl : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hagr : AgreeE (envTab st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache)))
    (lv : TableLeaves F st0 st.long st.cache.sccs st.jets COLE MO0 (A 0) sof)
    (hdec0 : NestKind.dec MO0 (cacheNoun st.cache))
    (hkl : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true →
      CCBelowD (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) MO0 (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) (ht b'.toNoun) →
      KindLeafAt MO0 (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b')
    (hwF : ∀ k v, FinW F st0 k v → NestKind.wOk MO0 k v)
    (huF : ∀ M, IsMap mugF M → (∀ k v, Get M k v → FinW F st0 k v) → NestKind.uOk MO0 M) :
    SccRet (Compiler.RKD (sccsNoun st.cache.sccs) MO0 (Compiler.inlSt st.long.code) (fun _ => False))
      (envTab st.long COLE (A 0) sof) st (sccSet st.long.code b) st.cache := by
  have hg5 := hg6.good5
  have hana : CodeAna (codeNoun flagsOf st.long.code) := codeAna_of_good hg5
  have htrap : TrapCalls st.long.code := trapCalls_of_sites hg5.good4.sites
  obtain ⟨⟨CALL, G⟩, hcm⟩ := gateSt_good hg6 hh hcole
  have htab := table_of_leaves G hana hcole hcm (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) sof
    hg5.good4.good3.good2.closed hg5.good4.info htrap hFL hg5.sccsIs hg5.sccsClosed
    (pgoodK_sccs hg5.good4.good3.good2.cache.sccs) lv
  -- the run, `RK` and `CacheDec` (track I22)
  have hcg := hg5.good4.good3.good2.cache
  have hrk : Compiler.RK (sccsNoun st.cache.sccs) (Compiler.inlSt st.long.code) (cuRest (cacheNoun st.cache)) :=
    ⟨⟨_, _, _, _, rfl, hcg.inlMap, hinl⟩, pgoodK_nary hcg.nary⟩
  have hsc : ∀ k ∈ tapList (FinMap.setNoun (sccSet st.long.code b)),
      getF mugF k (sccsNoun st.cache.sccs) = some (C (A 0) (FinMap.setNoun (sccSet st.long.code b))) := by
    obtain ⟨S, hS⟩ := hin
    have eS : S = sccSet st.long.code b := hg5.sccsIs b S hS
    rw [eS] at hS
    intro k hk
    exact ((pgoodK_sccs hcg.sccs _ _ (sccs_getF hS)).2.2 k hk).1
  obtain ⟨ht, hR, hS⟩ := heights_good5 hg5
  obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg5.good4.good3
  have hbel := (tower_of_leaves sof hg6 hh hFL hcole lv hkl hwF huF hR hS).2.1 (ht b.toNoun)
  by_cases hhit : ∀ k, (sccSet st.long.code b).1 k = some () → (st.cache.nary.1 k).isSome
  · obtain ⟨OUT, hh', hmO, hO, hinO⟩ := csi_hit_at st (sccSet st.long.code b) st.cache hhit
    refine ⟨OUT, _, hh', ⟨Compiler.rKP_empty.2 hrk, hdec0⟩, hagr, fun k hk => ?_, hmO, fun k v hg =>
      ⟨st.cache.nary.toNoun Straight.toNoun, by simp [cacheNoun, nock_exec], hO k v hg⟩⟩
    obtain ⟨c, hc', rfl⟩ := (FinMap.has_setNoun _ k).1 ((mem_tapList_set (FinMap.isSet_setNoun _) k).1 hk)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hhit c hc')
    exact ⟨_, hinO c s hc' hs⟩
  obtain ⟨k, hk, hkn⟩ : ∃ k, (sccSet st.long.code b).1 k = some () ∧ st.cache.nary.1 k = none := by
    refine Classical.byContradiction fun hno => hhit fun c hc => ?_
    cases e' : st.cache.nary.1 c with
    | some v => rfl
    | none => exact absurd ⟨c, hc, e'⟩ hno
  have hkm : k.toNoun ∈ tapList (FinMap.setNoun (sccSet st.long.code b)) :=
    (mem_tapList_set (FinMap.isSet_setNoun _) _).2 ((FinMap.has_setNoun _ _).2 ⟨k, hk, rfl⟩)
  have hmiss : getF mugF k.toNoun (st.cache.nary.toNoun Straight.toNoun) = some (A 0) := by
    rcases getF_cases (k := k.toNoun) (FinMap.isMap_toNoun _ _ : IsMap mugF (st.cache.nary.toNoun Straight.toNoun)) with h0 | ⟨u, hu⟩
    · exact h0
    · obtain ⟨k', v, h1, h2, -⟩ := (FinMap.get_toNoun _ _ _ _).1
        (getF_get_map (FinMap.isMap_toNoun _ _ : IsMap mugF (st.cache.nary.toNoun Straight.toNoun)) hu)
      obtain rfl := TKey.enc_inj _ _ (show TKey.enc k = TKey.enc k' from h2)
      have h1' : st.cache.nary.1 k = some v := h1
      rw [hkn] at h1'
      cases h1'
  have hscb : getF mugF b.toNoun (sccsNoun st.cache.sccs)
      = some (C (A 0) (FinMap.setNoun (sccSet st.long.code b))) := by
    obtain ⟨S, hS'⟩ := hin
    have eS : S = sccSet st.long.code b := hg5.sccsIs b S hS'
    rw [eS] at hS'
    exact sccs_getF hS'
  have hLR : LoopRest (envTab st.long COLE (A 0) sof)
      (Compiler.RKD (sccsNoun st.cache.sccs) MO0 (Compiler.inlSt st.long.code)
        (fun _ => False)) (fun _ => False) (FinMap.setNoun (sccSet st.long.code b)) (cuRest (cacheNoun st.cache))
      (st.cache.nary.toNoun Straight.toNoun)
      (C (st.cache.mono.toNoun Straight.toNoun) (C (st.cache.sccs.toNoun FinMap.setNoun)
        (C st.cache.rest.1 st.cache.rest.2))) := by
    obtain ⟨NRc, h2, hclo⟩ := hrk.2
    have h2' : slot? 2 (cacheNoun st.cache) = some NRc := h2
    rw [show slot? 2 (cacheNoun st.cache) = some (st.cache.nary.toNoun Straight.toNoun) by
      simp [cacheNoun, nock_exec]] at h2'
    obtain rfl := Option.some.inj h2'
    exact ⟨agreeIP_of_E _ hagr, ⟨Compiler.rKP_empty.2 hrk, hdec0⟩, rfl,
      members_miss hsg (hsc _ hkm) hclo (FinMap.isMap_toNoun _ _) hmiss⟩
  cases hd : doneT st.long b with
  | true =>
    have hn := setOne_of_done hd
    have hO := oneCalleeS_of_leaves G hana hcole hcm (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) sof
      hg5.good4.good3.good2.closed hg5.good4.info htrap hFL hg5.sccsIs hg5.sccsClosed lv hR hS hin hd
    obtain rfl : k = b := by
      rw [hn, tapList_setOne] at hkm
      exact bell_toNoun_inj (List.mem_singleton.1 hkm)
    rw [hn] at hscb hLR
    exact sccRet_of_oneCalleeS hh hO hbel hn hagr hrk hdec0 hmiss (fun s T hnk => by
      rw [hh] at hnk
      exact ((hkl ht hR hS k hin hd hbel) _ _ _ (above_empty ht _) _ _ _ hscb hLR _ _ hnk).1 k s rfl)
  | false =>
    have hnd := loopShape_of_notDone hd
    obtain ⟨r, xs, order, kids, nout, NL⟩ := lv.loop ht hR hS b hin hd _ _ _ _ _ (above_empty ht _) hLR
    have hret := sccRet_nest NL hbel (hS _ _ hscb) hsg hcj hscb hnd hLR huF
    rw [← hh] at hret
    exact hret

/-- **The leaves of the gate record of `+compile-unary` at the table's witnesses**
(`env := envTab st.long COLE ~ sof`, `inl := inlSt st.long.code`, `D := InSc st.cache.sccs`), at
a key `b` with entry `e`: what is NOT a theorem under the fields of `GateRest8` (hint-free key) and
`GateRestH` (hinted key) at those witnesses.  `inlIs` is no leaf (reflexivity), `table` is
`table_of_leaves`.  Since track I22 the fields `csi`, `rest`, `dec` of the gate record are DERIVED
(`gateRestAt_of_leaves`): the run and `RK` of the cache it returns by `sccRet_of_case`, `CacheDec`
by `sccGate_of_case` and `cacheDec_of_out`, and since track I23 `nmDec` (the field `top` until then,
false at a hit: `topDecSh_hit_false`) by `maps_of_out`; so `NM` and `CA` are no parameters any more (the
theorem produces them), and the leaves that speak of the cache after the gate (`agree`, `callees`)
are asked at whatever the gate returns.  Track I23: the field `nmDec` (until then `top`, false at a
hit of a multi-bell SCC) and the field `agree` are DERIVED too (`maps_of_out`, `sccRet_of_case`); in
the place of the leaf `agree` stand the state fact `agree0` (the cache BEFORE the gate), the model
fact `henv` inside `scc`, and the agreement at one bell inside `one`.  The first case of the field
`callees` (the callee is readable in the cache the gate returns) is derived as well
(`anyCalleeH_read`); the leaf `callees` is what its second case asks, so NO leaf speaks of what the gate returns any more.
Track I24: the three STATE FACTS are theorems and no fields any more.  `inl0` (every entry of
`inl.cache` is the model's nomm of its key) is the hypothesis `hinl` of `gateRestAt_of_leaves`, a
theorem at every `UnaryRun` pair (`inlEnt_of_run`); `cls` (the class of the key's nomm) is
`cls_of_noAx0` on `invB_noAx0`; the conjunct `InSc st.cache.sccs b'` of `callees` is `keyBells_inSc`.
What stands: `scc`, `agree0`, `callees` (a need of the table) and `table`.  Aim 2 of track I24: the
leaf `one` (the one-bell case of the gate returns a cache with `RK` that agrees with the table) is a
THEOREM from the leaves of `table` (`sccRet_of_oneCalleeS` on `oneCalleeS_of_leaves`: the key of a
one-bell SCC is itself a `doneT` bell of the table's domain, and the run link K's record holds of it
as a callee holds at the gate, with no bell in progress).
Track I25: THE LEAF `scc` IS GONE (the case `SccCase` of the gate's run: in its loop case `LoopHyp`
at `RNest`, the loop's hypotheses a SECOND time beside the leaf `loop` of `table`; in its one-bell
case the conditional gate fact `SccGate`).  `gateRestAt_of_leaves` now takes the three cases of the
gate from the leaves of `table`, all at the tower's rest predicate `RKD .. ∅` of the kind `Noun`
(`SccRet` over the rest predicate): the hit is `csi_hit_at`; one bell is `sccRet_of_oneCalleeS`
(`sccRet_one` over the kind: `CacheDec` of the returned cache is the kind's `put`); the loop is
`sccRet_nest` on the leaf `TableLeaves.loop` at no bell in progress (`above_empty`), the same
`NestLoopLeaves` the field `table` takes for a loop callee, with `LoopRest` of the state's own cache
(`agree0`, `RK`, `CacheDec`, and every member misses when one does: `members_miss`).  So `sweepMay`,
`sweepMust`, `doneCall` (and `fdata`, `henv`) are asked ONCE, in `NestLoopLeaves`.  What
the record read off `SccOut` (`CacheDec`, the decode of the returned map, its pairs in the new
`nary.cache`) is in `SccRet` at that rest predicate.  What stands: `agree0`, `callees`, `table`. -/
structure GateLeaves (st : PSt) (b : Bell) (e : VarEntry FinMap) (COLE : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop where
  /-- A STATE FACT (track I23; no keeper proved): the cache the state holds, BEFORE the gate, agrees
  with the table's needs and sure needs (`AgreeE`: every `nary.cache` entry holds the table's need
  of its bell and has a `sure.cache` entry, every `sure.cache` entry is the table's sure need and
  has a `nary.cache` entry).  It stands where the leaf `agree` stood, which asked the same of the
  cache AFTER the gate: that is now derived (`sccRet_of_case`), from this at a hit (the cache is
  unchanged), from the pill half `agreeIP_uni` and the model fact `henv` of `scc` in the loop case,
  from the leaves of `table` at one bell (`sccRet_of_oneCalleeS`).  Its content is a fact of the TABLE MODEL against the compiler's caches
  (tracks I and M: every entry a returned compile left is the table's, also after the table grew:
  the second kind of `UnaryRun` pair holds the cache of the state before `+ska-poke` and the table
  after it).  Executed shadow: `tools/hoon/hitfields.txt`, `%same` (the members' entries equal a
  cold compile at the state's table, 19 pairs, after a later poke too). -/
  agree0 : AgreeE (envTab st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache))
  /-- Each callee whose need the mono run reads has a need in the table (a FACT OF THE TABLE MODEL,
  tracks I and M).  Until track I24 the leaf also asked that the callee has an `sccs.cache` entry: a
  state fact, now `keyBells_inSc`.  Track I23: until then this leaf asked `AnyCalleeH` of the cache the gate
  returns, whose FIRST case (the callee is readable there: a member of the SCC in the returned map,
  a bell outside in the returned `nary.cache`) is a PILL LINK; that case is now derived
  (`anyCalleeH_read`, from the agreement `sccRet_of_case` gives and the members the returned map
  holds), and where the callee is not readable it is outside the SCC (the members are readable) and
  the second case is this leaf.  So no statement about the pill's run is left here.  Executed:
  `tools/hoon/hitfields.txt`, `%cal` (no callee in neither case; at the hit of the two-bell SCC one
  callee of each member is NOT readable and takes the second case). -/
  callees : ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
    ∃ nb, (envTab st.long COLE (A 0) sof).need b' = some nb
  /-- The leaves of the field `table` (`TableLeaves`), at the kind `Noun` (the `mono.cache` noun of
  the state), for an `F` and a state of the loops' leaves that the prover picks (track K57: they were
  picked per rest inside the field `loop`). -/
  table : ∃ (F : FinData) (st' : PSt),
    TableLeaves F st' st.long st.cache.sccs st.jets COLE (st.cache.mono.toNoun Straight.toNoun) (A 0) sof

/-- **THE DECODE OF THE GATE'S MAP AND THE FIELD `callees`, FROM THE GATE'S RETURN** (track K58: cut
out of `gateRestAt_of_leaves`, where the returned `nary.cache` decoded by `CacheDec`; the mono run
at another kind decodes it by the kind): the map `NM` the gate returns is the noun of a model map,
and every callee whose need the mono run reads is readable in the returned cache
(`anyCalleeH_read`) or outside the SCC with a need of `env` (`hneed`, the leaf `callees`). -/
theorem gateCallees_of_ret {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {b : Bell} {e : VarEntry FinMap}
    {env : Comp.CallEnv} {NM CA : Noun} {mN : FinMap Bell (Straight (TreapMap mugF))}
    (hg5 : PGood5 Cls st) (he : FinMap.get st.long.code b = some e) (hin : InSc st.cache.sccs b)
    (hneed : ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm), ∃ nb, env.need b' = some nb)
    (hagr : AgreeE env (cuRest CA))
    (hmem : ∀ k ∈ tapList (FinMap.setNoun (sccSet st.long.code b)), KIn NM k) (hmM : IsMap mugF NM)
    (hsubN : ∀ k v, Get NM k v → ∃ NU, slot? 2 CA = some NU ∧ Get NU k v)
    (hmN2 : slot? 2 CA = some (mN.toNoun Straight.toNoun)) :
    (∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun) ∧
    ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
      AnyCalleeH env (FinMap.setNoun (sccSet st.long.code b)) (InSc st.cache.sccs)
        (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
          (C st.jets (callsNoun st.long)) st.hot NM)
        (cuRest CA) b' := by
  have hsub : ∀ k v, Get NM k v → Get (mN.toNoun Straight.toNoun) k v := fun k v hg => by
    obtain ⟨NU, hNU, hgu⟩ := hsubN k v hg
    obtain rfl := Option.some.inj (hmN2.symm.trans hNU)
    exact hgu
  refine ⟨strMap_of_pairs hmM fun k v hg => by
      obtain ⟨b', s, -, hk', hv'⟩ := (FinMap.get_toNoun _ _ _ _).1 (hsub k v hg)
      exact ⟨b', s, hk', hv'⟩, ?_⟩
  have hmN : IsMap mugF (mN.toNoun Straight.toNoun) := FinMap.isMap_toNoun _ _
  intro b' hb'
  have hD : InSc st.cache.sccs b' := keyBells_inSc hg5 he hin b' hb'
  obtain ⟨nb, hnb⟩ := hneed b' hb'
  rcases getF_cases (k := b'.toNoun) hmN with h0 | ⟨u, hu⟩
  · refine Or.inr ⟨?_, hD, nb, hnb⟩
    obtain ⟨t, ht, htt⟩ := hasInF_spec mugF (FinMap.setNoun (sccSet st.long.code b)) b'.toNoun
      (FinMap.isSet_setNoun _)
    cases t with
    | false => exact ht
    | true =>
      obtain ⟨u', hu'⟩ := hmem _ ((mem_tapList_set (FinMap.isSet_setNoun _) _).2 (htt.1 rfl))
      have h3 := (getF_some hmN (hsub _ _ hu')).symm.trans h0
      simp at h3
  · exact anyCalleeH_read (FinMap.isSet_setNoun _) hagr hmM hsub hmem hmN2 hu

/-- **The record `GateRestAt` at a key of a `PGood6` state with `jets-hot = ~`, at the table's
witnesses, from the record of leaves**, at the `NM`, `CA` the gate returns.  The state facts are
the invariant's: `InlGateSt` (`inlGateSt_good`, at `jets-hot = ~` the gate `hot` is constantly
false, as in `inlGateSt_reached`), `call.cole` a map of ring nouns (`gateCole_of_good`,
`ringAtG_of_good`), `CodeClosed`, `InfoCalls`, `SccsIs`, `SccsClosedM`, `CodeAna`
(`codeAna_of_good`, N9); `FlagsLoob` is a hypothesis as in `unaryOutR_of_gate8` (a theorem at
`OptTotal`, `flagsLoob_good`).  Track I22: the fields `csi`, `rest`, `dec` of the record are
derived here.  `RK` of the state's cache is the invariant's (`CacheGood.inlMap`, `pgoodK_nary`)
with `hinl` (the leaf `inl0` until track I24; a theorem at a `UnaryRun` pair, `inlEnt_of_run`); the SCC is the `sccs.cache` entry of each member by `hin` (the key has an
entry: `inSc_of_run` at a `UnaryRun` pair), `SccsIs` and `SccsGood`; then (track I25) the three cases of the gate give `SccRet` at the tower's
rest predicate of the kind `Noun` (the run, `RK` and `CacheDec` of the cache it returns, the
agreement, the members and the pairs of the returned map), and `strMap_of_pairs` the decode `nmDec`
of the returned map. -/
theorem gateRestAt_of_leaves {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {b : Bell}
    {e : VarEntry FinMap} {COLE : Noun} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hin : InSc st.cache.sccs b)
    (hinl : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (lv : GateLeaves st b e COLE sof) :
    ∃ NM CA, GateRestAt flagsOf st b e NM CA COLE (envTab st.long COLE (A 0) sof) e.nomm.noHint := by
  have hg5 := hg6.good5
  have hana : CodeAna (codeNoun flagsOf st.long.code) := codeAna_of_good hg5
  have htrap : TrapCalls st.long.code := trapCalls_of_sites hg5.good4.sites
  have hmeans : ∀ b' ∈ meanBells e.nomm, ∃ c, Compiler.codeOf (codeNoun flagsOf st.long.code) b' = some c :=
    fun b' hb' => codeOf_key hFL
      ((hg5.good4.good3.good2.closed b e he).1 b' (htrap b e he b' (meanBells_sub _ b' hb')))
  obtain ⟨⟨CALL, G⟩, hcm⟩ := gateSt_good hg6 hh hcole
  obtain ⟨F, st', lvt⟩ := lv.table
  have htab := table_of_leaves G hana hcole hcm (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) sof
    hg5.good4.good3.good2.closed hg5.good4.info htrap hFL hg5.sccsIs hg5.sccsClosed
    (pgoodK_sccs hg5.good4.good3.good2.cache.sccs) lvt
  have htab' : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → CalleeHSDSw (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs)
        (st.cache.mono.toNoun Straight.toNoun) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
        (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) b' := by
    rw [hh]
    exact htab
  -- the three cases of the gate (tracks I25, K57): `sccRet_of_leaves` at the kind `Noun`
  have hretK : SccRet (Compiler.RKD (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      (Compiler.inlSt st.long.code) (fun _ => False)) (envTab st.long COLE (A 0) sof) st
      (sccSet st.long.code b) st.cache :=
    sccRet_of_leaves sof hg6 hh hFL hcole hin hinl lv.agree0 lvt
      ⟨by simp [cacheNoun, nock_exec], st.cache.nary, by simp [cacheNoun, nock_exec]⟩
      (fun _ _ _ _ _ _ _ => kindLeafAt_noun)
      (fun k v hf => by
        obtain ⟨b', -, -, -, -, -, -, s, hk', hv', -⟩ := hf
        exact ⟨b', s, hk', hv'⟩)
      (fun M hM hf => strMap_of_pairs hM fun k v hg => by
        obtain ⟨b', -, -, -, -, -, -, s, hk', hv', -⟩ := hf k v hg
        exact ⟨b', s, hk', hv'⟩)
  obtain ⟨NM, CA, hret, hrkd, hagr, hmem, hmM, hsubN⟩ := hretK
  have hrest := hrkd.1.1
  have hdec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA := hrkd.2
  have hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA) := by
    rw [cu_csi_eq]
    exact hret
  obtain ⟨-, mN, hmN2⟩ := hdec
  obtain ⟨hnm, hcal⟩ := gateCallees_of_ret hg5 he hin lv.callees hagr hmem hmM hsubN hmN2
  have hdec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA := hrkd.2
  have hcl : cond e.nomm.noHint (DirOk e.nomm) (HintOkM e.nomm) = true := by
    obtain ⟨lib, hI⟩ := hg5.invB
    exact cls_of_noAx0 (invB_noAx0 hI b e he)
  refine ⟨NM, CA, ?_⟩
  cases hd : e.nomm.noHint with
  | true =>
    rw [hd] at hcl hcal
    show ∃ (inl : Noun → Option Nomm) (D : Bell → Prop),
      GateRest8 flagsOf st b e NM CA COLE (envTab st.long COLE (A 0) sof) inl D
    exact ⟨Compiler.inlSt st.long.code, InSc st.cache.sccs,
      ⟨hcsi, hagr, hrest, hdec, fun _ => rfl, hnm, hcl, hana, htab', hcal⟩⟩
  | false =>
    rw [hd] at hcl hcal
    show ∃ (inl : Noun → Option Nomm) (D : Bell → Prop),
      GateRestH flagsOf st b e NM CA COLE (envTab st.long COLE (A 0) sof) inl D
    exact ⟨Compiler.inlSt st.long.code, InSc st.cache.sccs,
      ⟨hcsi, hagr, hrest, hdec, fun _ => rfl, hnm, hcl, hana, hmeans, htab', hcal⟩⟩

/-! ## `GateRest8All` from the leaves, at every pair of the class (N7) -/

/-- **The leaves of `hG`**: at every key `b` of a `PGood6` state `st` with `jets-hot = ~` where the
class `W` holds, the record of leaves `GateLeaves` at some test `sof`.  At the top theorem's
class `W := UnaryRun ArP` these are the 5 named hypotheses that stand under `hG` (2 fields of
`GateLeaves`: `agree0`, `callees`; 3 of `TableLeaves`: `ans`,
`oneOut`, `loop`; owners and kinds in the docstrings of the fields).  Until track I25 there were 6:
`scc` (the case of the gate's own run) is a theorem from the leaves of `table` (`sccRet_nest`,
`sccRet_of_oneCalleeS`, `csi_hit_at`).  Until track I24 there were 9:
`inl0`, `cls` and the conjunct `InSc` of `callees` are theorems of the reached state
(`inlEnt_of_run`, `cls_of_noAx0`, `keyBells_inSc`), and `one` is a theorem from the leaves of `table`
(`sccRet_of_oneCalleeS`).  Track I23: the leaf `top` is
gone with the field (`nmDec` is derived), and the leaf `agree` (the cache AFTER the gate) is derived
from `agree0` (a state fact, the cache before it), `henv` in `scc` and `one`.  Since I22 `csi`, `rest`, `dec`
are gone: `scc` (the case of the proved gates), `one` (the one-bell return) and `inl0` (a state
fact) stand in their place.  Until track N8
there were 14: `means` and `trap` are clauses of the poke invariant since N8 (`PGood4.sites`),
`ana` is a theorem since N9 (`codeAna_of_good`: `CodeAna` reads `NoAx0`, and `InvB.bellNV`), and
`still` is gone since N11 (`envFinT_at`: no sweep at a `doneT` bell).  Since N11 `loop` is no longer
the loop gate's conclusion but the leaves of the loop (`NestLoopLeaves`). -/
def GateLeavesAll (Cls : Straight (TreapMap mugF) → Prop) (W : PSt → Bell → Prop) : Prop :=
  ∀ st b e COLE, W st b → PGood6 Cls st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool), GateLeaves st b e COLE sof

/-- **`GateRest8All` from the leaves** (N7, 2026-12-04; aim 2): at any class `W`, the record of
leaves at every pair of the class gives the gate record there, at the table's witnesses
(`need := tabOf.need st.long ~`, `sure := tabOf.sure st.long ~`, the leaves' `sof`,
`inl := inlSt st.long.code`, `D := InSc st.cache.sccs`): `gateRestAt_of_leaves` at each pair.  At
`Cls := OptTotal` the hypothesis `hFL` is the theorem `flagsLoob_good`, and at `W := UnaryRun ArP`
the conclusion is the hypothesis `hG` of `full17_top` word for word.  Track I22: `hW`, the key has
an `sccs.cache` entry at a pair of the class (`inSc_of_run` at `UnaryRun ArP`).  Track I24: `hI`,
the state's `inl.cache` has the clause `InlEnt (inlSt ..)` at a pair of the class (the leaf `inl0`
until then). -/
theorem gateRest8All_of_leaves {Cls : Straight (TreapMap mugF) → Prop} {W : PSt → Bell → Prop}
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code)
    (hW : ∀ st b, W st b → InSc st.cache.sccs b)
    (hI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (lv : GateLeavesAll Cls W) :
    GateRest8All flagsOf Cls W := by
  intro st b e COLE hw hg hh he hcole
  obtain ⟨sof, L⟩ := lv st b e COLE hw hg hh he hcole
  obtain ⟨NM, CA, H⟩ := gateRestAt_of_leaves sof hg hh (hFL st hg) he hcole (hW st b hw) (hI st b hw) L
  exact ⟨NM, CA, tabOf.need st.long (A 0), tabOf.sure st.long (A 0), sof, H⟩

/-- **`hG` of `full17_top` from the leaves**: `gateRest8All_of_leaves` at `OptTotal` and the class
of the pokes' gates.  Track I24: the leaves give the record at the `UnaryRun` pairs whose
`inl.cache` has the state clause `InlEnt (inlSt ..)` (the class is the conjunction, so the clause is
`hI`), and the record at those pairs gives it at every `UnaryRun` pair (`gateRest8All_of_inl`: the
reach `reachInl_of` asks the record at such pairs only, and every `UnaryRun` pair is one,
`inlEnt_of_run`).  `hD` is the hypothesis `hD` of `full17_top`; `hS` is a theorem there
(`spRestReach_of_leaves` at `route17` and `spLeavesReach_of_jet`, `Glue/PokeLeaf17.lean`, which
imports this file's imports). -/
theorem gateRest8All_top (hD : DireParts ArP) (hS : SpRestReach ArP)
    (lv : GateLeavesAll OptTotal (UnaryRun ArP)) :
    GateRest8All flagsOf OptTotal (UnaryRun ArP) :=
  gateRest8All_of_inl route17
    (gateRest8All_of_leaves flagsLoob_good (fun _ _ h => inSc_of_run h.1) (fun _ _ h => h.2)
      (fun st b e COLE hw => lv st b e COLE hw.1))
    flagsLoob_good hD hS

/-- **At its class, `hG` is what `hT.env` already says** (N7): the field `env` of `FinTabOK` asks
the same record `GateRestAt` at the same pairs (`UnaryRun ArP`, a `PGood6` state, `jets-hot = ~`, a
key), with one more conjunct (the record's needs are the table's at the direct calls).  So since
`GateRest8All` is asked at `UnaryRun ArP` only, the hypothesis `hG` of `full17_top` follows from
its hypothesis `hT`, and the two are not independent. -/
theorem gateRest8All_of_finTab {T : FinTab} {F : FinData} {FM : MonoClassH} {FN : NaryClass}
    (hT : FinTabOK T F FM FN (TabReach ArP)) : GateRest8All flagsOf OptTotal (UnaryRun ArP) := by
  intro st b e COLE hw hg hh he hcole
  obtain ⟨NM, CA, need, sure, sof, H, -⟩ := hT.env st b e COLE (tabReach_of_run hw) hg hh hw he hcole
  exact ⟨NM, CA, need, sure, sof, H⟩

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.one_self
#check @Formalization.SkaModel.Glue.loopShape_of_notDone
#check @Formalization.SkaModel.Glue.tree_tap_one
#check @Formalization.SkaModel.Glue.setOne_of_done
#check @Formalization.SkaModel.Glue.doneT_of_one
#check @Formalization.SkaModel.Glue.oneCalleeS_of_leaves
#check @Formalization.SkaModel.Glue.sccRet_of_oneCalleeS
#print axioms Formalization.SkaModel.Glue.sccRet_of_oneCalleeS
#check @Formalization.SkaModel.Glue.hintOkM_of_noAx0
#check @Formalization.SkaModel.Glue.dirOk_of_noAx0
#check @Formalization.SkaModel.Glue.cls_of_noAx0
#check @Formalization.SkaModel.Glue.keyBells_inSc
#print axioms Formalization.SkaModel.Glue.cls_of_noAx0
#print axioms Formalization.SkaModel.Glue.keyBells_inSc
#print axioms Formalization.SkaModel.Glue.gateRest8All_top
#check @Formalization.SkaModel.Glue.sccOut_of_csi
#check @Formalization.SkaModel.Glue.anyCalleeH_read
#print axioms Formalization.SkaModel.Glue.anyCalleeH_read
#check @Formalization.SkaModel.Glue.inSc_of_run
#check @Formalization.SkaModel.Glue.topDecSh_hit_false
#print axioms Formalization.SkaModel.Glue.topDecSh_hit_false
#print axioms Formalization.SkaModel.Glue.inSc_of_run
#check @Formalization.SkaModel.Glue.cacheDec_of_out
#print axioms Formalization.SkaModel.Glue.sccOut_of_csi
#print axioms Formalization.SkaModel.Glue.cacheDec_of_out
#check @Formalization.SkaModel.Glue.GateLeavesAll
#check @Formalization.SkaModel.Glue.gateRest8All_of_leaves
#check @Formalization.SkaModel.Glue.gateRest8All_top
#check @Formalization.SkaModel.Glue.gateRest8All_of_finTab
#print axioms Formalization.SkaModel.Glue.gateRest8All_of_leaves
#print axioms Formalization.SkaModel.Glue.gateRest8All_of_finTab
#check @Formalization.SkaModel.Glue.OneCls
#check @Formalization.SkaModel.Glue.OneAnsT
#check @Formalization.SkaModel.Glue.oneAnsT_of_old
#check @Formalization.SkaModel.Glue.TableLeaves
#check @Formalization.SkaModel.Glue.GateLeaves
#check @Formalization.SkaModel.Glue.table_of_leaves
#check @Formalization.SkaModel.Glue.gateRestAt_of_leaves
#print axioms Formalization.SkaModel.Glue.table_of_leaves
#print axioms Formalization.SkaModel.Glue.gateRestAt_of_leaves
