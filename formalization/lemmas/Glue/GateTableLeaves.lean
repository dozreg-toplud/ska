import lemmas.Glue.OneStatTab
import lemmas.Glue.UnaryGate8
import lemmas.Compiler.InlGateState
import lemmas.Glue.SccNestCallee

/-!
# The field `table` of the gate records AT THE TABLE'S WITNESSES, from named leaves (track N6, 2026-12-04)

`hG : GateRest8All flagsOf OptTotal (UnaryRun ArP)` (`Glue/UnaryGate8.lean`; the class `UnaryRun ArP`
since N7) is a hypothesis of `full17_top` that is
to be PROVED, and whoever proves its `∃` chooses the witnesses.  Here the field `table` of
`GateRest8` and of `GateRestH`,

    ∀ ht, HtRank .. ht → HtScc .. ht → ∀ b', D b' → CalleeHSDSw env SC0 MO0 CODE JETS CALLS JH inl ht D b'

is a THEOREM at the witnesses of the table model `T := tabOf cf` (`Glue/TabOf.lean`):
`env := envTab cf L COLE h sof` (the needs `T.need L h` and sure needs `T.sure L h`, any `sof`),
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
@[reducible] noncomputable def envTab (cf : Nat) (L : LongB FinMap) (COLE h : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Comp.CallEnv :=
  envOf (codeNoun flagsOf L.code) COLE ((tabOf cf).need L h) ((tabOf cf).sure L h) sof

/-- **The class of a one-bell callee, on the table**: `OneTabCls` (N5) at the table's own
environment `envFinT cf L b` and the nomm of `+inlined`.  Executed: `tools/hoon/gatetab.txt`
(610 of 638 one-bell pairs), `Glue/GateTabCheck.lean`. -/
def OneCls (cf : Nat) (L : LongB FinMap) (COLE h : Noun) (b : Bell) : Prop :=
  ∀ e nm, envFinT cf L b = some e → Compiler.inlSt L.code b.toNoun = some nm → OneTabCls cf L COLE h b e nm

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
answers (the table does not run it; `finishLFCS2_need` gives its need once it does). -/
def OneAnsT (cf : Nat) (L : LongB FinMap) (COLE h : Noun) (b : Bell) : Prop :=
  ∃ (cape : Cape) (DATA FOL : Noun) (e : CallEnv) (nm : Nomm) (fuel : Nat) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd) (nedF : Comp.Need) (g2 : Comp.Gen (TreapMap mugF))
    (st : Straight (TreapMap mugF)),
    b = ⟨Sock.mk cape DATA, FOL⟩ ∧ envFinT cf L b = some e ∧
    Compiler.inlSt L.code b.toNoun = some nm ∧
    runLCS2 ({ e with ring := ringOf COLE } : CallEnv) (sfSnd (codeNoun flagsOf L.code)) Option.none nm
      (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
    shapeCol fuel nex.laz cape = some ord ∧ nex.th.args = [] ∧
    needOrdAllocRegs ord g1.g = some (nedF, g2) ∧
    sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some ((tabOf cf).sure L h b) ∧
    finishLFCS2 (S := CSet) (Map := TreapMap mugF) ({ e with ring := ringOf COLE } : CallEnv)
      (sfSnd (codeNoun flagsOf L.code)) TreapMap.tap nm ord cape (fun n => bakeNeed n (Sock.mk cape DATA)) = some st ∧
    (tabOf cf).need L h b = some st.need

/-- **The leaves of the field `table` at the table's witnesses**, one per disjunct of
`CalleeHSDSw` and per kind of bell that the executed count found (`tools/hoon/gatetab.txt`). -/
structure TableLeaves (cf : Nat) (L : LongB FinMap) (sc : FinMap Bell (FinMap Bell Unit))
    (JETS COLE MO0 h : Noun) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop where
  /-- The model's compile of a one-bell callee of the class answers at the table's environment
  (`OneAnsT`).  A FACT OF THE TABLE MODEL ("the table answers": tracks M and K; the pill's own
  compile returning does not give it, the link runs from the model to the pill).  It does NOT
  reduce to "the table has a state at `b`" (N11; the three things it asks beyond `tabOf_done` are
  in the docstring of `OneAnsT`). -/
  ans : ∀ b, InSc sc b → doneT L b = true → OneCls cf L COLE h b → OneAnsT cf L COLE h b
  /-- A one-bell callee OUTSIDE the class (`gatetab.txt`: 28 of 638 one-bell pairs, the two bells
  of `hs1`, a soft call under a kept `%spot`): the disjunct `OneCalleeS` itself.  A PILL LINK that
  is missing (the soft-run track K, K28's 5.2: the class `SoftChainOk2` has no clause for a kept
  dynamic hint around the soft call). -/
  oneOut : ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
    ∀ b, InSc sc b → doneT L b = true → ¬ OneCls cf L COLE h b →
      OneCalleeS (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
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
  heights), `own` (`LoopOwn`: `ranked`, the sweeps' static part, `doneCall`, `fdata`) and `henv`
  (the table's need and sure need at the members are the model loop's; LEDGER 10.3 F8). -/
  loop : ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
    ∀ b, InSc sc b → doneT L b = false → ∀ (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun),
      Above ht (ht b.toNoun) P Pf →
      LoopRest (envTab cf L COLE h sof) (Compiler.RKD (sccsNoun sc) MO0 (Compiler.inlSt L.code) Pf) P
        (FinMap.setNoun (sccSet L.code b)) x NR CR →
      ∃ (F : FinData) (st : PSt) (r : RealCfg) (xs : ShapeX) (order : List Noun) (kids : Noun → List Noun)
        (nout : Noun → NeedOrd),
        NestLoopLeaves F st (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
          (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun) (FinMap.setNoun (sccSet L.code b)) P Pf x NR CR
          r xs order kids nout COLE

open Classical in
/-- **The field `table` of `GateRest8` and of `GateRestH` at the table's witnesses, from the
leaves**: at `env := envTab cf L COLE h sof`, `inl := inlSt L.code`, `D := InSc sc` and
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
theorem table_of_leaves (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {JETS CALL COLE MO0 h : Noun} {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    (G : InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
      (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (htrap : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc) (hsg : SccsGood (sccsNoun sc))
    (lv : TableLeaves cf L sc JETS COLE MO0 h sof) :
    ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht → ∀ b', InSc sc b' →
      CalleeHSDSw (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) ht (InSc sc) b' := by
  intro ht hR hS b' hb'
  obtain ⟨S, hbs⟩ := hb'
  cases hd : doneT L b' with
  | true =>
    refine Or.inl (Or.inr ?_)
    by_cases hc : OneCls cf L COLE h b'
    · obtain ⟨cape, DATA, FOL, e, nm, fuel, nex, g1, ord, nedF, g2, st, hb, he, hn, hrunL, hcol, hargs,
        hnoar, hsur, hfin, hneed⟩ := lv.ans b' ⟨S, hbs⟩ hd hc
      have hst := (tabOf_done cf L h hd).1
      have hd1 : sccL L b' = [b'.toNoun] := by
        have hd' := hd
        unfold doneT at hd'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
        exact hd'.1
      obtain ⟨eb, hbk⟩ := (mem_sccL.1 (show b'.toNoun ∈ sccL L b' by rw [hd1]; exact List.mem_singleton.2 rfl)).1
      exact oneCalleeS_tab cf G hana hcs hcm hring sof hC hI htrap hFL hsi hcl hR hS (fun c hc => hc) hb hbs hbk hd
        hst he hn fuel nex g1 ord nedF g2 st hrunL hcol hargs hnoar hsur hfin hneed
        (hc e nm he hn)
    · exact lv.oneOut ht hR hS b' ⟨S, hbs⟩ hd hc
  | false =>
    have hSeq := hsi _ S hbs
    subst hSeq
    have hnd : (∀ n, FinMap.setNoun (sccSet L.code b') ≠ C n (C (A 0) (A 0))) ∨
        ∃ n, FinMap.setNoun (sccSet L.code b') = C n (C (A 0) (A 0)) ∧ CalleeIn (callsNoun L) n n := by
      by_cases hx : ∃ n, FinMap.setNoun (sccSet L.code b') = C n (C (A 0) (A 0))
      · obtain ⟨n, hn⟩ := hx
        refine Or.inr ⟨n, hn, ?_⟩
        have hl : sccL L b' = [n] := by
          show tapList (FinMap.setNoun (sccSet L.code b')) = [n]
          rw [hn]
          exact tapList_setOne n
        obtain ⟨m, hm⟩ := sccL_bell (L := L) (b := b') (k := n) (by rw [hl]; exact List.mem_singleton.2 rfl)
        have hmm : m.toNoun ∈ sccL L b' := by rw [hl, hm]; exact List.mem_singleton.2 rfl
        have hself := inScc_self (mem_sccL.1 hmm)
        have hbn : b'.toNoun = n := by
          have h1 := mem_sccL.2 hself
          rw [hl] at h1
          exact List.mem_singleton.1 h1
        subst hbn
        have hcp : callsP L b' b' = true := by
          have hd' := hd
          unfold doneT at hd'
          rw [hl] at hd'
          simpa using hd'
        obtain ⟨eb, hbk⟩ := hself.1
        have hcx : FinMap.get eb.calls b' = some () := by
          cases hg : FinMap.get eb.calls b' with
          | none => simp [callsP, hbk, hg] at hcp
          | some u => cases u; rfl
        exact ⟨FinMap.setNoun eb.calls, (FinMap.get_toNoun _ _ _ _).2 ⟨b', eb, hbk, rfl, rfl⟩,
          (FinMap.has_setNoun _ _).2 ⟨b', hcx, rfl⟩⟩
      · exact Or.inl fun n hn => hx ⟨n, hn⟩
    refine Or.inr ⟨_, sccs_getF hbs, hnd, fun P Pf hab hIH x NR CR hLR => ?_⟩
    obtain ⟨F, st, r, xs, order, kids, nout, NL⟩ := lv.loop ht hR hS b' ⟨_, hbs⟩ hd P Pf x NR CR hab hLR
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

/-- **The leaves of the gate record of `+compile-unary` at the table's witnesses**
(`env := envTab cf st.long COLE ~ sof`, `inl := inlSt st.long.code`, `D := InSc st.cache.sccs`), at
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
What stands: `scc`, `one`, `agree0`, `callees` (a need of the table) and `table`. -/
structure GateLeaves (cf : Nat) (st : PSt) (b : Bell) (e : VarEntry FinMap) (COLE : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop where
  /-- The case of the run of `+compile-scc-in` on the key's SCC at the state's cache (`SccCase`, at
  some final data `F`, at the gate record's `sccs.cache` and `inlSt`): the hypothesis of the PROVED
  gates `sccGate_of_case` and `sccRet_of_case` (the hit is no leaf; the loop is `LoopHyp` at
  `RNest`; an SCC of one bell with no self call holds the conditional gate fact).  At EVERY pair
  where this record is asked (a `PGood6` state with `jets-hot = ~`, the key in `sccs.cache`: both
  kinds of `UnaryRun` pair) it is `sccCase_run17` (restated by track I23) from `LoopLeaves` at
  `inlSt` at the state itself and the one-bell gate fact.
  What is not a theorem under it: in the loop case `LoopOwn.ranked` and `fdata` (M), `sweepMay`,
  `sweepMust`, `doneCall` (P), the configuration's `agree` (state fact: `agree0`) and `rinl` (state
  fact, a theorem: `inlEnt_of_run`); in the one-bell case the gate fact `SccGate` (P, `sccGate_one` from `OneRunS`).
  Track I23: the case is at the record's ENVIRONMENT (`envTab ..`, a parameter of `SccCase`), and
  its loop case carries the MODEL FACT `henv` (`LoopEnvIs`: the table's need and sure need of each
  member are what the model's loop on the case's configuration ends with; named, not proved; in
  content `NestLoopLeaves.henv`, LEDGER 10.3 F8). -/
  scc : ∃ F : FinData, SccCase F (sccsNoun st.cache.sccs) (Compiler.inlSt st.long.code)
    (envTab cf st.long COLE (A 0) sof) st (sccSet st.long.code b) st.cache
  /-- On an SCC of ONE bell with no self call WHOSE BELL MISSES in `nary.cache` (track I23: at a hit
  the leaf is not asked, `csi_hit_at`) the gate returns, and the cache it returns keeps `RK` and
  agrees with the table's needs and sure needs (`SccRet`; the agreement since track I23: what the
  leaf `agree` asked, at this one case of three).  A PILL LINK with model facts: `sccRet_one` gives
  it from the value of `csi_gate_one_soft` when the model's finish `finishLFCS2` answers (M), the
  member's run keeps `RK` and, with the bell in progress, the agreement (P, K's `OneRunS`), and the
  table reads the need of the model's straight and its `sure` at the bell (M). -/
  one : ∀ n, FinMap.setNoun (sccSet st.long.code b) = setOne n → NoSelfCall n (callsNoun st.long) →
    (∃ k, (sccSet st.long.code b).1 k = some () ∧ st.cache.nary.1 k = none) →
    SccRet (sccsNoun st.cache.sccs) (Compiler.inlSt st.long.code) (envTab cf st.long COLE (A 0) sof) st
      (sccSet st.long.code b) st.cache
  /-- A STATE FACT (track I23; no keeper proved): the cache the state holds, BEFORE the gate, agrees
  with the table's needs and sure needs (`AgreeE`: every `nary.cache` entry holds the table's need
  of its bell and has a `sure.cache` entry, every `sure.cache` entry is the table's sure need and
  has a `nary.cache` entry).  It stands where the leaf `agree` stood, which asked the same of the
  cache AFTER the gate: that is now derived (`sccRet_of_case`), from this at a hit (the cache is
  unchanged), from the pill half `agreeIP_uni` and the model fact `henv` of `scc` in the loop case,
  from `one` at one bell.  Its content is a fact of the TABLE MODEL against the compiler's caches
  (tracks I and M: every entry a returned compile left is the table's, also after the table grew:
  the second kind of `UnaryRun` pair holds the cache of the state before `+ska-poke` and the table
  after it).  Executed shadow: `tools/hoon/hitfields.txt`, `%same` (the members' entries equal a
  cold compile at the state's table, 19 pairs, after a later poke too). -/
  agree0 : AgreeE (envTab cf st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache))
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
    ∃ nb, (envTab cf st.long COLE (A 0) sof).need b' = some nb
  /-- The leaves of the field `table` (`TableLeaves`). -/
  table : TableLeaves cf st.long st.cache.sccs st.jets COLE (st.cache.mono.toNoun Straight.toNoun) (A 0) sof

/-- **The record `GateRestAt` at a key of a `PGood6` state with `jets-hot = ~`, at the table's
witnesses, from the record of leaves**, at the `NM`, `CA` the gate returns.  The state facts are
the invariant's: `InlGateSt` (`inlGateSt_good`, at `jets-hot = ~` the gate `hot` is constantly
false, as in `inlGateSt_reached`), `call.cole` a map of ring nouns (`gateCole_of_good`,
`ringAtG_of_good`), `CodeClosed`, `InfoCalls`, `SccsIs`, `SccsClosedM`, `CodeAna`
(`codeAna_of_good`, N9); `FlagsLoob` is a hypothesis as in `unaryOutR_of_gate8` (a theorem at
`OptTotal`, `flagsLoob_good`).  Track I22: the fields `csi`, `rest`, `dec` of the record are
derived here.  `RK` of the state's cache is the invariant's (`CacheGood.inlMap`, `pgoodK_nary`)
with `hinl` (the leaf `inl0` until track I24; a theorem at a `UnaryRun` pair, `inlEnt_of_run`); the SCC is the `sccs.cache` entry of each member by `hin` (the key has an
entry: `inSc_of_run` at a `UnaryRun` pair), `SccsIs` and `SccsGood`; then `sccRet_of_case` gives
the run and `RK` of the cache it returns, and `sccGate_of_case` with `cacheDec_of_out` gives
`CacheDec` and with `maps_of_out` the decode `nmDec` of the returned map (track I23). -/
theorem gateRestAt_of_leaves (cf : Nat) {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} {b : Bell}
    {e : VarEntry FinMap} {COLE : Noun} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hin : InSc st.cache.sccs b)
    (hinl : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (lv : GateLeaves cf st b e COLE sof) :
    ∃ NM CA, GateRestAt flagsOf st b e NM CA COLE (envTab cf st.long COLE (A 0) sof) e.nomm.noHint := by
  have hg5 := hg6.good5
  have hana : CodeAna (codeNoun flagsOf st.long.code) := codeAna_of_good hg5
  have htrap : TrapCalls st.long.code := trapCalls_of_sites hg5.good4.sites
  have hmeans : ∀ b' ∈ meanBells e.nomm, ∃ c, Compiler.codeOf (codeNoun flagsOf st.long.code) b' = some c :=
    fun b' hb' => codeOf_key hFL
      ((hg5.good4.good3.good2.closed b e he).1 b' (htrap b e he b' (meanBells_sub _ b' hb')))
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
  have htab := table_of_leaves cf G hana hcole hcm (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) sof
    hg5.good4.good3.good2.closed hg5.good4.info htrap hFL hg5.sccsIs hg5.sccsClosed
    (pgoodK_sccs hg5.good4.good3.good2.cache.sccs) lv.table
  have htab' : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → CalleeHSDSw (envTab cf st.long COLE (A 0) sof) (sccsNoun st.cache.sccs)
        (st.cache.mono.toNoun Straight.toNoun) (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot
        (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) b' := by
    rw [hh]
    exact htab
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
  obtain ⟨F, hc⟩ := lv.scc
  obtain ⟨NM, CA, hret, hrest, hagr, hmem⟩ := sccRet_of_case hc hrk lv.agree0 hsc lv.one
  have hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA) := by
    rw [cu_csi_eq]
    exact hret
  have hout := sccGate_of_case hc NM CA hret
  have hdec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA := cacheDec_of_out hout
  have hnm : ∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun := (maps_of_out hout).2
  have hcl : cond e.nomm.noHint (DirOk e.nomm) (HintOkM e.nomm) = true := by
    obtain ⟨lib, hI⟩ := hg5.invB
    exact cls_of_noAx0 (invB_noAx0 hI b e he)
  -- the field `callees` (track I23): readable in the returned cache, or outside with the leaf
  have hcal : ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
      AnyCalleeH (envTab cf st.long COLE (A 0) sof) (FinMap.setNoun (sccSet st.long.code b)) (InSc st.cache.sccs)
        (cuCtx b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
          (C st.jets (callsNoun st.long)) st.hot NM)
        (cuRest CA) b' := by
    obtain ⟨NARYU, REST, hCA, hmN, hmM, hsub, -⟩ := hout
    intro b' hb'
    have hD : InSc st.cache.sccs b' := keyBells_inSc hg5 he hin b' hb'
    obtain ⟨nb, hnb⟩ := lv.callees b' hb'
    have hN : slot? 2 CA = some NARYU := by rw [hCA]; simp [nock_exec]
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
    · exact anyCalleeH_read (FinMap.isSet_setNoun _) hagr hmM hsub hmem hN hu
  refine ⟨NM, CA, ?_⟩
  cases hd : e.nomm.noHint with
  | true =>
    rw [hd] at hcl hcal
    show ∃ (inl : Noun → Option Nomm) (D : Bell → Prop),
      GateRest8 flagsOf st b e NM CA COLE (envTab cf st.long COLE (A 0) sof) inl D
    exact ⟨Compiler.inlSt st.long.code, InSc st.cache.sccs,
      ⟨hcsi, hagr, hrest, hdec, fun _ => rfl, hnm, hcl, hana, htab', hcal⟩⟩
  | false =>
    rw [hd] at hcl hcal
    show ∃ (inl : Noun → Option Nomm) (D : Bell → Prop),
      GateRestH flagsOf st b e NM CA COLE (envTab cf st.long COLE (A 0) sof) inl D
    exact ⟨Compiler.inlSt st.long.code, InSc st.cache.sccs,
      ⟨hcsi, hagr, hrest, hdec, fun _ => rfl, hnm, hcl, hana, hmeans, htab', hcal⟩⟩

/-! ## `GateRest8All` from the leaves, at every pair of the class (N7) -/

/-- **The leaves of `hG`**: at every key `b` of a `PGood6` state `st` with `jets-hot = ~` where the
class `W` holds, the record of leaves `GateLeaves` at some test `sof`.  At the top theorem's
class `W := UnaryRun ArP` these are the 7 named hypotheses that stand under `hG` (4 fields of
`GateLeaves`: `scc`, `one`, `agree0`, `callees`; 3 of `TableLeaves`: `ans`,
`oneOut`, `loop`; owners and kinds in the docstrings of the fields).  Until track I24 there were 9:
`inl0`, `cls` and the conjunct `InSc` of `callees` are theorems of the reached state
(`inlEnt_of_run`, `cls_of_noAx0`, `keyBells_inSc`).  Track I23: the leaf `top` is
gone with the field (`nmDec` is derived), and the leaf `agree` (the cache AFTER the gate) is derived
from `agree0` (a state fact, the cache before it), `henv` in `scc` and `one`.  Since I22 `csi`, `rest`, `dec`
are gone: `scc` (the case of the proved gates), `one` (the one-bell return) and `inl0` (a state
fact) stand in their place.  Until track N8
there were 14: `means` and `trap` are clauses of the poke invariant since N8 (`PGood4.sites`),
`ana` is a theorem since N9 (`codeAna_of_good`: `CodeAna` reads `NoAx0`, and `InvB.bellNV`), and
`still` is gone since N11 (`envFinT_at`: no sweep at a `doneT` bell).  Since N11 `loop` is no longer
the loop gate's conclusion but the leaves of the loop (`NestLoopLeaves`). -/
def GateLeavesAll (cf : Nat) (Cls : Straight (TreapMap mugF) → Prop) (W : PSt → Bell → Prop) : Prop :=
  ∀ st b e COLE, W st b → PGood6 Cls st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    ∃ (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool), GateLeaves cf st b e COLE sof

/-- **`GateRest8All` from the leaves** (N7, 2026-12-04; aim 2): at any class `W`, the record of
leaves at every pair of the class gives the gate record there, at the table's witnesses
(`need := (tabOf cf).need st.long ~`, `sure := (tabOf cf).sure st.long ~`, the leaves' `sof`,
`inl := inlSt st.long.code`, `D := InSc st.cache.sccs`): `gateRestAt_of_leaves` at each pair.  At
`Cls := OptTotal` the hypothesis `hFL` is the theorem `flagsLoob_good`, and at `W := UnaryRun ArP`
the conclusion is the hypothesis `hG` of `full17_top` word for word.  Track I22: `hW`, the key has
an `sccs.cache` entry at a pair of the class (`inSc_of_run` at `UnaryRun ArP`).  Track I24: `hI`,
the state's `inl.cache` has the clause `InlEnt (inlSt ..)` at a pair of the class (the leaf `inl0`
until then). -/
theorem gateRest8All_of_leaves (cf : Nat) {Cls : Straight (TreapMap mugF) → Prop} {W : PSt → Bell → Prop}
    (hFL : ∀ st, PGood6 Cls st → FlagsLoob flagsOf st.long.code)
    (hW : ∀ st b, W st b → InSc st.cache.sccs b)
    (hI : ∀ st b, W st b → Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (lv : GateLeavesAll cf Cls W) :
    GateRest8All flagsOf Cls W := by
  intro st b e COLE hw hg hh he hcole
  obtain ⟨sof, L⟩ := lv st b e COLE hw hg hh he hcole
  obtain ⟨NM, CA, H⟩ := gateRestAt_of_leaves cf sof hg hh (hFL st hg) he hcole (hW st b hw) (hI st b hw) L
  exact ⟨NM, CA, (tabOf cf).need st.long (A 0), (tabOf cf).sure st.long (A 0), sof, H⟩

/-- **`hG` of `full17_top` from the leaves**: `gateRest8All_of_leaves` at `OptTotal` and the class
of the pokes' gates.  Track I24: the leaves give the record at the `UnaryRun` pairs whose
`inl.cache` has the state clause `InlEnt (inlSt ..)` (the class is the conjunction, so the clause is
`hI`), and the record at those pairs gives it at every `UnaryRun` pair (`gateRest8All_of_inl`: the
reach `reachInl_of` asks the record at such pairs only, and every `UnaryRun` pair is one,
`inlEnt_of_run`).  `hD` is the hypothesis `hD` of `full17_top`; `hS` is a theorem there
(`spRestReach_of_leaves` at `route17` and `spLeavesReach_of_jet`, `Glue/PokeLeaf17.lean`, which
imports this file's imports). -/
theorem gateRest8All_top (cf : Nat) (hD : DireParts ArP) (hS : SpRestReach ArP)
    (lv : GateLeavesAll cf OptTotal (UnaryRun ArP)) :
    GateRest8All flagsOf OptTotal (UnaryRun ArP) :=
  gateRest8All_of_inl route17
    (gateRest8All_of_leaves cf flagsLoob_good (fun _ _ h => inSc_of_run h.1) (fun _ _ h => h.2)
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
#check @Formalization.SkaModel.Glue.TableLeaves
#check @Formalization.SkaModel.Glue.GateLeaves
#check @Formalization.SkaModel.Glue.table_of_leaves
#check @Formalization.SkaModel.Glue.gateRestAt_of_leaves
#print axioms Formalization.SkaModel.Glue.table_of_leaves
#print axioms Formalization.SkaModel.Glue.gateRestAt_of_leaves
