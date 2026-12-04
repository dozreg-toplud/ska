import lemmas.Glue.OneStatTab
import lemmas.Glue.UnaryGate8

/-!
# The field `table` of the gate records AT THE TABLE'S WITNESSES, from named leaves (track N6, 2026-12-04)

`hG : GateRest8All flagsOf OptTotal` (`Glue/UnaryGate8.lean`) is a hypothesis of `full17_top` that is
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
* `TableLeaves`: the record of leaves, one per disjunct of `CalleeHSDSw` and per kind that the
  executed count found (`tools/hoon/gatetab.py`, `gatetab.txt`: of 1,195 pairs (gate, bell of
  `sccs.cache`) 557 take the loop disjunct, 610 the one-bell disjunct in the class, 28 the one-bell
  disjunct OUTSIDE the class, none anything else).
* **`table_of_leaves`**: the field `table`, word for word, at those witnesses.  The one-bell
  disjunct in the class is `oneCalleeS_tab`; the SCC entry and the shape of the loop disjunct
  (more than one bell, or a self call) are `SccsIs` and `doneT`.
* `GateLeaves`, **`gateRest8_of_leaves`**, **`gateRestH_of_leaves`**, **`gateRestAt_of_leaves`**:
  the whole record at those witnesses from a record of leaves (`inlIs` holds by reflexivity).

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
a state at `b`, an environment of its `%done` compile and a nomm of `+inlined`, and at that
environment with the rings of `call.cole` the soft run, `+shape-collapse`, the registers of the
need and the finisher answer, with no argument left, the table's sure need of `b` and a straight
whose need is the table's need of `b`. -/
def OneAnsT (cf : Nat) (L : LongB FinMap) (COLE h : Noun) (b : Bell) : Prop :=
  ∃ (cape : Cape) (DATA FOL : Noun) (s : St Noun NeedOrd) (e : CallEnv) (nm : Nomm) (fuel : Nat) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd) (nedF : Comp.Need) (g2 : Comp.Gen (TreapMap mugF))
    (st : Straight (TreapMap mugF)),
    b = ⟨Sock.mk cape DATA, FOL⟩ ∧ tabSt cf L b = some s ∧ envFinT cf L b = some e ∧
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
  /-- The trap bell of every `%mean` of a code entry is in the entry's `calls` (the named
  hypothesis of `inl_calls`, track M5).  A STATE FACT with no keeper yet: the poke track (P, N)
  owes it as a clause of the invariant; `+fol-loop` registers the call of the scan (line 2718). -/
  trap : TrapCalls L.code
  /-- L1 at a one-bell callee of the class: the final pass moves no entry (`FinalStillT`).  A FACT
  OF THE TABLE MODEL (track M; `finalStillT_of` reduces it to F1 and the assert `%shape-mismatch`). -/
  still : ∀ b, InSc sc b → doneT L b = true → OneCls cf L COLE h b → FinalStillT cf L b
  /-- The model's compile of a one-bell callee of the class answers at the table's environment
  (`OneAnsT`).  A FACT OF THE TABLE MODEL ("the table answers": tracks M and K; the pill's own
  compile returning does not give it, the link runs from the model to the pill). -/
  ans : ∀ b, InSc sc b → doneT L b = true → OneCls cf L COLE h b → OneAnsT cf L COLE h b
  /-- A one-bell callee OUTSIDE the class (`gatetab.txt`: 28 of 638 one-bell pairs, the two bells
  of `hs1`, a soft call under a kept `%spot`): the disjunct `OneCalleeS` itself.  A PILL LINK that
  is missing (the soft-run track K, K28's 5.2: the class `SoftChainOk2` has no clause for a kept
  dynamic hint around the soft call). -/
  oneOut : ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
    ∀ b, InSc sc b → doneT L b = true → ¬ OneCls cf L COLE h b →
      OneCalleeS (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) ht (InSc sc) b
  /-- An SCC that goes through the loop (more than one bell, or a bell that calls itself): the
  sweep data at every `(P, Pf)` above the SCC, as `CalleeHSDSw` asks it.  A PILL LINK (the loop
  track I: `SccLoopDataSDSw` / `SccLoopDataDSSw`, I19's `LoopLeaves` side). -/
  loop : ∀ ht, HtRank (sccsNoun sc) (callsNoun L) ht → HtScc (sccsNoun sc) ht →
    ∀ b, InSc sc b → doneT L b = false → ∀ P Pf, Above ht (ht b.toNoun) P Pf →
      SccLoopDataSDSw (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) P Pf (FinMap.setNoun (sccSet L.code b)) ht (InSc sc) (ht b.toNoun) ∨
      SccLoopDataDSSw (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
        (Compiler.inlSt L.code) P Pf (FinMap.setNoun (sccSet L.code b))
        (CCBelowD (envTab cf L COLE h sof) (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0)
          (Compiler.inlSt L.code) ht (InSc sc) (ht b.toNoun))

open Classical in
/-- **The field `table` of `GateRest8` and of `GateRestH` at the table's witnesses, from the
leaves**: at `env := envTab cf L COLE h sof`, `inl := inlSt L.code`, `D := InSc sc` and
`jets-hot = ~`, every bell with an `sccs.cache` entry has `CalleeHSDSw`.  The hypotheses beside
the leaves are state facts of a `PGood9` state (`InlGateSt`: `inlGateSt_reached`; `CodeAna`;
`call.cole` a map of ring nouns; `CodeClosed`, `InfoCalls`, `FlagsLoob`, `SccsIs`, `SccsClosedM`).
A bell alone in its SCC with no self call (`doneT`) takes the disjunct `OneCalleeS`: in the class
`OneCls` by `oneCalleeS_tab` (N5) from the leaves `trap`, `still`, `ans`, outside it by the leaf
`oneOut`.  Any other bell takes the loop disjunct: its SCC entry is `sccSet` (`SccsIs`), the
entry is not a single bell without a self call (`doneT` is false), and the sweep data is the leaf
`loop`.  The disjunct `OneCalleeA` is not used. -/
theorem table_of_leaves (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {JETS CALL COLE MO0 h : Noun} {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    (G : InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
      (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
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
    · obtain ⟨cape, DATA, FOL, s, e, nm, fuel, nex, g1, ord, nedF, g2, st, hb, hst, he, hn, hrunL, hcol, hargs,
        hnoar, hsur, hfin, hneed⟩ := lv.ans b' ⟨S, hbs⟩ hd hc
      have hd1 : sccL L b' = [b'.toNoun] := by
        have hd' := hd
        unfold doneT at hd'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
        exact hd'.1
      obtain ⟨eb, hbk⟩ := (mem_sccL.1 (show b'.toNoun ∈ sccL L b' by rw [hd1]; exact List.mem_singleton.2 rfl)).1
      exact oneCalleeS_tab cf G hana hcs hcm hring sof hC hI lv.trap hFL hsi hcl hR hS (fun c hc => hc) hb hbs hbk hd
        hst (lv.still b' ⟨S, hbs⟩ hd hc) he hn fuel nex g1 ord nedF g2 st hrunL hcol hargs hnoar hsur hfin hneed
        (hc e nm he hn)
    · exact lv.oneOut ht hR hS b' ⟨S, hbs⟩ hd hc
  | false =>
    have hSeq := hsi _ S hbs
    subst hSeq
    refine Or.inr ⟨_, sccs_getF hbs, ?_, fun P Pf hab => lv.loop ht hR hS b' ⟨_, hbs⟩ hd P Pf hab⟩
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

end Glue
end SkaModel
end Formalization

#check @Formalization.SkaModel.Glue.table_of_leaves
#print axioms Formalization.SkaModel.Glue.table_of_leaves
