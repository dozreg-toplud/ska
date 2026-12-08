import lemmas.Glue.LeftModel
import lemmas.Glue.EntryPathD
import lemmas.Glue.EntryFragX

/-!
# The optimizer step of the three soft contracts, beside the top (track S2, 2026-12-08)

The three CONTRACT fields `softContract`, `softPess`, `softHinted` of `LinkedLeft`
(`Glue/Linked17Fin.lean`) conclude `BellContract libP (refN ..) b false (ArP.optimize s)` at a straight
`s` of the soft reference `softR (DOf tabOf)`.  Track S1 (README Gaps 38) mapped them: each is the RAW
contract of `s` (a class of `finishLFCS2`, none exists) moved through `+optimize` by a class-free step.
Here that step, as theorems whose conclusion is the fields' text, from named leaves:

* **`softOpt_contract`**: from the raw contract of `s` (C), OPTFACTS (`RefOptFacts`, the optimizer's
  link class: `SoftCntSt`, `DefFirst`, `DownPar`, `ReadsLoop`), the bracket of the trace hints
  (`∃ K, TrimBr`) and `EntryOK` at every split of a fitting subject.  `OptTotal` (`optTotal_finishLFCS2_treap`),
  `TotInv` (`totInv_finishLFCS2_treap`), `Keeps` (`optimize_keeps_optIn` at `optimizeP_ref`) and the
  transfer (`bellContract_of_keeps`) are theorems.
* **`softEntry_of`**: `EntryOK` at every split (`SoftEntry`) from the static leaves of `entryOK_ofK`
  (`ReadsIn`, `NoPoison`, `CelAnn`; `DefFirst` is OPTFACTS'), the argument count a theorem
  (`finishLFCS2_nargs`).
* **`softField_of`**: the two together, and **`softField_noTr`**: at blocks with no trace-hint op
  (`NoTr`) the bracket is `trimBr_of_noTr`.  The three fields' texts follow (`softContract_of_leaves`,
  `softPess_of_leaves`, `softHinted_of_leaves`), each from the record `SoftOptLeaves` at its scope.
* Track S6 (option A2): the fields `softPess`, `softHinted` ask `BellContractAt`.  The record, the step
  and `softField_of` / `softField_noTr` are over the contract kind `w` (`SoftK w`: `BellContractAt` at
  `true`, `BellContract` at `false`), with the optimizer step for `BellContractAt`
  (`bellContractAt_of_keeps`); `softContract_of_leaves` is at `w = false`, `softPess_of_leaves` and
  `softHinted_of_leaves` at `w = true` (their RAW leaf is now `BellContractAt`, true at a live fall as
  far as executed, where `BellContract` is false).

Findings of the same track (`reports-2026-12-08/track-S2.md`): the static `ReadsIn` is false on 20
registered straights (`RawInvRegCheck` FINDING 2), one of them (index 332) in `softContract`'s scope;
on every one of the 20 the blocks with the bad read are UNREACHABLE at run time (a path-sensitive
search over the loobean facts of the branches, `tools/hoon/softrunreach.py`): each is the other side
of a re-test of a flag whose first test crashed (`%bom`) on that side.  So `EntryOK` plausibly holds
there; its static route `ReadsIn` does not.  Static `NoPoison` (no reachable jump passes `~`) is false
on 25 registered straights (`332` and `242` in `softContract`'s scope, 19 hinted, 4 with no soft call,
hint or pessimization), each reaching such a jump on a path the facts allow: the `~` goes to a
parameter nothing reads on that path, which `EntryOK` allows (`ArgsOK` asks the `some` arguments
only).  Hence `SoftOptLeaves` asks `EntryOK` itself (`SoftEntry`), and `softEntry_of` is the static route
where it holds.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

open Comp in
/-- **The argument count of a soft finish** is the count of its need (both ends of `finPes` are
`+to-straight`). -/
theorem finishLFCS2_nargs {S : Type} [Comp.HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight Map} (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) :
    c.nargs = countArgs c.need := by
  obtain ⟨_, _, _, _, _, _, g4, -, hp⟩ := Raw.finState_of h
  unfold finPes at hp
  split at hp
  · exact toStraightF_nargs hp
  · obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.mp hp
    exact toStraightF_nargs hp

open Comp in
/-- **`softR` unfolded**: its straight is the soft finish at the table's data (the form `RefOptFacts`
reads). -/
theorem softR_finish {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hs : softR (DOf tabOf) L j h c false = some s) :
    ∃ cape data nm, c.less = Sock.mk cape data ∧ inlP L j h c = some nm ∧
      finishLFCS2 (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) TreapMap.tap nm
        (ordT L c) cape (fun n => bakeNeed n (Sock.mk cape data)) ((tabOf.pes L h c).map fun np => (c, np)) =
        some s := by
  unfold softR at hs
  simp only [Bool.false_eq_true, if_false] at hs
  revert hs
  cases hl : c.less with
  | mk cape data =>
    simp only []
    intro hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨nm, hinl, hs⟩ := Option.bind_eq_some_iff.1 hs
    exact ⟨cape, data, nm, rfl, hinl, by rw [← hl]; exact hs⟩
  | void => intro hs; cases hs

/-- `EntryOK` of `s` at every split of a subject that fits the bell: the third premise of
`bellContract_of_keeps` at `m = false`. -/
def SoftEntry (b : Bell) (s : Straight (TreapMap mugF)) : Prop :=
  ∀ x, SkaModel.Fits b.less x → ∀ args, SkaModel.split s.need x = some args →
    ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace), Opt.EntryOK libP O s gul st args t

section
variable {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]

/-- **The optimizer step for `BellContractAt`** (track S6): `CompHypOf.bellContract_of_keeps` for the
contract with the fall.  The two are statements about two definitions that A2 keeps apart
(`BellContract`, what the classes prove; `BellContractAt`, what `Sound` asks); the step is the same: the
optimized code runs as the raw code at the entries (`Opt.Keeps`, `EntryOK`). -/
theorem bellContractAt_of_keeps {lib : Lib} {N : Needs} {b : Bell} {m : Bool} {s s' : Straight Map}
    (hc : BellContractAt lib N b m s) (hk : Opt.Keeps s s')
    (he : ∀ x, SkaModel.Fits b.less x → ∀ args, (if m then some [x] else SkaModel.split s.need x) = some args →
      ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace), Opt.EntryOK lib O s gul st args t) :
    BellContractAt lib N b m s' := by
  obtain ⟨hneed, -, -, hrun⟩ := hk
  intro x hx args hargs
  have hargs' : (if m then some [x] else SkaModel.split s.need x) = some args := by rw [← hneed]; exact hargs
  obtain ⟨F, B⟩ := hc x hx args hargs'
  have eq : ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st s' args t gul = execEntry lib O st s args t gul :=
    fun σ O st t gul => (hrun lib σ O gul st args t (he x hx args hargs' σ O gul st t)).1
  refine ⟨fun σ Inv ν O n gul ti tm r h1 h2 h3 hm st hI htr => ?_,
    fun σ Inv ν O gul ti tm h1 h2 h3 st ton st' hI htr hr => ?_⟩
  · rw [eq]; exact F σ Inv ν O n gul ti tm r h1 h2 h3 hm st hI htr
  · rw [eq] at hr; exact B σ Inv ν O gul ti tm h1 h2 h3 st ton st' hI htr hr

end

/-- **The contract a soft field asks** (track S6): `BellContractAt` at `w = true` (`softPess`,
`softHinted`: the fall of `+coerce-soft` calls the bell by subject at the fuel of the whole run) and
`BellContract` at `w = false` (`softContract`). -/
def SoftK (w : Bool) (N : Needs) (b : Bell) (c : Straight (TreapMap mugF)) : Prop :=
  if w then BellContractAt libP N b false c else BellContract libP N b false c

/-- **THE OPTIMIZER STEP OF A SOFT FORM** (class-free): the contract of the raw soft straight `s` of
`softR` moves to `ArP.optimize s`, given OPTFACTS at `s`, the bracket of its trace hints and
`EntryOK` at its entries. -/
theorem softOpt_contract {w : Bool} {long : LongB FinMap} {jets hot : Noun} {b : Bell} {s : Straight (TreapMap mugF)}
    {N : Needs} (hs : softR (DOf tabOf) long jets hot b false = some s)
    (hraw : SoftK w N b s) (hF : RefOptFacts long jets hot b s)
    (hBr : ∃ K, Opt.TrimBr s.blocks K) (hE : SoftEntry b s) :
    SoftK w N b (ArP.optimize s) := by
  obtain ⟨cape, data, nm, hl, hinl, hfin⟩ := softR_finish hs
  obtain ⟨hC, hD, hW, hR⟩ := hF cape data nm hl hinl hfin
  have hOT : OptTotal s := optTotal_finishLFCS2_treap hfin hC (Comp.bakeRegs_bakeNeed _) hD hW hR
  have hTI : Opt.TotInv s.blocks := totInv_finishLFCS2_treap hfin hC (Comp.bakeRegs_bakeNeed _) hD hW
  have hIn : Opt.OptIn s.blocks := Opt.optIn_iff.mpr (hTI.br hBr)
  obtain ⟨fuel, sfuel, hopt⟩ := optimizeP_ref hOT
  have hk : Opt.Keeps s (optimizeP s) := Opt.optimize_keeps_optIn FinMap hIn hopt
  rw [route17.optimize]
  have he : ∀ x, SkaModel.Fits b.less x → ∀ args,
      (if false = true then some [x] else SkaModel.split s.need x) = some args →
      ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace), Opt.EntryOK libP O s gul st args t :=
    fun x hx args hargs => by
      simp only [Bool.false_eq_true, if_false] at hargs
      exact hE x hx args hargs
  cases w with
  | false => exact bellContract_of_keeps (show BellContract libP N b false s from hraw) hk he
  | true => exact bellContractAt_of_keeps (show BellContractAt libP N b false s from hraw) hk he

/-- **`EntryOK` from the static leaves** of `entryOK_ofK` at a soft straight: `DefFirst` (OPTFACTS'),
`ReadsIn`, `NoPoison`, `CelAnn`; the argument count is `finishLFCS2_nargs` and `split_length`. -/
theorem softEntry_of {long : LongB FinMap} {jets hot : Noun} {b : Bell} {s : Straight (TreapMap mugF)}
    (hs : softR (DOf tabOf) long jets hot b false = some s) (hF : RefOptFacts long jets hot b s)
    (hR : Compiler.ReadsIn s.nargs s.blocks) (hP : NoPoison s.blocks) {K : Nat → Nat → Prop}
    (hK : CelAnn s.blocks K) : SoftEntry b s := by
  obtain ⟨cape, data, nm, hl, hinl, hfin⟩ := softR_finish hs
  have hD := (hF cape data nm hl hinl hfin).2.1
  intro x _ args hargs σ O gul st t
  have hn : s.nargs ≤ args.length := by
    rw [split_length _ _ _ hargs, finishLFCS2_nargs hfin]; exact Nat.le_refl _
  exact entryOK_ofK hD hR (poisAnn_of_noPoison hP) hK hn libP O gul st t

/-- **The leaves of one soft form** (named; their kinds in the report): the RAW contract of the soft
straight (CONTRACT: a class of `finishLFCS2` with soft calls, `+coerce-soft` and hints; none exists),
OPTFACTS (`RefOptFacts`, the optimizer's link class, the same leaves as `callee`'s OPTTOT), the
bracket of the trace hints (`TrimBr`; a theorem at blocks with no trace-hint op, `softField_noTr`; FALSE
on 12 hinted registered straights, `RawInvRegCheck` FINDING 1), and `EntryOK` at the entries (a RUN
property; `softEntry_of` gives it from static leaves, but on the registered corpus static `ReadsIn`
fails at 20 straights and static `NoPoison` at 25, at blocks the runs never reach (`ReadsIn`) or
reach passing `~` to parameters nothing reads on that path (`NoPoison`): `tools/hoon/softrunreach.py`). -/
structure SoftOptLeaves (w : Bool) (long : LongB FinMap) (jets hot : Noun) (b : Bell) (s : Straight (TreapMap mugF)) :
    Prop where
  raw : SoftK w (refN ArP (refS (DOf tabOf)) long jets hot) b s
  facts : RefOptFacts long jets hot b s
  br : ∃ K, Opt.TrimBr s.blocks K
  entry : SoftEntry b s

/-- **A soft form's contract after `+optimize` from its leaves** (the common conclusion of the three
fields). -/
theorem softField_of {w : Bool} {long : LongB FinMap} {jets hot : Noun} {b : Bell} {s : Straight (TreapMap mugF)}
    (hs : softR (DOf tabOf) long jets hot b false = some s) (hL : SoftOptLeaves w long jets hot b s) :
    SoftK w (refN ArP (refS (DOf tabOf)) long jets hot) b (ArP.optimize s) :=
  softOpt_contract hs hL.raw hL.facts hL.br hL.entry

/-- **At blocks with no trace-hint op** the bracket is a theorem (`trimBr_of_noTr`). -/
theorem softField_noTr {w : Bool} {long : LongB FinMap} {jets hot : Noun} {b : Bell} {s : Straight (TreapMap mugF)}
    (hs : softR (DOf tabOf) long jets hot b false = some s)
    (hraw : SoftK w (refN ArP (refS (DOf tabOf)) long jets hot) b s)
    (hF : RefOptFacts long jets hot b s) (hT : Raw.NoTr s.blocks) (hR : Compiler.ReadsIn s.nargs s.blocks)
    (hP : NoPoison s.blocks) {K : Nat → Nat → Prop} (hK : CelAnn s.blocks K) :
    SoftK w (refN ArP (refS (DOf tabOf)) long jets hot) b (ArP.optimize s) :=
  softField_of hs ⟨hraw, hF, ⟨_, Raw.trimBr_of_noTr hT⟩, softEntry_of hs hF hR hP hK⟩

/-- **The field `softContract` (its text) from the leaves at its scope.** -/
theorem softContract_of_leaves
    (hL : ∀ long jets hot b nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      refR (DOf tabOf) long jets hot b false = none → tabOf.pes long hot b = none →
      inlP long jets hot b = some nm → nm.noHint = true →
      softR (DOf tabOf) long jets hot b false = some s → SoftOptLeaves false long jets hot b s) :
    ∀ long jets hot b nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      refR (DOf tabOf) long jets hot b false = none → tabOf.pes long hot b = none →
      inlP long jets hot b = some nm → nm.noHint = true →
      softR (DOf tabOf) long jets hot b false = some s →
      BellContract libP (refN ArP (refS (DOf tabOf)) long jets hot) b false (ArP.optimize s) :=
  fun long jets hot b nm s h1 h2 h3 h4 h5 h6 h7 hs => softField_of hs (hL long jets hot b nm s h1 h2 h3 h4 h5 h6 h7 hs)

/-- **The field `softPess` (its text) from the leaves at its scope.** -/
theorem softPess_of_leaves
    (hL : ∀ long jets hot b np nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      tabOf.pes long hot b = some np → inlP long jets hot b = some nm → nm.noHint = true →
      softR (DOf tabOf) long jets hot b false = some s → SoftOptLeaves true long jets hot b s) :
    ∀ long jets hot b np nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      tabOf.pes long hot b = some np → inlP long jets hot b = some nm → nm.noHint = true →
      softR (DOf tabOf) long jets hot b false = some s →
      BellContractAt libP (refN ArP (refS (DOf tabOf)) long jets hot) b false (ArP.optimize s) :=
  fun long jets hot b np nm s h1 h2 h3 h4 h5 h6 hs => softField_of hs (hL long jets hot b np nm s h1 h2 h3 h4 h5 h6 hs)

/-- **The field `softHinted` (its text) from the leaves at its scope.** -/
theorem softHinted_of_leaves
    (hL : ∀ long jets hot b nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      inlP long jets hot b = some nm → nm.noHint = false →
      softR (DOf tabOf) long jets hot b false = some s → SoftOptLeaves true long jets hot b s) :
    ∀ long jets hot b nm s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      inlP long jets hot b = some nm → nm.noHint = false →
      softR (DOf tabOf) long jets hot b false = some s →
      BellContractAt libP (refN ArP (refS (DOf tabOf)) long jets hot) b false (ArP.optimize s) :=
  fun long jets hot b nm s h1 h2 h3 h4 h5 hs => softField_of hs (hL long jets hot b nm s h1 h2 h3 h4 h5 hs)

#check @finishLFCS2_nargs
#check @softR_finish
#check @bellContractAt_of_keeps
#check @SoftK
#check @SoftOptLeaves
#check @softOpt_contract
#check @softEntry_of
#check @softField_of
#check @softField_noTr
#check @softContract_of_leaves
#check @softPess_of_leaves
#check @softHinted_of_leaves
#print axioms bellContractAt_of_keeps
#print axioms softOpt_contract
#print axioms softField_noTr
#print axioms softContract_of_leaves
#print axioms softPess_of_leaves
#print axioms softHinted_of_leaves

end Glue
end SkaModel
end Formalization
