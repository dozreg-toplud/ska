import lemmas.Glue.SoftContractFallState
import lemmas.Glue.SoftContractOpt
import lemmas.Glue.SoftContractWhole
import lemmas.Glue.SoftReads

/-! # The raw leaf of `softPess` at a pessimized table bell (track S10, README Gaps 38)

At a bell `c` the table pessimizes (`tabOf.pes L h c = some np`), the soft straight `s` of `softR` is
the soft finish at `some (c, np)` (`softR_finish`), so S9's `fallRun_finishLFCS2_treap` gives F1 there,
at the need of the same finish at `~`: the bake at the bell's sock of a need of shape `ordT L c`, i.e.
`bakeNeedOrd (ordT L c) c.less` (`bakeNeed_ord`, `needOrdAllocRegs_ord`).

* **`fallRun_softR`**: F1 `FallRun libP c (bakeNeedOrd (ordT L c) c.less) s` from `DFRunEnd` at the
  table's env (kind I, OPEN: the `DefFirst` line's premise).
* **`softPessRaw_of_fall`**: the raw leaf `SoftK true N c s` (S2's `SoftOptLeaves.raw` of `softPess`)
  from `DFRunEnd`, for F2 `RebuildMink` the test `∃ d, readsSelf d s.need c = true` (track S12:
  `rebuildMink_of_readsSelf`, SR1; kind M, OPEN, EXECUTED on `u4-8` / `u5-41`), the bell known by
  subject (`N c true`) and the contract at the subjects the plain need splits (S4 7.2, OPEN).
* **`key_of_softR`**, **`plainAt_tab`**, **`softPessRaw_tab`**: at `N = refN ArP (refS (DOf tabOf)) L j (A 0)`
  the bell known by subject is WHOLEANS (`wholeAnsN_tab`, `Glue/SoftContractWhole.lean`) at the key
  `softR` reads, under the code-table invariants of a reached state (SOFTANS's); the passing subjects are
  the plain straight's (`PassRun`, S11), which exists (track S12, `plainAt_tab`, `softAns_tab` at `~`)
  and runs as the soft one from the static facts `PassFrameT` (track S12, `plainFrame_of`): the leaf asks
  `DFRunEnd`, the test `readsSelf`, `PassFrameT` and the plain straight's `BellContract`.
* (track S13) **`PlainContract`**, the raw contract class of the soft finish at `~`: `softPessRaw_tab`'s
  `hB`, and `softContract`'s raw leaf word for word (`softContractRaw_of_plain`, `softContractRaw_of_soft`).
  Where the ring model `refR` answers it is a THEOREM of the top's own hypotheses (`plainContract_refR`:
  `ClassLeavesH.rawNary`, `LinkedLeft.inFrag`, `LinkedLeft.callee`, the theorem `ringLeaves`); the one open
  part is **`PlainSoft`** (refR does not answer: a soft call; `plainContract_of`).  `hot_of_trOf17`: the
  soft fields are asked at `jets-hot = ~` only, so the leaves at `A 0` suffice.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

open Comp in
/-- (track S11) **The plain straight at a table bell**: the soft finish of the final pass at `~` (the
`(finish ~)` of the same state beside the pessimized one). -/
def PlainAt (L : LongB FinMap) (j h : Noun) (c : Bell) (c0 : Straight (TreapMap mugF)) : Prop :=
  ∀ cape data nm, c.less = Sock.mk cape data → inlP L j h c = some nm →
    finishLFCS2 (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) TreapMap.tap nm
      (ordT L c) cape (fun n => bakeNeed n (Sock.mk cape data)) Option.none = some c0

open Comp in
/-- (track S11) **`PassFrame` at a table bell** (kind C; OPEN; EXECUTED, `softrun.py --state` `ent` `jlt`
`live`, 0 failures; track S12: the static facts `PlainLive` of the final pass's state, which give the plain
code's frame from its entry, `plainFrame_of`; it was that frame, executed through `PassRun`). -/
def PassFrameT (L : LongB FinMap) (j h : Noun) (c : Bell) : Prop :=
  ∀ cape data nm, c.less = Sock.mk cape data → inlP L j h c = some nm →
    PassFrame (S := CSet) ((DOf tabOf).env L j h c false) (snP L) TreapMap.tap nm (ordT L c) cape
      (fun n => bakeNeed n (Sock.mk cape data))

open Comp in
/-- **F1 at a pessimized table bell**: the soft straight of `softR` runs, at every subject of the bell
that the plain need `bakeNeedOrd (ordT L c) c.less` does not split, as the oracle's answer to the bell by
subject on the rebuilt subject; from the run's end `DFRunEnd` at the table's env (kind I, open).  And
(track S11) the plain straight `c0` (`PlainAt`) has that need and, under the plain code's frame
(`PassFrameT`, kind C, open), `PassRun`. -/
theorem fallRun_softR {L : LongB FinMap} {j h : Noun} {c : Bell} {np : NeedOrd} {nm : Nomm}
    {s : Straight (TreapMap mugF)}
    (hp : tabOf.pes L h c = some np) (hinl : inlP L j h c = some nm)
    (hs : softR (DOf tabOf) L j h c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm) :
    FallRun libP c (bakeNeedOrd (ordT L c) c.less) s ∧
      ∀ c0, PlainAt L j h c c0 → c0.need = bakeNeedOrd (ordT L c) c.less ∧
        (PassFrameT L j h c → PassRun libP c c0 s) := by
  obtain ⟨cape, data, nm', hl, hinl', hfin⟩ := softR_finish hs
  rw [hinl] at hinl'
  cases hinl'
  rw [hp, Option.map_some] at hfin
  obtain ⟨ned, hn0, ⟨nedF, ho, rfl⟩, F1, PR⟩ :=
    fallRun_finishLFCS2_treap (lib := libP) hR (bakeRegs_bakeNeed _) hfin
  refine ⟨by rw [bakeNeed_ord, ho, ← hl] at F1; exact F1, fun c0 h0 => ?_⟩
  have h0' := h0 cape data nm hl hinl
  have e := hn0 c0 h0'
  rw [bakeNeed_ord, ho, ← hl] at e
  exact ⟨e, fun PF => PR (PF cape data nm hl hinl) c0 h0'⟩

/-- **THE RAW LEAF OF `softPess` AT A PESSIMIZED TABLE BELL** (`SoftOptLeaves.raw` at `w = true`): F1
is `fallRun_softR`; (track S12) F2 `RebuildMink` is `rebuildMink_of_readsSelf` (SR1) of the test
`readsSelf` at the bell and the soft straight's need at some depth (kind M, a computation; EXECUTED true
on `u4-8` / `u5-41`, `Glue/SoftRebuildCheck.lean`); what is left is `DFRunEnd` (I), that test, the bell
known by subject `N c true` (a theorem at the reference's needs, `softPessRaw_tab`) and the contract at
the subjects the plain need splits (`hP`, S4 7.2).  (Track S13: F2 from SR2's weaker test `f2Test` at the
plain need, `rebuildMink_of_f2Test`: `forcedS` (the sock forces the plain need, F2 vacuous) or `readsSelf`;
EXECUTED true at all 38 pessimized bells with a fall, `Glue/SoftReadsCheck.lean`, `tools/sweeps/`.) -/
theorem softPessRaw_of_fall {N : Needs} {L : LongB FinMap} {j h : Noun} {c : Bell} {np : NeedOrd}
    {nm : Nomm} {s : Straight (TreapMap mugF)} {nd : NeedOrd}
    (hp : tabOf.pes L h c = some np) (hinl : inlP L j h c = some nm)
    (hs : softR (DOf tabOf) L j h c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm)
    (hF2 : ∃ d, f2Test d (Comp.bakeNeedOrd (ordT L c) c.less) s.need c = true)
    (hN : N c true = some nd)
    (hP : ∀ x, Fits c.less x → (split (Comp.bakeNeedOrd (ordT L c) c.less) x).isSome →
      ∀ args, split s.need x = some args →
        ContractFwdAt libP N 1 x c.fol args s ∧ ContractBwd libP N x c.fol args s) :
    SoftK true N c s :=
  bellContractAt_of_fall (fallRun_softR hp hinl hs hR).1 (rebuildMink_of_f2Test hF2.choose_spec) hN hP

/-- **The soft model answers at keys only**: `softR` reads the code entry of the bell (`realOf`). -/
theorem key_of_softR {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hs : softR (DOf tabOf) L j h c false = some s) : ∃ e, FinMap.get L.code c = some e := by
  unfold softR at hs
  simp only [Bool.false_eq_true, if_false] at hs
  split at hs
  · obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨e, he⟩
  · cases hs

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The contract at the passing subjects** (`hP` of `bellContractAt_of_fall`) from `PassRun` and the
contract of the plain straight `c0` (`BellContract`, the RAW contract class of the soft finish, here at
`~`: the class `softContract`'s raw leaf asks; open): both halves read `c` only through its run. -/
theorem passLeaf_of {lib : Lib} {N : Needs} {b : Bell} {np0 : NeedOrd} {c0 c : Straight Map}
    (hn : c0.need = np0) (hR : PassRun lib b c0 c) (hC : BellContract lib N b false c0) :
    ∀ x, Fits b.less x → (split np0 x).isSome → ∀ args, split c.need x = some args →
      ContractFwdAt lib N 1 x b.fol args c ∧ ContractBwd lib N x b.fol args c := by
  intro x hx h0 args ha
  subst hn
  obtain ⟨a0, ha0⟩ := Option.isSome_iff_exists.1 h0
  obtain ⟨F, B⟩ := hC x hx a0 (by simp only [Bool.false_eq_true, if_false]; exact ha0)
  have he := hR x hx a0 ha0 args ha
  refine ⟨fun σ Inv ν O n gul ti tm r h1 h2 h3 h4 st hst hfr => ?_,
    fun σ Inv ν O gul ti tm h1 h2 h3 st ton st' hst hfr hex => ?_⟩
  · obtain ⟨ton, st', e, rel⟩ := (F.mono (Nat.zero_le 1)) σ Inv ν O n gul ti tm r h1 h2 h3 h4 st hst hfr
    exact ⟨ton, st', by rw [he]; exact e, rel⟩
  · exact B σ Inv ν O gul ti tm h1 h2 h3 st ton st' hst hfr (by rw [← he]; exact hex)

end

/-- (track S12) **The plain straight exists** at a key of a code table with the invariants of a reached
state, at `jets-hot = ~`: the finish of the final pass at `~` answers (`softAns_tab` at `pes = ~`). -/
theorem plainAt_tab {L : LongB FinMap} {j : Noun} {c : Bell} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) (hk : ∃ e, FinMap.get L.code c = some e) :
    ∃ c0, PlainAt L j (A 0) c c0 := by
  obtain ⟨cape, data, nm, c0, hl, hinl, h0⟩ :=
    softAns_tab (j := j) hC hI hT hFL hana hax hk (finalStillT_tab hC hI hT hFL hana hax c) (Or.inl rfl)
  refine ⟨c0, fun cape' data' nm' hl' hinl' => ?_⟩
  rw [hl] at hl'
  cases hl'
  rw [hinl] at hinl'
  cases hinl'
  exact h0

/-! ## The raw contract class of the soft finish at `~` (track S13) -/

section S13
open AnnotSF

/-- (track S13) **Where the soft fields are asked, `jets-hot = ~`**: `TrOf (Rd17 Ar)` (the premise of
`LinkedLeft.softContract` / `.softPess` / `.softHinted` and of their leaves `softContract_of_leaves` ..) names
a state of `Rd17`, whose second conjunct is `st.hot = A 0`.  So the raw leaves are needed at `A 0` only. -/
theorem hot_of_trOf17 {Ar : ArmsP} {L : LongB FinMap} {j h : Noun} (hT : TrOf (Rd17 Ar) L j h) : h = A 0 := by
  obtain ⟨st, _, hrd, -, -, rfl⟩ := hT
  exact hrd.2

/-- (track S13) The table of a state where the compile step runs has `InvK` (`Rd14`'s first conjunct). -/
theorem invK_of_trOf17 {Ar : ArmsP} {L : LongB FinMap} {j h : Noun} (hT : TrOf (Rd17 Ar) L j h) : InvK libP L := by
  obtain ⟨st, _, hrd, rfl, -, -⟩ := hT
  exact hrd.1.1

/-- (track S13) **THE RAW CONTRACT CLASS OF THE SOFT FINISH AT `~`** at a table bell: every plain straight
(`PlainAt`, the soft finish of the final pass at `~`) meets `BellContract` at the reference's needs.  The
raw leaf of `softPess` asks it at a pessimized bell (`softPessRaw_tab`, through `PassRun`); the raw leaf of
`softContract` IS it at a bell the table does not pessimize (`softContractRaw_of_plain`). -/
def PlainContract (L : LongB FinMap) (j h : Noun) (c : Bell) : Prop :=
  ∀ c0, PlainAt L j h c c0 → BellContract libP (refN ArP (refS (DOf tabOf)) L j h) c false c0

/-- (track S13) **THE SOFT-CALL PART OF THAT CLASS** (kind C, CONTRACT; OPEN): `PlainContract` at a
hint-free table bell where the ring model `refR` does not answer (a soft call: `callL` at `env.sof`).
Where `refR` answers, `PlainContract` is a theorem of the top's own hypotheses (`plainContract_refR`).  The
one premise the raw leaves of `softContract` (`softContractRaw_of_soft`, whose scope has `refR = none`) and
of `softPess` (`plainContract_of`) share. -/
def PlainSoft (L : LongB FinMap) (j h : Noun) (c : Bell) : Prop :=
  ∀ nm, inlP L j h c = some nm → nm.noHint = true → refR (DOf tabOf) L j h c false = none →
    PlainContract L j h c

/-- (track S13) **At a bell the table does not pessimize, `softR`'s straight is the plain straight.** -/
theorem plainAt_of_softR {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hp : tabOf.pes L h c = Option.none) (hs : softR (DOf tabOf) L j h c false = some s) : PlainAt L j h c s := by
  obtain ⟨cape, data, nm, hl, hinl, hfin⟩ := softR_finish hs
  intro cape' data' nm' hl' hinl'
  rw [hl] at hl'
  cases hl'
  rw [hinl] at hinl'
  cases hinl'
  rw [hp] at hfin
  exact hfin

/-- (track S13) **THE RAW LEAF OF `softContract` IS THE CLASS AT `~`** (`SoftOptLeaves.raw` at `w = false`):
at a bell the table does not pessimize, `softR`'s straight is the plain straight (`plainAt_of_softR`). -/
theorem softContractRaw_of_plain {L : LongB FinMap} {j h : Noun} {c : Bell} {s : Straight (TreapMap mugF)}
    (hp : tabOf.pes L h c = Option.none) (hs : softR (DOf tabOf) L j h c false = some s)
    (hB : PlainContract L j h c) : SoftK false (refN ArP (refS (DOf tabOf)) L j h) c s :=
  hB s (plainAt_of_softR hp hs)

/-- (track S13) **THE RAW LEAF OF `softContract` FROM `PlainSoft`**, at its scope word for word (no ring
reference answers, the table does not pessimize, a hint-free nomm). -/
theorem softContractRaw_of_soft {L : LongB FinMap} {j h : Noun} {c : Bell} {nm : Nomm}
    {s : Straight (TreapMap mugF)} (hr : refR (DOf tabOf) L j h c false = Option.none)
    (hp : tabOf.pes L h c = Option.none) (hinl : inlP L j h c = some nm) (hh : nm.noHint = true)
    (hs : softR (DOf tabOf) L j h c false = some s) (hS : PlainSoft L j h c) :
    SoftK false (refN ArP (refS (DOf tabOf)) L j h) c s :=
  softContractRaw_of_plain hp hs (hS nm hinl hh hr)

open Comp in
/-- (track S13) **THE CLASS AT `~` WHERE THE RING MODEL ANSWERS IS A THEOREM** of the top's own hypotheses:
`ClassLeavesH.rawNary` (`hK`, CONTRACT) on the no-ring form, which is in `FN` by `LinkedLeft.inFrag` (`hF`)
with the callees' needs of `LinkedLeft.callee` (`hCal`); the plain straight IS `refR`'s
(`finishLFCS2_of_finishLFCR` at `~`), which is the no-ring form up to rings (`refDHR_rel` at the theorem
`ringLeaves`), and the contract moves across rings (`bellContract_ringSameN`). -/
theorem plainContract_refR {FM : MonoClassH} {FN : NaryClass} {Tr : LongB FinMap → Noun → Noun → Prop}
    (hK : ClassLeavesH CSet libP FM FN)
    (hF : InFragOnH CSet ArP libP (noRingD (DOf tabOf)) snP (refN ArP (refS (DOf tabOf))) FM FN Tr)
    {L : LongB FinMap} {j h : Noun} {c : Bell} {x : Straight (TreapMap mugF)}
    (hB : InvB libP L) (hIK : InvK libP L) (hT : Tr L j h)
    (hCal : CalleeNeeds ((DOf tabOf).env L j h c false) (refN ArP (refS (DOf tabOf)) L j h))
    (hr : refR (DOf tabOf) L j h c false = some x) : PlainContract L j h c := by
  intro c0 h0
  obtain ⟨less, fol⟩ := c
  have hx : c0 = x := by
    have hr' := hr
    simp only [refR, refDHR, Bool.false_eq_true, if_false] at hr'
    revert hr' h0
    cases less with
    | mk cape data =>
      intro h0 hr'
      obtain ⟨_, -, hr'⟩ := Option.bind_eq_some_iff.1 hr'
      obtain ⟨nm, hinl, hr'⟩ := Option.bind_eq_some_iff.1 hr'
      have e := finishLFCS2_of_finishLFCR (tapS := TreapMap.tap) _ (snP L) rfl _ _ _ _ Option.none hr'
      have e0 := h0 cape data nm rfl hinl
      exact Option.some.inj (e0.symm.trans e)
    | void => intro _ hr'; cases hr'
  subst hx
  obtain ⟨s0, e0, hRS⟩ := ringRel_some
    (refDHR_rel (S := CSet) (sn := snP) (ringLeaves CSet libP (DOf tabOf) snP Tr) hB hT ⟨less, fol⟩ false) hr
  have e1 := e0
  rw [refDH_false] at e1
  obtain ⟨nm, nb, cape, data, hnb, hinl, hbl, hs0⟩ := refNary_refD (S := CSet) (noRingD (DOf tabOf)) e1
  have hn : NormSock (⟨less, fol⟩ : Bell).less := hB.bellNorm _ nb hnb
  rw [hbl] at hn
  have hc := hK.rawNary _ ⟨less, fol⟩ nm _ _ cape data _ s0 _ hB.codeOK
    (inlAnnot_of_invK (inlPill_DOf tabOf) L j h _ nm hIK hinl) hbl (capeNorm_of_normCape hn)
    (hF.inFragN L j h _ nm cape data hB hT hinl hbl (by rw [e0]; rfl)) hCal hs0
  exact bellContract_ringSameN hRS hc

/-- (track S13) **THE CLASS AT `~` FROM ITS SOFT-CALL PART**: `PlainContract` at a hint-free table bell
from `PlainSoft` (where `refR` does not answer) and, where it answers, `plainContract_refR`. -/
theorem plainContract_of {FM : MonoClassH} {FN : NaryClass} {Tr : LongB FinMap → Noun → Noun → Prop}
    (hK : ClassLeavesH CSet libP FM FN)
    (hF : InFragOnH CSet ArP libP (noRingD (DOf tabOf)) snP (refN ArP (refS (DOf tabOf))) FM FN Tr)
    {L : LongB FinMap} {j h : Noun} {c : Bell} {nm : Nomm}
    (hB : InvB libP L) (hIK : InvK libP L) (hT : Tr L j h)
    (hCal : Comp.CalleeNeeds ((DOf tabOf).env L j h c false) (refN ArP (refS (DOf tabOf)) L j h))
    (hinl : inlP L j h c = some nm) (hh : nm.noHint = true) (hS : PlainSoft L j h c) : PlainContract L j h c := by
  cases hr : refR (DOf tabOf) L j h c false with
  | none => exact hS nm hinl hh hr
  | some x => exact plainContract_refR hK hF hB hIK hT hCal hr

end S13

/-- **THE RAW LEAF OF `softPess` AT THE REFERENCE'S NEEDS** (`SoftOptLeaves.raw` at `w = true`, at a
pessimized table bell, under the code-table invariants of a reached state, as SOFTANS, at `jets-hot = ~`):
the bell known by subject is WHOLEANS (`wholeAnsN_tab`); (track S11) the passing subjects are `PassRun`
(`fallRun_softR`, `passLeaf_of`) of the plain straight `c0` (`PlainAt`; track S12: it exists,
`plainAt_tab`).  What is left: `DFRunEnd` (I), for F2 the test `readsSelf` at some depth (M, a
computation, executed on `u4-8` / `u5-41`; track S12: wired, `rebuildMink_of_readsSelf`; track S13: SR2's
weaker `f2Test` at the plain need, executed true at all 38 pessimized bells with a fall), the static facts
`PassFrameT` of the final state (C, executed; track S12: they give the plain code's frame) and the plain
straight's `BellContract` (the raw contract class of the soft finish at `~`; track S13: `PlainContract`,
from `PlainSoft` and the top's hypotheses by `plainContract_of`). -/
theorem softPessRaw_tab {L : LongB FinMap} {j : Noun} {c : Bell} {np : NeedOrd} {nm : Nomm}
    {s : Straight (TreapMap mugF)} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm)
    (hp : tabOf.pes L (A 0) c = some np) (hinl : inlP L j (A 0) c = some nm)
    (hs : softR (DOf tabOf) L j (A 0) c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j (A 0) c false) (snP L) nm)
    (hF2 : ∃ d, f2Test d (Comp.bakeNeedOrd (ordT L c) c.less) s.need c = true) (PF : PassFrameT L j (A 0) c)
    (hB : PlainContract L j (A 0) c) :
    SoftK true (refN ArP (refS (DOf tabOf)) L j (A 0)) c s := by
  obtain ⟨nd, hN⟩ := wholeAnsN_tab (Ar := ArP) (j := j) (h := A 0) hC hI hT hFL hana hax (key_of_softR hs)
  obtain ⟨c0, h0⟩ := plainAt_tab (j := j) hC hI hT hFL hana hax (key_of_softR hs)
  obtain ⟨-, P⟩ := fallRun_softR hp hinl hs hR
  obtain ⟨hn, PR⟩ := P c0 h0
  exact softPessRaw_of_fall hp hinl hs hR hF2 hN (passLeaf_of hn (PR PF) (hB c0 h0))


#check @PlainAt
#check @PassFrameT
#check @passLeaf_of
#print axioms passLeaf_of
#check @fallRun_softR
#check @softPessRaw_of_fall
#check @key_of_softR
#check @plainAt_tab
#check @softPessRaw_tab
#check @hot_of_trOf17
#check @invK_of_trOf17
#check @PlainContract
#check @PlainSoft
#check @plainAt_of_softR
#check @softContractRaw_of_plain
#check @softContractRaw_of_soft
#check @plainContract_refR
#check @plainContract_of
#print axioms fallRun_softR
#print axioms softPessRaw_of_fall
#print axioms plainAt_tab
#print axioms softPessRaw_tab
#print axioms plainAt_of_softR
#print axioms softContractRaw_of_soft
#print axioms plainContract_refR
#print axioms plainContract_of

end Glue
end SkaModel
end Formalization
