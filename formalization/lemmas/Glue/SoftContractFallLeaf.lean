import lemmas.Glue.SoftContractFallState
import lemmas.Glue.SoftContractOpt
import lemmas.Glue.SoftContractWhole
import lemmas.Glue.SoftRebuild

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
the subjects the plain need splits (`hP`, S4 7.2). -/
theorem softPessRaw_of_fall {N : Needs} {L : LongB FinMap} {j h : Noun} {c : Bell} {np : NeedOrd}
    {nm : Nomm} {s : Straight (TreapMap mugF)} {nd : NeedOrd}
    (hp : tabOf.pes L h c = some np) (hinl : inlP L j h c = some nm)
    (hs : softR (DOf tabOf) L j h c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm)
    (hF2 : ∃ d, Reads.readsSelf d s.need c = true)
    (hN : N c true = some nd)
    (hP : ∀ x, Fits c.less x → (split (Comp.bakeNeedOrd (ordT L c) c.less) x).isSome →
      ∀ args, split s.need x = some args →
        ContractFwdAt libP N 1 x c.fol args s ∧ ContractBwd libP N x c.fol args s) :
    SoftK true N c s :=
  bellContractAt_of_fall (fallRun_softR hp hinl hs hR).1 (rebuildMink_of_readsSelf hF2.choose_spec) hN hP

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

/-- **THE RAW LEAF OF `softPess` AT THE REFERENCE'S NEEDS** (`SoftOptLeaves.raw` at `w = true`, at a
pessimized table bell, under the code-table invariants of a reached state, as SOFTANS, at `jets-hot = ~`):
the bell known by subject is WHOLEANS (`wholeAnsN_tab`); (track S11) the passing subjects are `PassRun`
(`fallRun_softR`, `passLeaf_of`) of the plain straight `c0` (`PlainAt`; track S12: it exists,
`plainAt_tab`).  What is left: `DFRunEnd` (I), for F2 the test `readsSelf` at some depth (M, a
computation, executed on `u4-8` / `u5-41`; track S12: wired, `rebuildMink_of_readsSelf`), the static facts
`PassFrameT` of the final state (C, executed; track S12: they give the plain code's frame) and the plain
straight's `BellContract` (the raw contract class of the soft finish at `~`). -/
theorem softPessRaw_tab {L : LongB FinMap} {j : Noun} {c : Bell} {np : NeedOrd} {nm : Nomm}
    {s : Straight (TreapMap mugF)} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm)
    (hp : tabOf.pes L (A 0) c = some np) (hinl : inlP L j (A 0) c = some nm)
    (hs : softR (DOf tabOf) L j (A 0) c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j (A 0) c false) (snP L) nm)
    (hF2 : ∃ d, Reads.readsSelf d s.need c = true) (PF : PassFrameT L j (A 0) c)
    (hB : ∀ c0, PlainAt L j (A 0) c c0 → BellContract libP (refN ArP (refS (DOf tabOf)) L j (A 0)) c false c0) :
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
#print axioms fallRun_softR
#print axioms softPessRaw_of_fall
#print axioms plainAt_tab
#print axioms softPessRaw_tab

end Glue
end SkaModel
end Formalization
