import lemmas.Glue.SoftContractFallState
import lemmas.Glue.SoftContractOpt
import lemmas.Glue.SoftContractWhole

/-! # The raw leaf of `softPess` at a pessimized table bell (track S10, README Gaps 38)

At a bell `c` the table pessimizes (`tabOf.pes L h c = some np`), the soft straight `s` of `softR` is
the soft finish at `some (c, np)` (`softR_finish`), so S9's `fallRun_finishLFCS2_treap` gives F1 there,
at the need of the same finish at `~`: the bake at the bell's sock of a need of shape `ordT L c`, i.e.
`bakeNeedOrd (ordT L c) c.less` (`bakeNeed_ord`, `needOrdAllocRegs_ord`).

* **`fallRun_softR`**: F1 `FallRun libP c (bakeNeedOrd (ordT L c) c.less) s` from `DFRunEnd` at the
  table's env (kind I, OPEN: the `DefFirst` line's premise).
* **`softPessRaw_of_fall`**: the raw leaf `SoftK true N c s` (S2's `SoftOptLeaves.raw` of `softPess`)
  from `DFRunEnd`, F2 `RebuildMink` (kind M, OPEN, EXECUTED on `u4-8` / `u5-41`), the bell known by
  subject (`N c true`) and the contract at the subjects the plain need splits (S4 7.2, OPEN).
* **`key_of_softR`**, **`softPessRaw_tab`**: at `N = refN ArP (refS (DOf tabOf)) L j h` the bell known by
  subject is WHOLEANS (`wholeAnsN_tab`, `Glue/SoftContractWhole.lean`) at the key `softR` reads, under
  the code-table invariants of a reached state (SOFTANS's): the leaf asks `DFRunEnd`, F2 and `hP`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

open Comp in
/-- **F1 at a pessimized table bell**: the soft straight of `softR` runs, at every subject of the bell
that the plain need `bakeNeedOrd (ordT L c) c.less` does not split, as the oracle's answer to the bell by
subject on the rebuilt subject; from the run's end `DFRunEnd` at the table's env (kind I, open). -/
theorem fallRun_softR {L : LongB FinMap} {j h : Noun} {c : Bell} {np : NeedOrd} {nm : Nomm}
    {s : Straight (TreapMap mugF)}
    (hp : tabOf.pes L h c = some np) (hinl : inlP L j h c = some nm)
    (hs : softR (DOf tabOf) L j h c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm) :
    FallRun libP c (bakeNeedOrd (ordT L c) c.less) s := by
  obtain ⟨cape, data, nm', hl, hinl', hfin⟩ := softR_finish hs
  rw [hinl] at hinl'
  cases hinl'
  rw [hp, Option.map_some] at hfin
  obtain ⟨ned, -, ⟨nedF, ho, rfl⟩, F1⟩ :=
    fallRun_finishLFCS2_treap (lib := libP) hR (bakeRegs_bakeNeed _) hfin
  rw [bakeNeed_ord, ho, ← hl] at F1
  exact F1

/-- **THE RAW LEAF OF `softPess` AT A PESSIMIZED TABLE BELL** (`SoftOptLeaves.raw` at `w = true`): F1
is `fallRun_softR`; what is left is `DFRunEnd` (I), F2 `RebuildMink` (M), the bell known by subject
`N c true` (a theorem at the reference's needs, `softPessRaw_tab`) and the contract at the subjects the
plain need splits (`hP`, S4 7.2). -/
theorem softPessRaw_of_fall {N : Needs} {L : LongB FinMap} {j h : Noun} {c : Bell} {np : NeedOrd}
    {nm : Nomm} {s : Straight (TreapMap mugF)} {nd : NeedOrd}
    (hp : tabOf.pes L h c = some np) (hinl : inlP L j h c = some nm)
    (hs : softR (DOf tabOf) L j h c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm)
    (F2 : RebuildMink libP c (Comp.bakeNeedOrd (ordT L c) c.less) s.need)
    (hN : N c true = some nd)
    (hP : ∀ x, Fits c.less x → (split (Comp.bakeNeedOrd (ordT L c) c.less) x).isSome →
      ∀ args, split s.need x = some args →
        ContractFwdAt libP N 1 x c.fol args s ∧ ContractBwd libP N x c.fol args s) :
    SoftK true N c s :=
  bellContractAt_of_fall (fallRun_softR hp hinl hs hR) F2 hN hP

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

/-- **THE RAW LEAF OF `softPess` AT THE REFERENCE'S NEEDS** (`SoftOptLeaves.raw` at `w = true`, at a
pessimized table bell, under the code-table invariants of a reached state, as SOFTANS): the bell known
by subject is WHOLEANS (`wholeAnsN_tab`); what is left is `DFRunEnd` (I), F2 `RebuildMink` (M) and the
contract at the subjects the plain need splits (`hP`, S4 7.2). -/
theorem softPessRaw_tab {L : LongB FinMap} {j h : Noun} {c : Bell} {np : NeedOrd} {nm : Nomm}
    {s : Straight (TreapMap mugF)} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm)
    (hp : tabOf.pes L h c = some np) (hinl : inlP L j h c = some nm)
    (hs : softR (DOf tabOf) L j h c false = some s)
    (hR : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) ((DOf tabOf).env L j h c false) (snP L) nm)
    (F2 : RebuildMink libP c (Comp.bakeNeedOrd (ordT L c) c.less) s.need)
    (hP : ∀ x, Fits c.less x → (split (Comp.bakeNeedOrd (ordT L c) c.less) x).isSome →
      ∀ args, split s.need x = some args →
        ContractFwdAt libP (refN ArP (refS (DOf tabOf)) L j h) 1 x c.fol args s ∧
          ContractBwd libP (refN ArP (refS (DOf tabOf)) L j h) x c.fol args s) :
    SoftK true (refN ArP (refS (DOf tabOf)) L j h) c s := by
  obtain ⟨nd, hN⟩ := wholeAnsN_tab (Ar := ArP) (j := j) (h := h) hC hI hT hFL hana hax (key_of_softR hs)
  exact softPessRaw_of_fall hp hinl hs hR F2 hN hP

section
variable {Map : Type → Type} [HoonMap Map]

/-- **THE PASSING SUBJECTS' RUN** (aim 3's map, kind C: a model of the run of the `+coerce-soft` entry;
OPEN, not executed): at every subject of the bell that the plain straight `c0` (the finish at `~`) and
the pessimized straight `c` both split, the run of `c` is the run of `c0`, under every oracle (every try
fits, `tries_go`; the run goes on at the plain code's entry with the plain need's registers). -/
def PassRun (lib : Lib) (b : Bell) (c0 c : Straight Map) : Prop :=
  ∀ x, Fits b.less x → ∀ a0, split c0.need x = some a0 → ∀ args, split c.need x = some args →
    ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = execEntry lib O st c0 a0 t gul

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

#check @PassRun
#check @passLeaf_of
#print axioms passLeaf_of
#check @fallRun_softR
#check @softPessRaw_of_fall
#check @key_of_softR
#check @softPessRaw_tab
#print axioms fallRun_softR
#print axioms softPessRaw_of_fall
#print axioms softPessRaw_tab

end Glue
end SkaModel
end Formalization
