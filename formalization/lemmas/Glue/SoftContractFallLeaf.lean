import lemmas.Glue.SoftContractFallState
import lemmas.Glue.SoftContractOpt

/-! # The raw leaf of `softPess` at a pessimized table bell (track S10, README Gaps 38)

At a bell `c` the table pessimizes (`tabOf.pes L h c = some np`), the soft straight `s` of `softR` is
the soft finish at `some (c, np)` (`softR_finish`), so S9's `fallRun_finishLFCS2_treap` gives F1 there,
at the need of the same finish at `~`: the bake at the bell's sock of a need of shape `ordT L c`, i.e.
`bakeNeedOrd (ordT L c) c.less` (`bakeNeed_ord`, `needOrdAllocRegs_ord`).

* **`fallRun_softR`**: F1 `FallRun libP c (bakeNeedOrd (ordT L c) c.less) s` from `DFRunEnd` at the
  table's env (kind I, OPEN: the `DefFirst` line's premise).
* **`softPessRaw_of_fall`**: the raw leaf `SoftK true N c s` (S2's `SoftOptLeaves.raw` of `softPess`)
  from `DFRunEnd`, F2 `RebuildMink` (kind M, OPEN, EXECUTED on `u4-8` / `u5-41`), the bell known by
  subject (`N c true`, kind T, OPEN: WHOLEANS) and the contract at the subjects the plain need splits
  (S4 7.2, OPEN).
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
`N c true` (T, WHOLEANS) and the contract at the subjects the plain need splits (`hP`, S4 7.2). -/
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

#check @fallRun_softR
#check @softPessRaw_of_fall
#print axioms fallRun_softR
#print axioms softPessRaw_of_fall

end Glue
end SkaModel
end Formalization
