import proofs.Link.Compile.ManyFinStep
import proofs.Link.Compile.ManyParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The clause `FinStep` of `ManySteps` at the instance of the poke

**`manyFin_drv`: the member step of the roll of `final &` is a THEOREM at the instance of the poke**, on the
pattern of `manyMay_drv` (`ManyParts.lean`), from

* the callee texts at the class: T2 (`RunGateText`, the gate of `+run` at the door of `member`), which is the field of
  `NaryParts` (`CompiledLinks.lean`); T3 (`CoerceLazyText`, `+coerce-lazy`), T4 (`SoftDoneText`, `+soft-done`) and T5 (`ToStraightText`,
  `+to-straight`), which are theorems at the caller (`coerceLazyText_drv`, `softDoneText_drv`, `toStraightText_drv`).

What is proved here: T1 (`inlinedText_drv`), the leaf (`hLeaf_drv`, at the list `(S x).2 ++ p`), the gate of the roll
(`classNF .. .fin true` is `finG` of the pill's `member` by `rfl`), the Nock of `member` at `%done` on both
branches of the entry of `map-local` (`memDone_run`, `memDoneP_run`), `+coerce-soft` by its row (`cs_run`).

"The class list has no repeats" (so that a member of the roll is not done yet: `b ∉ p`) is a theorem,
`tapKeys_nodup`, from `finTap_pairwise` (`BodyInv.lean`) and `hS1`; it is no hypothesis. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- **The keys of a finite map, in the order of `tap`, have no repeats.** -/
theorem tapKeys_nodup {ν : Type} (m : FinMap Bell ν) : (tapKeys m).Pairwise (· ≠ ·) := by
  unfold tapKeys
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h e => h.1 (congrArg TKey.enc e)) (finTap_pairwise m)

theorem notMem_of_pairwise_ne {α : Type} {p q : List α} {b : α} (h : (p ++ b :: q).Pairwise (· ≠ ·)) : b ∉ p :=
  fun hb => (List.pairwise_append.mp h).2.2 b hb b List.mem_cons_self rfl

/-- **The clause `FinStep` of `ManySteps` at the instance of the poke**, from the callee texts T2 to T5 at the class. -/
theorem manyFin_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : KC} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm} {func : Bell}
    {c0 U : Drv.Cache} {x : Bell} {sc : FinMap Bell Unit}
    (hB : InvB lib L) (hfc : ∃ e, Treap.get L.code func = some e)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs0.sccs)
    (hscc : ∀ a, Treap.has scc a = true ↔ CReach L.code func a ∧ CReach L.code a func)
    (hinl : InlInv L j inl) (hkey : Treap.get sccs0.sccs func = some scc) (hx : CReach L.code func x)
    (hS1 : (ordX sccFuelX L j sccs0.sccs scc x).1 = tapKeys sc)
    (hRT : RTable (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets)
    (hT2 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache),
      RunGateText (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets x (FinMap.setNoun sc)
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) b.toNoun
        ml run V)
    (hT3 : CoerceLazyText (FinMap.setNoun sc)
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))))
    (hT4 : SoftDoneText (FinMap.setNoun sc)
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))))
    (hT5 : ToStraightText (FinMap.setNoun sc)
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))) :
    ManyAt lib (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) ((Treap.tap L.code).length + 1)
      sccs0 c0 U x (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) compileSccContext
      (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f) (callsNoun L)
      (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) (InlJ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0)
      (fun c cR V => FinStep (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1) sccs0 c0 U x
        (classNF L (tabX sccFuelX L j sccs0.sccs scc inl) sc (Frame.codeNoun L.code)
          (Frame.jetsNoun j pend) (FinMap.toNoun Frame.heldNoun j.held) (A 0) compileSccContext cR.1
          ((orderM (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc)).getD []))
        (manyW Gen.CompileScc.formula3 sc (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
          (A 0) compileSccContext c) c V) := by
  intro c cR hPc hJc hsure V hVU hVn hVs hleafX p b q hsplit y y' c1 hfin hPc1 hI
  have hs : SccIs L.code (sccX sccFuelX L sccs0.sccs scc) := sccT_is (sccX_sccT sccFuelX_ok hS hin hscc)
  have hb : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).1 := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  have hb2 : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).2 := (sccOrd_mem _ _ x b).mpr hb
  have hcb : CReach L.code func b := hx.trans ((hs.1 x b).mp hb).1
  -- the class list has no repeats: the member is not done yet in this roll
  have hbp : b ∉ p := by
    have hnd := tapKeys_nodup sc
    rw [← hS1, hsplit] at hnd
    exact notMem_of_pairwise_ne hnd
  have hsnd : ∀ nm, (tabX sccFuelX L j sccs0.sccs scc inl).inl b = some nm →
      SndD (tabX sccFuelX L j sccs0.sccs scc inl).code 3 nm := by
    intro nm hnm
    obtain ⟨e, he⟩ := creach_code hin hx hfc
    exact sndD_member (QRet.tabOK_tabX hB sccFuelX sccs0.sccs scc inl)
      (membersX hB hcov hin hS hscc hinl (b := x) (by rw [he]; rfl)) hb2 hnm
  refine ifxT_step_run hVU hVs hsplit hbp hfin hI hPc1 hJc hRT (RunSpec.Drv.tabX_hot sccFuelX L j sccs0.sccs scc inl)
    (L := L)
    (flag (Drv.alone (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc))) (jugN (kidsJ L sc)) Gen.CompileScc.formula3
    (FinMap.setNoun sc) (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
    (Frame.cacheNoun cR.1) (heldRead_long _ _ _ j.held b) rfl ?_ hsnd (inlinedText_drv L j pend _ b)
    (fun mN => hT2 b mN y.1 y.2.2 V)
    (fun mN hMl => hLeaf_drv (RunSpec.Drv.tabX_hot sccFuelX L j sccs0.sccs scc inl) hS1 c hPc hJc V hVU hVn hVs hleafX
      ((ordX sccFuelX L j sccs0.sccs scc x).2 ++ p) b y c1 mN hb hMl)
    (hT3 b) (hT4 b) (hT5 b)
    (fun mN g cN sfN spN mi np ned o hd r hr gul tr =>
      cs_run g cN sfN spN (A 0) (FinMap.setNoun sc) (Frame.codeNoun L.code) (callsNoun L) (A 0) (mapN mN) mi j pend b np
        ned o hd r hr gul tr)
  intro nm hnm I hI'
  obtain ⟨J, h1, h2, -⟩ := inlinedX_closing hcov hin hS hscc hinl hkey c1.1 c1.2 hcb hnm I hI'
  exact ⟨J, h1, h2⟩

end Formalization.Link
