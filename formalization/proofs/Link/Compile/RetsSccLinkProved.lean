import proofs.Link.Compile.RetsSccRun
import proofs.Link.Compile.RetsSccDrv
import proofs.Link.Compile.ClassNock
import proofs.Link.Compile.RootArm
import proofs.Link.Compile.MemLink
import proofs.Link.State.StateEncoders
import proofs.Link.Library.LibPill
import proofs.Total.DireRet

/-!
# The link of `+rets-scc` at the call of `+compile-scc-in`

**`retsSccLink : RetsSccLink`**: at every state with the invariant and every class that a root with code reaches, the
Nock of `(rets-scc scc long-ska jets-hot cache)` returns the noun of a cache that `RetsRun` describes.  The Nock is
`retsSccN` (`retsSccN_drv`), and `retsSccN` is the model of the arm (`retsSccN_run`), whose hypotheses on the tables
are `retsEnv_X`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame (codeNoun jetsNoun SX)

/-! ## The call -/

/-- The arm `+rets-scc`, at its axis in the core of the driver's arms. -/
noncomputable def retsArm : Noun := (slot? 2879471 compileSccContext).getD (A 0)

theorem compileSccContext_rets : slot? 2879471 compileSccContext = some retsArm := by kernel_rfl

theorem retsArm_fast : FastArm retsArm := by unfold FastArm fastBunt fastBody; kernel_rfl

theorem retsFol_eq : fastBody retsArm = Gen.Forms.formula22 := by unfold fastBody; kernel_rfl

/-- The gate of `+rets-scc` slammed on a sample is the formula of the table on that sample. -/
theorem csiRetsG_eq (scN lsN jhN cN : Noun) :
    csiRetsG compileSccContext (C scN (C lsN (C jhN cN))) =
      nock (C Gen.Forms.formula22 (C (C scN (C lsN (C jhN cN))) compileSccContext)) Gen.Forms.formula22 := by
  have hg : nock compileSccContext (C (A 9) (C (A 2879471) (C (A 0) (A 1)))) =
      some (C Gen.Forms.formula22 (C (fastBunt retsArm) compileSccContext)) := by
    have h1 := compileSccContext_rets
    have h2 := fastArm_nock retsArm_fast compileSccContext
    rw [retsFol_eq] at h2
    generalize compileSccContext = K at *
    simp [nock_exec, h1, h2]
  unfold csiRetsG
  rw [hg]
  generalize compileSccContext = K
  generalize Gen.Forms.formula22 = F
  generalize fastBunt retsArm = u
  simp [nock_exec]

/-! ## The tables of the call -/

/-- The callees of a member as a set. -/
noncomputable def kidsSet (a b : Nomm) : FinMap Bell Unit := Treap.silt (nommCallees a ++ nommCallees b)

theorem kidsSet_are : KidsAre kidsSet := fun a b k => by
  have h := mem_rap_silt (M := FinMap) (nommCallees a ++ nommCallees b) k
  rw [mem_rapKeys, List.mem_append] at h
  rw [← h]
  unfold Treap.has kidsSet
  exact Option.isSome_iff_exists

theorem kidsSet_has (a b : Nomm) (k : Bell) : Treap.has (kidsSet a b) k =
    (Treap.has (nommCalleesS a) k || Treap.has (nommCalleesS b) k) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, kidsSet_are a b k, has_nommCalleesS, has_nommCalleesS]

section

variable {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {sccs : FinMap Bell (FinMap Bell Unit)}
variable {scc : FinMap Bell Unit} {func : Bell} {inl : FinMap Bell Nomm}

/-- A callee that `+rets-scc` takes of a member is reached from it. -/
theorem retsKids_reach (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) (hinl : InlInv L j inl)
    {m c : Bell} (hm : ∃ mm, realOf L.code m = some mm) (hc : c ∈ retsKids (tabX sccFuelX L j sccs scc inl) m) :
    CReach L.code m c := by
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  rw [tabX_scan sccFuelX_ok hI hcov hin hS hscc hinl] at hc
  unfold tab0X at hc
  obtain ⟨mm, hmm⟩ := hm
  obtain ⟨r, hr, -, hrc⟩ := inlined_reach_scan (held := fun b => Treap.gut j.held b (Cape.no, Cape.no)) hI hcov hs
    (flagX L) (fun b => Treap.get j.cole b) hmm
  unfold retsKids at hc
  rw [hr] at hc
  rcases List.mem_append.mp hc with h | h
  · have h' : c ∈ nommCallees r := h
    exact (hrc c (infoB_sub_callB r c (nommCallees_sub_infoB r c h'))).1
  · have hcd : (withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
          (sccX sccFuelX L sccs scc)) (rkOf L.code)).code m = some mm := hmm
    rw [hcd] at h
    have h' : c ∈ nommCallees mm := h
    exact CReach.one (calls_of_callB hcov hmm (infoB_sub_callB mm c (nommCallees_sub_infoB mm c h')))

/-- **What the arm asks of the tables, at the call** (`RetsEnv`), on the bells that the root reaches. -/
theorem retsEnv_X (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) (hinl : InlInv L j inl)
    (hkey : Treap.get sccs func = some scc) :
    RetsEnv (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (CReach L.code func) sccs (inlinedX L ((Treap.tap L.code).length + 1)) kidsSet where
  rank := rRank_tabX hI hcov hin hS hscc hinl
  nomm := fun m hm => by
    have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccX_is sccFuelX_ok hS hin hscc
    have hm' : ∃ mm, realOf L.code m = some mm := Option.isSome_iff_exists.mp hm
    rw [tabX_scan sccFuelX_ok hI hcov hin hS hscc hinl]
    unfold tab0X
    exact inl_noAx0_scan (held := fun b => Treap.gut j.held b (Cape.no, Cape.no)) hI hcov hs (flagX L)
      (fun b => Treap.get j.cole b) m hm'
  kids := kidsSet_are
  kid := fun m c hP hm hc =>
    hP.trans (retsKids_reach hI hcov hin hS hscc hinl (Option.isSome_iff_exists.mp hm) hc)
  cls := fun b hP => by
    obtain ⟨s, h1, h2, -⟩ := sccsHitX (j := j) hS hscc hkey hP
    refine ⟨s, h1, h2, fun x hx => ?_⟩
    rw [mem_tapKeys_has] at hx
    exact hP.trans ((hS.cls b s h1 x).mp hx).1
  inl := fun c b m hP hm hc hT => inlinedX_closing hcov hin hS hscc hinl hkey c hc hP hm c.rest.inl hT

end

/-! ## The link -/

/-- **The link of `+rets-scc` at the call of `+compile-scc-in`** (`RetsSccIs`, `ClassNock.lean`), at every class that a
root with code reaches.  A theorem: `retsSccLink`. -/
def RetsSccLink : Prop :=
  ∀ (s : SX), InvXN (M := FinMap) (H := Unit) libP s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell),
    (∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func) →
    Treap.get q.2 func = some q.1 → (∃ e, Treap.get s.long.code func = some e) →
    ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code func x → Treap.get q.2 x = some sc →
      RetsSccIs (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        ((Treap.tap s.long.code).length + 1) q.2 compileSccContext
        (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held)))) (A 0) sc

/-- **THE LINK OF `+rets-scc`** at the call of `+compile-scc-in`. -/
theorem retsSccLink : RetsSccLink := by
  intro s hN b q hq pend func hscc hkey hfc x sc hx hsc
  have hJ := hN.inv.inv.inv
  -- the root of the scan has code: it is in the class of `func`
  have hscc0 : ∀ y, Treap.has q.1 y = true ↔ CReach s.long.code b y ∧ CReach s.long.code y b := by
    cases hgs : Treap.get s.cache.sccs b with
    | some sc0 =>
      have e : q = (sc0, s.cache.sccs) := by
        unfold sccArmF at hq
        simp only [hgs, Option.some.injEq] at hq
        exact hq.symm
      subst e
      exact hJ.sccs.cls b sc0 hgs
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hgs hq).1
  have hbc : ∃ e, Treap.get s.long.code b = some e :=
    creach_code hJ.callsIn ((hscc b).mp ((hscc0 b).mpr ⟨CReach.refl b, CReach.refl b⟩)).1 hfc
  obtain ⟨hS, -, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
  have hs := sccX_is sccFuelX_ok hS hJ.callsIn hscc
  obtain ⟨sc', h1, h2, h3⟩ := sccsHitX (j := s.jets) hS hscc hkey hx
  cases h1.symm.trans hsc
  have hcl : ∀ m ∈ tapKeys sc, CReach s.long.code func m ∧
      ((tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl).code m).isSome = true ∧
      (ordX sccFuelX s.long s.jets q.2 q.1 m).1 = tapKeys sc := by
    intro m hm
    rw [mem_tapKeys_has] at hm
    obtain ⟨r1, r2⟩ := (hS.cls x sc hsc m).mp hm
    refine ⟨hx.trans r1, ?_, (hs.2 x m r1 r2).trans h2⟩
    obtain ⟨e, he⟩ := creach_code hJ.callsIn (hx.trans r1) hfc
    exact Option.isSome_iff_exists.mpr ⟨e.nomm, by show realOf s.long.code m = _; unfold realOf; rw [he]; rfl⟩
  intro c hc hI hg
  obtain ⟨d, c1, hd, hr⟩ := retsSccN_run (retsEnv_X hJ.scan.invB hJ.cover hJ.callsIn hS hscc hJ.inl hkey)
    (fun m nm h => by
      obtain ⟨e, he⟩ := tabX_inl_code hJ.inl (sccX_sccT sccFuelX_ok hS hJ.callsIn hscc)
        (Option.isSome_iff_exists.mpr ⟨nm, h⟩)
      exact Option.isSome_iff_exists.mpr ⟨e.nomm, by show realOf s.long.code m = _; unfold realOf; rw [he]; rfl⟩) hcl c hc hI hg
  refine ⟨c1, ?_, hr⟩
  have hhot : (fun b => ((tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl).hot b).isSome) =
      inlHotF s.jets.cole := by
    funext b
    rw [inlHotF_eq, RunSpec.Drv.tabX_hot]
    rfl
  rw [hhot] at hd
  unfold RetsNock
  rw [csiRetsG_eq]
  exact nock_of_minkR (retsSccN_drv rpLib s.long s.jets pend (FinMap.toNoun Frame.heldNoun s.jets.held) kidsSet
    kidsSet_has _ d sc c c1 hd (A 0) [])

end Formalization.Link
