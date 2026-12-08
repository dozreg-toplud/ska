import lemmas.Glue.NaryFactsOf
import lemmas.Glue.LeftModel

/-!
# The run's context at `finT`'s own environment (track L3 of 2026-12-09, glue)

`FinCtx env snd nm ord less` (`Glue/NaryFactsOf.lean`: `RunPre`, `SoftCases`, `CovNode`, the three
premises of `softCntSt_of` that `downPar_finishLFCS2_treap` shares) was asked by L2's `FinRunFacts` at
every finish of `finT`.  At the reference's environment `envD` it was a theorem (`refRun_pre`,
`covNode_of_run` at `refCol_ordT`); here it is one at `finT`'s own environment, the table's `%done`
environment `envFinT` with any rings, on the nomm of `+inlined` with no hot bell, at the shape `ordT`.

* `good6_of_rd17`, `codeInv_of_rd17` (moved from `Glue/CalleeOf.lean`): the invariants of the code
  table at a state of `Rd17 ArP`.
* **`finCtx_tab`**: `FinCtx` at `{ e with ring := R }` for `envFinT L c = some e`, at a code table with
  the invariants of a reached state.  `RunPre`, `SoftCases`: `runPre_of_env` (as `refRun_pre` at
  `envD`), the needs and code entries by `envFinT_at` under L1 (`finalStillT_tab`) at the callees
  (`calleeOf_inl`).  `CovNode`: `covNode_of_run` at the collapse `ordT`: the run returns the `NextL`
  of the run without rings (`runLCS2_noRing_nex`), which is the reference's (`runAgree_tab`), whose
  collapse is `ordT` (`refCol_ordT`).
* **`naryCtx_finT`**: `NaryCtx finT (Rd17 ArP)` (`hot = ~`, so `inlP` is `+inlined` with no hot bell,
  `hotP_empty`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **A state where the compile step runs has a `PGood6` state with its table**: a reached state
is `PGood6`; at the mid state of `%full` after `+ska-poke` from a reached state, `good6_mid` gives
`PGood6` of the state after `+scc-of` (`sccOfP_total`), whose table is the mid state's. -/
theorem good6_of_rd17 {st : PSt} {b : Bell} (h : Rd17 ArP st b) :
    ∃ st' : PSt, st'.long = st.long ∧ PGood6 OptTotal st' := by
  rcases h.1.2 with ⟨-, hg⟩ | ⟨st0, s0, f0, r, ⟨-, hg⟩, e1, rfl, rfl⟩
  · exact ⟨st, rfl, hg⟩
  · obtain ⟨q, hq⟩ := sccOfP_total r.1 r.2.1 st0.cache.sccs
    have e3 : ArP.sccOf r.1 r.2.1 st0.cache.sccs = some q := by rw [route17.sccOf]; exact hq
    exact ⟨{ st0 with long := r.2.1, jets := r.2.2.1, cache := { st0.cache with sccs := q.2 } }, rfl,
      good6_mid route17.skaPoke (skaKeeps_of_armP ArP route17.skaPoke jetsOfGood_P)
      (sccOfKeeps_of route17.sccOf) (sccOfIsK_of route17.sccOf) tarjanExists jetsOfCole6_P st0 s0 f0 hg r e1 q e3⟩

/-- **The invariants of the code table at a state where the compile step runs** (read off `PGood6`
as `fixOK_finT` reads them). -/
theorem codeInv_of_rd17 {st : PSt} {b : Bell} (h : Rd17 ArP st b) :
    CodeClosed st.long.code ∧ InfoCalls st.long.code ∧ TrapCalls st.long.code ∧
      FlagsLoob flagsOf st.long.code ∧ CodeAna (codeNoun flagsOf st.long.code) ∧
      ∀ b e, FinMap.get st.long.code b = some e → NoAx0 e.nomm := by
  obtain ⟨st', hl, hg6⟩ := good6_of_rd17 h
  have hg5 := hg6.good5
  obtain ⟨lib, hib⟩ := hg5.invB
  rw [← hl]
  exact ⟨hg5.good4.good3.good2.closed, hg5.good4.info, trapCalls_of_sites hg5.good4.sites, flagsLoob_good st' hg6,
    codeAna_of_good hg5, invB_noAx0 hib⟩

open Classical Comp in
/-- **THE RUN'S CONTEXT AT THE TABLE'S `%done` ENVIRONMENT** (track L3 of 2026-12-09): at a code table
with the invariants of a reached state, `FinCtx` holds at `envFinT L c` with any rings `R`, on the
nomm of `+inlined` with no hot bell, at the shape `ordT L c` and the cape of `c`'s sock.  `RunPre` and
`SoftCases` by `runPre_of_env`: every call and trap `d` of the nomm is a callee of `c` with a code entry
(`calleeOf_inl`, `codeOf_inl_tab`), where under L1 (`finalStillT_tab`) the environment has the table's
need (`envFinT_at`; there, `tabNeed_inl`, in the author's normal form by `tabOf_need_inv`) and the code
noun's entry.  `CovNode` by `covNode_of_run` at the collapse `ordT L c`: dropping the rings keeps the
run's `NextL` (`runLCS2_noRing_nex`, `envFinT_noRing`), the table's run returns the reference's
(`runAgree_tab` at the run `runLCS2_done_some` gives at `refRun_pre`), and that collapses to `ordT L c`
(`refCol_ordT`). -/
theorem finCtx_tab {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell} {e : CallEnv}
    (he : envFinT L c = some e) (R : Bell → Option Noun) {nm : Nomm} (hinl : inlOf L (fun _ => false) c = some nm)
    {cape : Cape} {data : Noun} (hl : c.less = Sock.mk cape data) :
    FinCtx { e with ring := R } (snP L) nm (ordT L c) cape := by
  have hk := inlOf_key hinl
  obtain ⟨nm0, hnm0⟩ := inlSt_some hC hI hk
  obtain rfl : nm0 = nm := Option.some.inj ((inlSt_inlOf hC hk hnm0).symm.trans hinl)
  have hL1 : doneT L c = false → FinalStillT L c := finalStillT_tab hC hI hT hFL hana hax c
  obtain ⟨s, hs⟩ := tabSt_some L c
  obtain ⟨e', he', -, hco, hat⟩ := envFinT_at L (A 0) c hs
    (mem_sccL.2 ⟨hk, Compiler.Reach.refl c, Compiler.Reach.refl c⟩) hL1
  rw [Option.some.inj (he'.symm.trans he)] at hco hat
  have hcode := codeOf_inl_tab hC hI hT hFL hk hnm0
  obtain ⟨hpre, hTc⟩ : RunPre { e with ring := R } (snP L) true Option.none nm0 ∧
      SoftCases { e with ring := R } nm0 :=
    runPre_of_env hana (Compiler.inlSt_noAx0 hax hnm0) hcode
      (fun d hd => by
        obtain ⟨v, hv⟩ := hcode d (Or.inl (hintBells_sub nm0 d hd))
        show (e.cod d).isSome = true
        rw [hco]
        show (Compiler.codeOf (codeNoun flagsOf L.code) d).isSome = true
        rw [hv]
        rfl)
      (fun d hd => by
        obtain ⟨nb, hnb⟩ := tabNeed_inl (h := A 0) hC hI hT hk hnm0 d (hd.imp (callBells_infos nm0 d) id)
        exact ⟨nb, (hat d (calleeOf_inl hC hI hT hinl (hd.imp (callBells_infos nm0 d) id)).1).1.trans hnb,
          tabOf_need_inv SccLoop.entKeep_alloc L (A 0) d nb hnb⟩)
  refine ⟨hpre, hTc, fun nex g1 nedF g2 h1 h2 => covNode_of_run h1 ?_ h2⟩
  obtain ⟨hpreD, hTD⟩ := refRun_pre (j := A 0) hC hI hT hFL hana hax hk hnm0
  obtain ⟨nexD, gD, hD⟩ := runLCS2_done_some (S := CSet) (Map := TreapMap mugF) hpreD hTD
  obtain ⟨e2, g0, he2, h0⟩ := runAgree_tab hC hI hT hk hL1 hinl hD
  rw [Option.some.inj (he2.symm.trans he)] at h0
  obtain ⟨g0', h0'⟩ := runLCS2_noRing_nex _ _ _ h1
  rw [show ({ e with ring := R } : CallEnv).noRing = e from envFinT_noRing he, h0] at h0'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h0')
  exact refCol_ordT hC hI hT hFL hana hax hk hL1 hl hinl hD

/-- **THE RUN'S CONTEXT AT EVERY FINISH OF `finT` AT A STATE WHERE THE COMPILE STEP RUNS** (track L3 of
2026-12-09): `finCtx_tab` at the table's invariants (`codeInv_of_rd17`); `hot = ~` at `Rd17`, so the
nomm of `inlP` is `+inlined` with no hot bell (`hotP_empty`). -/
theorem naryCtx_finT : NaryCtx finT (Rd17 ArP) := by
  intro st b0 b env nm ord pes cape data hw hF hl
  obtain ⟨e, he, rfl, hinlP, rfl, -⟩ := hF
  obtain ⟨hC, hI, hT, hFL, hana, hax⟩ := codeInv_of_rd17 hw
  have hinl : inlOf st.long (fun _ => false) b = some nm := by
    have h' : inlOf st.long (hotP st.jets st.hot) b = some nm := hinlP
    rw [hw.2, hotP_empty] at h'
    exact h'
  exact finCtx_tab hC hI hT hFL hana hax he _ hinl hl

/-- **`NaryFacts finT (Rd17 ArP)` from the run facts alone** (track L3 of 2026-12-09): `naryFacts_of`
at `naryCtx_finT`. -/
theorem naryFacts_finT (H : NaryRunFacts finT (Rd17 ArP)) : NaryFacts finT (Rd17 ArP) :=
  naryFacts_of naryCtx_finT H

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @good6_of_rd17
open Formalization SkaModel Glue in
#check @codeInv_of_rd17
open Formalization SkaModel Glue in
#check @finCtx_tab
open Formalization SkaModel Glue in
#check @naryCtx_finT
open Formalization SkaModel Glue in
#check @naryFacts_finT
open Formalization SkaModel Glue in
#print axioms finCtx_tab
open Formalization SkaModel Glue in
#print axioms naryCtx_finT
open Formalization SkaModel Glue in
#print axioms naryFacts_finT
