import lemmas.Link.Mono.Close
import lemmas.Link.Mono.DemUWalk
import lemmas.Link.Mono.UnaryCtx
import lemmas.Link.Mono.TrapNock
import lemmas.Link.Mono.DropMono
import lemmas.Link.Gen.WalkKern.L2

/-! # The cut of `MonoTrapL` (track MONO, run one, 2026-12-24)

**`monoTrap_of : NaryPartsAtL → MonoRunL → MonoTrapR`**: the trap of `+compile-unary` returns the noun of the
product of the model's arm `unaryArmX`, from two hypotheses:

* `NaryPartsAtL` (DRV's text, `lemmas/Link/Drv/GateEq.lean`; owner track DRV): the open callee links of the n-ary
  compile, here at the root `b` of the trap.  The closing induction of `+compile-scc` runs under it at the class
  of `b` (Hoon 3428) and at the class of every bell that the walk by subject asks (4596).
* `MonoRunL` (the text below; owner track RUM): the gate of `+run` at `mono` `&` at the door of the trap
  (`HT2U` of `RunGate.lean`), at the state of the call.

`MonoTrapR` is the text of DRV's `MonoTrapL` with one more antecedent, `ColeRing s.jets.cole` ("every value of
`call.cole.jets` is the noun of a ring"), which the `%done` clause of the n-ary compile reads (`manyFin_drv`) and
which track RING turns into an antecedent of `MonoTrapL` itself; on that text `monoTrap_of` IS `monoTrapL_of`.
Nothing else is assumed: the miss of `mono.cache` is not read.

THE PROOF, in the order of the Hoon (3423 to 3448):

1. the model's arm returned, so `demandRun` returned: `unaryCtx` names the plan's cache `U` (with `B1Ctx` at
   `b`), the code nomm, the model's walk under `U`, and says the end cache is a cut of `U`;
2. `=^  n  cache.gen  (compile-scc-in ..)` (3428): `closeAt` at the root `b`; the Nock returns the member map
   and a cache `c1` that the model reads as the end of a derivation `Dem`;
3. `(run & nomm [%done ~] ~ ~)` (3441): `MonoRunL` at the predicate `PU`, its leaf paid by `leafU` (the closing
   induction at every ask, the two links of `+callee-compiled`); the walk returns under the cache `c2` that the
   Nock leaves and under no cut of a later cache at an ask;
4. so TOT's `DemU` holds of `c2` (`demU_of_walk`), the bridge gives that the model reads `c2` as the end cache of
   `demandRun` (`bridgeUX_run`), and `c2`, the member map are those of `unaryArmX` (`armEndU_eq`);
5. `+kerf` (3443: the row of the walk's kernel, `kerf_run`; `drop` is `|` behind the walk at `mono` `&`,
   `runModel_true_drop_gen0`), `+to-straight` (3445: T5 of `NaryParts`), and the trap's own Nock
   (`cuTrap_drvK`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Pill
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- The library of the section is the pill's, in this file only (as in `GateEq.lean`). -/
local instance libAtC : LibAt libP := ⟨⟩

/-! ## `+kerf` at the door of the trap -/

theorem kerfFol_eq : kerfFol = Gen.WalkKern.fol37 := by unfold kerfFol fastBody doorArm memBat; kernel_rfl

set_option maxRecDepth 100000 in
theorem kerf_den (g : GenSf (TreapMap mugF)) (cN scN lsN jhN mlN bN : Noun) (hrun : g.g.drop = false) :
    den Gen.WalkKern.st Gen.WalkKern.kerf_ctxK (C memBat (C (genSfNoun g cN (A 0)) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genSfNoun genNoun
  rw [hrun]
  den_fit

/-- **The Nock of `+kerf` at the door of `comp`**, by its row. -/
theorem kerf_run (g : GenSf (TreapMap mugF)) (cN scN lsN jhN mlN bN : Noun) (nex : NextL LS)
    (hrun : g.g.drop = false) (r : (Nat × Nat) × GenSf (TreapMap mugF)) (h : kerfS nex g = some r) :
    nock (C kerfFol (C (nextNoun nex) (memDoorK (genSfNoun g cN (A 0)) scN lsN jhN mlN bN))) kerfFol =
      some (C (C (A r.1.1) (A r.1.2)) (genSfNoun r.2 cN (A 0))) := by
  rw [kerfFol_eq]
  unfold memDoorK
  exact nock_of_minkR (Gen.WalkKern.«s6/comp/$/kerf».l2 rpLib g (kerf_den g cN scN lsN jhN mlN bN hrun) nex hrun
    (pay_l2 scN lsN jhN mlN bN) (pay_l1 scN lsN jhN mlN bN) r h (A 0) [])

/-! ## The texts -/

/-- **THE OPEN HYPOTHESIS OF THE WALK: the gate of `+run` at `mono` `&` at the door of the trap of
`+compile-unary`**, at the state of the call (owner: track RUM).  `HT2U` (`RunGate.lean`) at the table and the
classes of the state, the set that `+scc-of` returned, `long-ska` of the state, any member map and table of needs,
and a driving cache `V` with what `NaryPartsAtL` gives of the plan's cache.  Asked where the invariants hold,
every value of `call.cole.jets` is the noun of a ring, and the model's arm returned. -/
def MonoRunL : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    Formalization.SkaModel.Total.ColeRing s.jets.cole →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun),
    ∀ w, unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache = some w →
    ∀ (mN : FinMap Bell (Straight TM)) (ml : Drv.Tbl NeedOrd) (V : Drv.Cache),
      B1Ctx (TX s q) (OX s q) (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) V b →
      CacheLe [] (cacheOf (wsccs s q.2).cache) V →
      HT2U (TX s q) (OX s q) b (FinMap.setNoun q.1) (lsX s pend) (mapN mN) b.toNoun ml V

/-- **The text of DRV's `MonoTrapL` under the ring fact of the state** (the one antecedent
`ColeRing s.jets.cole` more; track RING puts it into `MonoTrapL`). -/
def MonoTrapR : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    Formalization.SkaModel.Total.ColeRing s.jets.cole →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun), Treap.get s.cache.mono b = none →
    ∀ w, unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache = some w →
      minkR libP (A 0) [] (C cuTrapBat
        (C (C b.toNoun (C (FinMap.setNoun q.1)
            (C (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
              (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
          (C (cuFolOf cuTrapBat)
            (C (C b.toNoun (C (FinMap.setNoun q.1)
                (C (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
                  (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
              drvK)))) cuTrapBat =
        some (Tone.zero (C (C (Straight.toNoun w.1.1) (FinMap.toNoun Straight.toNoun w.1.2)) (cacheNoun w.2)))

/-! ## The instance -/

set_option maxHeartbeats 1600000 in
/-- **The trap of `+compile-unary` at one call**, from DRV's open parts at the root and the gate of `+run` at
`mono` `&` at the door. -/
theorem monoTrap_at {s : SX} (hW : InvXW (M := FinMap) (H := Unit) libP RGN s)
    (hN : InvXN (M := FinMap) (H := Unit) libP RGN s)
    (hR : Formalization.SkaModel.Total.ColeRing s.jets.cole) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q) (pend : Noun)
    {w : (Straight TM × FinMap Bell (Straight TM)) × CacheX}
    (hw : unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache = some w)
    (HP : ∀ U, B1Ctx (TX s q) (OX s q) (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) U b →
      CacheLe [] (cacheOf (wsccs s q.2).cache) U → NaryParts s q.1 q.2 pend b U)
    (HR : ∀ (mN : FinMap Bell (Straight TM)) (ml : Drv.Tbl NeedOrd) (V : Drv.Cache),
      B1Ctx (TX s q) (OX s q) (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) V b →
      CacheLe [] (cacheOf (wsccs s q.2).cache) V →
      HT2U (TX s q) (OX s q) b (FinMap.setNoun q.1) (lsX s pend) (mapN mN) b.toNoun ml V) :
    minkR libP (A 0) [] (C cuTrapBat
      (C (C b.toNoun (C (FinMap.setNoun q.1) (C (lsX s pend) (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
        (C (cuFolOf cuTrapBat)
          (C (C b.toNoun (C (FinMap.setNoun q.1) (C (lsX s pend) (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
            drvK)))) cuTrapBat =
      some (Tone.zero (C (C (Straight.toNoun w.1.1) (FinMap.toNoun Straight.toNoun w.1.2)) (cacheNoun w.2))) := by
  have hJ := hN.inv.inv.inv
  obtain ⟨hS', hscc, hkey, hbc⟩ := mono_sides hN hq hw
  have hinl : InlInv s.long s.jets (wsccs s q.2).cache.rest.inl := hJ.inl
  have hfm : b ∈ tapKeys q.1 := by
    have hb1 : Treap.has q.1 b = true := (hscc b).mpr ⟨CReach.refl b, CReach.refl b⟩
    unfold Treap.has at hb1
    cases hgb : Treap.get q.1 b with
    | none => simp [hgb] at hb1
    | some v => exact (mem_tapKeys q.1 b).mpr ⟨v, hgb⟩
  have hs : SccIs s.long.code (sccX sccFuelX s.long q.2 q.1) := sccX_is sccFuelX_ok hS' hJ.callsIn hscc
  have hT : SccT s.long.code (sccX sccFuelX s.long q.2 q.1) := sccX_sccT sccFuelX_ok hS' hJ.callsIn hscc
  have ef : (OX s q b).1 = tapKeys q.1 := by
    show sccX sccFuelX s.long q.2 q.1 b = tapKeys q.1
    simp [sccX, hfm]
  have hcl : ClsS (OX s q) := clsS_sccOrd hs _
  have hrk : AskRank (TX s q) (OX s q) (rkOf s.long.code) :=
    askRankX hJ.scan.invB hJ.cover hJ.callsIn hS' hscc hinl
  have hwS : WholeS (OX s q) (cacheOf (wsccs s q.2).cache) := wholeS_sccOrd hs _ _ hW.whole
  have hd : SureDom (cacheOf (wsccs s q.2).cache) := hW.dom
  -- 1. the model's arm
  unfold unaryArmX at hw
  obtain ⟨⟨sm, cm, log⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hmX : unaryRunX sccFuelX s.long s.jets (wsccs s q.2).cache.sccs q.1 (wsccs s q.2).cache.rest.inl b
      (cacheOf (wsccs s q.2).cache) (unaFuelX sccFuelX b q.1 s.long s.jets (wsccs s q.2).cache) =
      some (sm, cm, log) := hm
  have hm' : demandRun (TX s q) (unaFuelX sccFuelX b q.1 s.long s.jets (wsccs s q.2).cache)
      (planU (TX s q) (OX s q) (Treap.tap s.long.code).length b)
      (asksU (TX s q) (OX s q) b ++ asksOf (TX s q) (OX s q b)) (OX s q b).1 (OX s q b).2 b
      (cacheOf (wsccs s q.2).cache) = some (sm, cm, log) := by
    unfold unaryRunX at hm
    rw [ef]
    exact hm
  obtain ⟨Cp, lgp, r, nm, hr0, hnm, hdone, hC, hcovK, hle0, htbl, Wc, hcm⟩ :=
    unaryCtx hcl hrk (rkOf_le s.long.code b) hwS hd hm'
  have P := HP r.2.1 hC hle0
  have hBody := fun (x : Bell) (hcx : CReach s.long.code b x) => bodyOne_parts hN hS' hscc hkey hbc P hR hcx
  -- 2. `+compile-scc-in` at the class of the root
  have hP0 : PWd (OX s q) (cacheOf (wsccs s q.2).cache) r.2.1 (cacheOf (wsccs s q.2).cache) :=
    ⟨hle0, hwS, fun _ h => h, hd⟩
  obtain ⟨c1, hN1, D1, hD1, hRd1⟩ := closeAt hN hS' hscc hkey hBody (CReach.refl b) hC
    (⟨(wsccs s q.2).cache, rfl⟩ : KX q.2) (inlTab_tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
    (hP0.pb b)
  obtain ⟨sc, m, hsc, -, hmo1, hq1, hnk1⟩ := hN1
  have esc : sc = q.1 := by rw [hkey] at hsc; exact (Option.some.inj hsc).symm
  subst esc
  have hD1' : Dem (TX s q) (OX s q) (cacheOf (wsccs s q.2).cache) (OX s q b) D1 := hD1
  have hRd1' : Reads (cacheOf c1.1) D1 := hRd1
  obtain ⟨b1, b4, -, -, -⟩ := dem_b1 hC hD1' b rfl (AskReach.refl b) hle0 hwS (fun _ h => h)
    (fun a ha => Or.inl (hd a ha))
  obtain ⟨k1, k2, k3⟩ := dem_keep hcl.partS hD1' b rfl hwS
  have start1 : ∀ a, (Drv.get (cacheOf (wsccs s q.2).cache).nary a).isSome = true →
      (Drv.get D1.nary a).isSome = true := fun a ha => by
    obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp ha
    rw [k1.1 a s0 hs0]; rfl
  have sd1 : SureDom D1 := fun a ha => by
    rcases b4 a with h | h
    · rw [h] at ha; exact start1 a (hd a ha)
    · exact h
  have hP1 : PWd (OX s q) (cacheOf (wsccs s q.2).cache) r.2.1 (cacheOf c1.1) :=
    (⟨b1, k2, start1, sd1⟩ : PWd (OX s q) (cacheOf (wsccs s q.2).cache) r.2.1 D1).reads hRd1'
  have hJ1 : InlTab (TX s q) c1.1.rest.inl :=
    hq1.inlTab (inlTab_tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
  have hmem1 : ∀ a ∈ (OX s q b).1, Treap.get c1.1.nary a ≠ none := fun a ha => by
    have h := k3 a ha
    rw [← (hRd1' a).1] at h
    have h2 : (Drv.get (Treap.tap c1.1.nary) a).isSome = true := h
    rw [get_tap (M := FinMap)] at h2
    intro e
    rw [e] at h2
    cases h2
  have hmlN : ∀ a ∈ (OX s q b).1, ∃ st, Treap.get c1.1.nary a = some st ∧ Treap.get m a = some st ∧
      Drv.get (r.1.map fun e => (e.1, e.2.need)) a = some st.need := fun a ha => by
    cases hg : Treap.get c1.1.nary a with
    | none => exact absurd hg (hmem1 a ha)
    | some st =>
      have h1 : Drv.get (cacheOf c1.1).nary a = some st := by
        show Drv.get (Treap.tap c1.1.nary) a = some st
        rw [get_tap (M := FinMap)]; exact hg
      have h2 := hP1.le.1 a st h1
      refine ⟨st, rfl, ?_, ?_⟩
      · rw [hmo1 a, if_pos (by rw [← ef]; exact ha)]; exact hg
      · rw [get_needs, htbl a ha, h2]; rfl
  have hg01 : ∀ a, Treap.get (wsccs s q.2).cache.nary a ≠ none → Treap.get c1.1.nary a ≠ none := fun a ha => by
    have h0 : (Drv.get (Treap.tap (wsccs s q.2).cache.nary) a).isSome = true := by
      rw [get_tap (M := FinMap)]; exact Option.isSome_iff_ne_none.mpr ha
    have h1 : (Drv.get (Treap.tap c1.1.nary) a).isSome = true := hP1.keys a h0
    rw [get_tap (M := FinMap)] at h1
    exact Option.isSome_iff_ne_none.mp h1
  -- 3. the walk
  have hcovU : ∀ k ∈ asksU (TX s q) (OX s q) b, ∀ x, AskReach (TX s q) (OX s q) k x → ∀ a ∈ (OX s q x).1,
      (Drv.get r.2.1.nary a).isSome = true := fun k hk => hcovK k (List.mem_append_left _ hk)
  have hreachU : ∀ k, k ∈ asksU (TX s q) (OX s q) b → CReach s.long.code b k := fun k hk => by
    obtain ⟨nm', hnm', hkn, -, -⟩ := asksU_mem hk
    exact CReach.one (calls_of_callB hJ.cover hnm' (infoB_sub_callB nm' k hkn))
  have hPE : PU (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1) q.2 (cacheOf (wsccs s q.2).cache) r.2.1
      c1.1 c1.1 := ⟨c1.2, hP1, StepQ.refl _ _ _ _, fun _ h => h⟩
  unfold unaryDone at hdone
  obtain ⟨⟨nex, s1⟩, hrs, hdone⟩ := Option.bind_eq_some_iff.mp hdone
  obtain ⟨⟨⟨o, sub⟩, s2⟩, hkerf, hts⟩ := Option.bind_eq_some_iff.mp hdone
  dsimp only at hkerf hts
  have hrs' : liftS (runLCHR (S := LS) (Map := TM)
      (Drv.envOf (TX s q) (OX s q b).1 (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) (sndOf (TX s q).code) true
      Option.none nm CGoalL.done []) (GenSf.ofGen gen0) = some (nex, s1) := hrs
  obtain ⟨c2, asks, ⟨hRD, hA⟩, hP2, ⟨hG1, hG2⟩, hnk2⟩ :=
    HR m (r.1.map fun e => (e.1, e.2.need)) r.2.1 hC hle0
      (PU (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1) q.2 (cacheOf (wsccs s q.2).cache) r.2.1 c1.1)
      (runLawsM_U _ _ _ _ _) nm hnm
      (fun k g1 cc nd hk hdrop hPc hnd =>
        leafU (lib := libP) (rk := rkOf s.long.code) (sc := q.1) (j := s.jets) (pend := pend)
          (codeN := codeNoun s.jets.flags s.long.code) (callsN := callsNoun s.long)
          (fin := Gen.Drv.st.env Gen.Drv.«s6/compile-scc-in/$».row.f)
          (fun _ => rfl) ef hcl hrk hC.inv hcovU
          (fun k hk c hJc hPc => closeAt hN hS' hscc hkey hBody (hreachU k hk) (b1Ctx_ask hC (hcovU k hk)) c hJc
            (hPc.pb k))
          (leafHitX (StepQ.refl _ _ _) (ccLink_drv libP))
          (leafMissX (ccLink_drv libP) (soLink_drv libP) drvK_dso_den drvK_l2)
          (CacheLe.refl [] r.2.1) hnm hJ1 hmem1
          (fun a ha => by
            obtain ⟨st, -, h2, h3⟩ := hmlN a ha
            rw [h2, h3]; rfl)
          b.toNoun k g1 cc nd hk hdrop hPc hnd)
      c1.1 hPE (nex, s1) hrs'
  obtain ⟨hs2, hPW2, hq2, hgrow2⟩ := hP2
  -- 4. the model reads the Nock's end cache as the end cache of `demandRun`
  have hml2 : ∀ a ∈ (OX s q b).1, ∃ st, Drv.get (cacheOf c2).nary a = some st ∧
      Drv.get (r.1.map fun e => (e.1, e.2.need)) a = some st.need := fun a ha => by
    obtain ⟨st, h1, -, h3⟩ := hmlN a ha
    have h1' : Drv.get (cacheOf c1.1).nary a = some st := by
      show Drv.get (Treap.tap c1.1.nary) a = some st
      rw [get_tap (M := FinMap)]; exact h1
    exact ⟨st, hRD.2.1.1 a st h1', h3⟩
  have h5 : unaryDone (Drv.envOf (TX s q) (OX s q b).1 (r.1.map fun e => (e.1, e.2.need)) [] (cacheOf c2))
      (sndOf (TX s q).code) nm = some sm := by
    have e : runModel true (Drv.envOf (TX s q) (OX s q b).1 (r.1.map fun e => (e.1, e.2.need)) [] (cacheOf c2))
        (sndOf (TX s q).code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := hG1
    unfold unaryDone
    rw [e]
    simp only [Option.bind_some]
    rw [hkerf]
    exact hts
  have h4 : ∀ x, BGen [] (CacheLe []) id needN asks (cacheOf c2) x →
      unaryDone (Drv.envOf (TX s q) (OX s q b).1 (r.1.map fun e => (e.1, e.2.need)) [] x)
        (sndOf (TX s q).code) nm = Option.none := fun x hx => by
    have e : runModel true (Drv.envOf (TX s q) (OX s q b).1 (r.1.map fun e => (e.1, e.2.need)) [] x)
        (sndOf (TX s q).code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = Option.none := hG2 x hx
    unfold unaryDone
    rw [e]
    rfl
  obtain ⟨cn, hDU, hRdn⟩ := demU_of_walk hnm hD1' hRd1' hRD hA hml2 h5 h4
  obtain ⟨-, hbr⟩ := bridgeUX_run (lib := libP) (c := (wsccs s q.2).cache) hJ.scan.invB hJ.cover hJ.callsIn hS'
    hscc hinl hW.whole hd hfm hDU hmX
  have hRd2 : Reads (cacheOf c2) cm := fun k =>
    ⟨((hRdn k).1).trans (hbr k).1, ((hRdn k).2).trans (hbr k).2⟩
  have hmo2 : ∀ a, Treap.get m a = if a ∈ tapKeys q.1 then Treap.get c2.nary a else Option.none := fun a => by
    rw [hmo1 a]
    by_cases ha : a ∈ tapKeys q.1
    · rw [if_pos ha, if_pos ha]
      obtain ⟨st, h1, -, -⟩ := hmlN a (by rw [ef]; exact ha)
      have h1' : Drv.get (cacheOf c1.1).nary a = some st := by
        show Drv.get (Treap.tap c1.1.nary) a = some st
        rw [get_tap (M := FinMap)]; exact h1
      have h2 : Drv.get (Treap.tap c2.nary) a = some st := hRD.2.1.1 a st h1'
      rw [get_tap (M := FinMap)] at h2
      rw [h1, h2]
    · rw [if_neg ha, if_neg ha]
  obtain ⟨em, ec⟩ := armEndU_eq (L := s.long) (j := s.jets) (c := (wsccs s q.2).cache) (c' := c2) (scc := q.1)
    hinl hT hcl hC.inv hle0 hd hcm hs2 hmo2 hRd2 (hq1.trans hq2 hg01 hgrow2)
  -- 5. the Nock
  obtain ⟨e, he⟩ := hbc
  have enm : e.nomm = nm := by
    have h : (Treap.get s.long.code b).map (·.nomm) = some nm := hnm
    rw [he] at h
    exact Option.some.inj h
  have hgot := nock_of_minkR (inl_gotCode_l2 libP s.jets.flags s.long.code b e he (A 0) [])
  rw [enm] at hgot
  have hd1 : s1.g.drop = false := runModel_true_drop_gen0 _ _ nm nex s1 hrs
  have hk := kerf_run s1 (cacheNoun c2) (FinMap.setNoun q.1) (lsX s pend) (A 0) (mapN m) b.toNoun nex hd1 _ hkerf
  have ht := nock_of_minkR (P.t5 b q.1 (CReach.refl b) hkey b m s2.g
    (softFrame s2.soft s2.sofp (cacheNoun c2) (A 0)) (Need.this sub) o sm hts (A 0) [])
  have hr := nock_of_minkR (hnk2 (A 0) [])
  have hsN := nock_of_minkR (hnk1 (A 0) [])
  have fin := cuTrap_drvK b.toNoun (FinMap.setNoun q.1) (codeNoun s.jets.flags s.long.code)
    (C (jetsNoun s.jets pend) (callsNoun s.long)) (cacheNoun (wsccs s q.2).cache) hsN hgot hr hk ht
  subst em
  subst ec
  refine (minkR_of_nock libP (A 0) [] fin).trans ?_
  refine congrArg (fun x => some (Tone.zero x)) ?_
  congr 2
  -- the member map: `unaryArmX` writes the fold of `readMembers` out
  refine congrArg (FinMap.toNoun Straight.toNoun) ?_
  show readMembers (M := FinMap) cm.nary (tapKeys q.1) =
    List.foldl _ (Treap.empty : FinMap Bell (Straight TM)) (tapKeys q.1)
  unfold readMembers
  congr 1
  funext acc x
  dsimp only
  cases Drv.get cm.nary x <;> rfl

/-! ## The cut -/

/-- **THE CUT: the trap of `+compile-unary` from DRV's open callee links and the gate of `+run` at `mono` `&`.** -/
theorem monoTrap_of (HP : NaryPartsAtL) (HR : MonoRunL) : MonoTrapR := by
  intro s hW hN hR b q hq pend _ w hw
  obtain ⟨hS', hscc, hkey, hbc⟩ := mono_sides hN hq hw
  exact monoTrap_at hW hN hR hq pend hw
    (fun U hU hle => HP s hW hN b q hq pend b hscc hkey hbc U hU hle)
    (fun mN ml V hV hle => HR s hW hN hR b q hq pend w hw mN ml V hV hle)

end Formalization.Link

#print axioms Formalization.Link.kerf_run
#print axioms Formalization.Link.monoTrap_at
#print axioms Formalization.Link.monoTrap_of
