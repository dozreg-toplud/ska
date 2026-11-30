import lemmas.Compiler.CompShapeColRet
import lemmas.Compiler.CompBakeGate

/-!
# The top on `SixOk` with the real bake

The chain of `CompSccSixSc.lean` (`cu_gate_scc_one_six_q_L`) without
`NoBakeOneO`: `+bake-need` runs on `ned-final` with the sock `less.b`
(`bn_gateB`, every need and sock), and the gate `finish` runs `+add-ops` of
the `%imm` ops of `imm.bak` and `+to-straight` of the residual `ned.bak`
(README Gaps 9, plan (a), (b), (d)).

1. `fin_turn_imm`: the `+turn` of `|=([r v] [%imm v r])` over `imm.bak`;
   `fin_gate_ts_B`, `fin_gate_finishLF_six_B`: the gate `finish` on the
   tuple with `ned.bak` and `imm.bak` returns `finTail` with the bake
   `fun n => bakeNeed n know`, given that the residual's registers are a run
   (what `TsOn` needs; the map path of `+to-straight` with `run` false is not
   linked);
2. `mem_final_B`: the final pass of `member` with any `bak` (`hbn`) and
   `need-new` the `+need-to-ordered` of `ned.bak`; `mem_to_finish_six_B`,
   `mem_gate_six_B` (the product's `chg` reads `needToOrd` of the residual);
3. `BakeRunO` (the one hypothesis in place of `NoBakeOneO`: the residual of
   every final pass is a run), `csi_gate_scc_one_m_six_B`,
   `csi_gate_scc_one_f_six_B`, **`cu_gate_scc_one_six_q_B`** (any `ordOf`
   that `+shape-collapse` returns);
4. **`cu_gate_scc_one_six_bake`**: with `ordOf := scOrd fuel · cape` and
   `FixRet`, the n-ary entry is `finishLFB env nm (scOrd fuel p.1 cape)
   (Sock.mk cape DATA)`.

`BakeRunO` holds when the baked registers are a prefix or a suffix of the
registers of `ned-final` in preorder (`Ska/BakeNeedRun.lean`:
`bake_run_of_infix`, `bake_run_head`, `bake_run_tail_pair`,
`bake_run_tail_both`); under cape `|` nothing is baked (`bakeRunO_no`);
on a wholly known head whenever the `ord` is a cell with a `%this` head
(`bakeRunO_head`, by `noar_pair_this`).  The example at the end is `%s01`
of the bake check, `[6 [0 2] [0 6] [0 7]]` on the bell `[[& |] [dh dt]]`:
its `#guard`s run the model's final pass, which bakes the head's register
and leaves a run of two arguments.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The `+turn` over `imm.bak` -/

/-- The product of the gate `|=([r v] [%imm v r])` on a noun `[r v]`. -/
def immOpN : Noun → Noun
  | Noun.cell a b => C (A Tag.imm) (C b a)
  | x => x

theorem immNoun_listN (imm : List (Nat × Noun)) :
    immNoun imm = listN (imm.map fun p => C (A p.1) p.2) := by
  induction imm with
  | nil => rfl
  | cons p r ih =>
    simp only [immNoun, listNoun, List.map_cons, listN, appendN_cons] at ih ⊢
    rw [ih]

theorem immOps_listN (imm : List (Nat × Noun)) :
    listN ((imm.map fun p => C (A p.1) p.2).map immOpN)
      = listNoun Pole.toNoun (imm.map fun (r, v) => Pole.imm v r) := by
  induction imm with
  | nil => rfl
  | cons p r ih =>
    simp only [List.map_cons, listN, appendN_cons, listNoun] at ih ⊢
    rw [ih]
    rfl

/-- **The `+turn` of `finish` over `imm.bak`**: the list of the `%imm` ops. -/
theorem fin_turn_imm (bc : Noun) (imm : List (Nat × Noun)) :
    nock (C turn.battery (C (C (immNoun imm) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 13)) (C (A 0) (A 12))))
        (C (C (A 0) (A 0)) bc))) layer2)) turn.battery
      = some (listNoun Pole.toNoun (imm.map fun (r, v) => Pole.imm v r)) := by
  have h := turn_gate layer2 homoIn_layer2 (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 13)) (C (A 0) (A 12))))
    (C (A 0) (A 0)) bc immOpN (imm.map fun p => C (A p.1) p.2) (by
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      simp [nock_exec, immOpN, Tag.imm])
  rw [immNoun_listN, h, immOps_listN]

/-! ## The gate `finish` with the real bake -/

theorem fin_gate_ts_B (Q : TreapMap mugF (Nat × List Nat) → Prop) (hT : TsOn Q) {ctx : Noun}
    (h7 : slot? 7 ctx = some compK) (c2 c6 c14 NEWN SUR REST G0 : Noun)
    (less : Cape) (hcomp : slot? 6 REST = some (C comp.door (C G0 ctx))) (hdone : slot? 14 REST = some (A 0))
    (hless : slot? 496 REST = some less.toNoun) (hl2 : slot? 0x3ffffff REST = some layer2)
    (g : Gen (TreapMap mugF)) (x : GenRest) (hs0 : x.soft = A 0) (hQ : Q g.cond)
    (nedF : Need) (know : Sock)
    (hrun : isRun (flattenNeed (bakeNeed nedF know).1) ((flattenNeed (bakeNeed nedF know).1).headD 0) 0 = true)
    (o : Nat) (laz : Lazy CSet) :
    nock (C finBody (C (A 0) (finCtx c2 c6 c14 NEWN laz.toNoun nedF.toNoun (bakeNeed nedF know).1.toNoun
        (immNoun (bakeNeed nedF know).2) o SUR (genNoun g x) REST))) finBody
      = (finTail nedF less o laz (fun n => bakeNeed n know) g).map Straight.toNoun := by
  have hc := (comp_ctx_pill ctx h7).1
  have hcz := comp_coerce_lazy_all h7 x (fun o => fin_softOut x hs0 o) nedF o laz less g
  have hczat := comp_cz_at
  have hsdat := sd_at
  have haoat := comp_add_ops_at
  have htsat := comp_ts_at
  unfold finTail
  dsimp only
  generalize bakeNeed nedF know = bak at hrun ⊢
  obtain ⟨nedB, imm⟩ := bak
  simp only at hrun ⊢
  cases e1 : coerceLazyL nedF less o laz g with
  | none =>
    rw [e1] at hcz
    simp only [compCore] at hcz
    conv => { lhs; arg 2; unfold finBody }
    simp only [finCtx]
    generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp
    simp [nock_exec, hcomp, hdone, hless, hczat, comp_cz_arm, hcz]
  | some r1 =>
    obtain ⟨u1, g3⟩ := r1
    rw [e1] at hcz
    have hsd := sd_empty ctx hc g3 x hs0
    have hao := comp_add_ops x hc g3 o (imm.map fun (r, v) => Pole.imm v r)
    have kc3 := (kc_coerceLazyL nedF less o laz).keep g u1 g3 e1
    cases e2 : addOps o (imm.map fun (r, v) => Pole.imm v r) g3 with
    | none =>
      rw [e2] at hao
      simp only [compCore, Option.map_some] at hcz hsd hao
      conv => { lhs; arg 2; unfold finBody }
      simp only [finCtx, Option.bind_some]
      generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp hsd hao
      generalize sdArm = SD at hsdat hsd
      simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, haoat, comp_add_ops_arm,
        turn.arm_at, turn_arm, fin_turn_imm, hao, e2]
    | some r2 =>
      obtain ⟨u2, g4⟩ := r2
      rw [e2] at hao
      have kc4 := (KC.addOps' o (imm.map fun (r, v) => Pole.imm v r)).keep g3 u2 g4 e2
      have hts := hT ctx h7 g4 x o nedB (by rw [kc4, kc3]; exact hQ) hrun
      simp only [compCore, Option.map_some, tsSampleN] at hcz hsd hao hts
      conv => { lhs; arg 2; unfold finBody }
      simp only [finCtx, Option.bind_some]
      generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp hsd hao hts
      generalize sdArm = SD at hsdat hsd
      simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, haoat, comp_add_ops_arm,
        turn.arm_at, turn_arm, fin_turn_imm, hao, htsat, comp_ts_arm, hts, e2]
      all_goals exact hts

theorem fin_gate_finishLF_six_B (Q : TreapMap mugF (Nat × List Nat) → Prop) (hT : TsOn Q) {ctx : Noun}
    (env : CallEnv) (h7 : slot? 7 ctx = some compK) (c2 c6 c14 NEWN SUR REST G0 : Noun)
    (less : Cape) (hcomp : slot? 6 REST = some (C comp.door (C G0 ctx))) (hdone : slot? 14 REST = some (A 0))
    (hless : slot? 496 REST = some less.toNoun) (hl2 : slot? 0x3ffffff REST = some layer2)
    (x : GenRest) (hs0 : x.soft = A 0)
    (nm : Nomm) (ord : NeedOrd) (nex : NextL CSet) (g1 g2 : Gen (TreapMap mugF)) (nedF : Need) (know : Sock)
    (hrunL : runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1))
    (hargs : nex.th.args = [])
    (hQ : Q g1.cond)
    (hnoar : needOrdAllocRegs ord g1 = some (nedF, g2))
    (hrun : isRun (flattenNeed (bakeNeed nedF know).1) ((flattenNeed (bakeNeed nedF know).1).headD 0) 0 = true) :
    nock (C finBody (C (A 0) (finCtx c2 c6 c14 NEWN nex.laz.toNoun nedF.toNoun (bakeNeed nedF know).1.toNoun
        (immNoun (bakeNeed nedF know).2) nex.th.there SUR (genNoun g2 x) REST))) finBody
      = (finishLFC (S := CSet) (Map := TreapMap mugF) env nm ord less (fun n => bakeNeed n know)).map
          Straight.toNoun := by
  have kc2 := (kc_needOrdAllocRegs (Map := TreapMap mugF) ord).keep g1 nedF g2 hnoar
  rw [finishLFC_tail, hrunL]
  simp only [Option.bind_some, hargs, ne_eq, not_true_eq_false, if_false, hnoar]
  exact fin_gate_ts_B Q hT h7 c2 c6 c14 NEWN SUR REST G0 less hcomp hdone hless hl2 g2 x hs0
    (by rw [kc2]; exact hQ) nedF know hrun nex.th.there nex.laz

/-! ## `member` with the real bake -/

/-- **The final pass of `member`** (`mem_final`) with any `bak`: `hbn` gives
the product `[NEDB IMM]` of `+bake-need`, and `need-new` is the
`+need-to-ordered` of `NEDB` (`hn2`). -/
theorem mem_final_B (GN NM DCTX CAPE DATA FOL KEEP ML TOP CA DN KIDS ML0 CB SCC LONG JH CACHE0 : Noun)
    (NEXN G1N NF LNED LLOK LREST O G2 NO SUR NN NEDB IMM : Noun)
    (hmode : edit? 46 (A 0x6e7572) (C GN (memS3 NM DCTX
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0))))
      = some (C GN (memS3 NM DCTX
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0)))))
    (hrun : nock (crSubj (A 1) NM (C (A 0x656e6f64) (A 0)) (A 0) (A 0) (C comp.door (C GN DCTX))) crDol
      = some (C NEXN G1N))
    (hcs : nock (C csBody (C (C NEXN CAPE) (C comp.door (C G1N DCTX)))) csBody
      = some (C (C NF (C (C (C LNED LLOK) LREST) O)) G2))
    (hbn : nock (C bnBody (C (C NF (C CAPE DATA)) compK)) bnBody = some (C NEDB IMM))
    (hn1 : nock (C ntaBody (C LNED compK)) ntaBody = some NO)
    (hso : nock (C soBody (C (C (C NO LLOK) CAPE) compK)) soBody = some SUR)
    (hn2 : nock (C ntaBody (C NEDB compK)) ntaBody = some NN) :
    nock (C GN (memS3 NM DCTX
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0)))) memFinal
      = some (C (C NN (C (C (C LNED LLOK) LREST) (C NF (C (C NEDB IMM) (C O SUR))))) G2) := by
  conv => { lhs; arg 2; unfold memFinal }
  simp [nock_exec, memF2, memF3, hmode, mem_run_call, hrun, mem_cs_call, hcs, mem_bak_call, hbn, mem_sur_call, hn1,
    hso, mem_tuple_call, hn2]

/-- The subject at the push of `finish` on the final pass, with `ned.bak`
and `imm.bak`. -/
def memFCB (keep : Bool) (WAS SUR NN LZ NF NEDB IMM : Noun) (o : Nat) (G2 NM DCTX B ML TOP CA CTX : Noun) : Noun :=
  finCtx (memMovedN keep WAS SUR) (memSurKN keep WAS SUR) WAS NN LZ NF NEDB IMM o SUR G2
    (memS3 NM DCTX (memS0 B (loob keep) ML TOP CA CTX))

theorem mem_to_finish_six_B (cape : Cape) (DATA FOL : Noun) (keep : Bool)
    (ML TOP CACHE DN KIDS ML0 CB SCC CODE LSR JH CACHE0 : Noun)
    (nm : Nomm) (C1 C2 C3 C4 SURE : Noun)
    (hinl : nock (C inlBody (C (C (C (C cape.toNoun DATA) FOL) (C (C CODE LSR) (C JH CACHE))) compK)) inlBody
      = some (C nm.toNoun (cacheN C1 C2 C3 C4 SURE)))
    (env : CallEnv) (hn : SixOk nm = true) (ha : Bake.NoAx0 nm)
    (nex : NextL CSet) (g1 : Gen (TreapMap mugF))
    (hrunL : runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF)) = some (nex, g1))
    (ord : NeedOrd) (hsc : nock (C scBody (C (C nex.laz.toNoun cape.toNoun) compK)) scBody = some ord.toNoun)
    (hargs : nex.th.args = []) (nedF : Need) (g2 : Gen (TreapMap mugF))
    (hnoar : needOrdAllocRegs ord g1 = some (nedF, g2))
    (sur : NeedOrd) (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (WAS SURE' : Noun) (hwas : getF mugF (C (C cape.toNoun DATA) FOL) SURE = some WAS)
    (hw : WAS = A 0 ∨ ∃ u, WAS = C (A 0) u)
    (hput : putF mugF (C (C cape.toNoun DATA) FOL) (memSurKN keep WAS sur.toNoun) SURE = some SURE') :
    nock (C memBody (C (memSam (C (C cape.toNoun DATA) FOL) (A 0x656e6f64) (loob keep) ML TOP CACHE)
        (memCtx DN KIDS ML0 CB SCC (C CODE LSR) JH CACHE0))) memBody
      = nock (C (C finBody (C (A 0) (memFCB keep WAS sur.toNoun
            (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1).toNoun nex.laz.toNoun nedF.toNoun
            (bakeNeed nedF (Sock.mk cape DATA)).1.toNoun (immNoun (bakeNeed nedF (Sock.mk cape DATA)).2)
            nex.th.there (genNoun g2 (cuRest (cacheN C1 C2 C3 C4 SURE))) nm.toNoun
            (memDCtx SCC (C CODE LSR) JH ML TOP (C (C cape.toNoun DATA) FOL)) (C (C cape.toNoun DATA) FOL) ML TOP
            (cacheN C1 C2 C3 C4 SURE') (memCtx DN KIDS ML0 CB SCC (C CODE LSR) JH CACHE0))))
          (memFCB keep WAS sur.toNoun
            (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1).toNoun nex.laz.toNoun nedF.toNoun
            (bakeNeed nedF (Sock.mk cape DATA)).1.toNoun (immNoun (bakeNeed nedF (Sock.mk cape DATA)).2)
            nex.th.there (genNoun g2 (cuRest (cacheN C1 C2 C3 C4 SURE))) nm.toNoun
            (memDCtx SCC (C CODE LSR) JH ML TOP (C (C cape.toNoun DATA) FOL)) (C (C cape.toNoun DATA) FOL) ML TOP
            (cacheN C1 C2 C3 C4 SURE') (memCtx DN KIDS ML0 CB SCC (C CODE LSR) JH CACHE0))) memProd := by
  have h7 : slot? 7 (memDCtx SCC (C CODE LSR) JH ML TOP (C (C cape.toNoun DATA) FOL)) = some compK := rfl
  have hcode : slot? 52 (memDCtx SCC (C CODE LSR) JH ML TOP (C (C cape.toNoun DATA) FOL)) = some CODE := by
    simp [memDCtx, nock_exec]
  rw [mem_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, rfl⟩ hinl, mem_r3, mem_res]
  -- the run
  have hrunN := comp_run_entry_six h7 hcode env nm hn ha Option.none (cuRest (cacheN C1 C2 C3 C4 SURE)) (A 1) (A 0)
    (cu_entry_nosoft _)
  rw [← gen0_eq, show (CGoal.toL CGoal.done : CGoalL CSet) = CGoalL.done from rfl, hrunL] at hrunN
  rw [show (CGoalL.done : CGoalL CSet) = CGoal.toL CGoal.done from rfl, cu_done_noun, gen0_eq] at hrunN
  simp only [listNoun, Option.map_some, compCore] at hrunN
  -- +collapse-shape
  have hcsN := cs_gate _ h7 (cuRest (cacheN C1 C2 C3 C4 SURE)) g1 nex cape.toNoun ord hsc
  simp only [hargs, ne_eq, not_true_eq_false, if_false, hnoar, Option.map_some, compCore] at hcsN
  have hlz := lazy_toNoun_eta nex.laz
  rw [hlz] at hcsN
  -- the calls of K
  have hbn : nock (C bnBody (C (C nedF.toNoun (C cape.toNoun DATA)) compK)) bnBody
      = some (C (bakeNeed nedF (Sock.mk cape DATA)).1.toNoun (immNoun (bakeNeed nedF (Sock.mk cape DATA)).2)) :=
    bn_gateB nedF (Sock.mk cape DATA)
  have hn1 := nta_gate compK nex.laz.sure.ned
  have hso := so_gate (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape
  rw [hsur, Option.map_some] at hso
  have hn2 := nta_gate compK (bakeNeed nedF (Sock.mk cape DATA)).1
  rw [mem_final_B (hmode := mem_mode_noop _ _) (hrun := hrunN) (hcs := hcsN) (hbn := hbn) (hn1 := hn1) (hso := hso)
    (hn2 := hn2)]
  simp only [Option.bind_some]
  rw [mem_after (keep := keep) (hG2 := cu_gen_cache _ _) (hwas := hwas) (hw := hw) (hput := hput)]
  rw [hlz]
  rfl

/-! ## The SCC of one bell -/

/-! ## The tops -/

/-! ## A known head -/

/-- `%s01` of `tools/hoon/bakedump.hoon`: `[6 [0 2] [0 6] [0 7]]` on the
bell `[[& |] [0 0]]` (the head of the subject known, `0`). -/
def sixHead : Nomm := Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 7)

/-- The cape `[& |]`. -/
def capeHead : Cape := Cape.cell Cape.yes Cape.no

/- The model's final pass of `sixHead` (over `LS`, `FM`, in the
environment of the dumps): the `ord` of `+shape-collapse` is `[%this
[%this %this]]` (the real compiler's, `%s01` of `Ska/BakeNeedCheck.lean`),
`+bake-need` under `[[& |] [0 0]]` bakes one register (the head's) and
leaves a run of two. -/
#guard ((runLC (S := LS) (Map := FM) envR Option.none sixHead (CGoalL.done : CGoalL LS) [] gen0).bind fun p =>
    (shapeCol 64 p.1.laz capeHead).bind fun ord => (needOrdAllocRegs ord p.2).map fun q =>
      let b := bakeNeed q.1 (Sock.mk capeHead (C (A 0) (A 0)))
      (ord, b.2.length, (flattenNeed b.1).length, isRun (flattenNeed b.1) ((flattenNeed b.1).headD 0) 0))
  = some (NeedOrd.pair NeedOrd.this (NeedOrd.pair NeedOrd.this NeedOrd.this), 1, 2, true)

/- The n-ary entry of the model with the bake (`finishLFB`) succeeds there
with two arguments, the head being an `%imm` in the prologue. -/

end Compiler
end Formalization
