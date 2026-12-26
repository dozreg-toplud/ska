import proofs.Total.MeanGraph
import proofs.Total.MeanOpen
import proofs.Total.MeanColdReg
import proofs.Total.SoftFlagReg
import proofs.Total.SoftStepTail
import proofs.Total.NedPar
import proofs.Total.CensusR
import proofs.Sound.Run.RunNedPar
import proofs.Total.SoftStepTries

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# One `softEmit` of a deferred `%mean` with tries

`softStep_mean`: the step `SoftStepTriesK` (`SoftStepCases.lean`) for an open call of kind 2 (a deferred `%mean`)
whose cuts hand on a cell.  `+soft-emit` takes the flag path there (`softEmitMean`, `softFlag`): the join block,
`fail0` and the walks, the chain of the tries between the head block and the block of the bond, `last` and the
epilogue test the flag.

The proof is an assembly, as `softStep_tail` (`SoftStepTail.lean`):

* `softEmit_tries` opens `softEmit` up to `+soft-cons`, `mean_open` (`MeanOpen.lean`) opens the rest;
* `softStep_cut` gives `MidN` of the state behind the cuts;
* `meanCold_reg` and `softFlagLoop_reg` give the new blocks as two `Reg`;
* the data `MD` and the local facts `MeanCx` (`MeanGraph.lean`) are filled from the state; `MeanCx.view` gives the
  path clauses of the view behind, `MeanCx.reach` the clause `psrc`;
* the local clauses of `MidN` are proved block by block.

The step reads two facts on the need of a deferred `%mean`, `NedPar` and `NedReq` (stated in
`NedPar.lean`, proved as `nedPar`, `nedReq` in `proofs/Sound/Run/RunNedPar.lean`): `softStepTries2 : SoftStepTries2`,
`softMid_of_ned : SoftPre → SoftMid`, `finishOpt_of_ned : CoerceMid → SoftPre → FinishOpt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

-- `needRoot_mem` (the root of a need is one of its registers) is in `proofs/Sound/Run/RunNedPar.lean`.

theorem nodup_flatMap_reverse {α β : Type} (l : List α) (f : α → List β) (h : (l.flatMap f).Nodup) :
    (l.reverse.flatMap f).Nodup :=
  ((List.reverse_perm l).flatMap_right f).nodup_iff.2 h

/-- A destination of an op owed behind the step is in the need of a request of another open call. -/
theorem reqOps_del_dst {sf : TM SoftCall} (hinj : HeadInj sf) {o : Nat} {e : SoftCall}
    (he : HoonMap.get sf o = some e) {k d : Nat}
    (hd : d ∈ (reqOps (HoonMap.del sf o) k).filterMap aliasDst) :
    ∃ o' c', HoonMap.get sf o' = some c' ∧ o' ≠ o ∧ ∃ q ∈ c'.req, d ∈ flattenNeed q.2.1 := by
  rw [reqOps_del hinj he] at hd
  by_cases hk : k = e.head
  · rw [ite_eq_left hk] at hd
    cases hd
  · rw [ite_eq_right hk] at hd
    by_cases hex : ∃ y e', HoonMap.get sf y = some e' ∧ e'.head = k
    · obtain ⟨y, e', hy, rfl⟩ := hex
      rw [reqOps_some hinj hy, reqOne_dsts] at hd
      obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hd
      refine ⟨y, e', hy, fun h => ?_, q, hq, hx⟩
      rw [h, he] at hy
      cases hy
      exact hk rfl
    · rw [reqOps_none (fun x e' hx hh => hex ⟨x, e', hx, hh⟩)] at hd
      cases hd

theorem hop0_regs {t x : Nat} : x ∉ finRegs (Termin.hop (jmp0 t)) := by simp [finRegs, jmpRegs, jmp0]

theorem hopN_regs {t x : Nat} : x ∉ finRegs (Termin.hop ⟨[Option.none], t⟩) := by simp [finRegs, jmpRegs]

theorem defs_nil0 {fin : Termin} {r : Nat} : r ∉ blockDefs ⟨[], [], fin⟩ := by simp [blockDefs]

theorem defs_one0 {op : Pole} (h : aliasDst op = none) {fin : Termin} {r : Nat} :
    r ∉ blockDefs ⟨[], [op], fin⟩ := by
  simp [blockDefs, h]

theorem brz0_args {f a b : Nat} {j : Jmp} (h : j ∈ getJmps (Termin.brz f (jmp0 a) (jmp0 b))) : j.args = [] := by
  rcases brz_jmps h with c | c <;> subst c <;> rfl

theorem defs_sub_regs (b : Blob) (r : Nat) (hr : r ∈ blockDefs b) :
    r ∈ b.par ++ (b.body.flatMap poleRegs ++ finRegs b.fin) := by
  have hr : r ∈ b.par ++ b.body.filterMap aliasDst := hr
  rcases List.mem_append.1 hr with c | c
  · exact List.mem_append_left _ c
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, aliasDst_regs hd⟩))

set_option maxHeartbeats 25600000 in
/-- **One `softEmit` of a deferred `%mean` with tries** (see the head of the file). -/
theorem softStep_mean {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hNP : NedPar) (hNR : NedReq)
    (hA : AllOK need s) (he : HoonMap.get s.soft o = some e) (hk : e.kin = 2)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Comp.Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ [])
    (hterm : TermL s.g.blocks s.g.bo) (hst : StartOK s o e (jmp0 ent))
    {epil : Nat} {body : Noun} (K2 : K2OK s o e epil body)
    (hM : MidN s.g ent giv (reqOps s.soft)) (hE : softEmit o e s.g = some ((), g')) :
    MidN g' ent giv (reqOps (HoonMap.del s.soft o)) ∧
      ∀ N0, N0 ≤ s.g.re → CallLt N0 e → ∃ Rm, Census s.g g' N0 Rm := by
  have hok := hA.ok
  have hinj := headInj_of hA
  have hC := hA.call o e he
  have hR := hC.req
  have sh := hok.dom.shape o e he
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  obtain ⟨bH, wal, kon, rub, g2, hbH, hpH, hfH, hbL, hcons, hrest⟩ := softEmit_tries hok he hR hE hax hc hnt
  obtain ⟨bO, hbO, hpO, hfO⟩ := sh.bond
  obtain ⟨pO, bodyO, fO⟩ := bO
  simp only at hpO hfO
  subst hpO
  subst hfO
  have hpl := sh.plain2x hk epil body K2.aux
  obtain ⟨hpos1, hpos2, hpos3⟩ := sh.pos
  have hlH := (hok.lab _ _ hbH).1
  have hlO := (hok.lab _ _ hbO).1
  have hlL := (hok.lab _ _ hbL).1
  have hlP := (hok.lab _ _ hpl).1
  have h0L := (hterm.lab _ _ hbL).1
  have h0P := (hterm.lab _ _ hpl).1
  have hh0 : e.head ≠ 0 := by omega
  have ho0 : o ≠ 0 := by omega
  have hl0 : e.last ≠ 0 := by omega
  have hp0 : e.plain ≠ 0 := by omega
  -- stage A: the cuts
  obtain ⟨gA, preA, hgA, hpreAe, hMA, hAV⟩ : ∃ (gA : Comp.Gen TM) (preA : Nat → List Pole),
      gA = { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ∧
      preA = preCut s.soft e.head (tryOps (softTriesP topsC)) ∧
      MidN gA ent giv preA ∧
      (e.head ≠ 0 → GFrom (midView gA ent giv preA) 0 e.head → ∀ q ∈ e.req,
        unproxy s.g.cond q.1 ∈ (bH.body.map (renPole (unproxy s.g.cond))).filterMap aliasDst ∨
        avOf (midView gA ent giv preA) 0 e.head (unproxy s.g.cond q.1)) :=
    ⟨_, _, rfl, rfl, softStep_cut hA he hc hbH hM⟩
  obtain ⟨⟨gotF, CS⟩, hle, hg1⟩ := softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
    e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
    (by simpa using hR.nodup)
    (fun x hx => by
      rw [List.nil_append] at hx
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
    (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
      hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc
  have hle : s.g.re ≤ g1.re := hle
  have hg1 : g1 = { s.g with re := g1.re } := hg1
  have hbl : g1.blocks = s.g.blocks := by have := congrArg Comp.Gen.blocks hg1; exact this
  have hcd : g1.cond = s.g.cond := by have := congrArg Comp.Gen.cond hg1; exact this
  have hdr : g1.drop = false := by have := congrArg Comp.Gen.drop hg1; exact this.trans hM.live
  have hbo1 : g1.bo = s.g.bo := by have := congrArg Comp.Gen.bo hg1; exact this
  have hNmem : ∀ {x : Nat}, x ∈ ([] : List Nat) ++ (e.req.reverse.flatMap fun q => flattenNeed q.2.1) ↔
      ∃ q ∈ e.req, x ∈ flattenNeed q.2.1 := by
    intro x
    rw [List.nil_append, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.1 hq, hx⟩
    · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.2 hq, hx⟩
  obtain ⟨dtnd, dtmv⟩ := tries_static topsC CS.topnd
  have dtN : ∀ r ∈ (softTriesP topsC).flatMap (fun t => flattenNeed t.2.2), ∃ q ∈ e.req, r ∈ flattenNeed q.2.1 := by
    intro r hr
    obtain ⟨t', ht', hx⟩ := List.mem_flatMap.1 hr
    obtain ⟨t, ht, _, hsub⟩ := tries_mem ht'
    exact hNmem.1 (CS.topr t ht r (hsub r hx)).1
  have dtlt : ∀ r ∈ (softTriesP topsC).flatMap (fun t => flattenNeed t.2.2), r < s.g.re := by
    intro r hr
    obtain ⟨q, hq, hx⟩ := dtN r hr
    exact (hsreq q hq).2 r hx
  have dtfix : ∀ r ∈ (softTriesP topsC).flatMap (fun t => flattenNeed t.2.2), unproxy s.g.cond r = r := by
    intro r hr
    obtain ⟨q, hq, hx⟩ := dtN r hr
    exact unproxy_fix (hR.nprox q hq r hx)
  have htsrc : ∀ t ∈ topsC, t.2.1 < g1.re := by
    intro t ht
    rcases CS.tsrc t ht with ⟨q, hq, e'⟩ | ⟨c, _⟩
    · rw [e']
      have := (hsreq q hq).1
      omega
    · rcases CS.dst _ c with c' | c'
      · obtain ⟨q, hq, hx⟩ := hNmem.1 c'
        have := (hsreq q hq).2 _ hx
        omega
      · exact c'.2
  have hult : ∀ x, x < g1.re → unproxy s.g.cond x < g1.re := by
    intro x hx
    by_cases hlt : x < s.g.re
    · have := unproxy_lt hM.regs.2.2 hlt
      omega
    · rw [unproxy_ge hok (by omega)]
      exact hx
  have hcN : ∀ r, s.g.re ≤ r → HoonMap.get s.g.cond r = none := by
    intro r hr
    cases hcn : HoonMap.get s.g.cond r with
    | none => rfl
    | some v =>
      have := (hM.regs.2.2 r v hcn).1
      omega
  -- the state behind the cuts
  have hAb : ∀ k, HoonMap.get gA.blocks k =
      if k = e.head then some (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)
      else HoonMap.get s.g.blocks k := by
    intro k
    rw [hgA]
    show HoonMap.get (HoonMap.put g1.blocks e.head _) k = _
    rw [HoonMap.get_put, hbl]
  have hAc : gA.cond = s.g.cond := by rw [hgA]; exact hcd
  have hAr : gA.re = g1.re := by rw [hgA]
  have holdA : ∀ k b, HoonMap.get gA.blocks k = some b →
      ∃ b0, HoonMap.get s.g.blocks k = some b0 ∧ b0.fin = b.fin ∧ b0.par = b.par := by
    intro k b hb
    rw [hAb] at hb
    split at hb
    · rename_i hk'
      cases hb
      exact ⟨bH, by rw [hk']; exact hbH, rfl, hpH⟩
    · exact ⟨b, hb, rfl, rfl⟩
  -- the ops owed
  have hreq0 : ∀ k ∈ ownL o e, k ≠ e.head → reqOps s.soft k = [] := by
    intro k hk' hne
    refine reqOps_none fun x e' hx hh => ?_
    by_cases hxo : x = o
    · rw [hxo, he] at hx
      cases hx
      exact hne hh.symm
    · exact hA.ex.disj x e' o e hx he hxo e'.head (by simp [ownL]) (by rw [hh]; exact hk')
  have hreqhi : ∀ k, s.g.bo ≤ k → reqOps s.soft k = [] := by
    intro k hk'
    refine reqOps_none fun x e' hx hh => ?_
    have := hA.ex.lt x e' hx e'.head (by simp [ownL])
    omega
  have hpreA_h : preA e.head = tryOps (softTriesP topsC) := by rw [hpreAe]; exact preCut_head _ _ _
  have hpreA_ne : ∀ k, k ≠ e.head → preA k = reqOps s.soft k := by
    intro k hk'
    rw [hpreAe]
    exact preCut_ne _ _ hk'
  have hpre' : ∀ k, reqOps (HoonMap.del s.soft o) k = if k = e.head then [] else reqOps s.soft k :=
    reqOps_del hinj he
  have hpreAlt : ∀ k, ∀ op ∈ preA k, ∀ x ∈ poleRegs op, x < gA.re := by
    intro k op hop x hx
    rw [hAr]
    by_cases hkh : k = e.head
    · rw [hkh, hpreA_h] at hop
      rcases tryOps_regs hop hx with ⟨t', ht', e1⟩ | c
      · obtain ⟨t, ht, e2, _⟩ := tries_mem ht'
        rw [e1, e2]
        exact htsrc t ht
      · have := dtlt x c
        omega
    · rw [hpreA_ne k hkh] at hop
      have := reqOps_lt hok hinj k op hop x hx
      omega
  have DS : ∀ k' d, d ∈ (preA k').filterMap aliasDst → ∃ k'', d ∈ (reqOps s.soft k'').filterMap aliasDst := by
    intro k' d hd
    by_cases hkh : k' = e.head
    · rw [hkh, hpreA_h, tryOps_dsts] at hd
      obtain ⟨q, hq, hx⟩ := dtN d hd
      exact ⟨e.head, by rw [reqOps_some hinj he, reqOne_dsts]; exact List.mem_flatMap.2 ⟨q, hq, hx⟩⟩
    · rw [hpreA_ne k' hkh] at hd
      exact ⟨k', hd⟩
  have dlt : ∀ k'' d, d ∈ (reqOps s.soft k'').filterMap aliasDst → d < s.g.re := by
    intro k'' d hd
    obtain ⟨op2, hop2, hd2⟩ := List.mem_filterMap.1 hd
    exact reqOps_lt hok hinj k'' op2 hop2 d (aliasDst_regs hd2)
  -- `+soft-cons`
  have hcons' : softConsM ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 (softKno e) g1 =
      some ((wal, kon, rub), g2) := hcons
  have htomS : ∀ p ∈ (topsC.map fun t => (t.1, t.2.1)).reverse, ∃ t ∈ topsC, p.2 = t.2.1 := by
    intro p hp
    obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact ⟨t, ht, by rw [← e1]⟩
  have htomlt : ∀ p ∈ (topsC.map fun t => (t.1, t.2.1)).reverse, p.2 < g1.re := by
    intro p hp
    obtain ⟨t, ht, e1⟩ := htomS p hp
    rw [e1]
    exact htsrc t ht
  have hnedlt : ∀ r ∈ flattenNeed e.ned, r < g1.re := fun r hr =>
    Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hle
  obtain ⟨⟨h2bo, h2bl, h2cd, h2dr⟩, h2re, hwalS, hwnd, hknd, hkw, hkd, hK, hrubS⟩ :=
    softCons_cold _ e.ned 1 (softKno e) g1 g2 wal kon rub hcons' hnedlt htomlt
  obtain ⟨_, hrublt, hkonlt⟩ := softConsM_static _ _ _ _ _ _ _ _ _ hcons' hnedlt htomlt
  have hL : g2.bo = s.g.bo := by rw [h2bo, hbo1]
  have hd2 : g2.drop = false := by rw [h2dr]; exact hdr
  have hlab2 : ∀ k b, HoonMap.get g2.blocks k = some b → k < g2.bo := by
    intro k b hb
    rw [h2bl, hbl] at hb
    rw [hL]
    exact (hok.lab k b hb).1
  have hbO2 : HoonMap.get g2.blocks o = some ⟨[], bodyO, Termin.hop (jmp0 e.last)⟩ := by
    rw [h2bl, hbl]
    exact hbO
  -- the rest of `+soft-emit`
  obtain ⟨hfyO, hcover, _⟩ := hC.tries axs opsC topsC g1 hax hc hnt
  have hent : ent ≠ o ∧ ent ≠ e.last := ⟨hst.bond, hst.last⟩
  have hdomS := hst.dom hk epil body K2.aux
  have hepl : epil < e.plain := by
    obtain ⟨ep', body', ha', hlt⟩ := sh.aux2 hk
    have h1 : (ep', body') = (epil, body) := Option.some.inj (ha'.symm.trans K2.aux)
    have h2 : ep' = epil := congrArg Prod.fst h1
    omega
  have hclosedS : ∀ x b j, HoonMap.get s.g.blocks x = some b → j ∈ getJmps b.fin → j.there < g2.bo := by
    intro x b j hb hj
    rw [hL]
    exact (hok.lab x b hb).2 j.there (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
  have hposS : ∀ x b0 j0, HoonMap.get s.g.blocks x = some b0 → j0 ∈ getJmps b0.fin → j0.there ≠ 0 := by
    intro x b0 j0 hb0 hj0 h0
    have h1 := (hterm.fin x b0 hb0).tgt j0.there
      (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j0, hj0, rfl⟩)
    cases hb : HoonMap.get s.g.blocks j0.there with
    | none =>
      rw [hb] at h1
      simp at h1
    | some bt =>
      have := (hterm.lab _ _ hb).1
      omega
  have houtlt : e.out < g2.bo := hclosedS e.plain _ (jmp0 e.out) hpl (hop_mem_jmps _)
  have hout0 : e.out ≠ 0 := hposS e.plain _ (jmp0 e.out) hpl (hop_mem_jmps _)
  -- the rest of `+soft-emit`: the flag path
  obtain ⟨gj, gf, fail, gW, pla, gP, first, f, gL, gF, epi, hgj, hgf, hw1, hplaW, hplaP, hplaF, hgP, hloop, hgF,
    hepiF, hepiP, hepiFin, hepiB, hg'⟩ := mean_open hk hd2 K2.aux hrest
  -- the join block
  have hjbo : gj.bo = g2.bo + 1 := by rw [hgj]
  have hjre : gj.re = g2.re + 1 := by rw [hgj]
  have hjdr : gj.drop = false := by rw [hgj]; exact hd2
  have hjcd : gj.cond = g2.cond := by rw [hgj]
  have hjbl : ∀ k, HoonMap.get gj.blocks k =
      if k = g2.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩ else HoonMap.get g2.blocks k := by
    intro k
    rw [hgj]
    exact HoonMap.get_put _ _ _ _
  have hjlab : Lab gj := by
    intro x b hb
    rw [hjbl] at hb
    rw [hjbo]
    by_cases hx : x = g2.bo
    · omega
    · rw [ite_eq_right hx] at hb
      have := hlab2 x b hb
      omega
  have hf0 : (emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], g2.bo⟩⟩ : CM TM Nat) gj =
      some (g2.bo + 1, gf) := by
    rw [emit_eqL hjdr, hjbo, hgf]
  -- the cold blocks
  obtain ⟨hfail1, hfailN, hfailP, hWf0, lo3, R3, hc3exit, hc3arg⟩ := meanCold_reg (B := g1.re) (N := g2.bo)
    (M := g2.re)
    (Sx := fun r => (∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r)
    (Sa := fun r => ∃ t ∈ topsC, r = t.2.1)
    hjlab hjbo hjdr (by rw [hjre]; exact Nat.lt_succ_self _) h2re
    (fun b2 hb2 => by
      rw [hjbl, ite_eq_left rfl] at hb2
      cases hb2
      rfl)
    hf0 hw1
    (fun w hw => by
      obtain ⟨⟨p, hp, e1⟩, hn, hge, hlt⟩ := hwalS w hw
      obtain ⟨t, ht, e2⟩ := htomS p hp
      have := htsrc t ht
      exact ⟨by rw [e1, e2]; omega, hlt, hge, hn, Or.inl ⟨t, ht, by rw [e1, e2]⟩, ⟨t, ht, by rw [e1, e2]⟩⟩)
    hwnd hknd hkd hkw hkonlt
    (KonOK.mono (fun x hx => by
      rcases hx with ⟨p, hp, e1⟩ | c | c
      · obtain ⟨t, ht, e2⟩ := htomS p hp
        exact Or.inl (Or.inl ⟨t, ht, by rw [e1, e2]⟩)
      · exact Or.inl (Or.inr c)
      · exact Or.inr c) hK)
    (by
      rcases hrubS with (⟨p, hp, e1⟩ | c | c) | c
      · obtain ⟨t, ht, e2⟩ := htomS p hp
        exact Or.inl (Or.inl ⟨t, ht, by rw [e1, e2]⟩)
      · exact Or.inl (Or.inr c)
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr c))
    hrublt
  have hrubC := softCons_rub _ e.ned 1 (softKno e) g1 g2 wal kon rub hcons'
  have hdW : gW.drop = false := by rw [R3.drop]; exact hjdr
  have hWcd : gW.cond = s.g.cond := by rw [R3.cond, hjcd, h2cd, hcd]
  have hWre : g2.re + 1 ≤ gW.re := by have := R3.re; omega
  have hgWb : ∀ x, x < g2.bo + 1 → HoonMap.get gW.blocks x =
      if x = g2.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩ else HoonMap.get s.g.blocks x := by
    intro x hx
    rw [R3.keep x (by rw [hjbo]; exact hx), hjbl, h2bl, hbl]
  have hplaE : pla = ⟨[], [Pole.hmp e.b (flattenNeed e.ned) body], Termin.hop (jmp0 e.out)⟩ := by
    have h := hplaW
    rw [hgWb e.plain (by omega), ite_eq_right (by omega), hpl] at h
    exact (Option.some.inj h).symm
  subst hplaE
  have hgP' := hgP hdW
  have hPre : gP.re = gW.re := by rw [hgP']
  have hPbl : ∀ k, HoonMap.get gP.blocks k =
      if k = e.plain then
        some ⟨[], [Pole.hmp e.b (flattenNeed e.ned) body], Termin.hop ⟨[Option.none], g2.bo⟩⟩
      else HoonMap.get gW.blocks k := by
    intro k
    rw [hgP']
    exact HoonMap.get_put _ _ _ _
  -- the chain of the tries
  obtain ⟨gp, hgp⟩ : ∃ gp : Comp.Gen TM, gp = { gP with re := gW.re + 1 + (softTriesP topsC).length } :=
    ⟨_, rfl⟩
  have hloop' : (softFlagLoop gW.re (softTriesP topsC).reverse
      (List.range' (gW.re + 1) (softTriesP topsC).length).reverse o : CM TM (Nat × Nat)) gp =
        some ((first, f), gL) := by
    rw [hgp, ← hPre]
    exact hloop
  have hpbo : gp.bo = gW.bo := by rw [hgp, hgP']
  have hpre : gp.re = gW.re + 1 + (softTriesP topsC).length := by rw [hgp]
  have hpcd : gp.cond = gW.cond := by rw [hgp, hgP']
  have hpdr : gp.drop = false := by rw [hgp, hgP']; exact hdW
  have hgpb : ∀ k, HoonMap.get gp.blocks k =
      if k = e.plain then
        some ⟨[], [Pole.hmp e.b (flattenNeed e.ned) body], Termin.hop ⟨[Option.none], g2.bo⟩⟩
      else HoonMap.get gW.blocks k := by
    intro k
    rw [hgp]
    exact hPbl k
  have hWbo : g2.bo + 1 ≤ gW.bo := by have := R3.bo; omega
  have hplab : Lab gp := by
    intro x b hb
    rw [hgpb] at hb
    rw [hpbo]
    by_cases hx : x = e.plain
    · omega
    · rw [ite_eq_right hx] at hb
      exact R3.lab x b hb
  obtain ⟨hLre, hLne, lo2, Tm, R2, E2, E3, E4, E5, E6, E7, T1, T2, T3⟩ :=
    softFlagLoop_reg gW.re gp.bo s.g.re (softTriesP topsC).reverse
      (List.range' (gW.re + 1) (softTriesP topsC).length).reverse o gp (first, f) gL hloop' hpdr hplab
      (by rw [hpbo]; omega) (Nat.le_refl _) (by simp)
      (nodup_flatMap_reverse _ _ dtnd)
      (fun x hx => by
        obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hx
        exact dtlt x (List.mem_flatMap.2 ⟨t, List.mem_reverse.1 ht, hxt⟩))
      (by rw [hpre]; omega)
      ((List.reverse_perm _).nodup_iff.2 List.nodup_range')
      (fun x hx => by
        have := List.mem_range'_1.1 (List.mem_reverse.1 hx)
        rw [hpre]
        omega)
      (by rw [hpre]; omega)
      (fun t ht => by
        obtain ⟨t0, ht0, e2, _⟩ := tries_mem (List.mem_reverse.1 ht)
        have := htsrc t0 ht0
        rw [e2, hpre]
        omega)
      (fun t ht => tries_pair (List.mem_reverse.1 ht))
      (fun b2 hb2 => by
        rw [hgpb, ite_eq_right (by omega), hgWb o (by omega), ite_eq_right (by omega), hbO] at hb2
        cases hb2
        rfl)
  obtain ⟨hfirst1, hfirst2, hfirstP, fl, fla, hFe, hffl⟩ :=
    hLne (fun h => hnt (List.reverse_eq_nil_iff.1 h))
  have hfirst1 : first + 1 = gL.bo := hfirst1
  have hfirstP : ∀ b, HoonMap.get gL.blocks first = some b → b.par = [] := hfirstP
  have hffl : f = fl := hffl
  have hFlt : ∀ x ∈ (List.range' (gW.re + 1) (softTriesP topsC).length).reverse, gW.re < x ∧ x < gp.re := by
    intro x hx
    have := List.mem_range'_1.1 (List.mem_reverse.1 hx)
    rw [hpre]
    omega
  have hfF : f ∈ (List.range' (gW.re + 1) (softTriesP topsC).length).reverse := by
    rw [hFe, hffl]
    exact List.mem_cons_self
  have hfre := hFlt f hfF
  have he2 : ∃ pn, HoonMap.get gL.blocks gp.bo = some ⟨pn ++ [f], [], Termin.hop (jmp0 o)⟩ := by
    cases hLL : (softTriesP topsC).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 hLL) hnt
    | cons t Lr =>
      obtain ⟨fl', fla', hFe', hb', _⟩ := E2 t Lr hLL
      rw [hFe] at hFe'
      have ef : f = fl' := hffl.trans (List.cons.inj hFe').1
      rw [ef]
      exact ⟨_, hb'⟩
  have hLre' : gp.re ≤ gL.re := hLre
  have hdL : gL.drop = false := by rw [R2.drop]; exact hpdr
  have hLcd : gL.cond = s.g.cond := by rw [R2.cond, hpcd]; exact hWcd
  have hgLb : ∀ x, x < gW.bo → HoonMap.get gL.blocks x =
      if x = e.plain then
        some ⟨[], [Pole.hmp e.b (flattenNeed e.ned) body], Termin.hop ⟨[Option.none], g2.bo⟩⟩
      else HoonMap.get gW.blocks x := by
    intro x hx
    rw [R2.keep x (by rw [hpbo]; exact hx), hgpb]
  -- the head block and `last`
  have hgF' := hgF hdL
  have hFbo : gF.bo = gL.bo := by rw [hgF']
  have hFre : gF.re = gL.re := by rw [hgF']
  have hFcd : gF.cond = gL.cond := by rw [hgF']
  have hdF : gF.drop = false := by rw [hgF']; exact hdL
  have hFbl : ∀ k, HoonMap.get gF.blocks k =
      if k = e.last then some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩
      else if k = e.head then
        some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)) ++ [Pole.imm (A 0) gW.re], Termin.hop (jmp0 first)⟩
      else HoonMap.get gL.blocks k := by
    intro k
    rw [hgF', hPre]
    show HoonMap.get (HoonMap.put (HoonMap.put gL.blocks e.head _) e.last _) k = _
    rw [HoonMap.get_put, HoonMap.get_put]
  -- the epilogue
  have hepi0 : HoonMap.get s.g.blocks epil = some epi := by
    have h := hepiF
    rw [hFbl, ite_eq_right (by omega), ite_eq_right (by omega), hgLb epil (by omega), ite_eq_right (by omega),
      hgWb epil (by omega), ite_eq_right (by omega)] at h
    exact h
  obtain ⟨pre, a, v, ff, hepiB⟩ := hepiB
  obtain ⟨epar, ebody, efin0⟩ := epi
  have hepiP : epar = [] := hepiP
  have hepiB : ebody = pre ++ [Pole.hme a v ff] := hepiB
  subst hepiP
  subst hepiB
  have hg'' := hg' hdF
  have eL : (pre ++ [Pole.hme a v ff]).getLast?.toList = [Pole.hme a v ff] := by simp
  have eD : (pre ++ [Pole.hme a v ff]).dropLast = pre := by simp
  have hgb : ∀ k, HoonMap.get g'.blocks k =
      if k = epil then some ⟨[], pre, Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))⟩
      else if k = gL.bo + 1 then some ⟨[], [Pole.hde Tag.mean g2.re body], efin0⟩
      else if k = gL.bo then some ⟨[], [Pole.hme a v ff], efin0⟩
      else if k = e.last then some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩
      else if k = e.head then
        some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)) ++ [Pole.imm (A 0) gW.re], Termin.hop (jmp0 first)⟩
      else HoonMap.get gL.blocks k := by
    intro k
    rw [hg'']
    show HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put gF.blocks gF.bo _) (gF.bo + 1) _) epil _) k = _
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, hFbl, hFbo]
    dsimp only
    rw [eL, eD]
  have hgc : g'.cond = s.g.cond := by rw [hg'', hFcd]; exact hLcd
  have hgr : g'.re = gL.re := by rw [hg'', hFre]
  have hgd : g'.drop = false := by rw [hg'']; exact hdF
  have hsL : s.g.re ≤ gL.re := by omega
  -- the blocks behind
  have hg'old : ∀ t, t < g2.bo → t ≠ epil → t ≠ e.last → t ≠ e.head → t ≠ e.plain →
      HoonMap.get g'.blocks t = HoonMap.get s.g.blocks t := by
    intro t ht h1 h2 h3 h4
    rw [hgb, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h3, hgLb t (by omega), ite_eq_right h4,
      hgWb t (by omega), ite_eq_right (by omega)]
  have hg'W : ∀ x, g2.bo ≤ x → x < gW.bo → HoonMap.get g'.blocks x = HoonMap.get gW.blocks x := by
    intro x h1 h2
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      hgLb x h2, ite_eq_right (by omega)]
  have hg'L : ∀ x, gW.bo ≤ x → x < gL.bo → HoonMap.get g'.blocks x = HoonMap.get gL.blocks x := by
    intro x h1 h2
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hg'e : HoonMap.get g'.blocks epil = some ⟨[], pre, Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))⟩ := by
    rw [hgb, ite_eq_left rfl]
  have hg'b : HoonMap.get g'.blocks (gL.bo + 1) = some ⟨[], [Pole.hde Tag.mean g2.re body], efin0⟩ := by
    rw [hgb, ite_eq_right (by omega), ite_eq_left rfl]
  have hg'a : HoonMap.get g'.blocks gL.bo = some ⟨[], [Pole.hme a v ff], efin0⟩ := by
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hg'l : HoonMap.get g'.blocks e.last = some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩ := by
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hg'h : HoonMap.get g'.blocks e.head =
      some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)) ++ [Pole.imm (A 0) gW.re], Termin.hop (jmp0 first)⟩ := by
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hg'p : HoonMap.get g'.blocks e.plain =
      some ⟨[], [Pole.hmp e.b (flattenNeed e.ned) body], Termin.hop ⟨[Option.none], g2.bo⟩⟩ := by
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      hgLb e.plain (by omega), ite_eq_left rfl]
  have hg'J : HoonMap.get g'.blocks g2.bo = some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩ := by
    rw [hg'W g2.bo (Nat.le_refl _) (by omega), hgWb g2.bo (by omega), ite_eq_left rfl]
  have hg'lab : ∀ k b, HoonMap.get g'.blocks k = some b → k < gL.bo + 2 := by
    intro k b hb
    by_cases h1 : k = epil
    · omega
    by_cases h2 : k = gL.bo + 1
    · omega
    by_cases h3 : k = gL.bo
    · omega
    by_cases h4 : k = e.last
    · omega
    by_cases h5 : k = e.head
    · omega
    rw [hgb, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5] at hb
    have := R2.lab k b hb
    omega
  have hpar_bw : ∀ t b2, t < g2.bo → HoonMap.get g'.blocks t = some b2 →
      ∃ b0, HoonMap.get s.g.blocks t = some b0 ∧ b0.par = b2.par := by
    intro t b2 ht hb
    by_cases h1 : t = epil
    · rw [h1, hg'e] at hb
      cases hb
      have h := hepi0
      rw [← h1] at h
      exact ⟨_, h, rfl⟩
    by_cases h2 : t = e.last
    · rw [h2, hg'l] at hb
      cases hb
      have h := hbL
      rw [← h2] at h
      exact ⟨_, h, rfl⟩
    by_cases h3 : t = e.head
    · rw [h3, hg'h] at hb
      cases hb
      exact ⟨bH, by rw [h3]; exact hbH, hpH⟩
    by_cases h4 : t = e.plain
    · rw [h4, hg'p] at hb
      cases hb
      have h := hpl
      rw [← h4] at h
      exact ⟨_, h, rfl⟩
    rw [hg'old t ht h1 h2 h3 h4] at hb
    exact ⟨b2, hb, rfl⟩
  have hcase : ∀ k b, HoonMap.get g'.blocks k = some b →
      (k = epil ∧ b = ⟨[], pre, Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))⟩) ∨
      (k = gL.bo + 1 ∧ b = ⟨[], [Pole.hde Tag.mean g2.re body], efin0⟩) ∨
      (k = gL.bo ∧ b = ⟨[], [Pole.hme a v ff], efin0⟩) ∨
      (k = e.last ∧ b = ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩) ∨
      (k = e.head ∧ b = ⟨[], (bH.body ++ (opsC ++ softMoves topsC)) ++ [Pole.imm (A 0) gW.re],
        Termin.hop (jmp0 first)⟩) ∨
      (gW.bo ≤ k ∧ k < gL.bo ∧ HoonMap.get gL.blocks k = some b) ∨
      (k = e.plain ∧ b = ⟨[], [Pole.hmp e.b (flattenNeed e.ned) body], Termin.hop ⟨[Option.none], g2.bo⟩⟩) ∨
      (g2.bo + 1 ≤ k ∧ k < gW.bo ∧ HoonMap.get gW.blocks k = some b) ∨
      (k = g2.bo ∧ b = ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩) ∨
      (k < g2.bo ∧ k ≠ epil ∧ k ≠ e.last ∧ k ≠ e.head ∧ k ≠ e.plain ∧ HoonMap.get s.g.blocks k = some b) := by
    intro k b hb
    have hlt := hg'lab k b hb
    by_cases h1 : k = epil
    · rw [h1, hg'e] at hb
      exact Or.inl ⟨h1, (Option.some.inj hb).symm⟩
    by_cases h2 : k = gL.bo + 1
    · rw [h2, hg'b] at hb
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj hb).symm⟩)
    by_cases h3 : k = gL.bo
    · rw [h3, hg'a] at hb
      exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj hb).symm⟩))
    by_cases h4 : k = e.last
    · rw [h4, hg'l] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, (Option.some.inj hb).symm⟩)))
    by_cases h5 : k = e.head
    · rw [h5, hg'h] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, (Option.some.inj hb).symm⟩))))
    by_cases h6 : gW.bo ≤ k
    · rw [hg'L k h6 (by omega)] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by omega, hb⟩)))))
    by_cases h7 : k = e.plain
    · rw [h7, hg'p] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, (Option.some.inj hb).symm⟩))))))
    by_cases h8 : g2.bo + 1 ≤ k
    · rw [hg'W k (by omega) (by omega)] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, by omega, hb⟩)))))))
    by_cases h9 : k = g2.bo
    · rw [h9, hg'J] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h9, (Option.some.inj hb).symm⟩))))))))
    rw [hg'old k (by omega) h1 h4 h5 h7] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨by omega, h1, h4, h5, h7, hb⟩))))))))
  -- the census (second conclusion), at the set of the one register `rum = g2.re`, the parameter of the join:
  -- the ten blocks of `hcase`
  have hcen : ∀ N0, N0 ≤ s.g.re → CallLt N0 e → ∃ Rm, Census s.g g' N0 Rm := by
    intro N0 hN0 hCL
    refine ⟨fun r => r = g2.re, ?_⟩
    have h12 : g1.re ≤ g2.re := h2re
    have hP : ∀ r, (r < N0 ∨ s.g.re ≤ r) → r ≠ g2.re → CenReg N0 s.g.re (fun r => r = g2.re) r :=
      fun r h1 h2 => ⟨h1, h2⟩
    have hcut := cuts_newRegs CS (N0 := N0)
      (fun r hr => by obtain ⟨q, hq, e'⟩ := hr; rw [e']; exact (hCL.2.2 q hq).1)
      (fun r hr => by obtain ⟨q, hq, hx⟩ := hNmem.1 hr; exact (hCL.2.2 q hq).2 r hx)
    have hAh0 : HoonMap.get gA.blocks e.head = some ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩ := by
      rw [hAb, ite_eq_left rfl]
    have hclt : ∀ op ∈ opsC ++ softMoves topsC, ∀ x ∈ poleRegs op, x < g1.re := by
      intro op hop x hx
      have := hMA.regs.2.1 e.head _ hAh0 x
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, List.mem_append_right _ hop, hx⟩))
      rw [hAr] at this
      exact this
    have htP : ∀ t ∈ topsC, CenReg N0 s.g.re (fun r => r = g2.re) t.2.1 := by
      intro t ht
      have hlt := htsrc t ht
      refine hP _ ?_ (by omega)
      rcases CS.tsrc t ht with ⟨q, hq, e'⟩ | ⟨_, c⟩
      · left; rw [e']; exact (hCL.2.2 q hq).1
      · exact Or.inr c
    have hSx : ∀ r, ((∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r) →
        CenReg N0 s.g.re (fun r => r = g2.re) r := by
      intro r hr
      rcases hr with ⟨t, ht, e'⟩ | c
      · rw [e']; exact htP t ht
      · have hm := nonTop_mem _ _ _ _ c
        have := hnedlt r hm
        exact hP r (Or.inl (hCL.1 r hm)) (by omega)
    have h8 : ∀ x b, g2.bo + 1 ≤ x → HoonMap.get gW.blocks x = some b →
        (∀ p ∈ b.body, ∀ r ∈ poleRegs p, CenReg N0 s.g.re (fun r => r = g2.re) r) ∧
          ∀ r ∈ finRegs b.fin, CenReg N0 s.g.re (fun r => r = g2.re) r :=
      fun x b hx hb => R3.allRegs (fun _ r hr => hSx r hr)
        (fun r hr => by
          rcases hr with c | c
          · exact hP r (Or.inr (by omega)) (by omega)
          · exact hP r (Or.inr (by omega)) (by omega))
        (by rw [hjbo]; exact hx) hb
    have h6 : ∀ x b, gW.bo ≤ x → HoonMap.get gL.blocks x = some b →
        (∀ p ∈ b.body, ∀ r ∈ poleRegs p, CenReg N0 s.g.re (fun r => r = g2.re) r) ∧
          ∀ r ∈ finRegs b.fin, CenReg N0 s.g.re (fun r => r = g2.re) r :=
      fun x b hx hb => R2.allRegs
        (fun y r hr => by
          rcases hr with ⟨t, ht, e'⟩ | c | c
          · obtain ⟨t0, ht0, e2, _⟩ := tries_mem (List.mem_reverse.1 ht)
            rw [e', e2]
            exact htP t0 ht0
          · exact hP r (Or.inr (by omega)) (by omega)
          · have := T1 y r c
            exact hP r (Or.inr (by omega)) (by omega))
        (fun r hr => by
          rcases hr with ⟨t, ht, c⟩ | c | c
          · have hm : r ∈ (softTriesP topsC).flatMap (fun t => flattenNeed t.2.2) :=
              List.mem_flatMap.2 ⟨t, List.mem_reverse.1 ht, c⟩
            obtain ⟨q, hq, hx'⟩ := dtN r hm
            have := dtlt r hm
            exact hP r (Or.inl ((hCL.2.2 q hq).2 r hx')) (by omega)
          · have := hFlt r c
            exact hP r (Or.inr (by omega)) (by omega)
          · exact hP r (Or.inr (by omega)) (by omega))
        (by rw [hpbo]; exact hx) hb
    have hbrz : ∀ a b : Nat, (∀ r ∈ finRegs (Termin.brz f (jmp0 a) (jmp0 b)),
          CenReg N0 s.g.re (fun r => r = g2.re) r) ∧
        ∀ j ∈ getJmps (Termin.brz f (jmp0 a) (jmp0 b)), Option.none ∈ j.args →
          ∃ bt rum, HoonMap.get g'.blocks j.there = some bt ∧ bt.par = [rum] ∧ (fun r => r = g2.re) rum := by
      intro a b
      refine ⟨fun r hr => ?_, fun j hj hn => ?_⟩
      · simp [finRegs, jmpRegs, jmp0] at hr
        rw [hr]
        exact hP f (Or.inr (by omega)) (by omega)
      · rw [brz0_args hj] at hn
        exact absurd hn List.not_mem_nil
    have hhop : ∀ t : Nat, (∀ r ∈ finRegs (Termin.hop (jmp0 t)), CenReg N0 s.g.re (fun r => r = g2.re) r) ∧
        ∀ j ∈ getJmps (Termin.hop (jmp0 t)), Option.none ∈ j.args →
          ∃ bt rum, HoonMap.get g'.blocks j.there = some bt ∧ bt.par = [rum] ∧ (fun r => r = g2.re) rum := by
      intro t
      refine ⟨fun r hr => absurd hr hop0_regs, fun j hj hn => ?_⟩
      have e' := hop_jmp hj
      subst e'
      simp [jmp0] at hn
    refine Census.of_blocksR (by rw [hgr]; exact hsL) hgc
      (fun r hr => by have hr : r = g2.re := hr; rw [hgr]; omega) ?_ ?_
    · intro k b0 hb0
      have hk0 := (hok.lab k b0 hb0).1
      by_cases h1 : k = epil
      · rw [h1, hepi0] at hb0
        cases hb0
        have h := hg'e
        rw [← h1] at h
        exact ⟨_, h, rfl⟩
      by_cases h2 : k = e.last
      · rw [h2, hbL] at hb0
        cases hb0
        have h := hg'l
        rw [← h2] at h
        exact ⟨_, h, rfl⟩
      by_cases h3 : k = e.head
      · rw [h3, hbH] at hb0
        cases hb0
        have h := hg'h
        rw [← h3] at h
        exact ⟨_, h, hpH.symm⟩
      by_cases h4 : k = e.plain
      · rw [h4, hpl] at hb0
        cases hb0
        have h := hg'p
        rw [← h4] at h
        exact ⟨_, h, rfl⟩
      exact ⟨b0, by rw [hg'old k (by omega) h1 h2 h3 h4]; exact hb0, rfl⟩
    · intro k b hb
      rcases hcase k b hb with ⟨hk1, hb1⟩ | ⟨hk1, hb1⟩ | ⟨hk1, hb1⟩ | ⟨hk1, hb1⟩ | ⟨hk1, hb1⟩ | ⟨hk1, hk2, hb1⟩ |
        ⟨hk1, hb1⟩ | ⟨hk1, hk2, hb1⟩ | ⟨hk1, hb1⟩ | ⟨hk1, _, _, _, _, hb1⟩
      · -- the epilogue block: its ops but the last, a branch on the flag
        subst hb1
        exact ⟨fun p hp => Or.inl ⟨epil, _, hepi0, List.mem_append_left _ hp⟩, Or.inr (hbrz _ _)⟩
      · -- the cold end of the epilogue: the keyed `%hde`, then the end of the epilogue
        subst hb1
        refine ⟨fun p hp => Or.inr (Or.inr ?_), Or.inl ⟨epil, _, hepi0, rfl⟩⟩
        rw [List.mem_singleton.1 hp]
        exact ⟨rfl, fun sr d h => by cases h⟩
      · -- the plain end of the epilogue: its last op, then its end
        subst hb1
        refine ⟨fun p hp => Or.inl ⟨epil, _, hepi0, ?_⟩, Or.inl ⟨epil, _, hepi0, rfl⟩⟩
        rw [List.mem_singleton.1 hp]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · -- `last`: a branch on the flag
        subst hb1
        exact ⟨fun p hp => absurd hp List.not_mem_nil, Or.inr (hbrz _ _)⟩
      · -- `head`: its ops, the cuts and the moves, the flag
        subst hb1
        refine ⟨fun p hp => ?_, Or.inr (hhop _)⟩
        rcases List.mem_append.1 hp with c | c
        · rcases List.mem_append.1 c with c | c
          · exact Or.inl ⟨e.head, bH, hbH, c⟩
          · refine Or.inr (Or.inl fun x hx => ?_)
            have := hclt p c x hx
            exact hP x (hcut p c x hx) (by omega)
        · rw [List.mem_singleton.1 c]
          exact Or.inr (Or.inr ⟨rfl, fun sr d h => by cases h⟩)
      · -- the blocks of the flags
        obtain ⟨c1, c2⟩ := h6 k b hk1 hb1
        exact ⟨fun p hp => Or.inr (Or.inl (c1 p hp)),
          Or.inr ⟨c2, fun j hj hn => absurd hn (R2.nn k b j (by rw [hpbo]; exact hk1) hb1 hj)⟩⟩
      · -- `plain`: the push, then `~` to the join
        subst hb1
        refine ⟨fun p hp => Or.inl ⟨e.plain, _, hpl, hp⟩, Or.inr ⟨fun r hr => absurd hr hopN_regs, fun j hj hn => ?_⟩⟩
        have e' := hop_jmp hj
        subst e'
        exact ⟨_, g2.re, hg'J, rfl, rfl⟩
      · -- the cold blocks
        obtain ⟨c1, c2⟩ := h8 k b hk1 hb1
        exact ⟨fun p hp => Or.inr (Or.inl (c1 p hp)),
          Or.inr ⟨c2, fun j hj hn => absurd hn (R3.nn k b j (by rw [hjbo]; exact hk1) hb1 hj)⟩⟩
      · -- the join
        subst hb1
        exact ⟨fun p hp => absurd hp List.not_mem_nil, Or.inr (hhop _)⟩
      · -- an old block
        exact ⟨fun p hp => Or.inl ⟨k, b, hb1, hp⟩, Or.inl ⟨k, b, hb1, rfl⟩⟩
  refine ⟨?_, hcen⟩
  obtain ⟨G, hG⟩ : ∃ G : BG, G = midView gA ent giv preA := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : BG, G' = midView g' ent giv (reqOps (HoonMap.del s.soft o)) := ⟨_, rfl⟩
  rw [← hG] at hAV
  have hGI : GInv (fun _ => False) G 0 := by rw [hG]; exact hMA.view
  have AV := av_of_first hGI.gFirst
  have hG0 : G 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], ent⟩⟩ := by
    rw [hG]
    unfold midView
    rw [ite_eq_left rfl]
  have vAt : ∀ k, k ≠ 0 → ∀ par body fin, HoonMap.get gA.blocks k = some ⟨par, body, fin⟩ →
      G k = some ⟨par.map (unproxy s.g.cond), body.map (renPole (unproxy s.g.cond)) ++
        (preA k).map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) fin⟩ := by
    intro k hk' par body fin hb
    simp only [hG, midView_ne0 hk', hAc, hb, Option.map_some, List.map_append]
  have vAt' : ∀ k, k ≠ 0 → ∀ par body fin, HoonMap.get g'.blocks k = some ⟨par, body, fin⟩ →
      G' k = some ⟨par.map (unproxy s.g.cond), body.map (renPole (unproxy s.g.cond)) ++
        (reqOps (HoonMap.del s.soft o) k).map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) fin⟩ := by
    intro k hk' par body fin hb
    simp only [hG', midView_ne0 hk', hgc, hb, Option.map_some, List.map_append]
  have hGh : G e.head = some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)) ++
      (tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)), Termin.hop ⟨[], o⟩⟩ := by
    have h1 := vAt e.head hh0 [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin (by rw [hAb, ite_eq_left rfl])
    rw [hpreA_h, hfH] at h1
    exact h1
  have hGo : G o = some ⟨[], bodyO.map (renPole (unproxy s.g.cond)), Termin.hop ⟨[], e.last⟩⟩ := by
    have h1 := vAt o ho0 [] bodyO (Termin.hop (jmp0 e.last)) (by rw [hAb, ite_eq_right (by omega)]; exact hbO)
    rw [hpreA_ne o (by omega), hreq0 o (by simp [ownL]) (by omega)] at h1
    simp only [List.map_nil, List.append_nil] at h1
    exact h1
  have hGl : G e.last = some ⟨[], [], Termin.hop ⟨[], e.plain⟩⟩ := by
    have h1 := vAt e.last hl0 [] [] (Termin.hop (jmp0 e.plain)) (by rw [hAb, ite_eq_right (by omega)]; exact hbL)
    rw [hpreA_ne e.last (by omega), hreq0 e.last (by simp [ownL]) (by omega)] at h1
    exact h1
  have mapsnoc : ∀ (l : List Pole) (x : Pole) (fn : Pole → Pole),
      (l ++ [x]).map fn ++ ([] : List Pole).map fn = l.map fn ++ [fn x] := by
    intro l x fn
    simp
  have eug : ∀ r, s.g.re ≤ r → unproxy s.g.cond r = r := fun r hr => unproxy_ge hok hr
  have hep0 : epil ≠ 0 := by have := (hterm.lab _ _ hepi0).1; omega
  have hepO : epil ∈ ownL o e := by simp [ownL, epiOf, K2.aux, hk]
  have hAe : HoonMap.get gA.blocks epil = some ⟨[], pre ++ [Pole.hme a v ff], efin0⟩ := by
    rw [hAb, ite_eq_right (by omega)]
    exact hepi0
  have hAh : HoonMap.get gA.blocks e.head = some ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩ := by
    rw [hAb, ite_eq_left rfl]
  have hGp : G e.plain = some ⟨[], [renPole (unproxy s.g.cond) (Pole.hmp e.b (flattenNeed e.ned) body)],
      Termin.hop ⟨[], e.out⟩⟩ := by
    have h1 := vAt e.plain hp0 [] [Pole.hmp e.b (flattenNeed e.ned) body] (Termin.hop (jmp0 e.out))
      (by rw [hAb, ite_eq_right (by omega)]; exact hpl)
    rw [hpreA_ne e.plain (by omega), hreq0 e.plain (by simp [ownL]) (by omega)] at h1
    exact h1
  have hGe : G epil = some ⟨[], pre.map (renPole (unproxy s.g.cond)) ++
      [renPole (unproxy s.g.cond) (Pole.hme a v ff)], renFin (unproxy s.g.cond) efin0⟩ := by
    have h1 := vAt epil hep0 [] (pre ++ [Pole.hme a v ff]) efin0 hAe
    rw [hpreA_ne epil (by omega), hreq0 epil hepO (by omega), mapsnoc] at h1
    exact h1
  -- the view behind
  have hpre'0 : ∀ k ∈ ownL o e, reqOps (HoonMap.del s.soft o) k = [] := by
    intro k hk'
    rw [hpre']
    by_cases c : k = e.head
    · rw [ite_eq_left c]
    · rw [ite_eq_right c]
      exact hreq0 k hk' c
  have hpre'hi : ∀ k, s.g.bo ≤ k → reqOps (HoonMap.del s.soft o) k = [] := by
    intro k hk'
    rw [hpre']
    by_cases c : k = e.head
    · rw [ite_eq_left c]
    · rw [ite_eq_right c]
      exact hreqhi k hk'
  have hG'p : G' e.plain = some ⟨[], [renPole (unproxy s.g.cond) (Pole.hmp e.b (flattenNeed e.ned) body)],
      Termin.hop ⟨[Option.none], g2.bo⟩⟩ := by
    have h1 := vAt' e.plain hp0 [] [Pole.hmp e.b (flattenNeed e.ned) body]
      (Termin.hop ⟨[Option.none], g2.bo⟩) hg'p
    rw [hpre'0 e.plain (by simp [ownL])] at h1
    exact h1
  have hG'J : G' g2.bo = some ⟨[g2.re], [], Termin.hop ⟨[], e.out⟩⟩ := by
    have h1 := vAt' g2.bo (by omega) [g2.re] [] (Termin.hop (jmp0 e.out)) hg'J
    rw [hpre'hi g2.bo (by omega)] at h1
    have h2 : G' g2.bo = some ⟨[unproxy s.g.cond g2.re], [], Termin.hop ⟨[], e.out⟩⟩ := h1
    rw [eug g2.re (by omega)] at h2
    exact h2
  have eImm : renPole (unproxy s.g.cond) (Pole.imm (A 0) gW.re) = Pole.imm (A 0) gW.re := by
    show Pole.imm (A 0) (unproxy s.g.cond gW.re) = _
    rw [eug gW.re (by omega)]
  have eHde : renPole (unproxy s.g.cond) (Pole.hde Tag.mean g2.re body) = Pole.hde Tag.mean g2.re body := by
    show Pole.hde Tag.mean (unproxy s.g.cond g2.re) body = _
    rw [eug g2.re (by omega)]
  have hG'h : G' e.head = some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)) ++
      [Pole.imm (A 0) gW.re], Termin.hop ⟨[], first⟩⟩ := by
    have h1 := vAt' e.head hh0 [] ((bH.body ++ (opsC ++ softMoves topsC)) ++ [Pole.imm (A 0) gW.re])
      (Termin.hop (jmp0 first)) hg'h
    rw [hpre'0 e.head (by simp [ownL]), mapsnoc, eImm] at h1
    exact h1
  have hG'l : G' e.last = some ⟨[], [], Termin.brz f ⟨[], e.plain⟩ ⟨[], fail⟩⟩ := by
    have h1 := vAt' e.last hl0 [] [] (Termin.brz f (jmp0 e.plain) (jmp0 fail)) hg'l
    rw [hpre'0 e.last (by simp [ownL])] at h1
    have h2 : G' e.last = some ⟨[], [], Termin.brz (unproxy s.g.cond f) ⟨[], e.plain⟩ ⟨[], fail⟩⟩ := h1
    rw [eug f (by omega)] at h2
    exact h2
  have hG'e : G' epil = some ⟨[], pre.map (renPole (unproxy s.g.cond)),
      Termin.brz f ⟨[], gL.bo⟩ ⟨[], gL.bo + 1⟩⟩ := by
    have h1 := vAt' epil hep0 [] pre (Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))) hg'e
    rw [hpre'0 epil hepO] at h1
    simp only [List.map_nil, List.append_nil] at h1
    have h2 : G' epil = some ⟨[], pre.map (renPole (unproxy s.g.cond)),
        Termin.brz (unproxy s.g.cond f) ⟨[], gL.bo⟩ ⟨[], gL.bo + 1⟩⟩ := h1
    rw [eug f (by omega)] at h2
    exact h2
  have hG'a : G' gL.bo = some ⟨[], [renPole (unproxy s.g.cond) (Pole.hme a v ff)],
      renFin (unproxy s.g.cond) efin0⟩ := by
    have h1 := vAt' gL.bo (by omega) [] [Pole.hme a v ff] efin0 hg'a
    rw [hpre'hi gL.bo (by omega)] at h1
    exact h1
  have hG'b : G' (gL.bo + 1) = some ⟨[], [Pole.hde Tag.mean g2.re body], renFin (unproxy s.g.cond) efin0⟩ := by
    have h1 := vAt' (gL.bo + 1) (by omega) [] [Pole.hde Tag.mean g2.re body] efin0 hg'b
    rw [hpre'hi (gL.bo + 1) (by omega)] at h1
    have h2 : G' (gL.bo + 1) = some ⟨[], [renPole (unproxy s.g.cond) (Pole.hde Tag.mean g2.re body)],
        renFin (unproxy s.g.cond) efin0⟩ := h1
    rw [eHde] at h2
    exact h2
  have hG'c : ∀ x, gp.bo ≤ x → x < gL.bo →
      G' x = (HoonMap.get gL.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x h1 h2
    rw [hpbo] at h1
    have hx0 : x ≠ 0 := by omega
    rw [hG', midView_ne0 hx0, hgc, hg'L x h1 h2, hpre'hi x (by omega)]
    cases HoonMap.get gL.blocks x with
    | none => rfl
    | some b =>
      simp only [Option.map_some, List.append_nil]
      rfl
  have hG'w : ∀ x, gj.bo ≤ x → x < gW.bo →
      G' x = (HoonMap.get gW.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x h1 h2
    rw [hjbo] at h1
    have hx0 : x ≠ 0 := by omega
    rw [hG', midView_ne0 hx0, hgc, hg'W x (by omega) h2, hpre'hi x (by omega)]
    cases HoonMap.get gW.blocks x with
    | none => rfl
    | some b =>
      simp only [Option.map_some, List.append_nil]
      rfl
  -- the jumps of the view before
  have hGj : ∀ x b j, G x = some b → j ∈ getJmps b.fin → (x = 0 ∧ j.there = ent) ∨
      (x ≠ 0 ∧ ∃ b0, HoonMap.get s.g.blocks x = some b0 ∧
        ∃ j0 ∈ getJmps b0.fin, j = renJmp (unproxy s.g.cond) j0) := by
    intro x b j hb hj
    by_cases hx : x = 0
    · rw [hx, hG0] at hb
      cases hb
      have hj : j ∈ [(⟨[], ent⟩ : Jmp)] := hj
      rw [List.mem_singleton.1 hj]
      exact Or.inl ⟨hx, rfl⟩
    · refine Or.inr ⟨hx, ?_⟩
      cases hbA : HoonMap.get gA.blocks x with
      | none =>
        rw [hG, midView_ne0 hx, hbA] at hb
        cases hb
      | some bA =>
        obtain ⟨pa, ba, fa⟩ := bA
        rw [vAt x hx pa ba fa hbA] at hb
        cases hb
        have hj : j ∈ getJmps (renFin (unproxy s.g.cond) fa) := hj
        rw [getJmps_ren] at hj
        obtain ⟨j0, hj0, e0⟩ := List.mem_map.1 hj
        obtain ⟨b0, hb0, hfin, _⟩ := holdA x _ hbA
        exact ⟨b0, hb0, j0, by rw [hfin]; exact hj0, e0.symm⟩
  have predO : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = o → x = e.head := by
    intro x b j hb hj hjo
    rcases hGj x b j hb hj with ⟨_, hje⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
    · exact absurd (hje.symm.trans hjo) hent.1
    · have hjt : j0.there = o := hjo
      exact ((hok.dom.pred x b0 hb0 j0.there
        (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j0, hj0, rfl⟩) e (by rw [hjt]; exact he)).1).symm
  have predL : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = e.last → x = o := by
    intro x b j hb hj hjl
    rcases hGj x b j hb hj with ⟨_, hje⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
    · exact absurd (hje.symm.trans hjl) hent.2
    · refine hC.lastPred x (renBlob (unproxy s.g.cond) b0) (by rw [get_unpM, hb0, Option.map_some])
        (renJmp (unproxy s.g.cond) j0) ?_ hjl
      show renJmp (unproxy s.g.cond) j0 ∈ getJmps (renFin (unproxy s.g.cond) b0.fin)
      rw [getJmps_ren]
      exact List.mem_map.2 ⟨j0, hj0, rfl⟩
  have hclosedG : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there < g2.bo := by
    intro x b j hb hj
    rw [hL]
    rcases hGj x b j hb hj with ⟨_, hje⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
    · obtain ⟨be, hbe, _⟩ := hM.ent
      rw [hje]
      exact (hok.lab ent be hbe).1
    · exact (hok.lab x b0 hb0).2 j0.there (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j0, hj0, rfl⟩)
  have hfreshG : ∀ x, g2.bo ≤ x → G x = none := by
    intro x hx
    have hx0 : x ≠ 0 := by omega
    rw [hG, midView_ne0 hx0, hAb, ite_eq_right (by omega)]
    cases hb : HoonMap.get s.g.blocks x with
    | none => rfl
    | some b =>
      have := (hok.lab x b hb).1
      omega
  have hGlt : ∀ k b, G k = some b → (∀ r ∈ blockDefs b, r < g1.re) ∧ ∀ i r, ReadAt b i r → r < g1.re := by
    intro k b hb
    rw [hG] at hb
    have := midView_lt hMA hpreAlt hb
    rw [hAr] at this
    exact this
  have hXd : ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst =
      (softTriesP topsC).flatMap fun t => flattenNeed t.2.2 := by
    rw [defs_ren, tryOps_dsts]
    exact map_fix _ dtfix
  have hFo : GFrom G 0 e.last → GFrom G 0 o := gFrom_pred predL hl0
  have hFh : GFrom G 0 o → GFrom G 0 e.head := gFrom_pred predO ho0
  have hAvL : ∀ r, (avOf G 0 e.head r ∨ ∃ b, G e.head = some b ∧ r ∈ blockDefs b) → avOf G 0 e.last r :=
    fun r h => avOf_succ predL hl0 (Or.inl (avOf_succ predO ho0 h))
  have hG'o : ∀ x, x ≠ e.plain → x ≠ g2.bo → x ≠ e.head → ¬ (gp.bo ≤ x ∧ x < gL.bo) → x ≠ e.last →
      ¬ (gj.bo ≤ x ∧ x < gW.bo) → x ≠ epil → x ≠ gL.bo → x ≠ gL.bo + 1 → G' x = G x := by
    intro x n1 n2 n3 n4 n5 n6 n7 n8 n9
    rw [hpbo] at n4
    rw [hjbo] at n6
    by_cases hx0 : x = 0
    · rw [hx0, hG, hG']
      unfold midView
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · by_cases hxN : x < g2.bo
      · rw [hG, hG', midView_ne0 hx0, midView_ne0 hx0, hgc, hAc, hg'old x hxN n7 n5 n3 n1, hAb, ite_eq_right n3, hpre',
          ite_eq_right n3, hpreA_ne x n3]
      · rw [hfreshG x (by omega), hG', midView_ne0 hx0]
        cases hb : HoonMap.get g'.blocks x with
        | none => rfl
        | some b =>
          have := hg'lab x b hb
          omega
  -- the paths of the view before
  have hraw : ∀ a x, GFrom G a x → a ≠ 0 → GFrom (rawG s.g) a x := by
    intro a x h
    induction h with
    | refl x => intro _; exact GFrom.refl x
    | @step a z b j hb hj hrest ih =>
      intro ha
      rcases hGj a b j hb hj with ⟨h0, _⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
      · exact absurd h0 ha
      · exact GFrom.step (show rawG s.g a = some b0 from hb0) hj0 (ih (hposS a b0 j0 hb0 hj0))
  have hreach : ∀ a x, GFrom G a x → a ≠ 0 → ∀ a0, Reach s a0 a → Reach s a0 x := by
    intro a x h
    induction h with
    | refl x => intro _ a0 h0; exact h0
    | @step a z b j hb hj hrest ih =>
      intro ha a0 h0
      rcases hGj a b j hb hj with ⟨h00, _⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
      · exact absurd h00 ha
      · refine ih (hposS a b0 j0 hb0 hj0) a0 (Reach.jmp (b := renBlob (unproxy s.g.cond) b0)
          (j := renJmp (unproxy s.g.cond) j0) h0 (by rw [get_unpM, hb0, Option.map_some]) ?_)
        show renJmp (unproxy s.g.cond) j0 ∈ getJmps (renFin (unproxy s.g.cond) b0.fin)
        rw [getJmps_ren]
        exact List.mem_map.2 ⟨j0, hj0, rfl⟩
  have haft : ∀ x, GFrom G e.out x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain ∧ x ≠ o :=
    fun x hx => K2.aftN x (hreach e.out x hx hout0 e.out Reach.refl)
  have predP : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = e.plain → x = e.last := by
    intro x b j hb hj hjl
    rcases hGj x b j hb hj with ⟨_, hje⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
    · exact absurd (hje.symm.trans hjl) hdomS.2
    · refine K2.plainPred x (renBlob (unproxy s.g.cond) b0) (by rw [get_unpM, hb0, Option.map_some])
        (renJmp (unproxy s.g.cond) j0) ?_ hjl
      show renJmp (unproxy s.g.cond) j0 ∈ getJmps (renFin (unproxy s.g.cond) b0.fin)
      rw [getJmps_ren]
      exact List.mem_map.2 ⟨j0, hj0, rfl⟩
  have hdom0 : GDom G 0 o epil := by
    have key : ∀ l, GPath G 0 l → ∀ x p, l = x :: p → o ∉ p → Before s o epil x →
        x = 0 ∨ Before s o epil ent := by
      intro l hl
      induction hl with
      | start =>
        intro x p e1 _ _
        cases e1
        exact Or.inl rfl
      | @step p0 y b j hp0 hb hj ih =>
        intro x p e1 hno hbf
        cases e1
        have hyo : y ≠ o := fun h => hno (by rw [h]; exact List.mem_cons_self)
        rcases hGj y b j hb hj with ⟨_, hje⟩ | ⟨hy0, b0, hb0, j0, hj0, rfl⟩
        · rw [hje] at hbf
          exact Or.inr hbf
        · have hby : Before s o epil y := Before.jmp (b := renBlob (unproxy s.g.cond) b0)
            (j := renJmp (unproxy s.g.cond) j0) hyo (by rw [get_unpM, hb0, Option.map_some])
            (by
              show renJmp (unproxy s.g.cond) j0 ∈ getJmps (renFin (unproxy s.g.cond) b0.fin)
              rw [getJmps_ren]
              exact List.mem_map.2 ⟨j0, hj0, rfl⟩) hbf
          rcases ih y p0 rfl (fun h => hno (List.mem_cons_of_mem _ h)) hby with c | c
          · exact absurd c hy0
          · exact Or.inr c
    intro p hp
    refine Classical.byContradiction fun hno => ?_
    rcases key _ hp epil p rfl hno Before.refl with c | c
    · exact hep0 c
    · exact hdomS.1 c
  -- the sources
  have hsx0 : ∀ r, ((∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r) →
      GFrom G 0 e.last → avOf G 0 e.last (unproxy s.g.cond r) := by
    intro r hr hl
    rcases hr with ⟨t, ht, rfl⟩ | hnT
    · rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨c, hge⟩
      · rw [e4]
        refine hAvL _ ?_
        rcases hAV hh0 (hFh (hFo hl)) q hq with c | c
        · exact Or.inr ⟨_, hGh, defs_app_left (by
            rw [List.map_append, List.filterMap_append]
            exact List.mem_append_left _ c)⟩
        · exact Or.inl c
      · rw [unproxy_ge hok hge]
        refine hAvL _ (Or.inr ⟨_, hGh, defs_app_left ?_⟩)
        rw [defs_ren]
        refine List.mem_map.2 ⟨t.2.1, ?_, unproxy_ge hok hge⟩
        rw [List.filterMap_append, List.filterMap_append]
        exact List.mem_append_right _ (List.mem_append_left _ c)
    · have hrn := nonTop_mem _ e.ned 1 r hnT
      have hfix := unproxy_fix (sh.nprox r hrn)
      rw [hfix]
      have hFp : GFrom G 0 e.plain :=
        hl.snoc hGl (show (⟨[], e.plain⟩ : Jmp) ∈ [(⟨[], e.plain⟩ : Jmp)] from List.mem_cons_self)
      have hrd : ReadAt ⟨[], [renPole (unproxy s.g.cond) (Pole.hmp e.b (flattenNeed e.ned) body)],
          Termin.hop ⟨[], e.out⟩⟩ 0 r := by
        refine readAt_body (op := renPole (unproxy s.g.cond) (Pole.hmp e.b (flattenNeed e.ned) body)) rfl ?_
        show r ∈ (flattenNeed e.ned).map (unproxy s.g.cond)
        exact List.mem_map.2 ⟨r, hrn, hfix⟩
      have hdef : GDefd G r := (hGI.reads _ _ _ _ hFp hGp hrd).elim id False.elim
      rcases AV.read _ _ _ _ hFp hGp hrd hdef with c | c | c
      · exact absurd c List.not_mem_nil
      · exact absurd c List.not_mem_nil
      · rcases AV.edge e.last _ ⟨[], e.plain⟩ hl hGl List.mem_cons_self r c with c' | c'
        · exact c'
        · exact absurd c' List.not_mem_nil
  have hsame : ∀ k b', G k = some b' → ∃ b0, midView s.g ent giv (reqOps s.soft) k = some b0 ∧
      b0.fin = b'.fin ∧ b0.par = b'.par := by
    rw [hG]
    exact midView_same hAc holdA
  have hGpar : ∀ z bz, G z = some bz → ∀ x ∈ bz.par, x < s.g.re := by
    intro z bz hz x hx
    obtain ⟨b0, hb0, _, hp0⟩ := hsame z bz hz
    rw [← hp0] at hx
    exact (midView_lt hM (fun k op hop y hy => reqOps_lt hok hinj k op hop y hy) hb0).1 x (par_defs hx)
  have hpathH : ∀ z, GFrom G e.out z → GFrom G e.head z := fun z h =>
    GFrom.step hGh (hop_mem_jmps _) (GFrom.step hGo (hop_mem_jmps _) (GFrom.step hGl (hop_mem_jmps _)
      (GFrom.step hGp (hop_mem_jmps _) h)))
  have hsaPar : ∀ t ∈ topsC, ∀ z bz, GFrom G e.out z → G z = some bz → unproxy s.g.cond t.2.1 ∉ bz.par := by
    intro t ht z bz hz hbz
    rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨c, hge⟩
    · rw [e4]
      obtain ⟨b0, hb0, _, hp0⟩ := hsame z bz hbz
      rw [← hp0]
      refine hM.psrc e.head (Pole.cel q.1) (unproxy s.g.cond q.1) z b0 ?_ ?_
        (gFrom_same (fun k b' h => by
          obtain ⟨b1, h1, h2, _⟩ := hsame k b' h
          exact ⟨b1, h1, h2⟩) (hpathH z hz)) hb0
      · rw [reqOps_some hinj he]
        unfold reqOne
        exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
      · show unproxy s.g.cond q.1 ∈ [unproxy s.g.cond q.1]
        exact List.mem_singleton.2 rfl
    · intro hm
      have := hGpar z bz hbz _ hm
      rw [unproxy_ge hok hge] at this
      omega
  have hsaPar' : ∀ r, (∃ t ∈ topsC, r = t.2.1) → ∀ z bz, GFrom G e.out z → G z = some bz →
      unproxy s.g.cond r ∉ bz.par := by
    rintro r ⟨t, ht, rfl⟩
    exact hsaPar t ht
  have hsaB : ∀ r, (∃ t ∈ topsC, r = t.2.1) → unproxy s.g.cond r < g1.re := by
    rintro r ⟨t, ht, rfl⟩
    exact hult _ (htsrc t ht)
  have hrubPar : ∀ z bz, GFrom G e.out z → G z = some bz → unproxy s.g.cond rub ∉ bz.par := by
    intro z bz hz hbz
    have hhi : s.g.re ≤ rub → unproxy s.g.cond rub ∉ bz.par := by
      intro hge hm
      have := hGpar z bz hbz _ hm
      rw [unproxy_ge hok hge] at this
      omega
    rcases hrubC with ⟨p, hp, e1⟩ | ⟨w, hw, e1⟩ | c | c
    · obtain ⟨t, ht, e2⟩ := htomS p hp
      rw [e1, e2]
      exact hsaPar t ht z bz hz hbz
    · have := (hwalS w hw).2.2.1
      exact hhi (by rw [e1]; omega)
    · have := (hkd rub c).1
      exact hhi (by omega)
    · have hfix := unproxy_fix (sh.nprox rub (needRoot_mem c))
      rw [hfix]
      by_cases hz0 : z = 0
      · rw [hz0, hG0] at hbz
        cases hbz
        exact List.not_mem_nil
      · cases hbA : HoonMap.get gA.blocks z with
        | none =>
          rw [hG, midView_ne0 hz0, hbA] at hbz
          cases hbz
        | some bA =>
          obtain ⟨pa, ba, fa⟩ := bA
          rw [vAt z hz0 pa ba fa hbA] at hbz
          cases hbz
          obtain ⟨b0, hb0, _, hp0⟩ := holdA z _ hbA
          intro hm
          obtain ⟨x0, hx0, ex⟩ := List.mem_map.1 hm
          have hx0' : x0 ∈ b0.par := by rw [hp0]; exact hx0
          rw [unproxy_fix (hM.proxy.1 z b0 hb0 x0 (par_defs hx0'))] at ex
          exact hNP need s o e hA he hk rub c z b0 (hraw e.out z hz hout0) hb0 (by rw [← ex]; exact hx0')
  have hrubM : unproxy s.g.cond rub < g2.re := by
    by_cases c : rub < s.g.re
    · have := unproxy_lt hM.regs.2.2 c
      omega
    · rw [unproxy_ge hok (by omega)]
      exact hrublt
  have hts0 : ∀ t ∈ (softTriesP topsC).reverse, unproxy s.g.cond t.2.1 < g1.re ∧
      (GFrom G 0 e.head → avOf G 0 e.head (unproxy s.g.cond t.2.1) ∨
        unproxy s.g.cond t.2.1 ∈
          ((bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst) := by
    intro t' ht'
    obtain ⟨t, ht, e2, _⟩ := tries_mem (List.mem_reverse.1 ht')
    rw [e2]
    refine ⟨hult _ (htsrc t ht), fun hF => ?_⟩
    rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨c, hge⟩
    · rw [e4]
      rcases hAV hh0 hF q hq with c | c
      · right
        rw [List.map_append, List.filterMap_append]
        exact List.mem_append_left _ c
      · exact Or.inl c
    · right
      rw [defs_ren]
      refine List.mem_map.2 ⟨t.2.1, ?_, rfl⟩
      rw [List.filterMap_append, List.filterMap_append]
      exact List.mem_append_right _ (List.mem_append_left _ c)
  have harg0 : ∀ y b j r, G y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      r ∉ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst := by
    intro y b j r hb hj hm hr
    rw [hXd] at hr
    rw [hG] at hb
    unfold midView at hb
    split at hb
    · cases hb
      have hj : j ∈ [(⟨[], ent⟩ : Jmp)] := hj
      rw [List.mem_singleton.1 hj] at hm
      cases hm
    · cases hbA : HoonMap.get gA.blocks y with
      | none => rw [hbA] at hb; cases hb
      | some bA =>
        rw [hbA] at hb
        cases hb
        have hj : j ∈ getJmps (renFin (unproxy gA.cond) bA.fin) := hj
        rw [getJmps_ren] at hj
        obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
        obtain ⟨a0, ha0, ea⟩ := List.mem_map.1 hm
        cases a0 with
        | none => cases ea
        | some r0 =>
          have ea : unproxy gA.cond r0 = r := Option.some.inj ea
          refine hMA.args y bA j0 r0 hbA hj0 ha0 e.head ?_
          rw [ea, hpreA_h, tryOps_dsts]
          exact hr
  have hMv : ∀ r, r ∈ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst ↔
      ∃ t ∈ (softTriesP topsC).reverse, r ∈ flattenNeed t.2.2 := by
    intro r
    rw [hXd, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, List.mem_reverse.2 ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, List.mem_reverse.1 ht, hx⟩
  have hmvB : ∀ r ∈ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst,
      r < g1.re ∧ unproxy s.g.cond r = r := by
    intro r hr
    rw [hXd] at hr
    exact ⟨by have := dtlt r hr; omega, dtfix r hr⟩
  have hheadN : e.head < g2.bo := by omega
  have hpreW : gW.re < gp.re := by omega
  have hufix : ∀ r, g1.re ≤ r → unproxy s.g.cond r = r := fun r hr => unproxy_ge hok (by omega)
  have hdeR : ∀ r ∈ aliasReads (Pole.hde Tag.mean g2.re body), r = g2.re := by
    intro r hr
    have hr : r ∈ [g2.re] := hr
    exact List.mem_singleton.1 hr
  have hmpD : aliasDst (renPole (unproxy s.g.cond) (Pole.hmp e.b (flattenNeed e.ned) body)) = none := rfl
  have hmeD : aliasDst (renPole (unproxy s.g.cond) (Pole.hme a v ff)) = none := rfl
  have hdeD : aliasDst (Pole.hde Tag.mean g2.re body) = none := rfl
  -- the local facts of the flag path
  have C : MeanCx (MD.mk G G' (unproxy s.g.cond) gj gW gp gL lo3 lo2 Tm g1.re e.head o e.last e.plain e.out epil
      g2.bo fail first g2.re f rub
      ((bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)))
      ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)))
      (bodyO.map (renPole (unproxy s.g.cond))) (pre.map (renPole (unproxy s.g.cond)))
      (renPole (unproxy s.g.cond) (Pole.hmp e.b (flattenNeed e.ned) body))
      (renPole (unproxy s.g.cond) (Pole.hme a v ff)) (Pole.hde Tag.mean g2.re body)
      (renFin (unproxy s.g.cond) efin0) (softTriesP topsC).reverse
      (List.range' (gW.re + 1) (softTriesP topsC).length).reverse
      (fun r => (∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r)
      (fun r => ∃ t ∈ topsC, r = t.2.1)) :=
    { inv0 := hGI, pos := sh.pos, epl := hepl, hN := hheadN, hjb := hjbo, hpb := hpbo, h0h := hGh, h0o := hGo,
      h0l := hGl, h0p := hGp, h0e := hGe, predO := predO, predL := predL, predP := predP, closed0 := hclosedG,
      fresh0 := hfreshG, aft := haft, dom0 := hdom0, reg0 := hGlt, h4p := hG'p, h4J := hG'J, h4h := hG'h,
      h4c := hG'c, h4l := hG'l, h4w := hG'w, h4e := hG'e, h4a := hG'a, h4b := hG'b, h4o := hG'o, hmpD := hmpD,
      hmeD := hmeD, hdeD := hdeD, hdeR := hdeR, hBM := h2re, hjre := hjre, hF := hFlt, hpre := hpreW,
      ufix := hufix, hMv := hMv, mvB := hmvB, ts0 := hts0, arg0 := harg0, R2 := R2,
      hfirst := ⟨hfirst1, hfirst2⟩, e2 := he2, fF := hfF, e3 := E3, e4 := E4, e6 := E6, e7 := E7, t1 := T1,
      t2 := T2, t3 := T3, R3 := R3, hfail := ⟨hfail1, hfailN⟩, c3f0 := ⟨_, hWf0⟩, c3exit := hc3exit,
      c3arg := hc3arg, sx0 := hsx0, saB := hsaB, saPar := hsaPar', rubM := hrubM, rubPar := hrubPar }
  have hview : GInv (fun _ => False) G' 0 := C.view
  have hreachC : ∀ x z, x < g2.bo → z < g2.bo → GFrom G' x z → GFrom G x z := fun x z hx hz h => C.reach hx hz h
  -- the ops owed behind
  have hsub : ∀ k' d, d ∈ (reqOps (HoonMap.del s.soft o) k').filterMap aliasDst →
      d ∈ (reqOps s.soft k').filterMap aliasDst := by
    intro k' d hd
    rw [hpre'] at hd
    by_cases c : k' = e.head
    · rw [ite_eq_left c] at hd
      exact absurd hd List.not_mem_nil
    · rw [ite_eq_right c] at hd
      exact hd
  have hsubO : ∀ k op, op ∈ reqOps (HoonMap.del s.soft o) k → op ∈ reqOps s.soft k ∧ k ≠ e.head := by
    intro k op hop
    rw [hpre'] at hop
    by_cases c : k = e.head
    · rw [ite_eq_left c] at hop
      exact absurd hop List.not_mem_nil
    · rw [ite_eq_right c] at hop
      exact ⟨hop, c⟩
  have hHi : ∀ r, s.g.re ≤ r → ∀ k', unproxy s.g.cond r ∉ (reqOps s.soft k').filterMap aliasDst := by
    intro r hr k' hm
    have := dlt k' _ hm
    rw [unproxy_ge hok hr] at this
    omega
  have hSaA : ∀ t ∈ topsC, ∀ k', unproxy s.g.cond t.2.1 ∉ (reqOps s.soft k').filterMap aliasDst := by
    intro t ht k' hm
    rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨_, hge⟩
    · rw [e4] at hm
      refine hM.rsrc e.head k' (Pole.cel q.1) q.1 ?_ ?_ hm
      · rw [reqOps_some hinj he]
        unfold reqOne
        exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
      · show q.1 ∈ [q.1]
        exact List.mem_singleton.2 rfl
    · exact hHi _ hge k' hm
  have hRubA : ∀ k', unproxy s.g.cond rub ∉ (reqOps (HoonMap.del s.soft o) k').filterMap aliasDst := by
    intro k' hm
    rcases hrubC with ⟨p, hp, e1⟩ | ⟨w, hw, e1⟩ | c | c
    · obtain ⟨t, ht, e2⟩ := htomS p hp
      rw [e1, e2] at hm
      exact hSaA t ht k' (hsub k' _ hm)
    · have := (hwalS w hw).2.2.1
      exact hHi rub (by rw [e1]; omega) k' (hsub k' _ hm)
    · have := (hkd rub c).1
      exact hHi rub (by omega) k' (hsub k' _ hm)
    · obtain ⟨o', c', ho', hne, q, hq, hx⟩ := reqOps_del_dst hinj he hm
      rw [unproxy_fix (sh.nprox rub (needRoot_mem c))] at hx
      exact hNR need s o e hA he hk rub c o' c' ho' hne q hq hx
  have hepiRg : ∀ x ∈ (pre ++ [Pole.hme a v ff]).flatMap poleRegs ++ finRegs efin0, x < s.g.re :=
    hM.regs.2.1 epil _ hepi0
  -- the local clauses, block by block
  have hBK : ∀ k b, HoonMap.get g'.blocks k = some b →
      b.par.Nodup ∧
      (∀ j, twoWay b.fin = true → j ∈ getJmps b.fin → j.args = []) ∧
      (∀ j b2, j ∈ getJmps b.fin → HoonMap.get g'.blocks j.there = some b2 → j.args.length = b2.par.length) ∧
      (∀ r ∈ blockDefs b, (∃ k0 b0, HoonMap.get gA.blocks k0 = some b0 ∧ r ∈ blockDefs b0) ∨
        (∃ q ∈ e.req, r ∈ flattenNeed q.2.1) ∨ s.g.re ≤ r) ∧
      (∀ x ∈ b.par ++ (b.body.flatMap poleRegs ++ finRegs b.fin), x < gL.re) ∧
      (∀ j r, j ∈ getJmps b.fin → some r ∈ j.args →
        ∀ k', unproxy s.g.cond r ∉ (reqOps (HoonMap.del s.soft o) k').filterMap aliasDst) := by
    intro k b hb
    rcases hcase k b hb with ⟨hk1, hbe⟩ | ⟨hk1, hbe⟩ | ⟨hk1, hbe⟩ | ⟨hk1, hbe⟩ | ⟨hk1, hbe⟩ | ⟨hk1, hk2, hb6⟩ |
      ⟨hk1, hbe⟩ | ⟨hk1, hk2, hb8⟩ | ⟨hk1, hbe⟩ | ⟨hk1, hn1, hn2, hn3, hn4, hb0⟩
    · -- the epilogue
      subst hbe
      refine ⟨List.nodup_nil, fun j _ hj => brz0_args hj, fun j b2 hj hb2 => ?_, fun r hr => ?_, fun x hx => ?_,
        fun j r hj hr => ?_⟩
      · rcases brz_jmps hj with c | c
        · subst c
          have hb2 : HoonMap.get g'.blocks gL.bo = some b2 := hb2
          rw [hg'a] at hb2
          cases hb2
          rfl
        · subst c
          have hb2 : HoonMap.get g'.blocks (gL.bo + 1) = some b2 := hb2
          rw [hg'b] at hb2
          cases hb2
          rfl
      · have hr : r ∈ pre.filterMap aliasDst := hr
        exact Or.inl ⟨epil, _, hAe, defs_app_left hr⟩
      · rcases List.mem_append.1 (show x ∈ pre.flatMap poleRegs ++
            finRegs (Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))) from hx) with c | c
        · have := hepiRg x (List.mem_append_left _ (by
            rw [List.flatMap_append]
            exact List.mem_append_left _ c))
          omega
        · rw [brz_regs c]
          omega
      · rw [brz0_args hj] at hr
        cases hr
    · -- the copy of the epilogue on the failed path
      subst hbe
      refine ⟨List.nodup_nil, fun j htw hj => hM.two epil _ j hepi0 htw hj, fun j b2 hj hb2 => ?_,
        fun r hr => absurd hr (defs_one0 rfl), fun x hx => ?_,
        fun j r hj hr k' hm => hM.args epil _ j r hepi0 hj hr k' (hsub k' _ hm)⟩
      · obtain ⟨b0, hb0, hp0⟩ := hpar_bw j.there b2 (hclosedS epil _ j hepi0 hj) hb2
        rw [← hp0]
        exact hM.arity epil _ j b0 hepi0 hj hb0
      · rcases List.mem_append.1 (show x ∈ [Pole.hde Tag.mean g2.re body].flatMap poleRegs ++ finRegs efin0
            from hx) with c | c
        · obtain ⟨op, hop, hxo⟩ := List.mem_flatMap.1 c
          rw [List.mem_singleton.1 hop] at hxo
          have hxo : x ∈ [g2.re] := hxo
          rw [List.mem_singleton.1 hxo]
          omega
        · have := hepiRg x (List.mem_append_right _ c)
          omega
    · -- the copy of the epilogue on the plain path
      subst hbe
      refine ⟨List.nodup_nil, fun j htw hj => hM.two epil _ j hepi0 htw hj, fun j b2 hj hb2 => ?_,
        fun r hr => absurd hr (defs_one0 rfl), fun x hx => ?_,
        fun j r hj hr k' hm => hM.args epil _ j r hepi0 hj hr k' (hsub k' _ hm)⟩
      · obtain ⟨b0, hb0, hp0⟩ := hpar_bw j.there b2 (hclosedS epil _ j hepi0 hj) hb2
        rw [← hp0]
        exact hM.arity epil _ j b0 hepi0 hj hb0
      · rcases List.mem_append.1 (show x ∈ [Pole.hme a v ff].flatMap poleRegs ++ finRegs efin0
            from hx) with c | c
        · obtain ⟨op, hop, hxo⟩ := List.mem_flatMap.1 c
          rw [List.mem_singleton.1 hop] at hxo
          have := hepiRg x (List.mem_append_left _ (List.mem_flatMap.2 ⟨Pole.hme a v ff, by simp, hxo⟩))
          omega
        · have := hepiRg x (List.mem_append_right _ c)
          omega
    · -- `last`
      subst hbe
      refine ⟨List.nodup_nil, fun j _ hj => brz0_args hj, fun j b2 hj hb2 => ?_, fun r hr => absurd hr defs_nil0,
        fun x hx => ?_, fun j r hj hr => ?_⟩
      · rcases brz_jmps hj with c | c
        · subst c
          have hb2 : HoonMap.get g'.blocks e.plain = some b2 := hb2
          rw [hg'p] at hb2
          cases hb2
          rfl
        · subst c
          have hb2 : HoonMap.get g'.blocks fail = some b2 := hb2
          rw [hg'W fail (by omega) (by omega)] at hb2
          exact (congrArg List.length (hfailP b2 hb2)).symm
      · have hx : x ∈ finRegs (Termin.brz f (jmp0 e.plain) (jmp0 fail)) := hx
        rw [brz_regs hx]
        omega
      · rw [brz0_args hj] at hr
        cases hr
    · -- the head block
      subst hbe
      refine ⟨List.nodup_nil, fun j htw _ => by simp [twoWay] at htw, fun j b2 hj hb2 => ?_, fun r hr => ?_,
        fun x hx => ?_, fun j r hj hr => ?_⟩
      · have := hop_jmp hj
        subst this
        have hb2 : HoonMap.get g'.blocks first = some b2 := hb2
        rw [hg'L first (by omega) (by omega)] at hb2
        exact (congrArg List.length (hfirstP b2 hb2)).symm
      · have hr : r ∈ ((bH.body ++ (opsC ++ softMoves topsC)) ++ [Pole.imm (A 0) gW.re]).filterMap aliasDst := hr
        rw [List.filterMap_append] at hr
        rcases List.mem_append.1 hr with c | c
        · exact Or.inl ⟨e.head, _, hAh, c⟩
        · have c : r ∈ [gW.re] := c
          rw [List.mem_singleton.1 c]
          exact Or.inr (Or.inr (by omega))
      · rcases List.mem_append.1 (show x ∈ ((bH.body ++ (opsC ++ softMoves topsC)) ++
            [Pole.imm (A 0) gW.re]).flatMap poleRegs ++ finRegs (Termin.hop (jmp0 first)) from hx) with c | c
        · obtain ⟨op, hop, hxo⟩ := List.mem_flatMap.1 c
          rcases List.mem_append.1 hop with c' | c'
          · have := hMA.regs.2.1 e.head _ hAh x (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, c', hxo⟩))
            rw [hAr] at this
            omega
          · rw [List.mem_singleton.1 c'] at hxo
            have hxo : x ∈ [gW.re] := hxo
            rw [List.mem_singleton.1 hxo]
            omega
        · exact absurd c hop0_regs
      · have := hop_jmp hj
        subst this
        have hr : some r ∈ ([] : List (Option Nat)) := hr
        cases hr
    · -- a block of the chain
      have hk6 : gp.bo ≤ k := by rw [hpbo]; exact hk1
      refine ⟨?_, fun j htw hj => R2.two k b j hk6 hb6 htw hj, fun j b2 hj hb2 => ?_, fun r hr => ?_,
        fun x hx => R2.regs k b hk6 hb6 x hx, fun j r hj hr k' hm => ?_⟩
      · have hnd : (b.par ++ b.body.filterMap aliasDst).Nodup := R2.dnd k b hk6 hb6
        exact (List.nodup_append.1 hnd).1
      · obtain ⟨hjlt, hT, _⟩ := R2.jmp k b j hk6 hb6 hj
        refine R2.arity k b j b2 hk6 hb6 hj ?_
        rcases hT with c | c
        · rw [c] at hb2 ⊢
          rw [hg'old o (by omega) (by omega) (by omega) (by omega) (by omega)] at hb2
          rw [hgLb o (by omega), ite_eq_right (by omega), hgWb o (by omega), ite_eq_right (by omega)]
          exact hb2
        · rw [hpbo] at c
          rw [hg'L j.there c (by omega)] at hb2
          exact hb2
      · rcases R2.defs k b r hk6 hb6 hr with ⟨t, ht, hx⟩ | c | c
        · obtain ⟨q, hq, hxq⟩ := dtN r (List.mem_flatMap.2 ⟨t, List.mem_reverse.1 ht, hx⟩)
          exact Or.inr (Or.inl ⟨q, hq, hxq⟩)
        · have := hFlt r c
          exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inr (by omega))
      · rcases E7 k b j r hk6 hb6 hj hr with c | c | ⟨c, _⟩
        · exact hHi r (by omega) k' (hsub k' _ hm)
        · exact hHi r (by omega) k' (hsub k' _ hm)
        · have := hFlt r c
          exact hHi r (by omega) k' (hsub k' _ hm)
    · -- `plain`
      subst hbe
      refine ⟨List.nodup_nil, fun j htw _ => by simp [twoWay] at htw, fun j b2 hj hb2 => ?_,
        fun r hr => absurd hr (defs_one0 rfl), fun x hx => ?_, fun j r hj hr => ?_⟩
      · have := hop_jmp hj
        subst this
        have hb2 : HoonMap.get g'.blocks g2.bo = some b2 := hb2
        rw [hg'J] at hb2
        cases hb2
        rfl
      · rcases List.mem_append.1 (show x ∈ [Pole.hmp e.b (flattenNeed e.ned) body].flatMap poleRegs ++
            finRegs (Termin.hop ⟨[Option.none], g2.bo⟩) from hx) with c | c
        · have := hM.regs.2.1 e.plain _ hpl x (List.mem_append_left _ c)
          omega
        · exact absurd c hopN_regs
      · have := hop_jmp hj
        subst this
        have hr : some r ∈ [(Option.none : Option Nat)] := hr
        simp at hr
    · -- a cold block
      have hk8 : gj.bo ≤ k := by rw [hjbo]; exact hk1
      refine ⟨?_, fun j htw hj => R3.two k b j hk8 hb8 htw hj, fun j b2 hj hb2 => ?_, fun r hr => ?_,
        fun x hx => ?_, fun j r hj hr k' hm => ?_⟩
      · have hnd : (b.par ++ b.body.filterMap aliasDst).Nodup := R3.dnd k b hk8 hb8
        exact (List.nodup_append.1 hnd).1
      · obtain ⟨hjlt, hT, _⟩ := R3.jmp k b j hk8 hb8 hj
        have hT : g2.bo ≤ j.there := hT
        refine R3.arity k b j b2 hk8 hb8 hj ?_
        rw [hg'W j.there hT (by omega)] at hb2
        exact hb2
      · rcases R3.defs k b r hk8 hb8 hr with c | c
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inr (by omega))
      · have := R3.regs k b hk8 hb8 x hx
        omega
      · rcases R3.arg k b j r hk8 hb8 hj hr with (⟨t, ht, e1⟩ | c) | c
        · rw [e1] at hm
          exact hSaA t ht k' (hsub k' _ hm)
        · rw [c] at hm
          exact hRubA k' hm
        · exact hHi r (by have := c.1; omega) k' (hsub k' _ hm)
    · -- the join block
      subst hbe
      refine ⟨List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun j htw _ => by simp [twoWay] at htw, fun j b2 hj hb2 => ?_,
        fun r hr => ?_, fun x hx => ?_, fun j r hj hr => ?_⟩
      · have := hop_jmp hj
        subst this
        have hb2 : HoonMap.get g'.blocks e.out = some b2 := hb2
        obtain ⟨b0, hb0, hp0⟩ := hpar_bw e.out b2 houtlt hb2
        rw [← hp0]
        exact hM.arity e.plain _ (jmp0 e.out) b0 hpl (hop_mem_jmps _) hb0
      · have hr : r ∈ [g2.re] := hr
        rw [List.mem_singleton.1 hr]
        exact Or.inr (Or.inr (by omega))
      · rcases List.mem_append.1 hx with c | c
        · have c : x ∈ [g2.re] := c
          rw [List.mem_singleton.1 c]
          omega
        · have c : x ∈ finRegs (Termin.hop (jmp0 e.out)) := c
          exact absurd c hop0_regs
      · have := hop_jmp hj
        subst this
        have hr : some r ∈ ([] : List (Option Nat)) := hr
        cases hr
    · -- an old block
      refine ⟨hM.par k b hb0, fun j htw hj => hM.two k b j hb0 htw hj, fun j b2 hj hb2 => ?_, fun r hr => ?_,
        fun x hx => ?_, fun j r hj hr k' hm => hM.args k b j r hb0 hj hr k' (hsub k' _ hm)⟩
      · obtain ⟨b1, hb1, hp1⟩ := hpar_bw j.there b2 (hclosedS k b j hb0 hj) hb2
        rw [← hp1]
        exact hM.arity k b j b1 hb0 hj hb1
      · exact Or.inl ⟨k, b, by rw [hAb, ite_eq_right hn3]; exact hb0, hr⟩
      · rcases List.mem_append.1 hx with c | c
        · have := hM.regs.1 k b hb0 x (List.mem_append_left _ c)
          omega
        · have := hM.regs.2.1 k b hb0 x c
          omega
  -- `MidN` behind the flag path
  subst hG
  subst hG'
  refine ⟨fun k b hb => (hBK k b hb).1, fun k b j hb htw hj => (hBK k b hb).2.1 j htw hj,
    fun k b j b2 hb hj hb2 => (hBK k b hb).2.2.1 j b2 hj hb2, ⟨?_, ?_⟩, ⟨hM.given.1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hgd,
    ?_, ?_, hview, ?_, ?_⟩
  · -- proxy, the definitions
    intro k b hb r hr
    rw [hgc]
    rcases (hBK k b hb).2.2.2.1 r hr with ⟨k0, b0, hb0, hd⟩ | ⟨q, hq, hx⟩ | c
    · have := hMA.proxy.1 k0 b0 hb0 r hd
      rw [hAc] at this
      exact this
    · exact hR.nprox q hq r hx
    · exact hcN r c
  · -- proxy, the bases
    intro k e' he'
    rw [hgc] at he' ⊢
    exact hM.proxy.2 k e' he'
  · -- given, below re-gen
    intro r hr
    have := hM.given.2.1 r hr
    exact ⟨by rw [hgc]; exact this.1, by rw [hgr]; omega⟩
  · -- given, no block defines one
    intro r hr k b hb hd
    rcases (hBK k b hb).2.2.2.1 r hd with ⟨k0, b0, hb0, hd0⟩ | ⟨q, hq, hx⟩ | c
    · exact hMA.given.2.2 r hr k0 b0 hb0 hd0
    · refine hM.gpre r hr e.head ?_
      rw [reqOps_some hinj he, reqOne_dsts]
      exact List.mem_flatMap.2 ⟨q, hq, hx⟩
    · have := (hM.given.2.1 r hr).2
      omega
  · -- ent
    obtain ⟨b, hb, hp⟩ := hM.ent
    have hlt : ent < g2.bo := by have := (hok.lab ent b hb).1; omega
    by_cases h1 : ent = epil
    · have h := hg'e
      rw [← h1] at h
      exact ⟨_, h, rfl⟩
    by_cases h2 : ent = e.last
    · exact absurd h2 hent.2
    by_cases h3 : ent = e.head
    · have h := hg'h
      rw [← h3] at h
      exact ⟨_, h, rfl⟩
    by_cases h4 : ent = e.plain
    · have h := hg'p
      rw [← h4] at h
      exact ⟨_, h, rfl⟩
    exact ⟨b, by rw [hg'old ent hlt h1 h2 h3 h4]; exact hb, hp⟩
  · -- regs, the definitions
    intro k b hb x hx
    rw [hgr]
    have h5 := (hBK k b hb).2.2.2.2.1
    rcases List.mem_append.1 hx with c | c
    · exact h5 x (List.mem_append_left _ c)
    · exact h5 x (defs_sub_regs b x c)
  · -- regs, the registers named
    intro k b hb x hx
    rw [hgr]
    exact (hBK k b hb).2.2.2.2.1 x (List.mem_append_right _ hx)
  · -- regs, cond
    intro k e' he'
    rw [hgc] at he'
    have := hM.regs.2.2 k e' he'
    rw [hgr]
    exact ⟨by omega, by omega⟩
  · -- args
    intro k b j r hb hj hr k'
    rw [hgc]
    exact (hBK k b hb).2.2.2.2.2 j r hj hr k'
  · -- gpre
    intro r hr k hm
    exact hM.gpre r hr k (hsub k r hm)
  · -- psrc
    intro k op r z bz hop hr hf hz
    obtain ⟨hopB, hkh⟩ := hsubO k op hop
    rw [hgc] at hr
    have hr0 := hr
    obtain ⟨x0, hx0, rfl⟩ := reads_ren _ hr
    have hx0lt : unproxy s.g.cond x0 < s.g.re :=
      unproxy_lt hM.regs.2.2 (reqOps_lt hok hinj k op hopB x0 (reads_sub hx0))
    have hkL : k < g2.bo := by
      refine Nat.lt_of_not_le fun c => ?_
      rw [hreqhi k (by omega)] at hopB
      exact absurd hopB List.not_mem_nil
    by_cases hzL : z < g2.bo
    · by_cases h1 : z = epil
      · rw [h1, hG'e] at hz
        cases hz
        exact List.not_mem_nil
      by_cases h2 : z = e.last
      · rw [h2, hG'l] at hz
        cases hz
        exact List.not_mem_nil
      by_cases h3 : z = e.head
      · rw [h3, hG'h] at hz
        cases hz
        exact List.not_mem_nil
      by_cases h4 : z = e.plain
      · rw [h4, hG'p] at hz
        cases hz
        exact List.not_mem_nil
      rw [hG'o z h4 (by omega) h3 (fun h => by have := h.1; rw [hpbo] at this; omega) h2
        (fun h => by have := h.1; rw [hjbo] at this; omega) h1 (by omega) (by omega)] at hz
      exact hMA.psrc k op _ z bz (by rw [hpreA_ne k hkh]; exact hopB) (by rw [hAc]; exact hr0)
        (hreachC k z hkL hzL hf) hz
    · by_cases h1 : z = g2.bo
      · rw [h1, hG'J] at hz
        cases hz
        intro hm
        have hm : unproxy s.g.cond x0 ∈ [g2.re] := hm
        have := List.mem_singleton.1 hm
        omega
      by_cases h2 : z < gW.bo
      · rw [hG'w z (by rw [hjbo]; omega) h2] at hz
        cases hb0 : HoonMap.get gW.blocks z with
        | none => rw [hb0] at hz; cases hz
        | some b0 =>
          rw [hb0, Option.map_some] at hz
          cases hz
          intro hm
          obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
          have hB' := R3.par z b0 r' (by rw [hjbo]; omega) hb0 hr'
          rw [unproxy_ge hok (by omega)] at e'
          omega
      by_cases h3 : z < gL.bo
      · rw [hG'c z (by rw [hpbo]; omega) h3] at hz
        cases hb0 : HoonMap.get gL.blocks z with
        | none => rw [hb0] at hz; cases hz
        | some b0 =>
          rw [hb0, Option.map_some] at hz
          cases hz
          intro hm
          obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
          obtain ⟨hE3, _⟩ := E3 z b0 r' (by rw [hpbo]; omega) hb0 hr'
          rcases hE3 with ⟨t, ht, hxt⟩ | c
          · have hrt : r' ∈ (softTriesP topsC).flatMap (fun t => flattenNeed t.2.2) :=
              List.mem_flatMap.2 ⟨t, List.mem_reverse.1 ht, hxt⟩
            rw [dtfix r' hrt] at e'
            obtain ⟨q, hq, hxq⟩ := dtN r' hrt
            refine hM.rsrc k e.head op x0 hopB hx0 ?_
            rw [← e', reqOps_some hinj he, reqOne_dsts]
            exact List.mem_flatMap.2 ⟨q, hq, hxq⟩
          · have := hFlt r' c
            rw [unproxy_ge hok (by omega)] at e'
            omega
      by_cases h4 : z = gL.bo
      · rw [h4, hG'a] at hz
        cases hz
        exact List.not_mem_nil
      by_cases h5 : z = gL.bo + 1
      · rw [h5, hG'b] at hz
        cases hz
        exact List.not_mem_nil
      rw [midView_ne0 (by omega : z ≠ 0)] at hz
      cases hb : HoonMap.get g'.blocks z with
      | none => rw [hb] at hz; cases hz
      | some b =>
        have := hg'lab z b hb
        omega
  · -- rsrc
    intro k k' op r hop hr hm
    rw [hgc] at hm
    exact hM.rsrc k k' op r (hsubO k op hop).1 hr (hsub k' _ hm)

/-- **The step with tries of a deferred `%mean`** (kind 2); the two facts of the walk are `nedPar`, `nedReq`. -/
theorem softStepTries2 : SoftStepTries2 := by
  intro need s ent giv o e g' hA hl he hr ht hk hterm hst hM hE
  obtain ⟨axs, opsC, topsC, g1, hax, hc, hnt⟩ := ht
  obtain ⟨epil, body, K2⟩ := (hA.call o e he).k2 hk hr
  exact (softStep_mean nedPar nedReq hA he hk hax hc hnt hterm (hst o e he) K2 hM hE).1

/-- **`SoftMid` from the premise of the walk.** -/
theorem softMid_of_ned (hP : SoftPre) : SoftMid :=
  softMid_of_tries hP softStepTries01 softStepTries2

/-- **`FinishOpt` from `CoerceMid` and the premise of the walk.** -/
theorem finishOpt_of_ned (hC : CoerceMid) (hP : SoftPre) : FinishOpt :=
  finishOpt_of_tries hC hP softStepTries01 softStepTries2

end Formalization.SkaModel.Total
