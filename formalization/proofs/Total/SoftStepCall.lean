import proofs.Total.SoftStepTail
import proofs.Total.MergeMid
import proofs.Total.ConvReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# One `softEmit` of a call with tries

`softStep_call`: the step of `SoftStepN` for an open call of kind 0 whose cuts hand on a cell, on the free path
(the bond block names no register of the tries: (FREE-YES), `CallOK.tries`).  The text of `+soft-emit` behind
`+soft-cons` takes registers for the parts of the product (`Text0`: `opt`, `mer`, `pv`), emits the merge block
`mer movs hop out` at the old `bo-gen` (the moves into the registers `pros`), rewrites `plain` to the call into `opt`
that hops to the merge block with `opt`, emits the cold call `pes` (`+conv` into `pv`, to the merge block), `fail0`, the
walks, the chain of the tries, and rewrites the head and `last`.

The proof is the one of `softStep_tail` with one more stage: behind the cuts (`softStep_cut`) the merge
(`merge_mid`, `merge_ext`), then the free path (`cold_reg`, `freeExt_of_reg`, `free_mid`) from the state behind the
merge.  The blocks behind `plain` are the merge block and what the open code reaches from `out` (`Reach`); what they
read is `FailD` (`K0OK.live`, `K0OK.hooks`), so no register of the tries and none of `opt`.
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

variable {mine : Formalization.SkaModel.Rets}

theorem imm_noread {u : Nat → Nat} {n : Noun} {x r : Nat} (h : r ∈ aliasReads (renPole u (Pole.imm n x))) :
    False := by
  have h : r ∈ [u x].erase (u x) := h
  simp at h

/-! ## The blocks that the open code reaches -/

/-- A label that the open code reaches from a block is a block. -/
theorem reach_blk {s : GenSf TM} (hok : StOK s) (hterm : TermL s.g.blocks s.g.bo) {a : Nat}
    (ha : (HoonMap.get s.g.blocks a).isSome = true) {x : Nat} (h : Reach s a x) :
    (HoonMap.get s.g.blocks x).isSome = true := by
  induction h with
  | refl => exact ha
  | @jmp x b j _ hb hj ih =>
    rw [get_unpM] at hb
    cases hb0 : HoonMap.get s.g.blocks x with
    | none => rw [hb0] at hb; cases hb
    | some b0 =>
      rw [hb0] at hb
      cases hb
      have hj : j ∈ getJmps (renFin (unproxy s.g.cond) b0.fin) := hj
      rw [getJmps_ren] at hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
      exact (hterm.fin x b0 hb0).tgt j0.there (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j0, hj0, rfl⟩)
  | @soft x c _ hc hk ih =>
    have sh := hok.dom.shape x c hc
    have hk2 := sh.kin
    by_cases h0 : c.kin = 0
    · have hp := sh.plain0 h0
      exact (hterm.fin c.plain _ hp).tgt c.out (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨jmp0 c.out, hop_mem_jmps _, rfl⟩)
    · obtain ⟨b, hb, hf⟩ := sh.plain2 (by omega)
      exact (hterm.fin c.plain b hb).tgt c.out (by
        rw [finTargets_getJmps, hf]
        exact List.mem_map.2 ⟨jmp0 c.out, hop_mem_jmps _, rfl⟩)

/-! ## The rest of `+soft-emit` of a call on the free path -/

set_option maxHeartbeats 3200000 in
/-- **`softEmitRest` of a call (kind 0) whose bond block names no register of the tries**: the state `g3` behind
the new registers (up to `R0`), the merge block and the rewrite of `plain`; the block `pes` at its `bo-gen`, the block
`fail0`, the walks, the chain of the tries from `plain`, and the two rewrites of the head and of `last`. -/
theorem call_open {o : Nat} {e : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {hfin : Termin}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 g' : Comp.Gen TM} {bodyO : List Pole}
    (hk : e.kin = 0) (hd2 : g2.drop = false)
    (hlab2 : ∀ k b, HoonMap.get g2.blocks k = some b → k < g2.bo)
    (hbO : HoonMap.get g2.blocks o = some ⟨[], bodyO, Termin.hop (jmp0 e.last)⟩) (hol : o ≠ e.last)
    (hopl : o ≠ e.plain) (hplt : e.plain < g2.bo)
    (hfy : ∀ p ∈ bodyO, ∀ x ∈ poleRegs p, ∀ t ∈ tries, x ∉ flattenNeed t.2.2)
    (hrest : softEmitRest mine o e ops tries (jmp0 o) (jmp0 e.plain) hfin wal kon rub g2 = some ((), g')) :
    ∃ R0 opt mer pv movs konP g3 gp fail0 gf fail gW first g6, Text0 e g2.re R0 opt mer pv movs konP ∧
      g3.bo = g2.bo + 1 ∧ g3.re = R0 ∧ g3.cond = g2.cond ∧ g3.drop = false ∧
      (∀ k, HoonMap.get g3.blocks k =
        if k = e.plain then
          some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, g2.bo⟩⟩
        else if k = g2.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
        else HoonMap.get g2.blocks k) ∧
      (emit ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, g2.bo⟩⟩ : CM TM Nat) g3 =
        some (g3.bo, gp) ∧
      (emit ⟨[], kon, Termin.hop (jmp0 g3.bo)⟩ : CM TM Nat) gp = some (fail0, gf) ∧
      (softWalksM wal fail0 : CM TM Nat) gf = some (fail, gW) ∧
      ((tries.map fun t => (t.2.1, t.2.2)).foldlM
        (fun nxt (rm : Nat × Need) => monoTryLoop fail rm.2 rm.1 nxt) e.plain : CM TM Nat) gW = some (first, g6) ∧
      (g6.drop = false → g' = { g6 with blocks := (HoonMap.put (HoonMap.put g6.blocks e.head ⟨[], ops, hfin⟩) e.last ⟨[], [], Termin.hop (jmp0 first)⟩) }) := by
  unfold softEmitRest at hrest
  rw [ite_eq_right (by rw [hk]; decide), ite_eq_right (by rw [hk]; decide), ite_eq_left hk] at hrest
  obtain ⟨pes, gp, hp1, hrest⟩ := bindC_some hrest
  obtain ⟨opt, ga, ha, hp1⟩ := bindC_some hp1
  obtain ⟨e1, eo⟩ := regsN_spec _ _ _ _ ha
  subst e1
  obtain ⟨mer, gb, hb, hp1⟩ := bindC_some hp1
  obtain ⟨e1, em⟩ := regsN_spec _ _ _ _ hb
  subst e1
  obtain ⟨⟨o0, orest⟩, gl, hl, hp1⟩ := bindC_some hp1
  obtain ⟨eol, e1⟩ : opt = o0 :: orest ∧ gl = { { g2 with re := g2.re + e.ret.size } with
      re := g2.re + e.ret.size + e.ret.size } := by
    cases opt with
    | nil => cases hl
    | cons a l => cases hl; exact ⟨rfl, rfl⟩
  subst e1
  obtain ⟨movs, gc, hmv, hp1⟩ := bindC_some hp1
  obtain ⟨mv, hmv1, hmv2⟩ := Option.map_eq_some_iff.1 (show (movsOf mer e.pros).map _ = some (movs, gc) from hmv)
  cases hmv2
  obtain ⟨merge, gd, hm, hp1⟩ := bindC_some hp1
  obtain ⟨em1, egd⟩ := emitC_at (by exact hd2) hm
  subst em1
  obtain ⟨uu, g1e, hem, hp1⟩ := bindC_some hp1
  have hdd : gd.drop = false := by rw [egd]; exact hd2
  have eg1 := emirC_at hdd hem
  obtain ⟨proPes, gp1, hr1, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at hr1
  subst e1; subst e2
  obtain ⟨pv, gp2, hr2, hp1⟩ := bindC_some hp1
  obtain ⟨e1, epv⟩ := regsN_spec _ _ _ _ hr2
  subst e1
  obtain ⟨konP, ge, hcv, hp1⟩ := bindC_some hp1
  have c1 := (conv_regs _ _ _ _ _ _ hcv).1
  have hre1 : g1e.re = g2.re + 2 * e.ret.size := by rw [eg1, egd]; show g2.re + e.ret.size + e.ret.size = _; omega
  have T : Text0 e g2.re ge.re opt mer pv movs konP := by
    refine ⟨eo, em, ?_, hmv1, ⟨_, _, (by rw [← hre1]; exact hcv), ?_, rfl⟩⟩
    · rw [← hre1]; exact epv
    · show g1e.re + 1 + e.ret.size = _
      omega
  have ege : ge = { gd with re := ge.re, blocks := (HoonMap.put gd.blocks e.plain
      ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, g2.bo⟩⟩) } := by
    rw [c1, eg1, eol]
    rfl
  have hde : ge.drop = false := by rw [ege]; exact hdd
  have hp1 : (emit ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, g2.bo⟩⟩ :
      CM TM Nat) ge = some (pes, gp) := by
    rw [← hre1]
    exact hp1
  obtain ⟨ep, egp⟩ := emitC_at hde hp1
  subst ep
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  have hdp : gp.drop = false := by rw [egp]; exact hde
  obtain ⟨ef, egf⟩ := emitC_at hdp hf1
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  dsimp only at hrest
  obtain ⟨gg, gg', hget, hrest⟩ := bindC_some hrest
  have eget : some (gW, gW) = some (gg, gg') := hget
  cases eget
  have hdf : gf.drop = false := by rw [egf]; exact hdp
  have hbd : gd.bo = g2.bo + 1 := by rw [egd]
  have hbe : ge.bo = g2.bo + 1 := by rw [ege]; exact hbd
  have hce : ge.cond = g2.cond := by rw [ege, egd]
  have hbp : gp.bo = g2.bo + 2 := by rw [egp]; show ge.bo + 1 = _; omega
  have hbf : gf.bo = g2.bo + 3 := by rw [egf]; show gp.bo + 1 = _; omega
  have hgete : ∀ k, HoonMap.get ge.blocks k =
      if k = e.plain then
        some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, g2.bo⟩⟩
      else if k = g2.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
      else HoonMap.get g2.blocks k := by
    intro k
    rw [ege, egd]
    show HoonMap.get (HoonMap.put (HoonMap.put g2.blocks g2.bo _) e.plain _) k = _
    rw [HoonMap.get_put, HoonMap.get_put]
  have hgetp : ∀ k, HoonMap.get gp.blocks k =
      if k = ge.bo then some ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, g2.bo⟩⟩
      else HoonMap.get ge.blocks k := by
    intro k
    rw [egp]
    exact HoonMap.get_put _ _ _ _
  have hgetf : ∀ k, HoonMap.get gf.blocks k =
      if k = gp.bo then some ⟨[], kon, Termin.hop (jmp0 ge.bo)⟩ else HoonMap.get gp.blocks k := by
    intro k
    rw [egf]
    exact HoonMap.get_put _ _ _ _
  have hlabf : ∀ k b, HoonMap.get gf.blocks k = some b → k < gf.bo := by
    intro k b hb
    rw [hgetf] at hb
    split at hb
    · omega
    · rw [hgetp] at hb
      split at hb
      · omega
      · rw [hgete] at hb
        split at hb
        · omega
        · split at hb
          · omega
          · have := hlab2 k b hb
            omega
  have hoL : o < g2.bo := hlab2 o _ hbO
  have hbOf : HoonMap.get gf.blocks o = some ⟨[], bodyO, Termin.hop (jmp0 e.last)⟩ := by
    rw [hgetf, ite_eq_right (by omega), hgetp, ite_eq_right (by omega), hgete, ite_eq_right hopl, ite_eq_right (by omega)]
    exact hbO
  obtain ⟨_, SW, _⟩ := softWalksM_grow (P := fun x => x = fail0) (g0 := gf) wal fail0 gf gW fail hw1
    (Grow.refl _ hdf hlabf)
    ⟨by omega, by rw [hgetf, ite_eq_left ef]; rfl, Or.inl rfl⟩
  have hbOW := SW.get (by omega : o < gf.bo) hbOf
  cases hF : softFreeF gW.blocks e.last ((tries.map fun (_, _, n) => flattenNeed n).flatten)
      (softFuel gW.blocks) [o] [] with
  | none => rw [hF] at hrest; cases hrest
  | some bb =>
    cases bb with
    | false =>
      refine absurd hF (softFreeF_yes hbOW hol (fun p hp x hx hd => ?_) _)
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hd
      obtain ⟨⟨a, r, n⟩, ht, rfl⟩ := List.mem_map.1 hl
      exact hfy p hp x hx (a, r, n) ht hxl
    | true =>
      rw [hF] at hrest
      obtain ⟨first, g6, hfold, hrest⟩ := bindC_some hrest
      obtain ⟨u1, g7, h1, h2⟩ := bindC_some hrest
      refine ⟨ge.re, opt, mer, pv, movs, konP, ge, gp, fail0, gf, fail, gW, first, g6, T, hbe, rfl, hce, hde, hgete, ?_, hf1, hw1, ?_, fun hd6 => ?_⟩
      · rw [hbe] at hp1 ⊢
        exact hp1
      · rw [List.foldlM_map]
        exact hfold
      · have e7 := emirC_at hd6 h1
        subst e7
        exact emirC_at (g := { g6 with blocks := HoonMap.put g6.blocks e.head ⟨[], ops, hfin⟩ }) hd6 h2

/-! ## The step -/

set_option maxHeartbeats 25600000 in
/-- **One `softEmit` of a call with tries** (see the head of the file). -/
theorem softStep_call {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hA : AllOK mine need s) (he : HoonMap.get s.soft o = some e) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Comp.Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ [])
    (hterm : TermL s.g.blocks s.g.bo) (hent : ent ≠ o ∧ ent ≠ e.last)
    (hM : MidN s.g ent giv (reqOps s.soft)) (hE : softEmit mine o e s.g = some ((), g')) :
    MidN g' ent giv (reqOps (HoonMap.del s.soft o)) ∧
      ∀ N0, N0 ≤ s.g.re → CallLt N0 e → Census s.g g' N0 (fun _ => False) := by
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
  have hreqne : e.req ≠ [] := by
    intro h0
    rw [h0] at hc
    have e0 : some ((([] : List Pole), ([] : List (Nat × Nat × Need))), s.g) = some ((opsC, topsC), g1) := hc
    cases e0
    exact hnt rfl
  have hK0 := hC.k0 hk hreqne
  have hpl := sh.plain0 hk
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
  obtain ⟨R0, opt, mer, pv, movs, konP, g3, gp, fail0, gf, fail, gW, first, g6, T, h3bo, h3re, h3cd, h3dr, h3bl, hp1, hf1, hw1, hfold, hfin'⟩ :=
    call_open hk hd2 hlab2 hbO2 (by omega) (by omega) (by omega) (hfyO _ hbO) hrest
  have hR3 := T.le
  have hsz := T.size_pos
  obtain ⟨hproR, hproL⟩ := hok.soft.pros o e he hk
  have hpne : e.pros ≠ [] := fun h => by
    rw [h] at hproL
    simp only [List.length_nil] at hproL
    omega
  obtain ⟨mv1, mv2, mv3⟩ := movs_static mer e.pros movs T.movsE (by rw [T.merL, hproL])
  obtain ⟨ps1, ps2, ps3, ps4, ps5⟩ := pes_static T rub
  -- the open code behind `out`
  have hout : (HoonMap.get s.g.blocks e.out).isSome = true :=
    (hterm.fin e.plain _ hpl).tgt e.out (by
      rw [finTargets_getJmps]
      exact List.mem_map.2 ⟨jmp0 e.out, hop_mem_jmps _, rfl⟩)
  have hRx : ∀ x, Reach s e.out x → x ≠ 0 ∧ x < s.g.bo ∧ x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain ∧ x ≠ o := by
    intro x hx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (reach_blk hok hterm hout hx)
    have h1 := (hterm.lab x b hb).1
    have h2 := (hok.lab x b hb).1
    obtain ⟨a1, a2, a3, a4⟩ := hK0.aftN x hx
    exact ⟨by omega, h2, a1, a2, a3, a4⟩
  have haft := hRx e.out Reach.refl
  -- the block `pes`
  have hlab3 : ∀ k b, HoonMap.get g3.blocks k = some b → k < g3.bo := by
    intro k b hb
    rw [h3bl] at hb
    rw [h3bo]
    split at hb
    · omega
    · split at hb
      · omega
      · have := hlab2 k b hb
        omega
  obtain ⟨_, hbp, hrp, hcp, hdp', hgetpN, R1⟩ := reg_emit (B := g1.re) (lo0 := g3.bo) (fun _ => g3.bo)
    (T := fun t => t = s.g.bo) (Src := fun _ r => r = rub) (ASrc := fun _ => False)
    (Dfs := fun r => g2.re + 2 * e.ret.size ≤ r ∧ r < R0)
    hp1 h3dr hlab3
    (fun j hj => by
      have := hop_jmp hj
      subst this
      exact ⟨by show g2.bo < g3.bo; omega, hL⟩)
    (Nat.le_refl _)
    (fun i r hr => by
      rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨hi, hf⟩
      · exact Or.inr ((ps1.read hop hrr).symm)
      · have hf : r ∈ pv := by simpa [finRegs, jmpRegs] using hf
        refine Or.inr (Or.inl ?_)
        rw [hi]
        show r ∈ (List.take (_ :: konP).length (_ :: konP)).filterMap aliasDst
        rw [List.take_length]
        exact ps4 r hf)
    ps3 ps2
    (fun r hr => absurd hr List.not_mem_nil)
    (fun j hj r hr => by
      have := hop_jmp hj
      subst this
      have hr' : r ∈ pv := by simpa using hr
      have := T.pvM hr'
      exact Or.inr ⟨by omega, ps4 r hr'⟩)
    (fun j hj b2 hb2 => by
      have := hop_jmp hj
      subst this
      have hb2 : HoonMap.get g3.blocks g2.bo = some b2 := hb2
      rw [h3bl, ite_eq_right (by omega), ite_eq_left rfl] at hb2
      cases hb2
      show (pv.map some).length = mer.length
      rw [List.length_map, T.pvL, T.merL])
    (fun htw => by
      have htw : false = true := htw
      cases htw)
    (fun r hr => by
      rw [h3re]
      have hr : r ∈ (softCallS e rub (g2.re + 2 * e.ret.size) :: konP).flatMap poleRegs ++
          finRegs (Termin.hop ⟨pv.map some, g2.bo⟩) := hr
      rcases List.mem_append.1 hr with c | c
      · obtain ⟨op, hop, hx⟩ := List.mem_flatMap.1 c
        rcases ps5 op hop r hx with c | c
        · omega
        · exact c.2
      · have c : r ∈ pv := by simpa [finRegs, jmpRegs] using c
        have := T.pvM c
        omega)
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
  -- the new blocks
  have hrf : reqFlat ((softTriesP topsC).map fun t => (t.2.1, t.2.2)) =
      (softTriesP topsC).flatMap fun t => flattenNeed t.2.2 := by
    unfold reqFlat
    rw [List.flatMap_map]
  obtain ⟨hfirst, hfL, lo, R, hP, hdK, hfp⟩ := cold_reg (B := g1.re) (N := g3.bo) (K := s.g.re) (M := g2.re)
    (Sx := fun r => (∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r)
    (Sa := fun r => ∃ t ∈ topsC, r = t.2.1)
    (plain := e.plain) (req := (softTriesP topsC).map fun t => (t.2.1, t.2.2))
    R1 rfl hbp (by rw [hdp']; exact h3dr)
    (fun b2 hb2 => by
      rw [hgetpN] at hb2
      cases hb2
      rfl)
    (fun t ht => by
      have ht : t = s.g.bo := ht
      omega)
    (fun r hr => by
      have hr : g2.re + 2 * e.ret.size ≤ r ∧ r < R0 := hr
      exact ⟨by omega, by rw [hrp, h3re]; exact hr.2⟩)
    h2re (by rw [h3re]; omega) hle (by rw [h3re]; omega) (by rw [h3bo]; omega)
    (fun b2 hb2 => by
      rw [h3bl, ite_eq_left rfl] at hb2
      cases hb2
      rfl)
    hf1 hw1 hfold
    (fun w hw => by
      obtain ⟨⟨p, hp, e1⟩, hn, hge, hlt⟩ := hwalS w hw
      obtain ⟨t, ht, e2⟩ := htomS p hp
      have := htsrc t ht
      exact ⟨by rw [e1, e2, h3re]; omega, hlt, hge, hn, Or.inl ⟨t, ht, by rw [e1, e2]⟩, ⟨t, ht, by rw [e1, e2]⟩⟩)
    hwnd hknd hkd hkw
    (fun p hp x hx => by
      have := hkonlt p hp x hx
      rw [h3re]
      omega)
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
    (by rw [hrf]; exact dtnd)
    (fun x hx => by rw [hrf] at hx; exact dtlt x hx)
    (fun rm hrm => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hrm
      obtain ⟨t, ht, e2, _⟩ := tries_mem ht'
      have := htsrc t ht
      exact ⟨by show t'.2.1 < g3.re; rw [e2, h3re]; omega, Or.inl ⟨t, ht, e2⟩⟩)
    (by
      obtain ⟨t', ht'⟩ := List.exists_mem_of_ne_nil _ hnt
      obtain ⟨hh, tt, e1⟩ := tries_pair ht'
      exact ⟨_, List.mem_map.2 ⟨t', ht', rfl⟩, by show t'.2.2 ≠ Need.none; rw [e1]; exact fun h => by cases h⟩)
  -- the code behind
  have hd6 : g6.drop = false := by rw [R.drop]; exact h3dr
  have hg' := hfin' hd6
  have hgb : ∀ k, HoonMap.get g'.blocks k =
      if k = e.last then some ⟨[], [], Termin.hop (jmp0 first)⟩
      else if k = e.head then some ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩
      else HoonMap.get g6.blocks k := by
    intro k
    rw [hg']
    show HoonMap.get (HoonMap.put (HoonMap.put g6.blocks e.head _) e.last _) k = _
    rw [HoonMap.get_put, HoonMap.get_put]
  have h6c : g6.cond = s.g.cond := by rw [R.cond, h3cd, h2cd, hcd]
  have hgc : g'.cond = s.g.cond := by rw [hg']; exact h6c
  have hgr : g'.re = g6.re := by rw [hg']
  have hgd : g'.drop = false := by rw [hg']; exact hd6
  have h6re := R.re
  -- the two views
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
  -- the state behind the merge
  obtain ⟨gM, hgM⟩ : ∃ gM : Comp.Gen TM, gM = { g3 with blocks := HoonMap.put g3.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } :=
    ⟨_, rfl⟩
  have hMb : ∀ k, HoonMap.get gM.blocks k =
      if k = e.head then some (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)
      else HoonMap.get g3.blocks k := by
    intro k
    rw [hgM]
    exact HoonMap.get_put _ _ _ _
  have hMc : gM.cond = s.g.cond := by
    rw [hgM]
    show g3.cond = _
    rw [h3cd, h2cd, hcd]
  have hMr : gM.re = R0 := by rw [hgM]; exact h3re
  have hMd : gM.drop = false := by rw [hgM]; exact h3dr
  have hMblk : ∀ k, HoonMap.get gM.blocks k =
      if k = e.plain then
        some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩
      else if k = s.g.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
      else HoonMap.get gA.blocks k := by
    intro k
    rw [hMb, h3bl, hAb, hL, h2bl, hbl]
    by_cases h1 : k = e.head
    · have h2 : k ≠ e.plain := by omega
      have h3 : k ≠ s.g.bo := by omega
      simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
    · simp only [ite_eq_right h1]
  have hpA : HoonMap.get gA.blocks e.plain =
      some ⟨[], softCallAt e (flattenNeed e.ned) e.pros, Termin.hop (jmp0 e.out)⟩ := by
    rw [hAb, ite_eq_right (by omega)]
    exact hpl
  have hprepA : preA e.plain = [] := by
    rw [hpreA_ne e.plain (by omega)]
    exact hreq0 e.plain (by simp [ownL]) (by omega)
  have hpremA : preA s.g.bo = [] := by
    rw [hpreA_ne s.g.bo (by omega)]
    exact hreqhi s.g.bo (Nat.le_refl _)
  have hmgt : ∀ a ∈ mer, g2.re ≤ a ∧ a < R0 := fun a h => by have := T.merM h; omega
  have hogt : ∀ a ∈ opt, g2.re ≤ a ∧ a < R0 := fun a h => by have := T.optM h; omega
  have hom : ∀ a ∈ opt, a ∉ mer := fun a h h' => by have := T.optM h; have := T.merM h'; omega
  have hmA : HoonMap.get gA.blocks s.g.bo = none := by
    rw [hAb, ite_eq_right (by omega)]
    cases hb : HoonMap.get s.g.blocks s.g.bo with
    | none => rfl
    | some b => exact absurd (hok.lab _ b hb).1 (Nat.lt_irrefl _)
  have hclA : ∀ x b j, HoonMap.get gA.blocks x = some b → j ∈ getJmps b.fin → j.there ≠ s.g.bo := by
    intro x b j hb hj
    obtain ⟨b0, hb0, hfin, _⟩ := holdA x b hb
    have := (hok.lab x b0 hb0).2 j.there
      (by rw [finTargets_getJmps, hfin]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
    omega
  have hentm : ent ≠ s.g.bo := by
    obtain ⟨be, hbe, _⟩ := hM.ent
    have := (hok.lab ent be hbe).1
    omega
  have hpm : e.plain ≠ s.g.bo := by omega
  have MX := merge_ext (gM := gM) (m := s.g.bo) hMA hpA hprepA hpremA
    (callAt_dsts hpne) (callAt_dsts T.optne) mv1 T.optN T.merN
    (fun i op r hop hr => (callAt_reads _ _ _ _ _ hop hr).2.2) mv2 mv3 hmA (by omega) hp0 hclA hentm
    (fun a h => by have := hogt a h; rw [hAr]; omega) (fun a h => by have := hmgt a h; rw [hAr]; omega) hom hpreAlt
    (hMc.trans hAc.symm) hMblk
  have hMM : MidN gM ent giv preA := merge_mid (m := s.g.bo) hMA hpA hprepA hpremA
    (callAt_dsts hpne) (callAt_dsts T.optne) mv1 T.optN T.merN (by rw [T.optL, T.merL])
    (fun i op r hop hr => (callAt_reads _ _ _ _ _ hop hr).2.2) mv2 mv3
    (fun op hop x hx => by
      rcases softCallAt_regs T.optne op hop x hx with c | c
      · exact Or.inl c
      · exact Or.inr ⟨_, List.mem_cons_self, by rw [poleRegs_softCallP]; exact List.mem_cons_of_mem _ c⟩)
    hmA (by omega) hp0 hclA hentm
    (fun a h => by have := hogt a h; rw [hAr]; omega) (fun a h => by have := hmgt a h; rw [hAr]; omega) hom
    (fun a h => by rw [hMr]; exact (hogt a h).2) (fun a h => by rw [hMr]; exact (hmgt a h).2)
    hpreAlt (hMc.trans hAc.symm) (by rw [hAr, hMr]; omega) hMd hMblk
  obtain ⟨GM, hGM⟩ : ∃ GM : BG, GM = midView gM ent giv preA := ⟨_, rfl⟩
  rw [hAc, ← hG, ← hGM] at MX
  have hGMI : GInv (fun _ => False) GM 0 := by rw [hGM]; exact hMM.view
  have AVM := av_of_first hGMI.gFirst
  have hGp := MX.hp
  have hMp := MX.hp'
  have hMm := MX.hm'
  have hGh' : G' e.head = some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)),
      Termin.hop ⟨[], o⟩⟩ := by
    have h1 := vAt' e.head hh0 [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin
      (by rw [hgb, ite_eq_right (by omega), ite_eq_left rfl])
    rw [hpre', ite_eq_left rfl, hfH] at h1
    simp only [List.map_nil, List.append_nil] at h1
    exact h1
  have hGl' : G' e.last = some ⟨[], [], Termin.hop ⟨[], first⟩⟩ := by
    have h1 := vAt' e.last hl0 [] [] (Termin.hop (jmp0 first)) (by rw [hgb, ite_eq_left rfl])
    rw [hpre', ite_eq_right (by omega), hreq0 e.last (by simp [ownL]) (by omega)] at h1
    exact h1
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
  -- the view before the step, away from the head
  have hG0eq : ∀ x, x ≠ e.head → G x = midView s.g ent giv (reqOps s.soft) x := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, hG]
      unfold midView
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [hG, midView_ne0 hx0, midView_ne0 hx0, hAc, hAb, ite_eq_right hx, hpreA_ne x hx]
  -- a path of the view from a block behind `out` stays behind `out`, and is a path of the view before the step
  have hLA : ∀ x z, GFrom G x z → Reach s e.out x →
      Reach s e.out z ∧ GFrom (midView s.g ent giv (reqOps s.soft)) x z := by
    intro x z hf
    induction hf with
    | refl x => exact fun hR => ⟨hR, GFrom.refl x⟩
    | @step x z b j hb hj _ ih =>
      intro hR
      obtain ⟨hx0, _, hxh, _, _, _⟩ := hRx x hR
      rcases hGj x b j hb hj with ⟨h0, _⟩ | ⟨_, b0, hb0, j0, hj0, rfl⟩
      · exact absurd h0 hx0
      · have hRj : Reach s e.out (renJmp (unproxy s.g.cond) j0).there :=
          Reach.jmp hR
            (show HoonMap.get (unpM s.g) x = some (renBlob (unproxy s.g.cond) b0) by
              rw [get_unpM, hb0, Option.map_some])
            (show renJmp (unproxy s.g.cond) j0 ∈ getJmps (renFin (unproxy s.g.cond) b0.fin) by
              rw [getJmps_ren]
              exact List.mem_map.2 ⟨j0, hj0, rfl⟩)
        obtain ⟨hRz, hfz⟩ := ih hRj
        exact ⟨hRz, GFrom.step ((hG0eq x hxh).symm.trans hb) hj hfz⟩
  have hXo : ∀ x, GFrom GM s.g.bo x → x = s.g.bo ∨ Reach s e.out x := by
    intro x hx
    by_cases hxm : x = s.g.bo
    · exact Or.inl hxm
    · exact Or.inr ((hLA e.out x ((MX.reach hx hxm).2 rfl) Reach.refl).1)
  have hXoN : ∀ x, GFrom GM s.g.bo x → x < g3.bo ∧ x ≠ e.head ∧ x ≠ o ∧ x ≠ e.last := by
    intro x hx
    rcases hXo x hx with c | c
    · exact ⟨by omega, by omega, by omega, by omega⟩
    · obtain ⟨_, a1, a2, a3, _, a5⟩ := hRx x c
      exact ⟨by omega, a2, a5, a3⟩
  -- the view behind the merge
  have hGMh : GM e.head = some ⟨[], (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)) ++
      (tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)), Termin.hop ⟨[], o⟩⟩ := by
    rw [MX.hoth e.head (by omega) (by omega)]
    exact hGh
  have hGMo : GM o = some ⟨[], bodyO.map (renPole (unproxy s.g.cond)), Termin.hop ⟨[], e.last⟩⟩ := by
    rw [MX.hoth o (by omega) (by omega)]
    exact hGo
  have hGMl : GM e.last = some ⟨[], [], Termin.hop ⟨[], e.plain⟩⟩ := by
    rw [MX.hoth e.last (by omega) (by omega)]
    exact hGl
  have hGMj : ∀ x b j, GM x = some b → j ∈ getJmps b.fin →
      (x = e.plain ∧ j = ⟨opt.map some, s.g.bo⟩) ∨ (x = s.g.bo ∧ j = ⟨[], e.out⟩) ∨
      (x ≠ e.plain ∧ x ≠ s.g.bo ∧ G x = some b) := by
    intro x b j hb hj
    rcases MX.blk hb with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨h1, h2, hb0⟩
    · exact Or.inl ⟨hx, hop_jmp hj⟩
    · exact Or.inr (Or.inl ⟨hx, hop_jmp hj⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, hb0⟩)
  have predOM : ∀ x b j, GM x = some b → j ∈ getJmps b.fin → j.there = o → x = e.head := by
    intro x b j hb hj hjo
    rcases hGMj x b j hb hj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have hjo : s.g.bo = o := hjo
      omega
    · exact absurd hjo haft.2.2.2.2.2
    · exact predO x b j hb0 hj hjo
  have predLM : ∀ x b j, GM x = some b → j ∈ getJmps b.fin → j.there = e.last → x = o := by
    intro x b j hb hj hjl
    rcases hGMj x b j hb hj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have hjl : s.g.bo = e.last := hjl
      omega
    · exact absurd hjl haft.2.2.2.1
    · exact predL x b j hb0 hj hjl
  have hclosedM : ∀ x b j, GM x = some b → j ∈ getJmps b.fin → j.there < g3.bo := by
    intro x b j hb hj
    rcases hGMj x b j hb hj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · show s.g.bo < g3.bo
      omega
    · show e.out < g3.bo
      have := haft.2.1
      omega
    · have := hclosedG x b j hb0 hj
      omega
  have hfreshM : ∀ x, g3.bo ≤ x → GM x = none := by
    intro x hx
    rw [MX.hoth x (by omega) (by omega)]
    exact hfreshG x (by omega)
  have hGMlt : ∀ k b, GM k = some b → (∀ r ∈ blockDefs b, r < g1.re ∨ r ∈ opt ∨ r ∈ mer) ∧
      ∀ i r, ReadAt b i r → r < g1.re ∨ r ∈ opt ∨ r ∈ mer := by
    intro k b hb
    rcases MX.blk hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · refine ⟨fun r hr => ?_, fun i r hr => ?_⟩
      · rw [MX.dP] at hr
        exact Or.inr (Or.inl hr)
      · rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨_, hf⟩
        · obtain ⟨op0, h0, h1⟩ := MX.hrd _ _ _ hop hrr
          exact Or.inl ((hGlt e.plain _ hGp).2 0 r (readAt_body (i := 0) h0 h1))
        · exact Or.inr (Or.inl (by simpa [finRegs, jmpRegs] using hf))
    · refine ⟨fun r hr => ?_, fun i r hr => ?_⟩
      · rw [MX.dM] at hr
        rcases List.mem_append.1 hr with c | c
        · exact Or.inr (Or.inr c)
        · exact Or.inl ((hGlt e.plain _ hGp).1 r (by rw [MX.dG]; exact c))
      · rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨_, hf⟩
        · exact Or.inr (Or.inr (MX.hrm op (List.mem_of_getElem? hop) r hrr))
        · exact absurd hf List.not_mem_nil
    · exact ⟨fun r hr => Or.inl ((hGlt k b hb0).1 r hr), fun i r hr => Or.inl ((hGlt k b hb0).2 i r hr)⟩
  have hnewR : ∀ r, g1.re ≤ r → r ∉ opt → r ∉ mer →
      unproxy s.g.cond r = r ∧ ¬ GDefd GM r ∧ ¬ GRead GM r := by
    intro r h1 h2 h3
    refine ⟨unproxy_ge hok (by omega), ?_, ?_⟩
    · rintro ⟨k, b, hb, hd⟩
      rcases (hGMlt k b hb).1 r hd with c | c | c
      · omega
      · exact h2 c
      · exact h3 c
    · rintro ⟨k, b, i, hb, hd⟩
      rcases (hGMlt k b hb).2 i r hd with c | c | c
      · omega
      · exact h2 c
      · exact h3 c
  -- the view behind, at the old and at the new labels
  have hold' : ∀ x, x < g3.bo → x ≠ e.head → x ≠ e.last → G' x = GM x := by
    intro x hx hxh hxl
    by_cases hx0 : x = 0
    · rw [hx0, hGM, hG']
      unfold midView
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [hGM, hG', midView_ne0 hx0, midView_ne0 hx0, hgc, hMc, hgb, ite_eq_right hxl, ite_eq_right hxh, R.keep x hx, hMb,
        ite_eq_right hxh, hpre', ite_eq_right hxh, hpreA_ne x hxh]
  have hnewG : ∀ x, g3.bo ≤ x → G' x = (HoonMap.get g6.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x hx
    have hx0 : x ≠ 0 := by omega
    have hxl : x ≠ e.last := by omega
    have hxh : x ≠ e.head := by omega
    rw [hG', midView_ne0 hx0, hgc, hgb, ite_eq_right hxl, ite_eq_right hxh, hpre', ite_eq_right hxh, hreqhi x (by omega)]
    cases HoonMap.get g6.blocks x with
    | none => rfl
    | some b =>
      simp only [Option.map_some, List.append_nil]
      rfl
  -- the registers of the tries
  have hXd : ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst =
      (softTriesP topsC).flatMap fun t => flattenNeed t.2.2 := by
    rw [defs_ren, tryOps_dsts]
    exact map_fix _ dtfix
  have hoR : ∀ i r, ReadAt ⟨[], bodyO.map (renPole (unproxy s.g.cond)), Termin.hop ⟨[], e.last⟩⟩ i r →
      r ∉ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst := by
    intro i r hr hm
    rw [hXd] at hm
    rcases readAt_cases hr with ⟨op', hop', hr'⟩ | c
    · obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hop'
      obtain ⟨x, hx, rfl⟩ := reads_ren _ hr'
      cases hcx : HoonMap.get s.g.cond x with
      | none =>
        rw [unproxy_fix hcx] at hm
        obtain ⟨t', ht', hxt⟩ := List.mem_flatMap.1 hm
        exact hfyO _ hbO op hop x (reads_sub hx) t' ht' hxt
      | some c =>
        have e1 : unproxy s.g.cond x = c.1 := by
          unfold unproxy
          rw [hcx]
        rw [e1] at hm
        obtain ⟨q, hq, hxq⟩ := dtN _ hm
        exact hC.nedNP x c hcx q hq hxq
    · exact absurd c List.not_mem_nil
  -- the sources of the new blocks
  have hFo : GFrom G 0 e.last → GFrom G 0 o := gFrom_pred predL hl0
  have hFh : GFrom G 0 o → GFrom G 0 e.head := gFrom_pred predO ho0
  have hAvL : ∀ r, (avOf G 0 e.head r ∨ ∃ b, G e.head = some b ∧ r ∈ blockDefs b) → avOf G 0 e.last r :=
    fun r h => avOf_succ predL hl0 (Or.inl (avOf_succ predO ho0 h))
  have hSsrc : ∀ r, ((∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r) →
      GFrom G 0 e.last → avOf G 0 e.last (unproxy s.g.cond r) ∧
        unproxy s.g.cond r ∉ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst := by
    intro r hr hl
    rw [hXd]
    rcases hr with ⟨t, ht, rfl⟩ | hnT
    · rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨c, hge⟩
      · rw [e4]
        refine ⟨hAvL _ ?_, fun hm => ?_⟩
        · rcases hAV hh0 (hFh (hFo hl)) q hq with c | c
          · exact Or.inr ⟨_, hGh, defs_app_left (by
              rw [List.map_append, List.filterMap_append]
              exact List.mem_append_left _ c)⟩
          · exact Or.inl c
        · obtain ⟨q', hq', hx⟩ := dtN _ hm
          exact hR.src q hq q' hq' hx
      · rw [unproxy_ge hok hge]
        refine ⟨hAvL _ (Or.inr ⟨_, hGh, defs_app_left ?_⟩), fun hm => ?_⟩
        · rw [defs_ren]
          refine List.mem_map.2 ⟨t.2.1, ?_, unproxy_ge hok hge⟩
          rw [List.filterMap_append, List.filterMap_append]
          exact List.mem_append_right _ (List.mem_append_left _ c)
        · have := dtlt _ hm
          omega
    · have hrn := nonTop_mem _ e.ned 1 r hnT
      have hfix := unproxy_fix (sh.nprox r hrn)
      rw [hfix]
      refine ⟨?_, fun hm => ?_⟩
      · have hFp : GFrom G 0 e.plain :=
          hl.snoc hGl (show (⟨[], e.plain⟩ : Jmp) ∈ [(⟨[], e.plain⟩ : Jmp)] from List.mem_cons_self)
        have hrd : ReadAt ⟨[], (softCallAt e (flattenNeed e.ned) e.pros).map (renPole (unproxy s.g.cond)),
            Termin.hop ⟨[], e.out⟩⟩ 0 r := by
          refine readAt_body (b := ⟨[], (softCallAt e (flattenNeed e.ned) e.pros).map (renPole (unproxy s.g.cond)),
            Termin.hop ⟨[], e.out⟩⟩) (i := 0) (op := renPole (unproxy s.g.cond)
              (softCallP e (flattenNeed e.ned) (e.pros.headD 0))) rfl ?_
          rw [softCallP_ren, softCallP_reads]
          exact List.mem_map.2 ⟨r, hrn, hfix⟩
        have hdef : GDefd G r := (hGI.reads _ _ _ _ hFp hGp hrd).elim id False.elim
        rcases AV.read _ _ _ _ hFp hGp hrd hdef with c | c | c
        · exact absurd c List.not_mem_nil
        · exact absurd c List.not_mem_nil
        · rcases AV.edge e.last _ ⟨[], e.plain⟩ hl hGl List.mem_cons_self r c with c' | c'
          · exact c'
          · exact absurd c' List.not_mem_nil
      · refine cover_nonTop (fun a ha => ?_) e.ned 1 r hcover hnT ?_
        · rw [← List.map_reverse] at ha ⊢
          exact lookup_none_map (fun t : Nat × Nat × Need => (t.1, t.2.1)) (fun t => (t.1, t.2.2)) (fun _ => rfl) _ a ha
        · obtain ⟨⟨a, b, n⟩, ht', hx⟩ := List.mem_flatMap.1 hm
          exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨(a, b, n), ht', rfl⟩, hx⟩
  -- what the blocks behind `plain` read
  have hXoR : ∀ x b i r, GFrom GM s.g.bo x → GM x = some b → ReadAt b i r →
      r ∈ mer ∨ FailD s e (bodyO.map (renPole (unproxy s.g.cond))) r := by
    intro x b i r hx hb hr
    rcases hXo x hx with c | hR
    · rw [c, hMm] at hb
      cases hb
      left
      rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨_, hf⟩
      · exact MX.hrm op (List.mem_of_getElem? hop) r hrr
      · exact absurd hf List.not_mem_nil
    · right
      obtain ⟨hx0, hxlt, hxh, hxl, hxp, hxo⟩ := hRx x hR
      rw [MX.hoth x hxp (by omega)] at hb
      cases hb0 : HoonMap.get s.g.blocks x with
      | none =>
        rw [hG, midView_ne0 hx0, hAb, ite_eq_right hxh, hb0] at hb
        cases hb
      | some b0 =>
        obtain ⟨pa, ba, fa⟩ := b0
        rw [vAt x hx0 pa ba fa (by rw [hAb, ite_eq_right hxh]; exact hb0)] at hb
        cases hb
        rw [hpreA_ne x hxh] at hr
        have hlive := hK0.live _ hbO x (renBlob (unproxy s.g.cond) ⟨pa, ba, fa⟩) hR
          (by rw [get_unpM, hb0, Option.map_some])
        rcases readAt_cases hr with ⟨op', hop', hr'⟩ | c
        · rcases List.mem_append.1 hop' with c1 | c1
          · exact hlive.1 op' c1 r (reads_sub hr')
          · obtain ⟨op0, hop0, rfl⟩ := List.mem_map.1 c1
            by_cases hex : ∃ y e', HoonMap.get s.soft y = some e' ∧ e'.head = x
            · obtain ⟨y, e', hy, rfl⟩ := hex
              rw [reqOps_some hinj hy] at hop0
              unfold reqOne at hop0
              rcases List.mem_append.1 hop0 with c2 | c2
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 c2
                have hr' : r ∈ [unproxy s.g.cond q.1] := hr'
                rw [List.mem_singleton.1 hr']
                obtain ⟨bH', hbH', _, hfH'⟩ := (hok.dom.shape y e' hy).head
                have hRy : Reach s e.out y :=
                  Reach.jmp (j := jmp0 y) hR
                    (show HoonMap.get (unpM s.g) e'.head = some (renBlob (unproxy s.g.cond) bH') by
                      rw [get_unpM, hbH', Option.map_some])
                    (show jmp0 y ∈ getJmps (renFin (unproxy s.g.cond) bH'.fin) by
                      rw [hfH']
                      exact hop_mem_jmps _)
                exact (hK0.hooks _ hbO y e' hRy hy).1 q hq
              · obtain ⟨q, hq, c3⟩ := List.mem_flatMap.1 c2
                unfold fillOps at c3
                obtain ⟨r0, _, rfl⟩ := List.mem_map.1 c3
                exact (imm_noread hr').elim
            · rw [reqOps_none (fun y e' hy hh => hex ⟨y, e', hy, hh⟩)] at hop0
              cases hop0
        · exact hlive.2 r c
  have hXoS : ∀ x b i r, GFrom GM s.g.bo x → GM x = some b → ReadAt b i r →
      ¬ (r ∈ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst ∨ r ∈ opt) := by
    intro x b i r hx hb hr hS
    rcases hXoR x b i r hx hb hr with c | hF
    · rcases hS with c' | c'
      · rw [hXd] at c'
        have := dtlt r c'
        have := hmgt r c
        omega
      · exact hom r c' c
    · rcases hS with c' | c'
      · rw [hXd] at c'
        obtain ⟨q, hq, hxq⟩ := dtN r c'
        exact hF.2.1 q hq hxq
      · have := hF.1
        have := hogt r c'
        omega
  -- the local facts of the free path
  have F := freeExt_of_reg (G := GM) (G' := G') (h := e.head) (o := o) (l := e.last) (p := e.plain)
    (body := (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)))
    (X := (tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)))
    (bo := bodyO.map (renPole (unproxy s.g.cond)))
    (Xo := fun x => GFrom GM s.g.bo x)
    (Sx := fun r => r ∈ ((tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst ∨
      r ∈ opt)
    (u := unproxy s.g.cond)
    R rfl hnewG hGMh hGMo hGMl predOM predLM ⟨by omega, by omega, by omega, ho0, hl0⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ hfreshM hclosedM hold' hGh' hGl'
    (fun x b j hx hb hj => hx.snoc hb hj) hXoN
    (fun x hx => GFrom.step hMp (hop_mem_jmps _) hx)
    hXoS hoR hfirst hfL
    (fun t ht => by
      rcases ht with c | c | c
      · refine Or.inr (Or.inr ?_)
        show GFrom GM s.g.bo t
        rw [c]
        exact GFrom.refl _
      · exact Or.inl c
      · exact Or.inr (Or.inl c))
    (fun r hr => by
      rcases hr with c | c | c | c
      · rw [hrf] at c
        exact ⟨dtfix r c, Or.inl (by rw [hXd]; exact c)⟩
      · have c : g2.re + 2 * e.ret.size ≤ r ∧ r < R0 := c
        obtain ⟨a1, a2, a3⟩ := hnewR r (by omega) (fun h => by have := T.optM h; omega)
          (fun h => by have := T.merM h; omega)
        exact ⟨a1, Or.inr ⟨a2, a3⟩⟩
      · obtain ⟨a1, a2, a3⟩ := hnewR r c.1 (fun h => by have := T.optM h; omega)
          (fun h => by have := T.merM h; omega)
        exact ⟨a1, Or.inr ⟨a2, a3⟩⟩
      · have c1 := c.1
        rw [hrp, h3re] at c1
        obtain ⟨a1, a2, a3⟩ := hnewR r (by omega) (fun h => by have := T.optM h; omega)
          (fun h => by have := T.merM h; omega)
        exact ⟨a1, Or.inr ⟨a2, a3⟩⟩)
    (fun r hr => unproxy_ge hok (by omega))
    (fun r hr y b j hb hj hm => by
      rw [hXd] at hr
      rcases hGMj y b j hb hj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb⟩
      · have h1 := hogt r (by simpa using hm)
        have h2 := dtlt r hr
        omega
      · exact absurd hm List.not_mem_nil
      · rw [hG] at hb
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
              exact hr)
    (fun x r hsrc hl => by
      have hlA : GFrom G 0 e.last := (MX.reach hl (by omega)).1 (by omega)
      obtain ⟨a1, a2⟩ := hSsrc r hsrc hlA
      exact ⟨MX.av a1 (by omega), a2⟩)
    (fun r hr => by
      rcases hr with c | ⟨t, ht, rfl⟩
      · exact False.elim c
      · refine ⟨hult _ (htsrc t ht), fun z bz hz hbz => ?_⟩
        rcases MX.blk hbz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hzp, hzm, hbz0⟩
        · exact List.not_mem_nil
        · intro hpar
          have h1 := hmgt _ hpar
          have h2 := hult _ (htsrc t ht)
          omega
        · -- a block that the open code reaches from `out`
          have hzA : GFrom G e.plain z := (MX.reach hz hzm).1 hpm
          have hzo : GFrom G e.out z := by
            cases hzA with
            | refl => exact absurd rfl hzp
            | step hb hj hrest =>
              rw [hGp] at hb
              cases hb
              have := hop_jmp hj
              subst this
              exact hrest
          obtain ⟨hRz, hz0⟩ := hLA e.out z hzo Reach.refl
          obtain ⟨hz0', hzlt, hzh, _, _, _⟩ := hRx z hRz
          rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨_, hge⟩
          · rw [e4]
            refine hM.psrc e.head (Pole.cel q.1) (unproxy s.g.cond q.1) z bz ?_ ?_ ?_
              ((hG0eq z hzh).symm.trans hbz0)
            · rw [reqOps_some hinj he]
              unfold reqOne
              exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
            · show unproxy s.g.cond q.1 ∈ [unproxy s.g.cond q.1]
              exact List.mem_singleton.2 rfl
            · have s4 : GFrom (midView s.g ent giv (reqOps s.soft)) e.plain z :=
                GFrom.step ((hG0eq e.plain (by omega)).symm.trans hGp) (hop_mem_jmps ⟨[], e.out⟩) hz0
              have s3 : GFrom (midView s.g ent giv (reqOps s.soft)) e.last z :=
                GFrom.step ((hG0eq e.last (by omega)).symm.trans hGl) (hop_mem_jmps ⟨[], e.plain⟩) s4
              have s2 : GFrom (midView s.g ent giv (reqOps s.soft)) o z :=
                GFrom.step ((hG0eq o (by omega)).symm.trans hGo) (hop_mem_jmps ⟨[], e.last⟩) s3
              exact GFrom.step
                (midView_at hh0 (show HoonMap.get s.g.blocks e.head = some ⟨bH.par, bH.body, bH.fin⟩ from hbH))
                (show (⟨[], o⟩ : Jmp) ∈ getJmps (renFin (unproxy s.g.cond) bH.fin) by
                  rw [hfH]
                  exact hop_mem_jmps _) s2
          · rw [unproxy_ge hok hge]
            intro hpar
            cases hb0 : HoonMap.get s.g.blocks z with
            | none =>
              rw [hG, midView_ne0 hz0', hAb, ite_eq_right hzh, hb0] at hbz0
              cases hbz0
            | some b0 =>
              obtain ⟨pa, ba, fa⟩ := b0
              rw [vAt z hz0' pa ba fa (by rw [hAb, ite_eq_right hzh]; exact hb0)] at hbz0
              cases hbz0
              obtain ⟨x0, hx0, e0⟩ := List.mem_map.1 hpar
              have h1 := hM.regs.1 z _ hb0 x0 (List.mem_append_left _ hx0)
              have h2 := unproxy_lt hM.regs.2.2 h1
              rw [e0] at h2
              omega)
    (fun r hr => by
      rw [hXd] at hr
      have := dtlt r hr
      omega)
    (fun x b j hx hb hj hjp r hr => hP x b j hx hb hj hjp r (by rw [hrf, ← hXd]; exact hr))
    (fun x b j hx hb hj hxo hl r hav hns => by
      -- the target is the merge block
      obtain ⟨b0, hb0', hbe⟩ : ∃ b0, HoonMap.get g6.blocks x = some b0 ∧ b = renBlob (unproxy s.g.cond) b0 := by
        rw [hnewG x hx] at hb
        cases hg : HoonMap.get g6.blocks x with
        | none => rw [hg] at hb; cases hb
        | some b0 => rw [hg] at hb; exact ⟨b0, rfl, (Option.some.inj hb).symm⟩
      subst hbe
      have hj : j ∈ getJmps (renFin (unproxy s.g.cond) b0.fin) := hj
      rw [getJmps_ren] at hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
      obtain ⟨_, hT, _⟩ := R.jmp x b0 j0 hx hb0' hj0
      have hxo : GFrom GM s.g.bo j0.there := hxo
      have hjt : j0.there = s.g.bo := by
        rcases hT with c | c | c
        · exact c
        · have := (hXoN _ hxo).1
          omega
        · rcases hXo _ hxo with c' | c'
          · omega
          · exact absurd c (hRx _ c').2.2.2.2.1
      -- what is available at the merge block
      have hav : avOf GM 0 j0.there r := hav
      rw [hjt] at hav
      have hlp : GFrom GM 0 e.plain := hl.snoc hGMl (hop_mem_jmps ⟨[], e.plain⟩)
      rcases AVM.edge e.plain _ ⟨opt.map some, s.g.bo⟩ hlp hMp (hop_mem_jmps _) r hav with c | c
      · rcases AVM.edge e.last _ ⟨[], e.plain⟩ hl hGMl (hop_mem_jmps _) r c with c' | c'
        · exact Or.inl ⟨c', fun h => hns (Or.inl h)⟩
        · exact absurd c' List.not_mem_nil
      · rw [MX.dP] at c
        exact absurd (Or.inr c) hns)
    (fun r hr => hdK r (by rw [hrf, ← hXd]; exact hr))
  -- `MidN` behind the free path
  subst hGM
  subst hG'
  -- the census (second conclusion): as at a tail call, with the two blocks of the merge: `plain` is rewritten
  -- (the call into a new register, passed to the merge block), the merge block is new (`%mov` from the new
  -- parameter into `pro`)
  have hcen : ∀ N0, N0 ≤ s.g.re → CallLt N0 e → Census s.g g' N0 (fun _ => False) := by
    intro N0 hN0 hCL
    have hcut := cuts_newRegs CS (N0 := N0)
      (fun r hr => by obtain ⟨q, hq, e'⟩ := hr; rw [e']; exact (hCL.2.2 q hq).1)
      (fun r hr => by obtain ⟨q, hq, hx⟩ := hNmem.1 hr; exact (hCL.2.2 q hq).2 r hx)
    have htP : ∀ t ∈ topsC, t.2.1 < N0 ∨ s.g.re ≤ t.2.1 := by
      intro t ht
      rcases CS.tsrc t ht with ⟨q, hq, e'⟩ | ⟨_, c⟩
      · left; rw [e']; exact (hCL.2.2 q hq).1
      · exact Or.inr c
    have hnew : ∀ x b, g3.bo ≤ x → HoonMap.get g6.blocks x = some b →
        (∀ p ∈ b.body, ∀ r ∈ poleRegs p, r < N0 ∨ s.g.re ≤ r) ∧ ∀ r ∈ finRegs b.fin, r < N0 ∨ s.g.re ≤ r :=
      fun x b hx hb => R.newRegs (N0 := N0) (lo' := s.g.re) hle
        (fun _ r hr => by
          rcases hr with ⟨t, ht, e'⟩ | c
          · rw [e']; exact htP t ht
          · exact Or.inl (hCL.1 r (nonTop_mem _ _ _ _ c)))
        (fun r hr => by
          rcases hr with c | c | c | c
          · rw [hrf] at c
            obtain ⟨q, hq, hx'⟩ := dtN r c
            exact Or.inl ((hCL.2.2 q hq).2 r hx')
          · right
            have c : g2.re + 2 * e.ret.size ≤ r ∧ r < R0 := c
            omega
          · exact Or.inr (Nat.le_trans hle c.1)
          · right; have := c.1; omega)
        hx hb
    refine Census.of_blocks (by rw [hgr]; have := R.re; omega) hgc ?_ ?_
    · intro k b0 hb0
      have hk0 := (hok.lab k b0 hb0).1
      rw [hgb]
      by_cases hkl : k = e.last
      · rw [ite_eq_left hkl]
        rw [hkl, hbL] at hb0
        cases hb0
        exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_right hkl]
        by_cases hkh : k = e.head
        · rw [ite_eq_left hkh]
          rw [hkh, hbH] at hb0
          cases hb0
          exact ⟨_, rfl, hpH.symm⟩
        · rw [ite_eq_right hkh, R.keep k (by omega), h3bl]
          by_cases hkp : k = e.plain
          · rw [ite_eq_left hkp]
            rw [hkp, hpl] at hb0
            cases hb0
            exact ⟨_, rfl, rfl⟩
          · rw [ite_eq_right hkp, ite_eq_right (by omega), h2bl, hbl]
            exact ⟨b0, hb0, rfl⟩
    · intro k b hb
      rw [hgb] at hb
      by_cases hkl : k = e.last
      · rw [ite_eq_left hkl] at hb
        cases hb
        refine ⟨fun p hp => absurd hp List.not_mem_nil, Or.inr ⟨fun r hr => ?_, fun j hj hn => ?_⟩⟩
        · simp [finRegs, jmp0, jmpRegs] at hr
        · have e' := hop_jmp hj
          subst e'
          simp [jmp0] at hn
      · rw [ite_eq_right hkl] at hb
        by_cases hkh : k = e.head
        · rw [ite_eq_left hkh] at hb
          cases hb
          refine ⟨fun p hp => ?_, Or.inl ⟨e.head, bH, hbH, rfl⟩⟩
          rcases List.mem_append.1 hp with c | c
          · exact Or.inl ⟨e.head, bH, hbH, c⟩
          · exact Or.inr (hcut p c)
        · rw [ite_eq_right hkh] at hb
          by_cases hx : k < g3.bo
          · rw [R.keep k hx, h3bl] at hb
            by_cases hkp : k = e.plain
            · rw [ite_eq_left hkp] at hb
              cases hb
              refine ⟨fun p hp => Or.inr ?_, Or.inr ⟨fun r hr => ?_, fun j hj hn => ?_⟩⟩
              · intro r hr
                rcases softCallAt_regs T.optne p hp r hr with c | c
                · have := hogt r c
                  right; omega
                · exact Or.inl (hCL.1 r c)
              · have := hogt r (by simpa [finRegs, jmpRegs] using hr)
                right; omega
              · have e' := hop_jmp hj
                subst e'
                simp at hn
            · rw [ite_eq_right hkp] at hb
              by_cases hkm : k = g2.bo
              · rw [ite_eq_left hkm] at hb
                cases hb
                refine ⟨fun p hp => Or.inr ?_, Or.inr ⟨fun r hr => ?_, fun j hj hn => ?_⟩⟩
                · intro r hr
                  rcases mv3 p hp r hr with c | c
                  · have := hmgt r c
                    right; omega
                  · exact Or.inl (hCL.2.1 hk r c)
                · simp [finRegs, jmp0, jmpRegs] at hr
                · have e' := hop_jmp hj
                  subst e'
                  simp [jmp0] at hn
              · rw [ite_eq_right hkm, h2bl, hbl] at hb
                exact ⟨fun p hp => Or.inl ⟨k, b, hb, hp⟩, Or.inl ⟨k, b, hb, rfl⟩⟩
          · obtain ⟨h1, h2⟩ := hnew k b (by omega) hb
            exact ⟨fun p hp => Or.inr (h1 p hp), Or.inr ⟨h2, fun j hj => R.nn k b j (by omega) hb hj⟩⟩
  refine ⟨?_, hcen⟩
  refine free_mid hMM F R rfl ?_ ?_ (hgc.trans hMc.symm) (by omega) (by omega) hgd ?_ ?_ ?_ ?_ ?_ ?_ hfp hfL ?_ ?_
    ?_ ?_ ?_ ?_
  · -- the ops owed behind
    intro k
    rw [hpre']
    by_cases hkh : k = e.head
    · rw [ite_eq_left hkh, ite_eq_left hkh]
    · rw [ite_eq_right hkh, ite_eq_right hkh, hpreA_ne k hkh]
  · intro k hk'
    rw [hpreA_ne k (by omega)]
    exact hreqhi k (by omega)
  · -- the labels before
    intro x b hb
    rw [hMblk] at hb
    split at hb
    · omega
    · split at hb
      · omega
      · obtain ⟨b0, hb0, _, _⟩ := holdA x b hb
        have := (hok.lab x b0 hb0).1
        omega
  · intro x b j hb hj
    rw [hMblk] at hb
    split at hb
    · cases hb
      have := hop_jmp hj
      subst this
      show s.g.bo < g3.bo
      omega
    · split at hb
      · cases hb
        have := hop_jmp hj
        subst this
        show e.out < g3.bo
        have := haft.2.1
        omega
      · obtain ⟨b0, hb0, hfin, _⟩ := holdA x b hb
        have := (hok.lab x b0 hb0).2 j.there
          (by rw [finTargets_getJmps, hfin]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
        omega
  · intro bl hbl'
    rw [hMblk, ite_eq_right (by omega), ite_eq_right (by omega), hAb, ite_eq_right (by omega), hbL] at hbl'
    cases hbl'
    rfl
  · -- the blocks behind
    intro x hx hxl
    rw [hgb, ite_eq_right hxl, hMb]
    by_cases hxh : x = e.head
    · rw [ite_eq_left hxh, ite_eq_left hxh]
    · rw [ite_eq_right hxh, ite_eq_right hxh, R.keep x hx]
  · rw [hgb, ite_eq_left rfl]
  · intro x hx
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega)]
  · -- a jump of a new block
    intro x b j b2 hx hb hj hb2
    obtain ⟨_, hT, _⟩ := R.jmp x b j hx hb hj
    have hne : j.there ≠ e.last ∧ j.there ≠ e.head := by
      rcases hT with c | c | c
      · constructor <;> omega
      · constructor <;> omega
      · constructor <;> omega
    rw [hgb, ite_eq_right hne.1, ite_eq_right hne.2] at hb2
    exact hb2
  · -- the registers defined by the new blocks
    intro r hr
    rw [hMc]
    have hge : r ∈ reqFlat ((softTriesP topsC).map fun t => (t.2.1, t.2.2)) ∨ g1.re ≤ r := by
      rcases hr with c | c | c | c
      · exact Or.inl c
      · have c : g2.re + 2 * e.ret.size ≤ r ∧ r < R0 := c
        exact Or.inr (by omega)
      · exact Or.inr c.1
      · have c1 := c.1
        rw [hrp, h3re] at c1
        exact Or.inr (by omega)
    rcases hge with c | c
    · rw [hrf] at c
      obtain ⟨q, hq, hx⟩ := dtN r c
      refine ⟨hR.nprox q hq r hx, fun hg => hM.gpre r hg e.head ?_⟩
      rw [reqOps_some hinj he, reqOne_dsts]
      exact List.mem_flatMap.2 ⟨q, hq, hx⟩
    · refine ⟨hcN r (by omega), fun hg => ?_⟩
      have := (hM.given.2.1 r hg).2
      omega
  · intro r hr
    rw [hMc]
    exact hcN r (by omega)
  · intro k' d hd
    obtain ⟨k'', hd''⟩ := DS k' d hd
    have := dlt k'' d hd''
    omega
  · -- the arguments of the new jumps
    intro r hr k' hmem
    rw [hMc] at hmem
    obtain ⟨k'', hd''⟩ := DS k' _ hmem
    rcases hr with c | ⟨t, ht, rfl⟩
    · exact False.elim c
    · rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨_, hge⟩
      · rw [e4] at hd''
        refine hM.rsrc e.head k'' (Pole.cel q.1) q.1 ?_ ?_ hd''
        · rw [reqOps_some hinj he]
          unfold reqOne
          exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
        · show q.1 ∈ [q.1]
          exact List.mem_singleton.2 rfl
      · have := dlt k'' _ hd''
        rw [unproxy_ge hok hge] at this
        omega
  · -- what the ops owed read
    intro k op r hop hr
    rw [hMc] at hr
    obtain ⟨x, hx, rfl⟩ := reads_ren _ hr
    have := hpreAlt k op hop x (reads_sub hx)
    rw [hAr] at this
    exact hult x this

end Formalization.SkaModel.Total
