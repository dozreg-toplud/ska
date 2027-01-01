import proofs.Total.SoftStepCut
import proofs.Total.SoftConsCold
import proofs.Total.SoftColdReg
import proofs.Total.FreeMid
import proofs.Total.TermSoft
import proofs.Total.ConvReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# One `softEmit` of a tail call with tries

`softStep_tail`: the step `SoftStepTriesK` (`SoftStepCases.lean`) for an open call of kind 1 (`%tail`) whose
cuts hand on a cell.  `+soft-emit` takes the free path there ((FREE-YES) is the clause `CallOK.tries` of the
invariant, `softFreeF_yes` of the finish of the walk): it emits the block `pes` (the jump to the subject
version), the block `fail0` (the ops of `+soft-cons`), the blocks of the walks, the chain of the tries, and
rewrites the head block and `last` (which hops to the chain now).

The proof is an assembly:

* `softEmit_tries` opens `softEmit` up to `+soft-cons`, `tail_open` (here) opens the rest;
* `softStep_cut` gives `MidN` of the state behind the cuts, in the view where the head block owes the ops of the
  tries, and the sources of the requests at the head;
* `softCons_cold` and `cold_reg` give the new blocks as one `Reg`;
* `freeExt_of_reg` gives the local facts `FreeExt` of the free path, `free_mid` gives `MidN` behind it.

Two hypotheses beside those of `SoftStepTriesK`: `TermL` of the blocks (no block at the label 0, which is the entry
block of the view) and that the entry of the view is no block of a bond and no `last` of an open call.  (PLAIN1), that
`plain` of a tail call is the bare jump to the callee, is `CallShape.plain1`.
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

/-! ## The end `jumpOpR` -/

theorem jumpOpR_jmpsA (b : Bell) (rin : Option Ring) (pes : Option Nat) (v : List Nat) :
    getJmps (jumpOpR b rin pes v) = [] := by
  cases rin <;> cases pes <;> rfl

theorem jumpOpR_two (b : Bell) (rin : Option Ring) (pes : Option Nat) (v : List Nat) :
    twoWay (jumpOpR b rin pes v) = false := by
  cases rin <;> cases pes <;> rfl

theorem jumpOpR_regs_some (b : Bell) (rin : Option Ring) (rub : Nat) :
    finRegs (jumpOpR b rin (some rub) []) = [rub] := by
  cases rin <;> rfl

theorem jumpOpR_regs_none (b : Bell) (rin : Option Ring) (v : List Nat) :
    finRegs (jumpOpR b rin Option.none v) = v := by
  cases rin <;> rfl

/-- A try is a cell. -/
theorem tries_pair {tops : List (Nat × Nat × Need)} {t' : Nat × Nat × Need} (h : t' ∈ softTriesP tops) :
    ∃ hh tt, t'.2.2 = Need.pair hh tt := by
  unfold softTriesP at h
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 h
  obtain ⟨q, r, ned⟩ := t
  cases ned with
  | none =>
    have e : (Option.none : Option (Nat × Nat × Need)) = some t' := e
    cases e
  | this d =>
    have e : (Option.none : Option (Nat × Nat × Need)) = some t' := e
    cases e
  | lax a b c d =>
    have e : (Option.none : Option (Nat × Nat × Need)) = some t' := e
    cases e
  | pair h' tt =>
    have e : some (q, r, Need.pair h' tt) = some t' := e
    cases e
    exact ⟨_, _, rfl⟩
  | both d h' tt =>
    have e : some (q, r, Need.pair h' tt) = some t' := e
    cases e
    exact ⟨_, _, rfl⟩

/-! ## The rest of `+soft-emit` of a tail call on the free path -/

set_option maxHeartbeats 1600000 in
/-- **`softEmitRest` of a tail call whose bond block names no register of the tries**: the block `pes`
(`+soft-back`, behind the registers up to `R0` that it takes) at the old `bo-gen`, the block `fail0`, the walks, the chain of the tries from `plain` (as a fold of `monoTryLoop` over the
pairs source and need), and the two rewrites of the head and of `last`. -/
theorem tail_open {o : Nat} {e : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {hfin : Termin}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 g' : Comp.Gen TM} {bodyO : List Pole}
    (hk : e.kin = 1) (hd2 : g2.drop = false)
    (hlab2 : ∀ k b, HoonMap.get g2.blocks k = some b → k < g2.bo)
    (hbO : HoonMap.get g2.blocks o = some ⟨[], bodyO, Termin.hop (jmp0 e.last)⟩) (hol : o ≠ e.last)
    (hfy : ∀ p ∈ bodyO, ∀ x ∈ poleRegs p, ∀ t ∈ tries, x ∉ flattenNeed t.2.2)
    (hrest : softEmitRest mine o e ops tries (jmp0 o) (jmp0 e.plain) hfin wal kon rub g2 = some ((), g')) :
    ∃ bP R0 gp fail0 gf fail gW first g6, g2.re ≤ R0 ∧ BackText bP rub g2.re R0 ∧
      (emit bP : CM TM Nat) { g2 with re := R0 } = some (g2.bo, gp) ∧
      (emit ⟨[], kon, Termin.hop (jmp0 g2.bo)⟩ : CM TM Nat) gp = some (fail0, gf) ∧
      (softWalksM wal fail0 : CM TM Nat) gf = some (fail, gW) ∧
      ((tries.map fun t => (t.2.1, t.2.2)).foldlM
        (fun nxt (rm : Nat × Need) => monoTryLoop fail rm.2 rm.1 nxt) e.plain : CM TM Nat) gW = some (first, g6) ∧
      (g6.drop = false → g' = { g6 with blocks := (HoonMap.put (HoonMap.put g6.blocks e.head ⟨[], ops, hfin⟩) e.last ⟨[], [], Termin.hop (jmp0 first)⟩) }) := by
  unfold softEmitRest at hrest
  rw [ite_eq_right (by rw [hk]; decide), ite_eq_left hk] at hrest
  obtain ⟨pes, gp, hp1, hrest⟩ := bindC_some hrest
  obtain ⟨bP, R0, hR0, hp1, hBT⟩ := softBack_open hp1
  obtain ⟨ep, egp⟩ := emitC_at (by exact hd2) hp1
  subst ep
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  have hdp : gp.drop = false := by rw [egp]; exact hd2
  obtain ⟨ef, egf⟩ := emitC_at hdp hf1
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  dsimp only at hrest
  obtain ⟨gg, gg', hget, hrest⟩ := bindC_some hrest
  have eget : some (gW, gW) = some (gg, gg') := hget
  cases eget
  have hdf : gf.drop = false := by rw [egf]; exact hdp
  have hbp : gp.bo = g2.bo + 1 := by rw [egp]
  have hbf : gf.bo = g2.bo + 2 := by rw [egf]; show gp.bo + 1 = _; omega
  have hgetp : ∀ k, HoonMap.get gp.blocks k =
      if k = g2.bo then some bP else HoonMap.get g2.blocks k := by
    intro k
    rw [egp]
    exact HoonMap.get_put _ _ _ _
  have hgetf : ∀ k, HoonMap.get gf.blocks k =
      if k = gp.bo then some ⟨[], kon, Termin.hop (jmp0 g2.bo)⟩ else HoonMap.get gp.blocks k := by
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
      · have := hlab2 k b hb
        omega
  have hoL : o < g2.bo := hlab2 o _ hbO
  have hbOf : HoonMap.get gf.blocks o = some ⟨[], bodyO, Termin.hop (jmp0 e.last)⟩ := by
    rw [hgetf, ite_eq_right (by omega), hgetp, ite_eq_right (by omega)]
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
      refine ⟨bP, R0, gp, fail0, gf, fail, gW, first, g6, hR0, hBT, hp1, hf1, hw1, ?_, fun hd6 => ?_⟩
      · rw [List.foldlM_map]
        exact hfold
      · have e7 := emirC_at hd6 h1
        subst e7
        exact emirC_at (g := { g6 with blocks := HoonMap.put g6.blocks e.head ⟨[], ops, hfin⟩ }) hd6 h2

/-! ## Small facts -/

theorem tryOps_regs {tries : List (Nat × Nat × Need)} {op : Pole} {x : Nat} (hop : op ∈ tryOps tries)
    (hx : x ∈ poleRegs op) : (∃ t ∈ tries, x = t.2.1) ∨ x ∈ tries.flatMap fun t => flattenNeed t.2.2 := by
  rcases regs_cases hx with c | c
  · exact Or.inl (tryOps_reads hop c)
  · right
    rw [← tryOps_dsts]
    exact List.mem_filterMap.2 ⟨op, hop, c⟩

theorem map_fix {u : Nat → Nat} : ∀ (l : List Nat), (∀ x ∈ l, u x = x) → l.map u = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a List.mem_cons_self, map_fix l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem defs_app_left {par : List Nat} {a x : List Pole} {fin : Termin} {r : Nat}
    (h : r ∈ a.filterMap aliasDst) : r ∈ blockDefs ⟨par, a ++ x, fin⟩ := by
  show r ∈ par ++ List.filterMap aliasDst (a ++ x)
  rw [List.filterMap_append]
  exact List.mem_append_right _ (List.mem_append_left _ h)

/-! ## The step -/

set_option maxHeartbeats 12800000 in
/-- **One `softEmit` of a tail call with tries** (see the head of the file). -/
theorem softStep_tail {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hA : AllOK mine need s) (he : HoonMap.get s.soft o = some e) (hk : e.kin = 1)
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
  have hpl := sh.plain1 hk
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
  obtain ⟨bP, R0, gp, fail0, gf, fail, gW, first, g6, hR0, hBT, hp1, hf1, hw1, hfold, hfin'⟩ :=
    tail_open hk hd2 hlab2 hbO2 (by omega) (hfyO _ hbO) hrest
  -- the block `pes`
  have hJ : ∀ j, j ∉ getJmps bP.fin := by
    intro j hj
    rw [hBT.jmps] at hj
    cases hj
  obtain ⟨_, hbp, hrp, hcp, hdp', hgetpN, R1⟩ := reg_emit (B := g1.re) (lo0 := g2.bo) (fun _ => g2.bo)
    (T := fun _ => False) (Src := fun _ r => r = rub) (ASrc := fun _ => False)
    (Dfs := fun r => g2.re ≤ r ∧ r < R0) hp1 hd2 hlab2 (fun j hj => absurd hj (hJ j)) (Nat.le_refl _)
    (fun i r hr => by
      rcases hBT.read i r hr with c | c
      · exact Or.inr (Or.inr c)
      · exact Or.inr (Or.inl c))
    hBT.defs hBT.nodup (fun r hr => by rw [hBT.par] at hr; cases hr)
    (fun j hj => absurd hj (hJ j)) (fun j hj => absurd hj (hJ j))
    (fun htw => by
      rw [hBT.two] at htw
      cases htw)
    (fun r hr => by
      rw [hBT.par, List.nil_append] at hr
      show r < R0
      rcases hBT.regs r hr with c | c
      · omega
      · exact c.2)
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
  have hrp : gp.re = R0 := hrp
  -- the new blocks
  have hrf : reqFlat ((softTriesP topsC).map fun t => (t.2.1, t.2.2)) =
      (softTriesP topsC).flatMap fun t => flattenNeed t.2.2 := by
    unfold reqFlat
    rw [List.flatMap_map]
  obtain ⟨hfirst, hfL, lo, R, hP, hdK, hfp⟩ := cold_reg (B := g1.re) (N := g2.bo) (K := s.g.re) (M := g2.re)
    (Sx := fun r => (∃ t ∈ topsC, r = t.2.1) ∨ nonTop ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 r)
    (Sa := fun r => ∃ t ∈ topsC, r = t.2.1)
    (plain := e.plain) (req := (softTriesP topsC).map fun t => (t.2.1, t.2.2))
    R1 rfl hbp (by rw [hdp']; exact hd2)
    (fun b2 hb2 => by
      rw [hgetpN] at hb2
      cases hb2
      exact hBT.par)
    (fun t ht => False.elim ht) (fun r hr => ⟨hr.1, by rw [hrp]; exact hr.2⟩) h2re hR0 hle
    (Nat.le_trans h2re hR0) (by omega)
    (fun b2 hb2 => by
      have hb2 : HoonMap.get g2.blocks e.plain = some b2 := hb2
      rw [h2bl, hbl, hpl] at hb2
      cases hb2
      rfl)
    hf1 hw1 hfold
    (fun w hw => by
      obtain ⟨⟨p, hp, e1⟩, hn, hge, hlt⟩ := hwalS w hw
      obtain ⟨t, ht, e2⟩ := htomS p hp
      have := htsrc t ht
      exact ⟨by show w.1 < R0; rw [e1, e2]; omega, hlt, hge, hn, Or.inl ⟨t, ht, by rw [e1, e2]⟩, ⟨t, ht, by rw [e1, e2]⟩⟩)
    hwnd hknd hkd hkw (fun p hp x hx => Nat.lt_of_lt_of_le (hkonlt p hp x hx) hR0)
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
      exact ⟨by show t'.2.1 < R0; rw [e2]; omega, Or.inl ⟨t, ht, e2⟩⟩)
    (by
      obtain ⟨t', ht'⟩ := List.exists_mem_of_ne_nil _ hnt
      obtain ⟨hh, tt, e1⟩ := tries_pair ht'
      exact ⟨_, List.mem_map.2 ⟨t', ht', rfl⟩, by show t'.2.2 ≠ Need.none; rw [e1]; exact fun h => by cases h⟩)
  -- the code behind
  have hd6 : g6.drop = false := by rw [R.drop]; exact hd2
  have hg' := hfin' hd6
  have hgb : ∀ k, HoonMap.get g'.blocks k =
      if k = e.last then some ⟨[], [], Termin.hop (jmp0 first)⟩
      else if k = e.head then some ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩
      else HoonMap.get g6.blocks k := by
    intro k
    rw [hg']
    show HoonMap.get (HoonMap.put (HoonMap.put g6.blocks e.head _) e.last _) k = _
    rw [HoonMap.get_put, HoonMap.get_put]
  have h6c : g6.cond = s.g.cond := by rw [show g6.cond = g2.cond from R.cond, h2cd, hcd]
  have hgc : g'.cond = s.g.cond := by rw [hg']; exact h6c
  have hgr : g'.re = g6.re := by rw [hg']
  have hgd : g'.drop = false := by rw [hg']; exact hd6
  have h6re : R0 ≤ g6.re := R.re
  have hRkeep : ∀ x, x < g2.bo → HoonMap.get g6.blocks x = HoonMap.get g2.blocks x := R.keep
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
  have hGp : G e.plain = some ⟨[], [], renFin (unproxy s.g.cond)
      (jumpOpR e.b e.rin Option.none (flattenNeed e.ned))⟩ := by
    have h1 := vAt e.plain hp0 [] [] (jumpOpR e.b e.rin Option.none (flattenNeed e.ned))
      (by rw [hAb, ite_eq_right (by omega)]; exact hpl)
    rw [hpreA_ne e.plain (by omega), hreq0 e.plain (by simp [ownL]) (by omega)] at h1
    exact h1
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
  have hGpz : ∀ z, GFrom G e.plain z → z = e.plain := by
    intro z hz
    cases hz with
    | refl => rfl
    | step hb hj _ =>
      rw [hGp] at hb
      cases hb
      have hj : _ ∈ getJmps (renFin (unproxy s.g.cond) (jumpOpR e.b e.rin Option.none (flattenNeed e.ned))) := hj
      rw [getJmps_ren, jumpOpR_jmpsA] at hj
      cases hj
  -- the view behind, at the old and at the new labels
  have hold' : ∀ x, x < g2.bo → x ≠ e.head → x ≠ e.last → G' x = G x := by
    intro x hx hxh hxl
    by_cases hx0 : x = 0
    · rw [hx0, hG, hG']
      unfold midView
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [hG, hG', midView_ne0 hx0, midView_ne0 hx0, hgc, hAc, hgb, ite_eq_right hxl, ite_eq_right hxh, hRkeep x hx, h2bl,
        hbl, hAb, ite_eq_right hxh, hpre', ite_eq_right hxh, hpreA_ne x hxh]
  have hnewG : ∀ x, g2.bo ≤ x → G' x = (HoonMap.get g6.blocks x).map (renBlob (unproxy s.g.cond)) := by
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
        have hrd : ReadAt ⟨[], [], renFin (unproxy s.g.cond)
            (jumpOpR e.b e.rin Option.none (flattenNeed e.ned))⟩ 0 r := by
          refine Or.inr ⟨rfl, ?_⟩
          show r ∈ finRegs (renFin (unproxy s.g.cond) (jumpOpR e.b e.rin Option.none (flattenNeed e.ned)))
          rw [finRegs_ren, jumpOpR_regs_none]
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
  -- the local facts of the free path
  have F := freeExt_of_reg (G := G) (G' := G') (h := e.head) (o := o) (l := e.last) (p := e.plain)
    (body := (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)))
    (X := (tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)))
    (bo := bodyO.map (renPole (unproxy s.g.cond)))
    (Xo := fun _ => False) (Sx := fun _ => False) (u := unproxy s.g.cond)
    R rfl hnewG hGh hGo hGl predO predL ⟨by omega, by omega, by omega, ho0, hl0⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ hfreshG hclosedG hold' hGh' hGl'
    (fun x b j hx => False.elim hx) (fun x hx => False.elim hx) (fun x hx => False.elim hx)
    (fun x b i r hx => False.elim hx) hoR hfirst hfL
    (fun t ht => by
      rcases ht with c | c | c
      · exact False.elim c
      · exact Or.inl c
      · exact Or.inr (Or.inl c))
    (fun r hr => by
      have hge : r ∈ reqFlat ((softTriesP topsC).map fun t => (t.2.1, t.2.2)) ∨ g1.re ≤ r := by
        rcases hr with c | c | c | c
        · exact Or.inl c
        · exact Or.inr (Nat.le_trans h2re c.1)
        · exact Or.inr c.1
        · exact Or.inr (by have := c.1; omega)
      rcases hge with c | c
      · rw [hrf] at c
        exact ⟨dtfix r c, Or.inl (by rw [hXd]; exact c)⟩
      · refine ⟨unproxy_ge hok (by omega), Or.inr ⟨?_, ?_⟩⟩
        · rintro ⟨k, b, hb, hd⟩
          have := (hGlt k b hb).1 r hd
          omega
        · rintro ⟨k, b, i, hb, hd⟩
          have := (hGlt k b hb).2 i r hd
          omega)
    (fun r hr => unproxy_ge hok (by omega))
    (fun r hr y b j hb hj hm => by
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
            exact hr)
    (fun x r hsrc hl => hSsrc r hsrc hl)
    (fun r hr => by
      rcases hr with c | ⟨t, ht, rfl⟩
      · exact False.elim c
      · refine ⟨hult _ (htsrc t ht), fun z bz hz hbz => ?_⟩
        rw [hGpz z hz, hGp] at hbz
        cases hbz
        exact List.not_mem_nil)
    (fun r hr => by
      rw [hXd] at hr
      have := dtlt r hr
      omega)
    (fun x b j hx hb hj hjp r hr => hP x b j hx hb hj hjp r (by rw [hrf, ← hXd]; exact hr))
    (fun x b j _ _ _ hxo => False.elim hxo)
    (fun r hr => hdK r (by rw [hrf, ← hXd]; exact hr))
  -- `MidN` behind the free path
  subst hG
  subst hG'
  -- the census (second conclusion): `last` hops to the first new block, the head block gains the ops of the cuts
  -- and the moves, the other old blocks stay; a new block (`Reg`) names parameters made in the step, registers it
  -- defines (needs of the requests or made in the step) and sources (tops, the callee's need)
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
    have hnew : ∀ x b, g2.bo ≤ x → HoonMap.get g6.blocks x = some b →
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
          · exact Or.inr (Nat.le_trans hle (Nat.le_trans h2re c.1))
          · exact Or.inr (Nat.le_trans hle c.1)
          · right; have := c.1; omega)
        hx hb
    refine Census.of_blocks (by rw [hgr]; omega) hgc ?_ ?_
    · intro k b0 hb0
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
        · rw [ite_eq_right hkh, hRkeep k (by rw [hL]; exact (hok.lab k b0 hb0).1), h2bl, hbl]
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
          by_cases hx : k < g2.bo
          · rw [hRkeep k hx, h2bl, hbl] at hb
            exact ⟨fun p hp => Or.inl ⟨k, b, hb, hp⟩, Or.inl ⟨k, b, hb, rfl⟩⟩
          · obtain ⟨h1, h2⟩ := hnew k b (by omega) hb
            exact ⟨fun p hp => Or.inr (h1 p hp), Or.inr ⟨h2, fun j hj => R.nn k b j (by omega) hb hj⟩⟩
  refine ⟨?_, hcen⟩
  refine free_mid hMA F R rfl ?_ ?_ (hgc.trans hAc.symm) (by omega) (by omega) hgd ?_ ?_ ?_ ?_ ?_ ?_ hfp hfL ?_ ?_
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
    obtain ⟨b0, hb0, _, _⟩ := holdA x b hb
    have := (hok.lab x b0 hb0).1
    omega
  · intro x b j hb hj
    obtain ⟨b0, hb0, hfin, _⟩ := holdA x b hb
    rw [hL]
    exact (hok.lab x b0 hb0).2 j.there
      (by rw [finTargets_getJmps, hfin]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
  · intro bl hbl'
    rw [hAb, ite_eq_right (by omega), hbL] at hbl'
    cases hbl'
    rfl
  · -- the blocks behind
    intro x hx hxl
    rw [hgb, ite_eq_right hxl, hAb]
    by_cases hxh : x = e.head
    · rw [ite_eq_left hxh, ite_eq_left hxh]
    · rw [ite_eq_right hxh, ite_eq_right hxh, hRkeep x hx, h2bl, hbl]
  · rw [hgb, ite_eq_left rfl]
  · intro x hx
    rw [hgb, ite_eq_right (by omega), ite_eq_right (by omega)]
  · -- a jump of a new block
    intro x b j b2 hx hb hj hb2
    obtain ⟨_, hT, _⟩ := R.jmp x b j hx hb hj
    have hne : j.there ≠ e.last ∧ j.there ≠ e.head := by
      rcases hT with c | c | c
      · exact False.elim c
      · constructor <;> omega
      · constructor <;> omega
    rw [hgb, ite_eq_right hne.1, ite_eq_right hne.2] at hb2
    exact hb2
  · -- the registers defined by the new blocks
    intro r hr
    rw [hAc]
    have hge : r ∈ reqFlat ((softTriesP topsC).map fun t => (t.2.1, t.2.2)) ∨ g1.re ≤ r := by
      rcases hr with c | c | c | c
      · exact Or.inl c
      · exact Or.inr (Nat.le_trans h2re c.1)
      · exact Or.inr c.1
      · exact Or.inr (by have := c.1; omega)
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
    rw [hAc]
    exact hcN r (by omega)
  · intro k' d hd
    obtain ⟨k'', hd''⟩ := DS k' d hd
    have := dlt k'' d hd''
    omega
  · -- the arguments of the new jumps
    intro r hr k' hmem
    rw [hAc] at hmem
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
    rw [hAc] at hr
    obtain ⟨x, hx, rfl⟩ := reads_ren _ hr
    have := hpreAlt k op hop x (reads_sub hx)
    rw [hAr] at this
    exact hult x this

end Formalization.SkaModel.Total
