import lemmas.Total.SoftStepTail
import lemmas.Total.MergeMid

/-!
# One `softEmit` of a call with tries (track TOT, run twenty-four, task 1, kind `%call`)

`softStep_call`: the step of `SoftStepN` for an open call of kind 0 whose cuts hand on a cell, on the free path
(the bond block names no register of the tries: (FREE-YES), `CallOK.tries`).  The text of `+soft-emit` behind
`+soft-cons` takes three registers (`proOpt`, `proPes`, `merged`), emits the merge block
`[merged] [mov merged pro] hop out` at the old `bo-gen`, rewrites `plain` to the call into `proOpt` that hops to the
merge block with `proOpt`, emits the cold call `pes` (into `proPes`, to the merge block), `fail0`, the walks, the
chain of the tries, and rewrites the head and `last`.

The proof is the one of `softStep_tail` with one more stage: behind the cuts (`softStep_cut`) the merge
(`merge_mid`, `merge_ext`), then the free path (`cold_reg`, `freeExt_of_reg`, `free_mid`) from the state behind the
merge.  The blocks behind `plain` are the merge block and what the open code reaches from `out` (`Reach`); what they
read is `FailD` (`K0OK.live`, `K0OK.hooks`), so no register of the tries and not `proOpt`.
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
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## The cold call op -/

theorem softCallS_dst (c : SoftCall) (s d : Nat) : aliasDst (softCallS c s d) = some d := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem softCallS_reads {c : SoftCall} {s d r : Nat} (h : r ∈ aliasReads (softCallS c s d)) : r = s := by
  unfold aliasReads at h
  rw [softCallS_dst, poleRegs_softCallS] at h
  have h : r ∈ [s, d].erase d := h
  by_cases hsd : s = d
  · rw [hsd] at h ⊢
    simpa using h
  · have e : [s, d].erase d = [s] := by simp [List.erase_cons, hsd]
    rw [e] at h
    simpa using h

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
the three registers, the merge block and the rewrite of `plain`; the block `pes` at its `bo-gen`, the block
`fail0`, the walks, the chain of the tries from `plain`, and the two rewrites of the head and of `last`. -/
theorem call_open {o : Nat} {e : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {hfin : Termin}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 g' : Comp.Gen TM} {bodyO : List Pole}
    (hk : e.kin = 0) (hd2 : g2.drop = false)
    (hlab2 : ∀ k b, HoonMap.get g2.blocks k = some b → k < g2.bo)
    (hbO : HoonMap.get g2.blocks o = some ⟨[], bodyO, Termin.hop (jmp0 e.last)⟩) (hol : o ≠ e.last)
    (hopl : o ≠ e.plain) (hplt : e.plain < g2.bo)
    (hfy : ∀ p ∈ bodyO, ∀ x ∈ poleRegs p, ∀ t ∈ tries, x ∉ flattenNeed t.2.2)
    (hrest : softEmitRest o e ops tries (jmp0 o) (jmp0 e.plain) hfin wal kon rub g2 = some ((), g')) :
    ∃ g3 gp fail0 gf fail gW first g6,
      g3.bo = g2.bo + 1 ∧ g3.re = g2.re + 3 ∧ g3.cond = g2.cond ∧ g3.drop = false ∧
      (∀ k, HoonMap.get g3.blocks k =
        if k = e.plain then
          some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], g2.bo⟩⟩
        else if k = g2.bo then some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩
        else HoonMap.get g2.blocks k) ∧
      (emit ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], g2.bo⟩⟩ : CM TM Nat) g3 =
        some (g3.bo, gp) ∧
      (emit ⟨[], kon, Termin.hop (jmp0 g3.bo)⟩ : CM TM Nat) gp = some (fail0, gf) ∧
      (softWalksM wal fail0 : CM TM Nat) gf = some (fail, gW) ∧
      ((tries.map fun t => (t.2.1, t.2.2)).foldlM
        (fun nxt (rm : Nat × Need) => monoTryLoop fail rm.2 rm.1 nxt) e.plain : CM TM Nat) gW = some (first, g6) ∧
      (g6.drop = false → g' = { g6 with blocks := (HoonMap.put (HoonMap.put g6.blocks e.head ⟨[], ops, hfin⟩) e.last ⟨[], [], Termin.hop (jmp0 first)⟩) }) := by
  unfold softEmitRest at hrest
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hrest
  obtain ⟨pes, gp, hp1, hrest⟩ := bindC_some hrest
  obtain ⟨proOpt, ga, ha, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at ha
  subst e1; subst e2
  obtain ⟨proPes, gb, hb, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at hb
  subst e1; subst e2
  obtain ⟨merged, gc, hcm, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at hcm
  subst e1; subst e2
  obtain ⟨merge, gd, hm, hp1⟩ := bindC_some hp1
  obtain ⟨em, egd⟩ := emitC_at (g := { { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 } with re := g2.re + 1 + 1 + 1 }) hd2 hm
  subst em
  obtain ⟨uu, ge, hem, hp1⟩ := bindC_some hp1
  have hdd : gd.drop = false := by rw [egd]; exact hd2
  have ege := emirC_at hdd hem
  have hde : ge.drop = false := by rw [ege]; exact hdd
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
  have hre : ge.re = g2.re + 3 := by rw [ege, egd]
  have hce : ge.cond = g2.cond := by rw [ege, egd]
  have hbp : gp.bo = g2.bo + 2 := by rw [egp]; show ge.bo + 1 = _; omega
  have hbf : gf.bo = g2.bo + 3 := by rw [egf]; show gp.bo + 1 = _; omega
  have hgete : ∀ k, HoonMap.get ge.blocks k =
      if k = e.plain then
        some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], g2.bo⟩⟩
      else if k = g2.bo then some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩
      else HoonMap.get g2.blocks k := by
    intro k
    rw [ege, egd]
    show HoonMap.get (HoonMap.put (HoonMap.put g2.blocks g2.bo _) e.plain _) k = _
    rw [HoonMap.get_put, HoonMap.get_put]
    rfl
  have hgetp : ∀ k, HoonMap.get gp.blocks k =
      if k = ge.bo then some ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], g2.bo⟩⟩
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
    rw [hgetf, if_neg (by omega), hgetp, if_neg (by omega), hgete, if_neg hopl, if_neg (by omega)]
    exact hbO
  obtain ⟨_, SW, _⟩ := softWalksM_grow (P := fun x => x = fail0) (g0 := gf) wal fail0 gf gW fail hw1
    (Grow.refl _ hdf hlabf)
    ⟨by omega, by rw [hgetf, if_pos ef]; rfl, Or.inl rfl⟩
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
      refine ⟨ge, gp, fail0, gf, fail, gW, first, g6, hbe, hre, hce, hde, hgete, ?_, hf1, hw1, ?_, fun hd6 => ?_⟩
      · rw [hbe] at hp1 ⊢
        exact hp1
      · rw [List.foldlM_map]
        exact hfold
      · have e7 := emirC_at hd6 h1
        subst e7
        exact emirC_at (g := { g6 with blocks := HoonMap.put g6.blocks e.head ⟨[], ops, hfin⟩ }) hd6 h2

#print axioms call_open

end Formalization.SkaModel.Total
