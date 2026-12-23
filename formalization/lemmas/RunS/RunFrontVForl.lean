import lemmas.RunS.RunForl
import lemmas.RunS.RunFrontVSite

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view of the blocks of `+forl` (track W, run four, 2026-12-23)

`[%3 p]` and `[%5 p q]` toward a goal with a need put, after `+collapse-lazy-atom` made the one register `r` at the
block `o`, the three blocks of `+forl` (`forlS` of `RunForl.lean`) and one block of a terminator alone:

    barg = [[r] ~ %hop [~ o]]                    at bo
    if0  = [~ [%imm 0 x0]~ %hop [[x0]~ barg]]     at bo+1      (x0 = re-gen)
    if1  = [~ [%imm 1 x1]~ %hop [[x1]~ barg]]     at bo+2      (x1 = re-gen + 1)
    test = [~ ~ fin]                             at bo+3      (the targets of `fin` are `if0`, `if1`)

The emit lemmas of the view kit (`vw_emit`, `VwN.emit`, `VwG.emit` of `RunVwComb.lean` / `RunVwRide.lean`,
`OnTop.new` of `RunVwSix.lean`) ask that the jumps of a new block pass NO register.  `if0` and `if1` pass one.  Of
the three clauses only (ARG-ND) reads that hypothesis, and `ArgND.emit` itself takes the weaker "a jump of the new
block passes nothing that a block at or below its target defines".  This file has the emit step with that weaker
hypothesis (`vw_emitA`: the proof of `vw_emit`, the hypothesis `hargs` moved into the (ARG-ND) part) and the view
of the four blocks.

**The hand check** (2026-12-23, before the proof; `G` is the view before, of the state `s1`):

* (LIVE-REL), from the head `o` with the sure register `r` to the head `bo+3` with the registers that `fin`
  reads.  `test` reads the registers of `fin` and has no op.  `if0` reads `x0` in its terminator, behind its
  definition `[%imm 0 x0]`, so it reads nothing before it defines it; the same for `if1`.  `barg` reads nothing and
  its parameter `r` is a definition.  So what is live at `test` and is not read by `fin` is live at `barg` (the
  only target of `if0`, `if1`), hence live at `o` in `G` and is not `r`.
* (ARG-ND).  `if0` passes `x0` and `if1` passes `x1` to `barg`; `barg` and `test` pass nothing.  `x0 = re-gen` and
  `x1 = re-gen + 1` of `s1`.  Every definition of the view `G` is BELOW `re-gen` of `s1` (`viewE_defs_lt`, from
  `StOK s1` and the hypothesis of the clause that the registers of the entries in flight are below `re-gen`: the
  same fact that puts the register of `+kern` above every definition in `VwG.ofFrontW`).  The view behind `barg`
  is `G` and `barg` itself, which defines its parameter `r < re-gen` alone; behind `if0` it has `if0` too, which
  defines `x0`.  So no block of the view at the time `if0` is put defines `x0`, and no block at the time `if1` is
  put defines `x1` (`x1 ≠ x0`).  No reach is needed: the registers passed are defined NOWHERE in the view below.
* (ARG-NS) toward `bo+3`: nothing jumps to the new block `test` (`ArgNS.emit_new`).
* (SRC-ND) with (SRC-AP) beside it, on both sides (the form of 2026-12-23, ruling (P1)): a new block is at or
  below no block of a bond (the blocks of the bonds are old and reach old blocks only), and no call, no record and
  no soft label is touched, so (SRC-ND) is kept block by block (`SrcNDv.step` inside the emit step) and (SRC-AP)
  is the same statement before and behind (`SrcAp.eq`: the same calls, proxies and soft labels, the same entries
  in flight).

The lemma is a LEAF: it uses no view of an operand, so no vacuous operand can enter.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. `+emit` of one block whose jumps may pass registers -/

/-- **The three clauses of `+emit` of one block `b`, for a list `F` of entries in flight** (`vw_emit` of
`RunVwComb.lean` without its hypothesis that the jumps of `b` pass nothing): (ARG-ND) is kept when the jumps of
`b` pass nothing that a block at or below their target defines in the view before.  The last conjunct is the
view behind, block by block. -/
theorem vw_emitA {s1 s0 : GenSf TM} {b : Blob} {H gs sr : List Nat} {F : List (LazyEnt LS)}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hF : FlightOK s1 F)
    (hself : ∀ t ∈ finTargets b.fin, t < s0.g.bo)
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ sr)
    (htgt : ∀ t ∈ finTargets b.fin, t ∈ H)
    (hdef : ∀ r ∈ gs, r ∉ blockDefs (renBlob (unproxy s0.g.cond) b) → r ∈ sr) :
    LiveRel (viewE F s1) (viewE F (emitS s0 b)) H gs [s0.g.bo] sr ∧
      (ArgND (viewE F s1) →
        (∀ j ∈ getJmps (renBlob (unproxy s0.g.cond) b).fin, ∀ r, some r ∈ j.args →
          ¬ DefB (viewE F s1) j.there r) → ArgND (viewE F (emitS s0 b))) ∧
      (∀ X : List Nat, ArgNS (viewE F (emitS s0 b)) s0.g.bo X) ∧
      (SrcNDv (viewE F s1) s1 ∧ SrcAp F s1 →
        SrcNDv (viewE F (emitS s0 b)) (emitS s0 b) ∧ SrcAp F (emitS s0 b)) ∧
      ∀ k, viewE F (emitS s0 b) k =
        if k = s0.g.bo then some (renBlob (unproxy s0.g.cond) b) else viewE F s1 k := by
  have hlab := hok0.lab
  have hhead : ∀ o c, HoonMap.get s0.soft o = some c → c.head ≠ s0.g.bo := fun o c hc' => by
    obtain ⟨bh, hbh, _, _⟩ := (hok0.dom.shape o c hc').head
    exact Nat.ne_of_lt (hlab _ _ hbh).1
  have hV : ∀ ents, viewE ents s0 = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
  have hF0 : FlightOK s0 F := fun e he => by rw [hbo]; exact hF e he
  have hG' : ∀ k, viewE F (emitS s0 b) k =
      if k = s0.g.bo then some (renBlob (unproxy s0.g.cond) b) else viewE F s1 k := by
    intro k
    rw [viewE_emitS_if b hok0 h0 hF0 k, hV]
  have hno : ∀ y b0 j, viewE F s1 y = some b0 → j ∈ getJmps b0.fin → j.there ≠ s0.g.bo := by
    intro y b0 j hy hj
    rw [← hV] at hy
    exact viewE_noJmpBo hok0 y b0 j hy hj
  have hselfJ : ∀ j ∈ getJmps (renBlob (unproxy s0.g.cond) b).fin, j.there ≠ s0.g.bo :=
    fun j hj => Nat.ne_of_lt (hself _ (renFin_tgt hj))
  refine ⟨?_, fun hND hnew => ArgND.emit hND hG' hno hselfJ hnew,
    fun X => ArgNS.emit_new hG' hno hselfJ X,
    fun hS => ⟨?_, SrcAp.eq (s := s1) (s' := emitS s0 b) hc hso hsp hS.2⟩, hG'⟩
  · have h := LiveRel.emitOf (ents := F) (s := s0) (b := b) (H := H) (gs := gs) (s' := sr) hlab h0 hF0 hhead hself
      hread htgt hdef
    rw [hV] at h
    exact h
  · refine SrcNDv.step (s := s1) (s' := emitS s0 b) hS.1 (fun _ => False) (fun o x ho hd => ?_)
      (fun o c' q hc' hq => ?_)
    · obtain ⟨z, bz, hg, hz, hx⟩ := hd
      have ho0 : (HoonMap.get s0.soft o).isSome = true := ho
      obtain ⟨c, hcc⟩ := Option.isSome_iff_exists.1 ho0
      obtain ⟨g1, g2⟩ := gFrom_emit hG' hno hg (Nat.ne_of_lt (hok0.key_lt hcc))
      rw [hG' z, if_neg g2] at hz
      exact Or.inl ⟨z, bz, g1, hz, hx⟩
    · have hc0 : HoonMap.get s0.soft o = some c' := hc'
      rw [hso] at hc0
      exact Or.inl ⟨c', hc0, hq, (by show unproxy s0.g.cond q.1 = unproxy s1.g.cond q.1; rw [hc]), fun h => h⟩

/-- The jumps of a terminator that passes nothing pass nothing through a renaming. -/
theorem noArgs_ren {u : Nat → Nat} {fin : Termin} (h : ∀ j ∈ getJmps fin, j.args = []) :
    ∀ j ∈ getJmps (renFin u fin), ∀ r, some r ∈ j.args → False := by
  intro j hj r hr
  rw [getJmps_ren] at hj
  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
  have e := h j0 hj0
  simp [renJmp, e] at hr

/-! ## 2. The blocks of `+forl`, one by one -/

/-- The block `[~ [%imm k x]~ %hop [[x]~ t]]` (`if0`, `if1` of `+forl`) reads nothing before it defines it. -/
theorem forlSide_noRead (u : Nat → Nat) (k : Noun) (x t : Nat) :
    ∀ i y, ReadAt (renBlob u ⟨[], [Pole.imm k x], Termin.hop ⟨[some x], t⟩⟩) i y →
      y ∉ ((renBlob u ⟨[], [Pole.imm k x], Termin.hop ⟨[some x], t⟩⟩).body.take i).filterMap aliasDst →
      False := by
  have hbl' : renBlob u ⟨[], [Pole.imm k x], Termin.hop ⟨[some x], t⟩⟩ =
      ⟨[], [Pole.imm k (u x)], Termin.hop ⟨[some (u x)], t⟩⟩ := rfl
  rw [hbl']
  intro i y hr hnd
  rcases readAt_iff.1 hr with ⟨op, hop, h⟩ | ⟨hi, h⟩
  · rcases i with _ | i
    · simp at hop
      subst hop
      simp [aliasReads, aliasDst, Opt.poleRegs] at h
    · simp at hop
  · simp [finRegs, Opt.jmpRegs] at h
    subst h
    simp at hi
    subst hi
    simp [aliasDst] at hnd

/-- The one jump of such a block goes to `t` and passes the register it defined. -/
theorem forlSide_arg (u : Nat → Nat) (k : Noun) (x t : Nat) :
    ∀ j ∈ getJmps (renBlob u ⟨[], [Pole.imm k x], Termin.hop ⟨[some x], t⟩⟩).fin, ∀ y, some y ∈ j.args →
      y = u x ∧ j.there = t := by
  intro j hj y hy
  have hj' : j ∈ [(⟨[some (u x)], t⟩ : Jmp)] := hj
  have e := List.mem_singleton.1 hj'
  subst e
  exact ⟨by simpa using hy, rfl⟩

/-- Such a block defines its one register. -/
theorem forlSide_defs (u : Nat → Nat) (k : Noun) (x t : Nat) {y : Nat}
    (h : y ∈ blockDefs (renBlob u ⟨[], [Pole.imm k x], Termin.hop ⟨[some x], t⟩⟩)) : y = u x := by
  have h' : y ∈ blockDefs (⟨[], [Pole.imm k (u x)], Termin.hop ⟨[some (u x)], t⟩⟩ : Blob) := h
  simpa [blockDefs, aliasDst] using h'

/-- The state after the first block of `+forl` (`barg`). -/
abbrev forlA (s : GenSf TM) (r o : Nat) : GenSf TM :=
  emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩

/-- The state after the second block of `+forl` (`if0`). -/
abbrev forlB (s : GenSf TM) (r o : Nat) : GenSf TM :=
  emitS (forlA s r o) ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩

theorem forlS_eqB (s : GenSf TM) (r o : Nat) :
    forlS s r o = emitS (forlB s r o) ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩ :=
  rfl

theorem forlA_ok {s : GenSf TM} (hok : StOK s) {r o : Nat} (ho : o < s.g.bo)
    (hso : HoonMap.get s.soft o = none) (hr : r < s.g.re) : StOK (forlA s r o) := by
  refine StOK_emit (StOK_re (StOK_re hok)) _ ?_ ?_ ?_ ?_
  · intro t ht
    simp [finTargets, jmp0] at ht
    rw [ht]; exact ho
  · intro x hx
    simp [Opt.blockDefs] at hx
    show x < s.g.re + 1 + 1
    omega
  · intro x hx
    simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
  · intro t ht
    simp [finTargets, jmp0] at ht
    rw [ht]; exact hso

theorem forlB_ok {s : GenSf TM} (hok : StOK s) {r o : Nat} (ho : o < s.g.bo)
    (hso : HoonMap.get s.soft o = none) (hr : r < s.g.re) : StOK (forlB s r o) := by
  refine StOK_emit (forlA_ok hok ho hso hr) _ ?_ ?_ ?_ ?_
  · intro t ht
    simp [finTargets] at ht
    show t < s.g.bo + 1
    omega
  · intro x hx
    simp [Opt.blockDefs, Opt.aliasDst] at hx
    show x < s.g.re + 1 + 1
    omega
  · intro x hx
    simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx
    show x < s.g.re + 1 + 1
    omega
  · intro t ht
    simp [finTargets] at ht
    rw [ht]; exact hok.soft_none (Nat.le_refl _)

/-! ## 3. The four blocks, for one list of entries in flight -/

/-- **The view of the three blocks of `+forl` and of one block of a terminator alone, for a list `F` of entries
in flight**: from the state `s1` with the one register `r` at the block `o`, to the block of the terminator `fin`
(put in a state `s3` with the blocks of `forlS s1 r o`), whose targets are `if0`, `if1` and which passes nothing;
`sr` holds the registers that `fin` reads. -/
theorem forl_vwF {s1 s3 : GenSf TM} {r o : Nat} {fin : Termin} {sr : List Nat} {F : List (LazyEnt LS)}
    (hok : StOK s1) (ho : o < s1.g.bo) (hso : HoonMap.get s1.soft o = none) (hr : r < s1.g.re)
    (hrc : HoonMap.get s1.g.cond r = none)
    (hbl3 : s3.g.blocks = (forlS s1 r o).g.blocks) (hc3 : s3.g.cond = (forlS s1 r o).g.cond)
    (hso3 : s3.soft = (forlS s1 r o).soft) (hsp3 : s3.sofp = (forlS s1 r o).sofp)
    (hbo3 : s3.g.bo = (forlS s1 r o).g.bo) (hok3 : StOK s3)
    (hfin : ∀ t ∈ finTargets fin, t = s1.g.bo + 1 ∨ t = s1.g.bo + 2)
    (hargs : ∀ j ∈ getJmps fin, j.args = [])
    (hreads : ∀ x ∈ finRegs fin, unproxy s3.g.cond x ∈ sr)
    (hF : FlightOK s1 F) :
    LiveRel (viewE F s1) (viewE F (emitS s3 ⟨[], [], fin⟩)) [o] [r] [s3.g.bo] sr ∧
      ((∀ e ∈ F, ∀ x ∈ flattenNeed e.sure.ned, x < s1.g.re) → ArgND (viewE F s1) →
        ArgND (viewE F (emitS s3 ⟨[], [], fin⟩))) ∧
      (∀ X : List Nat, ArgNS (viewE F (emitS s3 ⟨[], [], fin⟩)) s3.g.bo X) ∧
      (SrcNDv (viewE F s1) s1 ∧ SrcAp F s1 →
        SrcNDv (viewE F (emitS s3 ⟨[], [], fin⟩)) (emitS s3 ⟨[], [], fin⟩) ∧
          SrcAp F (emitS s3 ⟨[], [], fin⟩)) := by
  have okA : StOK (forlA s1 r o) := forlA_ok hok ho hso hr
  have okB : StOK (forlB s1 r o) := forlB_ok hok ho hso hr
  have hur : unproxy (reS (reS s1)).g.cond r = r := unproxy_fix hrc
  have hu0 : unproxy (forlA s1 r o).g.cond s1.g.re = s1.g.re := unproxy_ge hok (Nat.le_refl _)
  have hu1 : unproxy (forlB s1 r o).g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_ge hok (Nat.le_succ _)
  -- `barg`
  have KA := vw_emitA (s1 := s1) (s0 := reS (reS s1)) (b := ⟨[r], [], Termin.hop (jmp0 o)⟩) (H := [o])
    (gs := [r]) (sr := []) (F := F) rfl rfl rfl rfl rfl (StOK_re (StOK_re hok))
    (by show s1.g.bo ≠ 0; omega) hF
    (fun t ht => by
      simp [finTargets, jmp0] at ht
      rw [ht]; exact ho)
    (fun i x hx _ _ => by
      have h' : x ∈ finRegs (renFin (unproxy (reS (reS s1)).g.cond) (Termin.hop (jmp0 o))) := readAt_nilBody hx
      simp [renFin, finRegs, Opt.jmpRegs, renJmp, jmp0] at h')
    (fun t ht => by
      simp [finTargets, jmp0] at ht
      rw [ht]; exact List.mem_singleton.2 rfl)
    (fun x hx hnd => by
      exfalso
      apply hnd
      rw [List.mem_singleton.1 hx]
      show r ∈ blockDefs (⟨[unproxy (reS (reS s1)).g.cond r], [], _⟩ : Blob)
      rw [hur]
      simp [blockDefs])
  -- `if0`
  have KB := vw_emitA (s1 := forlA s1 r o) (s0 := forlA s1 r o)
    (b := ⟨[], [Pole.imm (A 0) s1.g.re], Termin.hop ⟨[some s1.g.re], s1.g.bo⟩⟩) (H := [s1.g.bo])
    (gs := []) (sr := []) (F := F) rfl rfl rfl rfl rfl okA
    (by show s1.g.bo + 1 ≠ 0; omega) (hF.le (by show s1.g.bo ≤ s1.g.bo + 1; omega))
    (fun t ht => by
      simp [finTargets] at ht
      show t < s1.g.bo + 1
      omega)
    (fun i x hx _ hd => (forlSide_noRead _ _ _ _ i x hx hd).elim)
    (fun t ht => by
      simp [finTargets] at ht
      rw [ht]; exact List.mem_singleton.2 rfl)
    (fun x hx => by cases hx)
  -- `if1`
  have KC := vw_emitA (s1 := forlB s1 r o) (s0 := forlB s1 r o)
    (b := ⟨[], [Pole.imm (A 1) (s1.g.re + 1)], Termin.hop ⟨[some (s1.g.re + 1)], s1.g.bo⟩⟩) (H := [s1.g.bo])
    (gs := []) (sr := []) (F := F) rfl rfl rfl rfl rfl okB
    (by show s1.g.bo + 1 + 1 ≠ 0; omega) (hF.le (by show s1.g.bo ≤ s1.g.bo + 1 + 1; omega))
    (fun t ht => by
      simp [finTargets] at ht
      show t < s1.g.bo + 1 + 1
      omega)
    (fun i x hx _ hd => (forlSide_noRead _ _ _ _ i x hx hd).elim)
    (fun t ht => by
      simp [finTargets] at ht
      rw [ht]; exact List.mem_singleton.2 rfl)
    (fun x hx => by cases hx)
  -- the block of the terminator
  have KD := vw_emitA (s1 := forlS s1 r o) (s0 := s3) (b := ⟨[], [], fin⟩) (H := [s1.g.bo + 1, s1.g.bo + 2])
    (gs := []) (sr := sr) (F := F) hbl3 hc3 hso3 hsp3 hbo3 hok3
    (by rw [hbo3]; show s1.g.bo + 1 + 1 + 1 ≠ 0; omega)
    (hF.le (by show s1.g.bo ≤ s1.g.bo + 1 + 1 + 1; omega))
    (fun t ht => by
      rw [hbo3]
      show t < s1.g.bo + 1 + 1 + 1
      rcases hfin t ht with e | e <;> omega)
    (fun i x hx _ _ => by
      have h' : x ∈ finRegs (renFin (unproxy s3.g.cond) fin) := readAt_nilBody hx
      rw [finRegs_renFin] at h'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
      exact hreads y hy)
    (fun t ht => by
      rcases hfin t ht with e | e
      · rw [e]; exact List.mem_cons_self ..
      · rw [e]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    (fun x hx => by cases hx)
  refine ⟨?_, fun hFr hND => ?_, fun X => KD.2.2.1 X, fun hS => KD.2.2.2.1 (KC.2.2.2.1 (KB.2.2.2.1 (KA.2.2.2.1 hS)))⟩
  · -- (LIVE-REL)
    intro h' hh' x hx
    rcases KD.1 h' hh' x hx with h | ⟨_, t, ht, hl⟩
    · exact Or.inl h
    · have hB : Live (viewE F (forlA s1 r o)) s1.g.bo x := by
        rcases List.mem_cons.1 ht with e | ht
        · subst e
          have hl' : Live (viewE F (forlB s1 r o)) (s1.g.bo + 1) x :=
            (Live.emitS_old (ents := F) (s := forlB s1 r o)
              (b := ⟨[], [Pole.imm (A 1) (s1.g.re + 1)], Termin.hop ⟨[some (s1.g.re + 1)], s1.g.bo⟩⟩) okB.lab
              (by show s1.g.bo + 1 < s1.g.bo + 1 + 1; omega)).1 hl
          rcases KB.1 _ (List.mem_singleton.2 rfl) x hl' with h | ⟨_, t', ht', hl''⟩
          · cases h
          · rw [List.mem_singleton.1 ht'] at hl''
            exact hl''
        · have e := List.mem_singleton.1 ht
          subst e
          rcases KC.1 _ (List.mem_singleton.2 rfl) x hl with h | ⟨_, t', ht', hl''⟩
          · cases h
          · rw [List.mem_singleton.1 ht'] at hl''
            exact (Live.emitS_old (ents := F) (s := forlA s1 r o)
              (b := ⟨[], [Pole.imm (A 0) s1.g.re], Termin.hop ⟨[some s1.g.re], s1.g.bo⟩⟩) okA.lab
              (by show s1.g.bo < s1.g.bo + 1; omega)).1 hl''
      rcases KA.1 _ (List.mem_singleton.2 rfl) x hB with h | h
      · cases h
      · exact Or.inr h
  · -- (ARG-ND): the registers passed are defined nowhere in the view below
    have hdA : ∀ z bz, viewE F (forlA s1 r o) z = some bz → ∀ y ∈ blockDefs bz, y < s1.g.re := by
      intro z bz hz y hy
      rw [KA.2.2.2.2 z] at hz
      split at hz
      · cases hz
        have h' : y ∈ blockDefs (⟨[unproxy (reS (reS s1)).g.cond r], [], Termin.hop (jmp0 o)⟩ : Blob) := hy
        rw [hur] at h'
        have e : y = r := by simpa [blockDefs] using h'
        rw [e]; exact hr
      · exact viewE_defs_lt hok hFr hz hy
    have hdB : ∀ z bz, viewE F (forlB s1 r o) z = some bz → ∀ y ∈ blockDefs bz, y < s1.g.re + 1 := by
      intro z bz hz y hy
      rw [KB.2.2.2.2 z] at hz
      split at hz
      · cases hz
        have e := forlSide_defs _ _ _ _ hy
        rw [hu0] at e
        omega
      · have := hdA z bz hz y hy
        omega
    refine KD.2.1 (KC.2.1 (KB.2.1 (KA.2.1 hND (fun j hj x hx => ?_)) (fun j hj x hx hd => ?_))
      (fun j hj x hx hd => ?_)) (fun j hj x hx => ?_)
    · exact (noArgs_ren (u := unproxy (reS (reS s1)).g.cond) (fin := Termin.hop (jmp0 o))
        (fun j hj => by
          simp [getJmps, jmp0] at hj
          rw [hj]) j hj x hx).elim
    · obtain ⟨e, _⟩ := forlSide_arg _ _ _ _ j hj x hx
      rw [hu0] at e
      obtain ⟨z, bz, _, hz, hy⟩ := hd
      have := hdA z bz hz x hy
      omega
    · obtain ⟨e, _⟩ := forlSide_arg _ _ _ _ j hj x hx
      rw [hu1] at e
      obtain ⟨z, bz, _, hz, hy⟩ := hd
      have := hdB z bz hz x hy
      omega
    · exact (noArgs_ren (u := unproxy s3.g.cond) hargs j hj x hx).elim

/-! ## 4. The form between two sides -/

/-- **The view of the blocks of `+forl` and of the block of a terminator alone** (`[%3 p]`: `[%clq x if0 if1]`,
`[%5 p q]`: `[%eqq x y if0 if1]`), between the side of the one register `r` at the block `o` and the side of the
registers `sr` that the terminator reads, at the new block. -/
theorem VwG.forl {s1 s3 : GenSf TM} {r o : Nat} {fin : Termin} {sr : List Nat}
    (hok : StOK s1) (ho : o < s1.g.bo) (hso : HoonMap.get s1.soft o = none) (hr : r < s1.g.re)
    (hrc : HoonMap.get s1.g.cond r = none)
    (hbl3 : s3.g.blocks = (forlS s1 r o).g.blocks) (hc3 : s3.g.cond = (forlS s1 r o).g.cond)
    (hso3 : s3.soft = (forlS s1 r o).soft) (hsp3 : s3.sofp = (forlS s1 r o).sofp)
    (hbo3 : s3.g.bo = (forlS s1 r o).g.bo) (hok3 : StOK s3)
    (hfin : ∀ t ∈ finTargets fin, t = s1.g.bo + 1 ∨ t = s1.g.bo + 2)
    (hargs : ∀ j ∈ getJmps fin, j.args = [])
    (hreads : ∀ x ∈ finRegs fin, unproxy s3.g.cond x ∈ sr) :
    VwG s1 (emitS s3 ⟨[], [], fin⟩) [] o [r] [] s3.g.bo sr := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    forl_vwF (F := F) hok ho hso hr hrc hbl3 hc3 hso3 hsp3 hbo3 hok3 hfin hargs hreads hF
  -- the new half of `src`: no block jumps to the new block, which is no block of a bond
  have hb3 : s3.g.bo = s1.g.bo + 3 := hbo3
  have hnj : ∀ y b0, HoonMap.get (emitS s3 ⟨[], [], fin⟩).g.blocks y = some b0 → s3.g.bo ∉ finTargets b0.fin :=
    ((NoJmp.of_ge hok3 (Nat.le_refl _)).emit ⟨[], [], fin⟩ (fun hm => by
      rcases hfin _ hm with h | h <;> omega)).blk
  exact ⟨fun F hF _ => (K F hF).1, fun F X hF _ hFr _ hND _ => ⟨(K F hF).2.1 hFr hND, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ _ hS => ⟨(K F hF).2.2.2 hS.1, SrcNS.of_noJmp hnj (hok3.soft_none (Nat.le_refl _)) _,
      EntFar.nil _ _ _⟩⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.vw_emitA
#print axioms Formalization.SkaModel.Total.forl_vwF
#print axioms Formalization.SkaModel.Total.VwG.forl
