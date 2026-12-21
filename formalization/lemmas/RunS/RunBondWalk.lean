import lemmas.RunS.RunBondPos

/-!
# (BOND-POS) at a walk that records and at the birth of a call (track RN1, Fable 5.2, thirty-third run, 2026-12-21)

The gates that RECORD a request of an entry at a soft label (`kern_gate_soft`, `collapse_gate_soft`: `WkS` of
`RunSoftWalk.lean`) put no op in front of the block of a bond: their ops go in front of the blocks of the
requests (`WkS.nil`), and the block of a request is no block of a bond (`hnb`).  **`WkS.bondPos`**: such a walk
keeps (BOND-POS), every record being at or under the node of a label of the walk of its call (the field `rsb`
of `WkS`; `WkM` of `+mede` has the same field, but its walk also puts the `imm` ops of the known leaves in front
of the bond, which are not treated here).  Used by no law yet.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem WkS.bondPos {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (W : WkS N P Q s s' L K R) (hB : BondPos s) (hok : StOK s)
    (hnb : ∀ q ∈ L, HoonMap.get s.soft q.o = none) : BondPos s' := by
  have hsub : ∀ o, ∀ x ∈ R o, ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ Sub p.node x.2.2.1 := by
    intro o x hx
    obtain ⟨q, hq, p, hp, ho, hs⟩ := W.rsb o x hx
    refine ⟨q, hq, p, hp, ho, ?_⟩
    rcases hs with e | e | h'
    · exact Or.inl e
    · rw [e]; exact Sub.refl _
    · exact Or.inr h'
  have old : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c' = { c with req := R o ++ c.req } := by
    intro o c' hc'
    rw [W.soft o] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c => rw [hc] at hc'; cases hc'; exact ⟨c, rfl, rfl⟩
  refine hB.stepRaw hok W.cond_old ?_ ?_ ?_
  · intro o c' hc'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    refine ⟨c, hc, rfl, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, _, p, hp, hpo, hs⟩ := hsub o q hq
      exact Or.inr ⟨q0.o, p, hp, hpo, hs⟩
    · exact Or.inl hq
  · intro l' p' hl'
    rw [W.sofp l'] at hl'
    by_cases hm : l' ∈ L.map (·.o)
    · rw [if_pos hm] at hl'; cases hl'
    · rw [if_neg hm] at hl'; exact ⟨l', p', hl', rfl, Sub.refl _⟩
  · intro o c' hc' b' hb'
    obtain ⟨c, hc, _⟩ := old o c' hc'
    have hK : K o = [] := W.nil o (List.filter_eq_nil_iff.2 fun q hq hqo => by
      have e : q.o = o := by simpa using hqo
      have := hnb q hq
      rw [e, hc] at this; cases this)
    have hb'' : HoonMap.get s'.g.blocks o = (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ :=
      W.prep.blocks o
    rw [hb'', hK] at hb'
    cases hb0 : HoonMap.get s.g.blocks o with
    | none => rw [hb0] at hb'; cases hb'
    | some b =>
      rw [hb0] at hb'
      cases hb'
      exact ⟨b, [], rfl, rfl, fun op hop => by cases hop⟩

/-- **(BOND-POS) across the birth of a call** (`bornS` of `RunBorn.lean`): the block of the new bond is a hop
with no op, and the blocks of the bonds of the calls that were open, their records and their labels are the
same (the new label names the new call). -/
theorem bornS_bondPos {s1 : GenSf TM} (B : Blob) (c : SoftCall) (region : List Nat) (hok : StOK s1)
    (hB : BondPos s1) : BondPos (bornS s1 B c region) := by
  intro o c' hc' b' hb' op hop y hy
  rw [bornS_soft] at hc'
  by_cases h2 : o = s1.g.bo + 2
  · rw [bornS_unpM, if_neg (by omega), if_pos h2] at hb'
    cases hb'
    cases hop
  · rw [if_neg h2] at hc'
    by_cases h0 : o = s1.g.bo
    · rw [if_pos h0] at hc'; cases hc'
    · rw [if_neg h0] at hc'
      have hlt : o < s1.g.bo := by
        have hk := hok.soft.key o c' hc'
        cases hb0 : HoonMap.get s1.g.blocks o with
        | none => rw [hb0] at hk; cases hk
        | some b0 => exact (hok.lab o b0 hb0).1
      rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb'
      obtain ⟨hr, hl⟩ := hB o c' hc' b' hb' op hop y hy
      refine ⟨hr, fun l p hp hpo => ?_⟩
      rw [bornS_sofp] at hp
      by_cases h4 : l = s1.g.bo + 4
      · rw [if_pos h4] at hp; cases hp
        have : s1.g.bo + 2 = o := hpo
        omega
      · rw [if_neg h4] at hp; exact hl l p hp hpo

/-- **(BOND-POS) when a soft label is retired with ops in front of the block of its bond** (the shape of the
gate of `+lerf` at a soft entry, Hoon lines 4912 to 4924, whose moves name registers of the entry and of the need
met): the open calls are the same, the label `x` is gone, the body of the block of the bond `sp.o` has ops in
front and no other block of a bond has; each of these ops names only registers of the part of the callee's
need at the node of the label, or registers that are none of the callee's ((ENT-REG) of the entry, `RegsE`;
for the need met, the rows `uGBlkOff`, `uNBlkOff` of the harness H69).  The nodes that are left, of the other
labels of the call and of its recorded requests, are apart from the node of the label ((NODES), (LAB-REQ)). -/
theorem BondPos.retire {s s' : GenSf TM} (hB : BondPos s) (hok : StOK s) (hR : ReqN s) {x : Nat} {sp : SoftPart}
    {c : SoftCall} (hx : HoonMap.get s.sofp x = some sp) (hc : HoonMap.get s.soft sp.o = some c)
    (hso : s'.soft = s.soft) (hsp : s'.sofp = HoonMap.del s.sofp x)
    (hbl : ∀ o b', HoonMap.get (unpM s'.g) o = some b' → ∃ b K, HoonMap.get (unpM s.g) o = some b ∧
      b'.body = K ++ b.body ∧ (o ≠ sp.o → K = []) ∧
      ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, RegAt c.ned 1 sp.node y ∨ y ∉ flattenNeed c.ned) : BondPos s' := by
  have labs : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p ∧ l ≠ x := by
    intro l p hl
    rw [hsp, HoonMap.get_del] at hl
    by_cases hle : l = x
    · rw [if_pos hle] at hl; cases hl
    · rw [if_neg hle] at hl; exact ⟨hl, hle⟩
  refine hB.step (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
    (fun l p hl => ⟨l, p, (labs l p hl).1, rfl, Sub.refl _⟩) ?_
  intro o c' hc' b' hb'
  rw [hso] at hc'
  obtain ⟨b, K, hb, hbody, hK0, hK⟩ := hbl o b' hb'
  refine ⟨b, K, hb, hbody, fun op hop y hy => ?_⟩
  by_cases ho : o = sp.o
  · subst ho
    rw [hc] at hc'; cases hc'
    have hnd := (hok.dom.shape sp.o c hc).nodup
    have good : ∀ k, k ≠ 0 → NApart sp.node k → ¬ BelowAt c.ned 1 k y := by
      intro k hk0 hap
      rcases hK op hop y hy with hr | hno
      · exact hr.not_below_apart hnd hk0 hap
      · exact not_belowAt_of_not_mem hno
    refine ⟨fun q hq hq0 => good _ hq0 (hR.2 x sp hx c hc q hq), fun l p hl hpo hp0 => ?_⟩
    obtain ⟨hl', hne⟩ := labs l p hl
    exact good _ hp0 (hok.dom.nodes x l sp p hx hl' (fun e' => hne e'.symm) hpo.symm)
  · rw [hK0 ho] at hop; cases hop

/-- **(BOND-POS) across a step that retires soft labels and puts ops in front of bonds** (the shape of the whole
of `+lerf`, `LerfPost`): the open calls are the same, every label behind is a label before, and each register
that an op put in front of the block of a bond names is none of the callee's, or a register of the part of the
callee's need at the node of a label of the call that the step retired.  The nodes that are left are apart from
the node of a retired label ((NODES), (LAB-REQ)). -/
theorem BondPos.retireL {s s' : GenSf TM} (hB : BondPos s) (hok : StOK s) (hR : ReqN s) (hso : s'.soft = s.soft)
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p)
    (hbl : ∀ o c, HoonMap.get s.soft o = some c → ∀ b', HoonMap.get (unpM s'.g) o = some b' →
      ∃ b K, HoonMap.get (unpM s.g) o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed c.ned ∨
          ∃ x sp, HoonMap.get s.sofp x = some sp ∧ sp.o = o ∧ HoonMap.get s'.sofp x = Option.none ∧
            RegAt c.ned 1 sp.node y) : BondPos s' := by
  refine hB.step (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
    (fun l p hl => ⟨l, p, hsp l p hl, rfl, Sub.refl _⟩) ?_
  intro o c' hc' b' hb'
  rw [hso] at hc'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  refine ⟨b, K, hb, hbody, fun op hop y hy => ?_⟩
  have hnd := (hok.dom.shape o c' hc').nodup
  rcases hK op hop y hy with hno | ⟨x, sp, hx, hspo, hgone, hr⟩
  · exact ⟨fun q hq hq0 => not_belowAt_of_not_mem hno, fun l p hl hpo hp0 => not_belowAt_of_not_mem hno⟩
  · subst hspo
    refine ⟨fun q hq hq0 => hr.not_below_apart hnd hq0 (hR.2 x sp hx c' hc' q hq), fun l p hl hpo hp0 => ?_⟩
    have hl' := hsp l p hl
    have hne : l ≠ x := fun e => by rw [e, hgone] at hl; cases hl
    exact hr.not_below_apart hnd hp0 (hok.dom.nodes x l sp p hx hl' (fun e' => hne e'.symm) hpo.symm)

/-- **(BOND-POS) IS KEPT BY `+lerf`** (the gate of the join at the entries at soft labels, Hoon lines 4912 to
4924; thirty-fourth run): from `StOK`, (REQ-NODES) with (LAB-REQ), and (ENT-REG) of the entries of the need
against the needs of their callees (`EntQ`, which the class of the round gives).  The ops put in front of a
bond name new registers and registers of the entries at the labels of the call (`LerfPost.breg`); the labels
are retired (`LerfPost.sofp_in`). -/
theorem LerfPost.bondPos {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {lo : NeedOrd} {nex' : NextL LS}
    (L : LerfPost s s' laz th lo nex') (hok : StOK s) (hR : ReqN s) (hB : BondPos s)
    (hE : ∀ q ∈ entries (A 0) laz whole, EntQ s q) : BondPos s' := by
  refine hB.retireL hok hR L.soft L.sofp_sub (fun o c hc b' hb' => ?_)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (show (HoonMap.get (unpM s.g) o).isSome = true by rw [isSome_unpM]; exact hok.soft.key o c hc)
  obtain ⟨K, hK, hreg⟩ := L.breg o c hc b b' hb hb'
  refine ⟨b, K, hb, hK, fun op hop y hy => ?_⟩
  rcases hreg op hop y hy with h | ⟨q, hq, sp, hsp, ho, hyq⟩
  · exact Or.inl (fun hm => by have := (hok.soft.regs o c hc).1 y hm; omega)
  · subst ho
    rcases (hE q hq sp hsp c hc).regs y hyq with h1 | h1
    · exact Or.inr ⟨q.o, sp, hsp, rfl, L.sofp_in q hq, h1⟩
    · exact Or.inl h1

/-- A register that stands strictly below the top of the part of the callee's need at the node of a record or
of an entry is a register of its need, when its prefix is not 0 ((ENT-SHAPE) read along the prefix). -/
theorem ShapeE.below_mem {cn : Need} {node : Nat} (hn : node ≠ 0) : ∀ (e : Need) (pre : Nat), pre ≠ 0 →
    ShapeE cn node e pre → ∀ y, BelowAt cn 1 node y → y ∈ flattenNeed e
  | Need.pair h t, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · have := ShapeE.below_mem hn h (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_append]; exact Or.inl this
    · have := ShapeE.below_mem hn t (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_append]; exact Or.inr this
  | Need.both r h t, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · have := ShapeE.below_mem hn h (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl this)
    · have := ShapeE.below_mem hn t (mas pre) (by have := mas_pos pre (by omega); omega) h2 y hb
      simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr this)
  | Need.none, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | h1
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
  | Need.this r, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨_, h1⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · exact absurd (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb) (by simp [innerRegs])
  | Need.lax g r h t, pre, hp, hs, y, hb => by
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨_, h1⟩
    · exact absurd h0 hn
    · exact absurd h0 hp
    · exact inner_sub _ _ (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb)
    · exact absurd (ShapeAt.below_inner cn 1 node _ (Nat.le_refl 1) h1 y hb) (by simp [innerRegs])

/-- A register of the requests at the labels of the call `o`: the request, its label and the part. -/
theorem treg_pend_lab {s : GenSf TM} {L : List Req} {o : Nat} {G : List Taken} (h : pend s L o = some G) {x : Nat}
    (hx : TReg G x) : ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ x ∈ flattenNeed q.sur.ned := by
  obtain ⟨t, ht, hx⟩ := hx
  unfold pend at h
  obtain ⟨q, hq, hf⟩ := mapM_mem h t ht
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  unfold atBond at hq2
  unfold takePend at hf
  cases hp : HoonMap.get s.sofp q.o with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rw [hp] at hf hq2
    simp only [Option.bind_some] at hf
    split at hf
    · cases hf
      exact ⟨q, hq1, p, hp, by simpa using hq2, hx⟩
    · cases hf

/-- **(BOND-POS) IS KEPT BY THE WALK OF `+mede`** (the gate at the entries at soft labels, Hoon lines 5975 to
6006, `+crash-need` line 6086; thirty-fourth run): from `StOK`, (LAB-REQ), and the clauses of the entries of the
walk against the needs of their callees (`EntQ`, `ShQ`, which the class of the round gives).  The walk puts the
immediates of the known leaves in front of the block of the bond (`WkM.bond`): each is into a new register or
into a register of an entry at a label of the call (`WkM.cut`), which stands at the node of that label
((ENT-REG)); the labels of the walk are retired, the other labels and the old records are apart from it
((NODES), (LAB-REQ)); and a record that the walk makes holds every register below its node ((REQ-SHAPE),
`WkM.rsh`) and none of an immediate (`WkM.kbr`: a need names a register once). -/
theorem WkM.bondPos {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (W : WkM N s s' L K H KB R) (hB : BondPos s)
    (hok : StOK s) (hR : ReqN s) (hE : ∀ q ∈ L, EntQ s q) (hsh : ∀ q ∈ L, ShQ s q) : BondPos s' := by
  have old : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c' = { c with req := R o ++ c.req } := by
    intro o c' hc'
    rw [W.soft o] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c => rw [hc] at hc'; cases hc'; exact ⟨c, rfl, rfl⟩
  have hspo : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p ∧ l ∉ L.map (·.o) := by
    intro l p hl
    rw [W.sofp l] at hl
    by_cases hm : l ∈ L.map (·.o)
    · rw [if_pos hm] at hl; cases hl
    · rw [if_neg hm] at hl; exact ⟨hl, hm⟩
  refine hB.step ?_ (fun l' p' hl' => ⟨l', p', (hspo l' p' hl').1, rfl, Sub.refl _⟩) ?_
  · intro o c' hc'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    refine ⟨c, hc, rfl, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, _, p, hp, hpo, hs⟩ := W.rsb o q hq
      refine Or.inr ⟨q0.o, p, hp, hpo, ?_⟩
      rcases hs with e | e | h'
      · exact Or.inl e
      · rw [e]; exact Sub.refl _
      · exact Or.inr h'
    · exact Or.inl hq
  · intro o c' hc' b' hb'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    rw [W.unpM o] at hb'
    cases hb : HoonMap.get (Raw.unpM s.g) o with
    | none => rw [hb] at hb'; cases hb'
    | some b =>
      rw [hb] at hb'
      cases hb'
      refine ⟨b, _, rfl, rfl, fun op hop y hy => ?_⟩
      rw [W.bond o c hc] at hop
      obtain ⟨q, hq, rfl⟩ := mem_immOps hop
      have hyq : y = q.1 := by simpa [Opt.poleRegs] using hy
      subst hyq
      have hnd := (hok.dom.shape o c hc).nodup
      obtain ⟨G, hG, hkb, _⟩ := W.cut o c hc
      have hfree : q.1 ∉ flattenNeed c.ned →
          (∀ z ∈ R o ++ c.req, z.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 z.2.2.1 q.1) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node q.1 :=
        fun hno => ⟨fun _ _ _ => not_belowAt_of_not_mem hno, fun _ _ _ _ _ => not_belowAt_of_not_mem hno⟩
      rcases hkb q hq with ht | hnew
      · obtain ⟨e, he, p, hp, hpo, hye⟩ := treg_pend_lab hG ht
        subst hpo
        have hEnt := hE e he p hp c hc
        rcases hEnt.regs _ hye with hr | hno
        · refine ⟨fun z hz hz0 hbel => ?_, fun l p' hl hpo' hp0 => ?_⟩
          · rcases List.mem_append.1 hz with hz | hz
            · -- a record of the walk
              rcases W.rpr p.o z hz with h0 | hpre | ⟨e3, he3, p3, hp3, hpo3, hpre3, hn3, hu3⟩
              · exact hz0 h0
              · have hS := (W.rsh p.o c.ned (fun q' hq' p' hp' ho' =>
                  ⟨(hE q' hq' p' hp' c (by rw [ho']; exact hc)).shape,
                    (hsh q' hq' p' hp' c (by rw [ho']; exact hc)).2⟩) z hz).1
                exact W.kbr p.o q hq z hz (ShapeE.below_mem hz0 _ _ hpre hS _ hbel)
              · by_cases hl : e3.o = e.o
                · rw [hl, hp] at hp3
                  cases hp3
                  have hP := hEnt.path
                  rw [hpre3] at hP
                  exact not_belowAt_of_not_mem (hP.zero_off _ hye) hbel
                · have hap : NApart p3.node p.node := hok.dom.nodes e3.o e.o p3 p hp3 hp hl hpo3
                  exact hr.not_below_apart hnd hz0 (hap.sub (Or.inr ⟨hn3, hu3⟩)).symm hbel
            · exact hr.not_below_apart hnd hz0 (hR.2 e.o p hp c hc z hz) hbel
          · obtain ⟨hl', hnm⟩ := hspo l p' hl
            have hne : e.o ≠ l := fun e' => hnm (List.mem_map.2 ⟨e, he, e'⟩)
            exact hr.not_below_apart hnd hp0 (hok.dom.nodes e.o l p p' hp hl' hne hpo'.symm)
        · exact hfree hno
      · exact hfree (fun hm => by have := (hok.soft.regs o c hc).1 _ hm; omega)

/-- (BOND-POS) across a step that leaves the block of every bond as it was (a new block, a step in front of
other blocks): the open calls are the same and every label behind is at or under an old label of its call. -/
theorem BondPos.ofFrame {s s' : GenSf TM} (hB : BondPos s) (hso : s'.soft = s.soft)
    (hfr : ∀ o c, HoonMap.get s.soft o = some c → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node) : BondPos s' := by
  refine hB.step (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩) hsp ?_
  intro o c' hc' b' hb'
  rw [hso] at hc'
  rw [hfr o c' hc'] at hb'
  exact ⟨b', [], hb', rfl, fun op hop => by cases hop⟩

/-- **(BOND-POS) across a step that changes no block of a bond** (`Step` of `RunStep.lean`, the step that the
laws take; `hT` is what `Step.okS` asks of a law already: the changed old blocks are `Bare`): the open calls are
the same and every label behind is at or under an old label of its call.  This is the default of the carrier:
a site of the law that emits only in front of the blocks of entries owes nothing more. -/
theorem BondPos.ofStep {s s' : GenSf TM} {T : Nat → Prop} {Tg : List Nat → Prop} (hB : BondPos s) (hok : StOK s)
    (st : Step s.g s'.g T Tg) (hT : ∀ x, x < s.g.bo → T x → Bare s x) (hso : s'.soft = s.soft)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node) : BondPos s' := by
  refine hB.stepRaw hok st.cond_old (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩) hsp ?_
  intro o c' hc' b' hb'
  rw [hso] at hc'
  have hlt : o < s.g.bo := by
    have hk := hok.soft.key o c' hc'
    cases hb0 : HoonMap.get s.g.blocks o with
    | none => rw [hb0] at hk; cases hk
    | some b0 => exact (hok.lab o b0 hb0).1
  have hnT : ¬ T o := fun h => by
    have := (hT o hlt h).1
    rw [hc'] at this; cases this
  rw [st.frame o hlt hnT] at hb'
  exact ⟨b', [], hb', rfl, fun op hop => by cases hop⟩

end Formalization.SkaModel.RunSpec
