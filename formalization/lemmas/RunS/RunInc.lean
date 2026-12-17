import lemmas.RunS.RunLoob

/-! # `[%4 p]` toward the goals without a need
Track RN1, 2026-12-17 (Fable), SPEC-CASES section 8 (8.3 item 2, 8.5 item 4).
```
    %done
  =^  pro  gen  re
  =^  arg  gen  re
  =^  o    gen  (emit ~ [%inc arg pro]~ %don pro)
  $(nomm p.nomm, goal [%next (lazy-from-reg arg) ~ o])
```
and the same with `%brn pro [z o]:goal` toward `%pick`.  What is here is the half `flat` of the law of `[%4 p]`
(`four_flatS`, `four_flatH`).  The half `next` is not proved: it needs (COLLAPSE), and the clause `frame` of
`PostN` is false there as it stands (SPEC-CASES 8.9, finding F-K, and 8.10, finding F-L).
Contents: `CallExt.post` (a state that only adds blocks and registers, as what a call toward a goal without a
need hands back with a new register at a new block), `oneB_flat` (one part toward the register of a block, toward
a goal without a need), `blockStep_inc_atom`, `blockStep_inc_cell`, `annot_four`, `Fits.four`, `FitsS.four`,
`four_done`, `four_pick`, `four_flatS`, `four_flatH`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. One part toward the register of a block -/

/-- A state that only adds blocks and registers to `s1`, with the need of a new register at a new block: what a
call toward a goal without a need hands back. -/
theorem CallExt.post {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) (goal : CGoalL LS)
    (rA ob : Nat) (hA1 : s1.g.re ≤ rA) (hA3 : rA < s3.g.re) (hAc : HoonMap.get s3.g.cond rA = none)
    (hob : s1.g.bo ≤ ob) (hblk : ∃ b, HoonMap.get (unpM s3.g) ob = some b ∧ b.par = [])
    (hsoft : HoonMap.get s3.soft ob = none) :
    Post s1 s3 goal region ⟨ofSure (lazyReg rA), jmp0 ob⟩ where
  ok := X.ok
  bo_le := X.bo_le
  re_le := X.re_le
  frame := X.frame
  soft_old := X.soft_old
  sofp_old := X.sofp_old
  cond_old := X.cond_old
  th_args := rfl
  th_new := Or.inl hob
  th_blk := hblk
  ent := fun q hq => by cases hq
  regs := fun r hr => by
    rw [lazyRegs_ofSure] at hr
    have e : r = rA := by simpa [lazyReg, flattenNeed] using hr
    rw [e]; exact ⟨hA1, hA3⟩
  nodup := by rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
  ncond := fun r hr => by
    rw [lazyRegs_ofSure] at hr
    have e : r = rA := by simpa [lazyReg, flattenNeed] using hr
    rw [e]; exact hAc
  cond := X.cond
  tags := X.tags
  ent_tag := fun q hq => by cases hq
  blk := fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq
  lax := laxOK_iff.2 ⟨rfl, fun e he => by cases he⟩
  norm := ⟨trivial, fun q hq => by cases hq⟩
  keys := keysOK_ofSure _
  lab_new := fun q hq => by cases hq
  th_soft := fun _ => hsoft

/-- **One part toward the register `rA` of the block `ob`, toward a goal without a need**: from the state `s3`
that holds the block, which `s1` was extended to.  The run of the code handed back is the run of `p` and then
the run of `s3` from the block with the product in `rA`. -/
theorem oneB_flat (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop}
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 s3 sb : GenSf TM} (hok : StOK s1) (goal : CGoalL LS) (hG : GoalOK s1 goal)
    (rA ob : Nat) (Pq : Post s1 s3 goal region ⟨ofSure (lazyReg rA), jmp0 ob⟩) (hp3 : pre s3)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) region s3 = some (nex, sb)) :
    pre sb ∧ Post s1 sb goal region nex ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleOK w.O code env.need → FitsS code sup p subj →
      (∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true) →
      (nommF libT (A 0) code n w.trace subj p).isSome = true →
      ∃ f1, RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) => KS w s3 (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) v f1 rs
          | r => r) := by
  obtain ⟨hpb, Pp, Ep, gb⟩ := hp _ _ region _ sb nex h hp3 Pq.ok (Pq.goalN hok hG) (Ents.ofSure E _ _)
    (StatPre.of_next Pq.norm Pq.keys Pq.lax)
  refine ⟨hpb, Pq.then Pp, gb, ?_⟩
  intro σ w subj rs n f hW hN hRA hO hFp hR hSp
  have hW1 : WOld w s3 (ofSure (lazyReg rA) :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have := (Pq.regs r hx).1; omega
      · exact hne l hl⟩
  have hN1 : NeedsOK s3 (rs.map (·.1)) :=
    fun l hl => ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((ofSure (lazyReg rA), A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
      have := (Pq.regs x hx).1; omega, hRA⟩
  have hL1 : LabApart s3 (ofSure (lazyReg rA)) (ridersE rs ++ w.frames) := fun e he => by cases he
  obtain ⟨f1, hpE⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 hO hFp hR hSp
  exact ⟨f1, hpE⟩

/-! ## 2. The block of `%4` -/

/-- The body `[%inc arg pro]` on an atom: the terminator runs with the successor in `pro`. -/
theorem blockStep_inc_atom (O : Oracle σ) (scry : Noun) (arg pro o : Nat) (fin : Termin) (rqs : List Req) (st : σ)
    (regs regs2 : Regs) (trace : Trace) (a : Nat) (h : fills regs rqs = some regs2)
    (hv : HoonMap.get regs2 arg = some (some (Noun.atom a))) :
    blockStep O scry ⟨[], [Pole.inc arg pro], fin⟩ rqs st regs trace ⟨[], o⟩ =
      finStep O scry fin st (HoonMap.put regs2 pro (some (A (a + 1)))) trace := by
  have h' : rqs.foldlM fillReq regs = some regs2 := h
  simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, read, store, hv]

/-- The body `[%inc arg pro]` on a cell: a crash with the trace of the entry. -/
theorem blockStep_inc_cell (O : Oracle σ) (scry : Noun) (arg pro o : Nat) (fin : Termin) (rqs : List Req) (st : σ)
    (regs regs2 : Regs) (trace : Trace) (a b : Noun) (h : fills regs rqs = some regs2)
    (hv : HoonMap.get regs2 arg = some (some (Noun.cell a b))) :
    blockStep O scry ⟨[], [Pole.inc arg pro], fin⟩ rqs st regs trace ⟨[], o⟩ =
      some (.inl (Tone.two trace, st)) := by
  have h' : rqs.foldlM fillReq regs = some regs2 := h
  simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, read, store, hv]

theorem annot_four {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n4 p → ∃ b, Annot libT code P b p := by
  induction h with
  | n4 hb => intro e; cases e; exact ⟨_, hb⟩
  | memo _ _ ih => exact ih
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | _ => intro e; cases e

theorem Fits.four {code : Bell → Option Nomm} {p : Nomm} {subj : Noun}
    (h : Fits code (Nomm.n4 p) subj) : Fits code p subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨_, hAp⟩ := annot_four hA rfl
  have hF' : FolAt code p subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, _, hAp, hP⟩, hF'⟩

theorem FitsS.four {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {subj : Noun}
    (h : FitsS code sup (Nomm.n4 p) subj) : FitsS code sup p subj := ⟨h.1.four, h.2⟩

/-- The requests at the block of `%4`: the product in `arg`, then the sure parts of the riders. -/
theorem inc_reqs {s1 : GenSf TM} (hok : StOK s1) (w : World σ) (v : Noun) (f1 : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) :
    ((about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) ++ w.frames).filter
        (·.o == s1.g.bo) =
      ⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ :: ridersS s1.g.bo rs := by
  have e1 : about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 =
      [⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩] := by rw [about_eq, entries_ofSure]; rfl
  have z1 : w.frames.filter (·.o == s1.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := (hW.frames x hx).1; omega)
  have z2 : ([⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩] : List Req).filter (·.o == s1.g.bo) =
      [⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩] := by simp
  rw [e1, List.filter_append, List.filter_append,
    riders_at_self _ rs (fun x hx => by have := hN.ridersE_lt hok x hx; omega), z1, z2, List.append_nil]
  rfl

/-- The store at the block of `%4` after its requests holds the product in `arg`. -/
theorem inc_fills {s1 : GenSf TM} (w : World σ) (v : Noun) (f1 : Form) (rs : List Rider)
    (hN : NeedsOK s1 (rs.map (·.1))) (regs2 : Regs)
    (hf : fills w.store (⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ :: ridersS s1.g.bo rs) = some regs2) :
    HoonMap.get regs2 (s1.g.re + 1) = some (some v) := by
  rw [fills_cons, show fillReq w.store ⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ =
    some (HoonMap.put w.store (s1.g.re + 1) (some v)) from fillReq_this _ _ _ _ _] at hf
  have hf : fills (HoonMap.put w.store (s1.g.re + 1) (some v)) (ridersS s1.g.bo rs) = some regs2 := hf
  rw [fills_get _ _ _ hf (s1.g.re + 1) (fun q hq hin => ?_), HoonMap.get_put, if_pos rfl]
  simp only [ridersS, List.mem_map] at hq
  obtain ⟨rd, hrd, rfl⟩ := hq
  have := hN.sure_lt rd hrd _ hin
  omega

/-- **The block `[~ [%inc arg pro]~ %don pro]`**: with an atom in `arg` it returns the successor, with a cell
it crashes with the trace of the entry, under riders whose nouns have the parts that their sure parts name. -/
theorem inc_don_run {s1 : GenSf TM} (hok : StOK s1) (w : World σ) (v : Noun) (f1 : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hD : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) :
    RunS w (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩) ⟨[], s1.g.bo⟩
        (about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) =
      match v with
      | Noun.cell _ _ => some (Tone.two w.trace)
      | Noun.atom a => some (Tone.zero (A (a + 1))) := by
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hb : HoonMap.get (unpM (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩).g) s1.g.bo =
      some ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩ := by
    rw [get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (⟨[], [Pole.inc (unproxy s1.g.cond (s1.g.re + 1))
      (unproxy s1.g.cond s1.g.re)], Termin.don (unproxy s1.g.cond s1.g.re)⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1]
  rw [RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), inc_reqs hok w v f1 rs hW hN]
  have hfs : (fills w.store (⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ :: ridersS s1.g.bo rs)).isSome = true := by
    rw [fills_cons, show fillReq w.store ⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ =
      some (HoonMap.put w.store (s1.g.re + 1) (some v)) from fillReq_this _ _ _ _ _]
    exact fills_ridersS_isSome s1.g.bo rs _ hD
  cases hf : fills w.store (⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ :: ridersS s1.g.bo rs) with
  | none => rw [hf] at hfs; cases hfs
  | some regs2 =>
    have hget := inc_fills w v f1 rs hN regs2 hf
    cases v with
    | atom a =>
      rw [blockStep_inc_atom _ _ _ _ _ _ _ _ _ regs2 _ a hf hget]
      simp [finStep, read, HoonMap.get_put, runCont]
    | cell a b =>
      rw [blockStep_inc_cell _ _ _ _ _ _ _ _ _ regs2 _ a b hf hget]; rfl

/-! ## 3. `[%4 p]` toward `%done` -/

/-- **`[%4 p]` toward `%done`** (Hoon lines 4136 to 4141), from the state `s1`: the block
`[~ [%inc arg pro]~ %don pro]` and `p` toward `arg` at it.  From the law of `p` toward `%next`. -/
theorem four_done (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩) = some (nex, sb)) :
    pre sb ∧ Post s1 sb CGoalL.done region nex ∧
      RunEq env code sup (Nomm.n4 p) CGoalL.done s1 sb nex ∧ Ents E sb nex.laz := by
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit _ ?_ ?_ ?_ ?_
    · intro t ht; simp [finTargets] at ht
    · intro x hx
      simp [Opt.blockDefs, Opt.aliasDst] at hx
      show x < s1.g.re + 1 + 1
      omega
    · intro x hx
      simp [Opt.poleRegs, Opt.finRegs] at hx
      show x < s1.g.re + 1 + 1
      omega
    · intro t ht; simp [finTargets] at ht
  have Pq : Post s1 (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩)
      CGoalL.done region ⟨ofSure (lazyReg (s1.g.re + 1)), jmp0 s1.g.bo⟩ :=
    X0.post CGoalL.done (s1.g.re + 1) s1.g.bo (Nat.le_succ _) (by show s1.g.re + 1 < s1.g.re + 1 + 1; omega)
      (cond_none_of_ge hok (Nat.le_succ _)) (Nat.le_refl _)
      ⟨_, (by rw [get_unpM_emitS]; exact if_pos rfl), rfl⟩ (hok.soft_none (Nat.le_refl _))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_flat env code rp p hp region hok CGoalL.done trivial (s1.g.re + 1) s1.g.bo Pq
    (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hDR hO hF hR hS
  have hFp := hF.four
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
  have hn2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n4 p) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun x =>
        match x with
        | Noun.cell _ _ => some (Tone.two w.trace)
        | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n4 p) with
      | some (Tone.zero u) => KS w s1 CGoalL.done u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | one x => exact hpE
    | two x => exact hpE
    | zero v =>
      refine hpE.trans ?_
      have hrun := inc_don_run hok w v f1 rs hW hN (hDR rfl)
      cases v with
      | atom a => exact congrArg RunSpec.blur hrun
      | cell a b => exact congrArg RunSpec.blur hrun

/-! ## 4. `[%4 p]` toward `%pick` -/

/-- `K` of a `%pick` on a successor: the second target on 1, a crash on any other. -/
theorem KS_pick_succ (w : World σ) (s : GenSf TM) (z o : Jmp) (a : Nat) (f : Form) (rs : List Rider) :
    KS w s (CGoalL.pick z o) (A (a + 1)) f rs = if a = 0 then RunS w s o (riders o.there rs) else crash w := by
  cases a with
  | zero => simp [KS, A]
  | succ k => simp [KS, A]

/-- A request that puts `v` into `x` and `u` into `y`. -/
theorem fillReq_two (m : Regs) (o x y : Nat) (v u : Noun) :
    fillReq m ⟨o, ⟨Need.pair (Need.this x) (Need.this y), HoonSet.empty⟩, Noun.cell v u, whole⟩ =
      some (HoonMap.put (HoonMap.put m x (some v)) y (some u)) := by
  have h : (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a (Noun.cell v u)).isSome) = true := by
    rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
  show (if (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a (Noun.cell v u)).isSome) then
    fillNeed whole (Need.pair (Need.this x) (Need.this y)) (Noun.cell v u) m else none) = _
  rw [if_pos h]; rfl

/-- **The block `[~ [%inc arg pro]~ %brn pro z o]`**: with a cell in `arg` it crashes with the trace of the
entry; with the atom `a` it does what `K` of `[%pick z o]` does on `a+1`. -/
theorem inc_brn_run {s1 : GenSf TM} (hok : StOK s1) (zt ot : Nat) (bz bo' : Blob)
    (hbz : HoonMap.get (unpM s1.g) zt = some bz)
    (hbo : HoonMap.get (unpM s1.g) ot = some bo') (hpo : bo'.par = [])
    (hso : HoonMap.get s1.soft ot = none)
    (w : World σ) (v : Noun) (f1 f : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA : RidersApart rs) :
    RunS w (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
        ⟨[], s1.g.bo⟩ (about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) =
      match v with
      | Noun.cell _ _ => some (Tone.two w.trace)
      | Noun.atom a => KS w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (A (a + 1)) f rs := by
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hb : HoonMap.get (unpM (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩).g) s1.g.bo =
      some ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩ := by
    rw [get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (⟨[], [Pole.inc (unproxy s1.g.cond (s1.g.re + 1))
      (unproxy s1.g.cond s1.g.re)], Termin.brn (unproxy s1.g.cond s1.g.re) ⟨[], zt⟩ ⟨[], ot⟩⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1]
  have hfr : ∀ x, x < s1.g.bo → HoonMap.get (unpM (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩).g) x =
        HoonMap.get (unpM s1.g) x := by
    intro x hx
    rw [get_unpM_emitS]
    show (if x = s1.g.bo then _ else _) = _
    rw [if_neg (Nat.ne_of_lt hx)]; rfl
  have hsoB : HoonMap.get (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩).soft s1.g.bo = none :=
    hok.soft_none (Nat.le_refl _)
  have hfq : ∀ m, fillReq m ⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ =
      some (HoonMap.put m (s1.g.re + 1) (some v)) := fun m => fillReq_this _ _ _ _ _
  by_cases hD : ¬ ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true
  · -- a rider lacks a part: both sides crash on entry
    obtain ⟨r, hr, hfalse⟩ : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false :=
      Classical.byContradiction (fun hc => hD (fun r hr => by
        cases e : hasParts r.1.sure r.2.1 with
        | true => rfl
        | false => exact absurd ⟨r, hr, e⟩ hc))
    have hL : RunS w (emitS (reS (reS s1))
        ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
        (about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) = some (Tone.two w.trace) := by
      refine RunS_entry_crash w _ _ _ hb rfl hsoB ?_
      rw [inc_reqs hok w v f1 rs hW hN, fills_cons, hfq]
      exact fills_ridersS_none s1.g.bo rs _ ⟨r, hr, hfalse⟩
    rw [hL]
    cases v with
    | cell a b => rfl
    | atom a =>
      show _ = KS w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (A (a + 1)) f rs
      rw [KS_pick_succ]
      by_cases ha : a = 0
      · rw [if_pos ha]
        have hq : ∀ m', fillReq m' ⟨ot, r.1.sure, r.2.1, r.2.2⟩ = none := fun m' => by
          have h1 := fillReq_isSome HoonMap.empty m' 0 ot r.1.sure r.2.1 whole r.2.2
          have h2 : (fillReq HoonMap.empty ⟨0, r.1.sure, r.2.1, whole⟩).isSome = false := hfalse
          rw [h2] at h1
          cases e : fillReq m' ⟨ot, r.1.sure, r.2.1, r.2.2⟩ with
          | none => rfl
          | some x => rw [e] at h1; cases h1
        refine (RunS_entry_crash w ot bo' _ hbo hpo hso ?_).symm
        refine fills_none_of_mem _ _ ⟨ot, r.1.sure, r.2.1, r.2.2⟩ ?_ hq
        refine List.mem_filter.2 ⟨List.mem_append_left _ ?_, by simp⟩
        exact List.mem_flatMap.2 ⟨r, hr, by rw [about_eq]; exact List.mem_cons_self⟩
      · rw [if_neg ha]; rfl
  · -- the riders can be honoured
    have hD : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := Classical.not_not.1 hD
    have hfs : (fills w.store (⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ :: ridersS s1.g.bo rs)).isSome = true := by
      rw [fills_cons, hfq]
      exact fills_ridersS_isSome s1.g.bo rs _ hD
    cases hf : fills w.store (⟨s1.g.bo, lazyReg (s1.g.re + 1), v, f1⟩ :: ridersS s1.g.bo rs) with
    | none => rw [hf] at hfs; cases hfs
    | some m1 =>
      have hget := inc_fills w v f1 rs hN m1 hf
      cases v with
      | cell a b =>
        rw [RunS_block w _ _ _ hb hsoB, inc_reqs hok w _ f1 rs hW hN,
          blockStep_inc_cell _ _ _ _ _ _ _ _ _ m1 _ a b hf hget]
        rfl
      | atom a =>
        show _ = KS w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (A (a + 1)) f rs
        rw [KS_pick_succ]
        by_cases ha : a ≠ 0
        · rw [if_neg ha, RunS_block w _ _ _ hb hsoB, inc_reqs hok w _ f1 rs hW hN,
            blockStep_inc_atom _ _ _ _ _ _ _ _ _ m1 _ a hf hget]
          simp [finStep, read, HoonMap.get_put, runCont, A, ha, crash]
        · have ha : a = 0 := Classical.not_not.1 ha
          subst ha
          rw [if_pos rfl]
          have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
          have n2 : HoonMap.get s1.sofp ot = none := hok.not_label (by rw [hbo]; rfl)
          have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
          have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
          have eS : ∀ (q0 : Req) (x : Nat), (q0 :: ridersS 0 rs).map (atO x) = atO x q0 :: ridersS x rs := by
            intro q0 x; rw [List.map_cons, ridersS_atO]
          -- the sure parts first, then the entries
          have stepA : RunS w (emitS (reS (reS s1))
                ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
                (about (Noun.atom 0) s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) =
              RunS w (emitS (reS (reS s1))
                ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
                ((⟨s1.g.bo, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
            rw [about_eq, entries_ofSure]
            refine RunS_reqEq w _ ((ReqEq.refl [⟨s1.g.bo, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩]).append
              (riders_split _ rs hRA)) ?_
            rw [labs_sofp (s' := emitS (reS (reS s1)) _) (s := s1) rfl, labs_sofp (s' := emitS (reS (reS s1)) _) (s := s1) rfl]
            show labs s1 ([_] ++ riders s1.g.bo rs) = labs s1 ([_] ++ (ridersS s1.g.bo rs ++ ridersE rs))
            rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
            rfl
          have hm2 : fills w.store ((⟨0, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩,
                Noun.cell (Noun.atom 0) (A 1), whole⟩ : Req) :: ridersS 0 rs) =
              some (HoonMap.put m1 s1.g.re (some (A 1))) := by
            rw [fills_cons, fillReq_two]
            show fills (HoonMap.put (HoonMap.put w.store (s1.g.re + 1) (some (Noun.atom 0))) s1.g.re (some (A 1)))
              (ridersS 0 rs) = _
            rw [fills_put s1.g.re (some (A 1)) (ridersS 0 rs) _ (fun q hq hin => by
              simp only [ridersS, List.mem_map] at hq
              obtain ⟨rd, hrd, rfl⟩ := hq
              exact Nat.lt_irrefl _ (hN.sure_lt rd hrd _ hin)), fills_ridersS 0 s1.g.bo]
            rw [fills_cons, hfq] at hf
            have hf : fills (HoonMap.put w.store (s1.g.re + 1) (some (Noun.atom 0))) (ridersS s1.g.bo rs) =
              some m1 := hf
            rw [hf]; rfl
          have stepB : RunS w (emitS (reS (reS s1))
                ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
                ((⟨s1.g.bo, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) =
              RunS w s1 ⟨[], ot⟩ ((⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩,
                Noun.cell (Noun.atom 0) (A 1), whole⟩ :: ridersS ot rs) ++ ridersE rs) := by
            have := RunS_viaB_at hok hfr rfl rfl rfl _ hb ot bo' hbo hpo w
              ((⟨0, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ : Req) :: ridersS 0 rs)
              ((⟨0, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩,
                Noun.cell (Noun.atom 0) (A 1), whole⟩ : Req) :: ridersS 0 rs) (ridersE rs) hEl hFl
              (HoonMap.put m1 s1.g.re (some (A 1)))
              (by
                rw [eS]
                show blockStep w.O (A 0) _ (⟨s1.g.bo, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ :: ridersS s1.g.bo rs)
                  w.st w.store w.trace ⟨[], s1.g.bo⟩ = _
                rw [blockStep_inc_atom _ _ _ _ _ _ _ _ _ m1 _ 0 hf hget]
                simp [finStep, read, HoonMap.get_put, A])
              hm2
            rwa [eS, eS] at this
          have stepC : RunS w s1 ⟨[], ot⟩ ((⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re),
                HoonSet.empty⟩, Noun.cell (Noun.atom 0) (A 1), whole⟩ :: ridersS ot rs) ++ ridersE rs) =
              RunS w s1 ⟨[], ot⟩ (⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re),
                HoonSet.empty⟩, Noun.cell (Noun.atom 0) (A 1), whole⟩ :: riders ot rs) := by
            refine RunS_reqEq w _ ((ReqEq.refl [⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re),
              HoonSet.empty⟩, Noun.cell (Noun.atom 0) (A 1), whole⟩]).append (riders_split _ rs hRA).symm) ?_
            show labs s1 ([_] ++ (ridersS ot rs ++ ridersE rs)) = labs s1 ([_] ++ riders ot rs)
            rw [labs_append, labs_append, labs_append, labs_riders n2, labs_ridersS n2, List.nil_append]
          rw [stepA, stepB, stepC]
          refine RunS_drop_freshN hok ot ⟨bo', hbo, hpo⟩ hso w _ rfl (riders ot rs) (fun m => ?_) (fun e he x hx => ?_)
          · exact ⟨_, fillReq_two m ot _ _ _ _, ((Agree.refl _ m).put_right _ _ (Nat.le_succ _)).put_right _ _
              (Nat.le_refl _)⟩
          · rcases List.mem_append.1 he with h1 | h1
            · obtain ⟨rd, hrd, hall⟩ := riders_regs h1
              exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 x (hall x hx)
            · exact ((hW.frames e h1).2 x hx).1

/-- **`[%4 p]` toward `%pick`** (Hoon lines 4143 to 4147), from the state `s1`: the block
`[~ [%inc arg pro]~ %brn pro z o]` and `p` toward `arg` at it.  From the law of `p` toward `%next`. -/
theorem four_pick (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (z o : Jmp)
    (hG : GoalOK s1 (CGoalL.pick z o)) {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re z o⟩) = some (nex, sb)) :
    pre sb ∧ Post s1 sb (CGoalL.pick z o) region nex ∧
      RunEq env code sup (Nomm.n4 p) (CGoalL.pick z o) s1 sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨za, zt⟩ := z
  obtain ⟨oa, ot⟩ := o
  have hG0 := hG
  obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo', hbo, hpo⟩, hsz, hso⟩ := hG
  have hza : za = [] := hza
  have hoa : oa = [] := hoa
  subst hza hoa
  have hbz : HoonMap.get (unpM s1.g) zt = some bz := hbz
  have hbo : HoonMap.get (unpM s1.g) ot = some bo' := hbo
  have hsz : HoonMap.get s1.soft zt = none := hsz
  have hso : HoonMap.get s1.soft ot = none := hso
  have hzt : zt < s1.g.bo := unpM_lt hok (by rw [hbz]; rfl)
  have hot : ot < s1.g.bo := unpM_lt hok (by rw [hbo]; rfl)
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit _ ?_ ?_ ?_ ?_
    · intro t ht
      simp [finTargets] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro x hx
      simp [Opt.blockDefs, Opt.aliasDst] at hx
      show x < s1.g.re + 1 + 1
      omega
    · intro x hx
      simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx
      show x < s1.g.re + 1 + 1
      omega
    · intro t ht
      simp [finTargets] at ht
      rcases ht with rfl | rfl <;> assumption
  have Pq : Post s1 (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
      (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) region ⟨ofSure (lazyReg (s1.g.re + 1)), jmp0 s1.g.bo⟩ :=
    X0.post _ (s1.g.re + 1) s1.g.bo (Nat.le_succ _) (by show s1.g.re + 1 < s1.g.re + 1 + 1; omega)
      (cond_none_of_ge hok (Nat.le_succ _)) (Nat.le_refl _)
      ⟨_, (by rw [get_unpM_emitS]; exact if_pos rfl), rfl⟩ (hok.soft_none (Nat.le_refl _))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_flat env code rp p hp region hok _ hG0 (s1.g.re + 1) s1.g.bo Pq
    (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA _ hO hF hR hS
  have hFp := hF.four
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
  have hn2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n4 p) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun x =>
        match x with
        | Noun.cell _ _ => some (Tone.two w.trace)
        | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n4 p) with
      | some (Tone.zero u) => KS w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | one x => exact hpE
    | two x => exact hpE
    | zero v =>
      refine hpE.trans ?_
      have hrun := inc_brn_run hok zt ot bz bo' hbz hbo hpo hso w v f1 f rs hW hN hRA
      cases v with
      | atom a => exact congrArg RunSpec.blur hrun
      | cell a b => exact congrArg RunSpec.blur hrun

/-! ## 5. The half `flat` of the law of `[%4 p]` -/

/-- **(RUN) for `[%4 p]` toward every goal without a need, `mono` `|`** (`runLCS2`), whatever soft calls are
open: from the law of `p` toward `%next`.  The half `flat` of the law of `[%4 p]`; the half `next` is not
proved (SPEC-CASES 8.9 and 8.10, findings F-K and F-L). -/
theorem four_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNG (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p) :
    RunLawG (Ents E) AnySoft (runLCS2 env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o =>
    rw [runLCS2] at h
    obtain ⟨pro, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_pick env code PreOK.any _ p hp region hok hps z o hG h
  | done =>
    rw [runLCS2] at h
    obtain ⟨pro, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_done env code PreOK.any _ p hp region hok hps h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem four_flatH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNG (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawG (Ents E) SoftNone (runH env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o =>
    have h : liftS (runLCHR env snd true sup (Nomm.n4 p) (CGoalL.pick z o) region) sa = some (nex, sb) := h
    simp only [runLCHR, runLCHG, runLCX] at h
    obtain ⟨pro, s2, h1, h⟩ := liftS_bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := liftS_bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := liftS_bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_pick env code PreOK.none (runH env snd sup p) p hp region hok hps z o hG h
  | done =>
    have h : liftS (runLCHR env snd true sup (Nomm.n4 p) CGoalL.done region) sa = some (nex, sb) := h
    simp only [runLCHR, runLCHG, runLCX] at h
    obtain ⟨pro, s2, h1, h⟩ := liftS_bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := liftS_bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := liftS_bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_done env code PreOK.none (runH env snd sup p) p hp region hok hps h

end Formalization.SkaModel.RunSpec
