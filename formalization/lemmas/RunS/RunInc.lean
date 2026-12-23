import lemmas.RunS.RunLoob

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%4 p]` toward the goals without a need, and `[%5 p q]` toward `%done` (section 6: `five_done`,
`five_flatS`, `five_flatH`, the half `flat` of the law of `[%5 p q]`)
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

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. One part toward the register of a block -/

/-- A state that only adds blocks and registers to `s1`, with the need of a new register at a new block: what a
call toward a goal without a need hands back. -/
theorem CallExt.post {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) (goal : CGoalL LS)
    (rA ob : Nat) (hA1 : s1.g.re ≤ rA) (hA3 : rA < s3.g.re) (hAc : HoonMap.get s3.g.cond rA = none)
    (hob : s1.g.bo ≤ ob) (hblk : ∃ b, HoonMap.get (unpM s3.g) ob = some b ∧ b.par = [])
    (hsoft : HoonMap.get s3.soft ob = none) (hcl : CelLab s3 ob) (hJ : Jmps s1 s3 (PickT goal)) (hD : Defs s1 s3 NoT)
    (hO : NoDef s3 rA) (hNJ : NoJmp s3 ob) (hOw : Own s3 ob) (hE : EJ s1.g.bo s1 s3 (PickT goal))
    (hB : SoftTop s1 → BornP s1.g.bo s3 ob) (hC : SoftTop s1 → ChainN s1.g.bo s3)
    (hF : FamHome s1 → FamG s3 (ofSure (lazyReg rA)) ∧ FamFr s1 s3)
    (hNm : Names s1 s3 (fun _ => False) (fun _ => False))
    (hV : Total.VwF s1 s3 (Total.flatHeads goal) ⟨ofSure (lazyReg rA), jmp0 ob⟩) :
    Post s1 s3 goal region ⟨ofSure (lazyReg rA), jmp0 ob⟩ where
  shape := X.shape
  celKeep := X.celKeep
  parKeep := X.parKeep
  celG := CelG.ofSure _ hcl
  names := hNm
  fam := hF
  edges := fun _ => hE
  born := hB
  chain := hC
  defs := hD
  once := fun x hx => by
    rw [lazyRegs_ofSure] at hx
    have e : x = rA := by simpa [lazyReg, flattenNeed] using hx
    rw [e]; exact hO
  th_lax := fun _ => rfl
  jumps := hJ
  vw := fun _ _ _ => hV
  th_nojmp := fun _ => hNJ
  own := ⟨X.owns, fun _ => hOw, OwnG.ofSureNoLax _ _ rfl⟩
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
  normB := ⟨trivial, fun e he => by cases he⟩
  keys := keysOK_ofSure _
  lab_new := fun q hq => by cases hq
  th_soft := fun _ => hsoft

/-- **One part toward the register `rA` of the block `ob`, toward a goal without a need**: from the state `s3`
that holds the block, which `s1` was extended to.  The run of the code handed back is the run of `p` and then
the run of `s3` from the block with the product in `rA`. -/
theorem oneB_flat (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop}
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 s3 sb : GenSf TM} (hok : StOK s1) (goal : CGoalL LS) (hG : GoalOK s1 goal)
    (rA ob : Nat) (Pq : Post s1 s3 goal region ⟨ofSure (lazyReg rA), jmp0 ob⟩) (hp3 : pre s3)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) region s3 = some (nex, sb)) :
    pre sb ∧ Post s1 sb goal region nex ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup p subj →
      (∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true) →
      (nommA libT gul ans n w.trace subj p).isSome = true →
      ∃ f1, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) v f1 rs
          | r => r) := by
  obtain ⟨hpb, Pp, Ep, gb⟩ := hp _ _ region _ sb nex h hp3 Pq.ok (Pq.goalN hok hG) (Ents.ofSure E _ _)
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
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
      · exact hne l hl, by wold_good⟩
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
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

theorem Fits.four {code : Bell → Option Nomm} {p : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n4 p) subj) : Fits (gul := gul) code p subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨_, hAp⟩ := annot_four hA rfl
  have hF' : FolAt (gul := gul) code p subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, _, hAp, hP⟩, hF'⟩

theorem FitsS.four {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.n4 p) subj) : FitsS (gul := gul) code sup p subj := ⟨h.1.four, h.2⟩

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
    RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩) ⟨[], s1.g.bo⟩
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

/-- **Two registers by `+re` and one block that names new registers only**, toward the need of a new register:
a step of the families (thirty-eighth run). -/
theorem emitRe_post {s1 : GenSf TM} (hok : StOK s1) (b : Blob) (rA : Nat) (hA : s1.g.re ≤ rA)
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, s1.g.re ≤ x) (hH : FamHome s1)
    (hbp : b.par = [] := by rfl) :
    FamG (emitS (reS (reS s1)) b) (ofSure (lazyReg rA)) ∧ FamFr s1 (emitS (reS (reS s1)) b) := by
  obtain ⟨a1, f1, k1⟩ := hH.emitRe hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
    (by show s1.g.re ≤ s1.g.re + 1 + 1; omega) b (fun x hx => Or.inl (hb x hx))
    (fun x hx => by rw [hbp] at hx; cases hx)
  refine ⟨FamG.ofSureFree a1 (fun x hx => ?_), f1⟩
  have e : x = rA := by simpa [lazyReg, flattenNeed] using hx
  rw [e]; exact k1.noFam (NoFam.of_ge hok hA)

/-! ## 3. `[%4 p]` toward `%done` -/

/-- **`[%4 p]` toward `%done`** (Hoon lines 4136 to 4141), from the state `s1`: the block
`[~ [%inc arg pro]~ %don pro]` and `p` toward `arg` at it.  From the law of `p` toward `%next`. -/
theorem four_done (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩) = some (nex, sb)) :
    pre sb ∧ Post s1 sb CGoalL.done region nex ∧
      RunEqA ans gul env code sup (Nomm.n4 p) CGoalL.done s1 sb nex ∧ Ents E sb nex.laz := by
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.don s1.g.re⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit _ ?_ ?_ ?_ ?_ (hp := by px_fresh hok) (hfr := by def_new hok)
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
      (CelLab.emitS_new (reS (reS s1)) (by ops_celO))
      (Jmps.emitOf (sa := s1) (s := reS (reS s1)) rfl rfl (Nat.le_refl _) _ (fun t ht => by
        simp [finTargets] at ht))
      (Defs.emitOf (sa := s1) (s := reS (reS s1)) hok rfl rfl rfl _ (fun d hd => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        exact Or.inl (by omega)))
      (NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_succ _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]))
      (NoJmp.emitOf (sa := s1) (s := reS (reS s1)) (NoJmp.of_ge hok (Nat.le_refl _)) rfl rfl _
        (by simp [finTargets]))
      ((Own.of_ge hok (Nat.le_refl _)).same rfl)
      (EJ.emitOf (sa := s1) (s := reS (reS s1)) (StOK_re (StOK_re hok)) rfl rfl _ (fun t ht => by
        simp [finTargets] at ht))
      (fun hs => BornP.same hs (by rfl) _) (fun hs => ChainN.ofSame hs rfl)
      (fun hH => emitRe_post hok _ _ (Nat.le_succ _) (fun x hx => by
        simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx; omega) hH)
      (Names.emitRe hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => Or.inl (by simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx; omega)))
      (Total.VwF.incFin (s1 := s1) (s0 := reS (reS s1)) (a := s1.g.re + 1) (pro := s1.g.re) rfl rfl rfl rfl rfl
        (StOK_re (StOK_re hok)) (cond_none_of_ge hok (Nat.le_succ _)) (cond_none_of_ge hok (Nat.le_refl _))
        (by omega) (by intro t ht; simp [finTargets] at ht) (by intro j hj; simp [Opt.getJmps] at hj)
        (by intro x hx; simp [Opt.finRegs] at hx; exact hx) (by intro t ht; simp [finTargets] at ht))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_flat (gul := gul) env code rp p hp region hok CGoalL.done trivial (s1.g.re + 1) s1.g.bo Pq
    (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hDR hO hF hR hS
  have hFp := hF.four
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n4 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        match x with
        | Noun.cell _ _ => some (Tone.two w.trace)
        | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n4 p) with
      | some (Tone.zero u) => KS (gul := gul) w s1 CGoalL.done u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | one x => exact hpE
    | two x => exact hpE
    | zero v =>
      refine hpE.trans ?_
      have hrun := inc_don_run (gul := gul) hok w v f1 rs hW hN (hDR rfl)
      cases v with
      | atom a => exact congrArg RunSpec.blur hrun
      | cell a b => exact congrArg RunSpec.blur hrun

/-! ## 4. `[%4 p]` toward `%pick` -/

/-- `K` of a `%pick` on a successor: the second target on 1, a crash on any other. -/
theorem KS_pick_succ (w : World σ) (s : GenSf TM) (z o : Jmp) (a : Nat) (f : Form) (rs : List Rider) :
    KS (gul := gul) w s (CGoalL.pick z o) (A (a + 1)) f rs = if a = 0 then RunS (gul := gul) w s o (riders o.there rs) else crash w := by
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
    RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
        ⟨[], s1.g.bo⟩ (about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) =
      match v with
      | Noun.cell _ _ => some (Tone.two w.trace)
      | Noun.atom a => KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (A (a + 1)) f rs := by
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
    have hL : RunS (gul := gul) w (emitS (reS (reS s1))
        ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
        (about v s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) = some (Tone.two w.trace) := by
      refine RunS_entry_crash w _ _ _ hb rfl hsoB ?_
      rw [inc_reqs hok w v f1 rs hW hN, fills_cons, hfq]
      exact fills_ridersS_none s1.g.bo rs _ ⟨r, hr, hfalse⟩
    rw [hL]
    cases v with
    | cell a b => rfl
    | atom a =>
      show _ = KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (A (a + 1)) f rs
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
        show _ = KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (A (a + 1)) f rs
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
          have stepA : RunS (gul := gul) w (emitS (reS (reS s1))
                ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
                (about (Noun.atom 0) s1.g.bo (ofSure (lazyReg (s1.g.re + 1))) f1 ++ riders s1.g.bo rs) =
              RunS (gul := gul) w (emitS (reS (reS s1))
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
          have stepB : RunS (gul := gul) w (emitS (reS (reS s1))
                ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
                ((⟨s1.g.bo, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) =
              RunS (gul := gul) w s1 ⟨[], ot⟩ ((⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩,
                Noun.cell (Noun.atom 0) (A 1), whole⟩ :: ridersS ot rs) ++ ridersE rs) := by
            have := RunS_viaB_at (gul := gul) hok hfr rfl rfl rfl _ hb ot bo' hbo hpo w
              ((⟨0, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ : Req) :: ridersS 0 rs)
              ((⟨0, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩,
                Noun.cell (Noun.atom 0) (A 1), whole⟩ : Req) :: ridersS 0 rs) (ridersE rs) hEl hFl
              (HoonMap.put m1 s1.g.re (some (A 1)))
              (by
                rw [eS]
                show blockStep w.O gul _ (⟨s1.g.bo, lazyReg (s1.g.re + 1), Noun.atom 0, f1⟩ :: ridersS s1.g.bo rs)
                  w.st w.store w.trace ⟨[], s1.g.bo⟩ = _
                rw [blockStep_inc_atom _ _ _ _ _ _ _ _ _ m1 _ 0 hf hget]
                simp [finStep, read, HoonMap.get_put, A])
              hm2
            rwa [eS, eS] at this
          have stepC : RunS (gul := gul) w s1 ⟨[], ot⟩ ((⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re),
                HoonSet.empty⟩, Noun.cell (Noun.atom 0) (A 1), whole⟩ :: ridersS ot rs) ++ ridersE rs) =
              RunS (gul := gul) w s1 ⟨[], ot⟩ (⟨ot, ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re),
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
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (z o : Jmp)
    (hG : GoalOK s1 (CGoalL.pick z o)) {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re z o⟩) = some (nex, sb)) :
    pre sb ∧ Post s1 sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n4 p) (CGoalL.pick z o) s1 sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨za, zt⟩ := z
  obtain ⟨oa, ot⟩ := o
  have hG0 := hG
  obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo', hbo, hpo⟩, hsz, hso, hzc, hoc⟩ := hG
  have hza : za = [] := hza
  have hoa : oa = [] := hoa
  subst hza hoa
  have hbz : HoonMap.get (unpM s1.g) zt = some bz := hbz
  have hbo : HoonMap.get (unpM s1.g) ot = some bo' := hbo
  have hsz : HoonMap.get s1.soft zt = none := hsz
  have hso : HoonMap.get s1.soft ot = none := hso
  have hzc : CelLab (reS (reS s1)) zt := hzc
  have hoc : CelLab (reS (reS s1)) ot := hoc
  have hzt : zt < s1.g.bo := unpM_lt hok (by rw [hbz]; rfl)
  have hot : ot < s1.g.bo := unpM_lt hok (by rw [hbo]; rfl)
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [Pole.inc (s1.g.re + 1) s1.g.re], Termin.brn s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit (hNew := newOK_two (z := ⟨[], zt⟩) (o := ⟨[], ot⟩) List.nodup_nil rfl rfl
      rfl (par_nil_of_unp ⟨bz, hbz, hpz⟩) (par_nil_of_unp ⟨bo', hbo, hpo⟩))
      (hcl := by
        intro t ht; simp [finTargets] at ht
        rcases ht with rfl | rfl
        · exact hzc
        · exact hoc) _ ?_ ?_ ?_ ?_ (hp := by px_fresh hok) (hfr := by def_new hok)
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
      (CelLab.emitS_new (reS (reS s1)) (by ops_celO))
      (Jmps.emitOf (sa := s1) (s := reS (reS s1)) rfl rfl (Nat.le_refl _) _ (fun t ht => by
        simp [finTargets] at ht; exact Or.inr ht))
      (Defs.emitOf (sa := s1) (s := reS (reS s1)) hok rfl rfl rfl _ (fun d hd => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        exact Or.inl (by omega)))
      (NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_succ _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]))
      (NoJmp.emitOf (sa := s1) (s := reS (reS s1)) (NoJmp.of_ge hok (Nat.le_refl _)) rfl rfl _ (fun hm => by
        rcases List.mem_cons.1 hm with e | e
        · have e' : s1.g.bo = zt := e
          omega
        · have e' : s1.g.bo = ot := List.mem_singleton.1 e
          omega))
      ((Own.of_ge hok (Nat.le_refl _)).same rfl)
      (EJ.emitOf (sa := s1) (s := reS (reS s1)) (StOK_re (StOK_re hok)) rfl rfl _ (fun t ht => by
        simp [finTargets] at ht; exact Or.inr ht))
      (fun hs => BornP.same hs (by rfl) _) (fun hs => ChainN.ofSame hs rfl)
      (fun hH => emitRe_post hok _ _ (Nat.le_succ _) (fun x hx => by
        simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx; omega) hH)
      (Names.emitRe hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => Or.inl (by simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hx; omega)))
      (Total.VwF.incFin (s1 := s1) (s0 := reS (reS s1)) (a := s1.g.re + 1) (pro := s1.g.re) rfl rfl rfl rfl rfl
        (StOK_re (StOK_re hok)) (cond_none_of_ge hok (Nat.le_succ _)) (cond_none_of_ge hok (Nat.le_refl _))
        (by omega)
        (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
        (by intro j hj; simp [Opt.getJmps] at hj; rcases hj with rfl | rfl <;> rfl)
        (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs] at hx; exact hx)
        (fun t ht => Total.flatHeads_pickT (by simp [finTargets] at ht; exact ht)))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_flat (gul := gul) env code rp p hp region hok _ hG0 (s1.g.re + 1) s1.g.bo Pq
    (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA _ hO hF hR hS
  have hFp := hF.four
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n4 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        match x with
        | Noun.cell _ _ => some (Tone.two w.trace)
        | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n4 p) with
      | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | one x => exact hpE
    | two x => exact hpE
    | zero v =>
      refine hpE.trans ?_
      have hrun := inc_brn_run (gul := gul) hok zt ot bz bo' hbz hbo hpo hso w v f1 f rs hW hN hRA
      cases v with
      | atom a => exact congrArg RunSpec.blur hrun
      | cell a b => exact congrArg RunSpec.blur hrun

/-! ## 5. The half `flat` of the law of `[%4 p]` -/

/-- **(RUN) for `[%4 p]` toward every goal without a need, `mono` `|`** (`runLCS2`), whatever soft calls are
open: from the law of `p` toward `%next`.  The half `flat` of the law of `[%4 p]`; the half `next` is not
proved (SPEC-CASES 8.9 and 8.10, findings F-K and F-L). -/
theorem four_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p) :
    RunLawGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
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
    exact four_pick (gul := gul) env code PreOK.envIf _ p hp region hok hps z o hG h
  | done =>
    rw [runLCS2] at h
    obtain ⟨pro, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_done (gul := gul) env code PreOK.envIf _ p hp region hok hps h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem four_flatH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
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
    exact four_pick (gul := gul) env code PreOK.none (runH env snd sup p) p hp region hok hps z o hG h
  | done =>
    have h : liftS (runLCHR env snd true sup (Nomm.n4 p) CGoalL.done region) sa = some (nex, sb) := h
    simp only [runLCHR, runLCHG, runLCX] at h
    obtain ⟨pro, s2, h1, h⟩ := liftS_bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := liftS_bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := liftS_bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_done (gul := gul) env code PreOK.none (runH env snd sup p) p hp region hok hps h

/-! ## 6. `[%5 p q]` toward `%done` -/

/-- The state of `[%5 p q]` toward `%done` before its parts are compiled: two registers, the two blocks of `%done`,
the block that compares (Hoon lines 4163 to 4172).  The registers are taken BEFORE the blocks of `%done`, so
`done_of_pick` does not apply. -/
def fiveS (s1 : GenSf TM) : GenSf TM :=
  emitS (doneS (reS (reS s1)))
    ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))⟩

/-- The three blocks of `fiveS` name new registers: the step in front of the two parts of `[%5 p q]`
(thirty-eighth run). -/
theorem fiveS_famX {s1 : GenSf TM} (hok : StOK s1) (laz : Lazy LS) :
    FamX s1 (fiveS s1) laz (ofSure (lazyReg (s1.g.re + 1))) (lazyReg s1.g.re) := fun hG => by
  have hokA : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  have hokD : StOK (doneS (reS (reS s1))) := (doneS_ext hokA []).ok
  have hA : FamHome (reS (reS s1)) := FamHome.reSet.1 (FamHome.reSet.1 hG.1 : FamHome (reS s1))
  obtain ⟨a1, f1⟩ := doneS_fam hokA hA
  have hn : ∀ x, s1.g.re ≤ x → x < s1.g.re + 2 → NoFam (doneS (reS (reS s1))) x := fun x h1 h2 =>
    f1.noFam (fun o c hc hf => NoFam.of_ge hok h1 o c hc hf) (by show x < s1.g.re + 1 + 1; omega)
  have hc : ∀ x, s1.g.re ≤ x → unproxy (doneS (reS (reS s1))).g.cond x = x := fun x hx =>
    unproxy_fix (cond_none_of_ge hok hx)
  obtain ⟨a2, f2, k2⟩ := a1.emitRe hokD hokD rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))⟩ (fun x hx => Or.inr (by
      have hx' : x = s1.g.re ∨ x = s1.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
      rw [hc x (by omega)]; exact hn x (by omega) (by omega)))
  have f02 : FamFr s1 (fiveS s1) :=
    FamFr.ofReL (s := s1) (N := s1.g.re + 1 + 1) (f1.trans f2 (doneS_ext hokA []).re_le) (by omega)
  refine ⟨⟨FamG.ofSureFree a2 (fun x hx => ?_), f02⟩, fun x hx => ?_⟩
  · have e : x = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hx
    exact k2.noFam (hn x (by omega) (by omega))
  · have e : x = s1.g.re := by simpa [lazyReg, flattenNeed] using hx
    exact k2.noFam (hn x (by omega) (by omega))

/-- (NAMES) of the three blocks of `fiveS`: they name new registers only. -/
theorem fiveS_names {s1 : GenSf TM} (hok : StOK s1) (R E : Nat → Prop) : Names s1 (fiveS s1) R E := by
  have hokA : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  have hokD : StOK (doneS (reS (reS s1))) := (doneS_ext hokA []).ok
  have hc : ∀ x, s1.g.re ≤ x → unproxy (doneS (reS (reS s1))).g.cond x = x := fun x hx =>
    unproxy_fix (cond_none_of_ge hok hx)
  have nE : Names (doneS (reS (reS s1))) (fiveS s1) (fun x => x = s1.g.re ∨ x = s1.g.re + 1) (fun _ => False) :=
    Names.emitRe hokD hokD rfl (fun _ => rfl) rfl (Nat.le_refl _) _ (fun x hx => Or.inr (by
      have hx' : x = s1.g.re ∨ x = s1.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
      rw [hc x (by omega)]; exact hx'))
  exact ((Names.sameU (sa := s1) (sb := reS (reS s1)) rfl (fun _ => rfl) rfl R E).trans
      (doneS_names hokA (fun _ => False) (fun _ => False))
      (by show s1.g.re ≤ s1.g.re + 1 + 1; omega) (Nat.le_refl _) (fun _ _ h => h.elim) (fun _ _ h => h.elim)).trans nE
    (Nat.le_trans (by show s1.g.re ≤ s1.g.re + 1 + 1; omega) (doneS_ext hokA []).re_le) (doneS_ext hokA []).bo_le
    (fun x hx h => by have h' : x = s1.g.re ∨ x = s1.g.re + 1 := h; omega) (fun _ _ h => h.elim)

/-- The three blocks of `fiveS` write the two registers of the blocks of `%done` only. -/
theorem fiveS_keep {s1 : GenSf TM} (hok : StOK s1) {x : Nat} (h : NoDef s1 x)
    (hx : x ≠ s1.g.re + 2 ∧ x ≠ s1.g.re + 3) : NoDef (fiveS s1) x := by
  have h0 := h.same (s' := reS (reS (reS (reS s1)))) rfl rfl rfl
  refine ((h0.emit _ (fun d hd e => ?_)).emit _ (fun d hd e => ?_)).emit _ (fun d hd e => ?_)
  · simp [Opt.blockDefs, Opt.aliasDst] at hd
    subst hd
    have e' : unproxy s1.g.cond (s1.g.re + 2) = x := e
    rw [unproxy_ge hok (by omega)] at e'
    omega
  · simp [Opt.blockDefs, Opt.aliasDst] at hd
    subst hd
    have e' : unproxy s1.g.cond (s1.g.re + 3) = x := e
    rw [unproxy_ge hok (by omega)] at e'
    omega
  · simp [Opt.blockDefs] at hd

theorem fiveS_ext {s1 : GenSf TM} (hok : StOK s1) (region : List Nat) : CallExt s1 (fiveS s1) region := by
  have hokA : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  refine (((((CallExt.refl hok region).re.re).re.re).emit _ ?_ ?_ ?_ ?_ (hp := by px_fresh hokA)
    (hfr := by def_new hokA)).emit _ ?_ ?_ ?_ ?_
    (hp := by px_fresh hokA)
    (hfr := ((DefFresh.same (s' := reS (reS (reS (reS s1))))
        (hokA.defFresh (l := [(reS (reS s1)).g.re + 1]) (by simp)) rfl).emitS
      (by intro r hr; rw [List.mem_singleton.1 hr]; simp [Opt.blockDefs, Opt.aliasDst])).sub
      (fun r hr => by simpa [Opt.blockDefs, Opt.aliasDst] using hr))).emit
    (hNew := newOK_two (z := jmp0 s1.g.bo) (o := jmp0 (s1.g.bo + 1)) List.nodup_nil rfl rfl rfl
      ((NoPar.self _ _ rfl).emitS (by show s1.g.bo < s1.g.bo + 1; omega) _) (NoPar.self _ _ rfl))
    (hcl := by
      intro t ht; simp [finTargets, jmp0] at ht
      rcases ht with rfl | rfl
      · exact doneS_cel0 (reS (reS s1))
      · exact doneS_cel1 (reS (reS s1))) _ ?_ ?_ ?_ ?_
  · intro t ht; simp [finTargets] at ht
  · intro x hx
    simp [Opt.blockDefs, Opt.aliasDst] at hx
    rw [hx]; show s1.g.re + 1 + 1 < s1.g.re + 1 + 1 + 1 + 1; omega
  · intro x hx
    simp [Opt.poleRegs, Opt.finRegs] at hx
    rw [hx]; show s1.g.re + 1 + 1 < s1.g.re + 1 + 1 + 1 + 1; omega
  · intro t ht; simp [finTargets] at ht
  · intro t ht; simp [finTargets] at ht
  · intro x hx
    simp [Opt.blockDefs, Opt.aliasDst] at hx
    rw [hx]; show s1.g.re + 1 + 1 + 1 < s1.g.re + 1 + 1 + 1 + 1; omega
  · intro x hx
    simp [Opt.poleRegs, Opt.finRegs] at hx
    rw [hx]; show s1.g.re + 1 + 1 + 1 < s1.g.re + 1 + 1 + 1 + 1; omega
  · intro t ht; simp [finTargets] at ht
  · intro t ht
    simp [finTargets, jmp0] at ht
    show t < s1.g.bo + 1 + 1
    omega
  · intro x hx
    simp [Opt.blockDefs] at hx
  · intro x hx
    simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
    show x < s1.g.re + 1 + 1 + 1 + 1
    omega
  · intro t ht
    simp [finTargets, jmp0] at ht
    rcases ht with rfl | rfl
    · exact hokA.soft_none (Nat.le_refl _)
    · exact hokA.soft_none (Nat.le_succ _)

theorem fiveS_blk {s1 : GenSf TM} (hok : StOK s1) :
    HoonMap.get (unpM (fiveS s1).g) (s1.g.bo + 2) =
      some ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))⟩ := by
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  rw [fiveS, get_unpM_emitS]
  show (if s1.g.bo + 2 = s1.g.bo + 2 then some (⟨[], [], Termin.eqq (unproxy s1.g.cond s1.g.re)
    (unproxy s1.g.cond (s1.g.re + 1)) (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))⟩ : Blob) else _) = _
  rw [if_pos rfl, hu0, hu1]

/-- **The block that compares, toward the two blocks of `%done`**: under the requests of its two registers and
riders that have their parts, the run returns the loobean of the comparison. -/
theorem eqq_done_run {s1 : GenSf TM} (hok : StOK s1) (w : World σ) (vq vp : Noun) (fq fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA : RidersApart rs)
    (hD : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) :
    RunS (gul := gul) w (fiveS s1) ⟨[], s1.g.bo + 2⟩ (riders (s1.g.bo + 2)
        ((ofSure (lazyReg (s1.g.re + 1)), vq, fq) :: (ofSure (lazyReg s1.g.re), vp, fP) :: rs)) =
      some (Tone.zero (eqCode vp vq)) := by
  have hokA : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  have hokD : StOK (doneS (reS (reS s1))) := (doneS_ext hokA ([] : List Nat)).ok
  have hfr : ∀ x, x < (doneS (reS (reS s1))).g.bo →
      HoonMap.get (unpM (fiveS s1).g) x = HoonMap.get (unpM (doneS (reS (reS s1))).g) x := by
    intro x hx
    have hx' : x < s1.g.bo + 2 := hx
    rw [fiveS, get_unpM_emitS]
    show (if x = s1.g.bo + 2 then _ else _) = _
    rw [if_neg (Nat.ne_of_lt hx')]
  have n1 : HoonMap.get (doneS (reS (reS s1))).sofp (s1.g.bo + 2) = none := hokD.sofp_none (Nat.le_refl _)
  have hEl : ∀ q ∈ ridersE rs, q.o < (doneS (reS (reS s1))).g.bo := fun q hq => by
    have := hN.ridersE_lt hok q hq
    show q.o < s1.g.bo + 2
    omega
  have hFl : ∀ q ∈ w.frames, q.o < (doneS (reS (reS s1))).g.bo := fun q hq => by
    have := (hW.frames q hq).1
    show q.o < s1.g.bo + 2
    omega
  have e0 : ∀ x, riders x ((ofSure (lazyReg (s1.g.re + 1)), vq, fq) :: (ofSure (lazyReg s1.g.re), vp, fP) :: rs) =
      [(⟨x, lazyReg (s1.g.re + 1), vq, fq⟩ : Req), ⟨x, lazyReg s1.g.re, vp, fP⟩] ++ riders x rs := by
    intro x; rw [riders_cons, riders_cons]; rfl
  have eS : ∀ x, ((⟨0, lazyReg (s1.g.re + 1), vq, fq⟩ : Req) :: ⟨0, lazyReg s1.g.re, vp, fP⟩ ::
        ridersS 0 rs).map (atO x) =
      ⟨x, lazyReg (s1.g.re + 1), vq, fq⟩ :: ⟨x, lazyReg s1.g.re, vp, fP⟩ :: ridersS x rs := by
    intro x; rw [List.map_cons, List.map_cons, ridersS_atO]; rfl
  have hno : ∀ x r, s1.g.re ≤ r → ∀ q ∈ ridersS x rs, r ∉ flattenNeed q.sur.ned := by
    intro x r hr q hq hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    exact absurd (hN.sure_lt rd hrd _ hin) (by omega)
  -- what the two requests and the sure parts of the riders put into the registers
  have hfill : ∀ x m2, fills w.store (⟨x, lazyReg (s1.g.re + 1), vq, fq⟩ :: ⟨x, lazyReg s1.g.re, vp, fP⟩ ::
        ridersS x rs) = some m2 →
      HoonMap.get m2 (s1.g.re + 1) = some (some vq) ∧ HoonMap.get m2 s1.g.re = some (some vp) := by
    intro x m2 hm
    have q1 : fillReq w.store ⟨x, lazyReg (s1.g.re + 1), vq, fq⟩ =
        some (HoonMap.put w.store (s1.g.re + 1) (some vq)) := fillReq_this _ _ _ _ _
    have q2 : fillReq (HoonMap.put w.store (s1.g.re + 1) (some vq)) ⟨x, lazyReg s1.g.re, vp, fP⟩ =
        some (HoonMap.put (HoonMap.put w.store (s1.g.re + 1) (some vq)) s1.g.re (some vp)) :=
      fillReq_this _ _ _ _ _
    rw [fills_cons, q1] at hm
    have hm1 : fills (HoonMap.put w.store (s1.g.re + 1) (some vq))
        (⟨x, lazyReg s1.g.re, vp, fP⟩ :: ridersS x rs) = some m2 := hm
    rw [fills_cons, q2] at hm1
    have hm' : fills (HoonMap.put (HoonMap.put w.store (s1.g.re + 1) (some vq)) s1.g.re (some vp))
        (ridersS x rs) = some m2 := hm1
    constructor
    · rw [fills_get _ _ _ hm' (s1.g.re + 1) (hno x _ (Nat.le_succ _)), HoonMap.get_put,
        if_neg (by omega), HoonMap.get_put, if_pos rfl]
    · rw [fills_get _ _ _ hm' s1.g.re (hno x _ (Nat.le_refl _)), HoonMap.get_put, if_pos rfl]
  have hsome : ∀ x, (fills w.store (⟨x, lazyReg (s1.g.re + 1), vq, fq⟩ :: ⟨x, lazyReg s1.g.re, vp, fP⟩ ::
        ridersS x rs)).isSome = true := by
    intro x
    rw [fills_cons, show fillReq w.store ⟨x, lazyReg (s1.g.re + 1), vq, fq⟩ =
      some (HoonMap.put w.store (s1.g.re + 1) (some vq)) from fillReq_this _ _ _ _ _]
    show (fills (HoonMap.put w.store (s1.g.re + 1) (some vq)) (⟨x, lazyReg s1.g.re, vp, fP⟩ :: ridersS x rs)).isSome
      = true
    rw [fills_cons, show fillReq (HoonMap.put w.store (s1.g.re + 1) (some vq)) ⟨x, lazyReg s1.g.re, vp, fP⟩ =
      some (HoonMap.put (HoonMap.put w.store (s1.g.re + 1) (some vq)) s1.g.re (some vp)) from fillReq_this _ _ _ _ _]
    exact fills_ridersS_isSome x rs _ hD
  have stepA : RunS (gul := gul) w (fiveS s1) ⟨[], s1.g.bo + 2⟩
        ([(⟨s1.g.bo + 2, lazyReg (s1.g.re + 1), vq, fq⟩ : Req), ⟨s1.g.bo + 2, lazyReg s1.g.re, vp, fP⟩] ++
          riders (s1.g.bo + 2) rs) =
      RunS (gul := gul) w (fiveS s1) ⟨[], s1.g.bo + 2⟩ ((⟨s1.g.bo + 2, lazyReg (s1.g.re + 1), vq, fq⟩ ::
        ⟨s1.g.bo + 2, lazyReg s1.g.re, vp, fP⟩ :: ridersS (s1.g.bo + 2) rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ ((ReqEq.refl [(⟨s1.g.bo + 2, lazyReg (s1.g.re + 1), vq, fq⟩ : Req),
      ⟨s1.g.bo + 2, lazyReg s1.g.re, vp, fP⟩]).append (riders_split _ rs hRA)) ?_
    rw [labs_sofp (s' := fiveS s1) (s := doneS (reS (reS s1))) rfl,
      labs_sofp (s' := fiveS s1) (s := doneS (reS (reS s1))) rfl]
    show labs (doneS (reS (reS s1))) ([_, _] ++ riders (s1.g.bo + 2) rs) =
      labs (doneS (reS (reS s1))) ([_, _] ++ (ridersS (s1.g.bo + 2) rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  -- the block that compares hops to the block of `%done` that returns `c`
  have stepB : ∀ (t : Nat) (c : Noun) (r : Nat), s1.g.bo ≤ t → t ≤ s1.g.bo + 1 →
      HoonMap.get (unpM (doneS (reS (reS s1))).g) t = some ⟨[], [Pole.imm c r], Termin.don r⟩ →
      (∀ m2, HoonMap.get m2 (s1.g.re + 1) = some (some vq) → HoonMap.get m2 s1.g.re = some (some vp) →
        finStep w.O gul (Termin.eqq s1.g.re (s1.g.re + 1) (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) w.st m2 w.trace =
          some (.inr (w.st, m2, w.trace, ⟨[], t⟩))) →
      RunS (gul := gul) w (fiveS s1) ⟨[], s1.g.bo + 2⟩ ((⟨s1.g.bo + 2, lazyReg (s1.g.re + 1), vq, fq⟩ ::
        ⟨s1.g.bo + 2, lazyReg s1.g.re, vp, fP⟩ :: ridersS (s1.g.bo + 2) rs) ++ ridersE rs) =
      some (Tone.zero c) := by
    intro t c r ht1 ht2 hbt hjump
    have hso : HoonMap.get (doneS (reS (reS s1))).soft t = none := hokA.soft_none ht1
    have := RunS_via_at (gul := gul) hokD hfr rfl rfl rfl _ (fiveS_blk hok) t _ hbt rfl w
      ((⟨0, lazyReg (s1.g.re + 1), vq, fq⟩ : Req) :: ⟨0, lazyReg s1.g.re, vp, fP⟩ :: ridersS 0 rs) (ridersE rs)
      hEl hFl (fun m2 hm => by
        rw [eS] at hm
        obtain ⟨g1, g2⟩ := hfill _ m2 hm
        exact hjump m2 g1 g2)
    rw [eS, eS] at this
    refine this.trans ?_
    rw [RunS_block w _ _ _ hbt hso]
    have zE : (ridersE rs).filter (·.o == t) = [] :=
      filter_o_nil (fun q hq => by have := hN.ridersE_lt hok q hq; omega)
    have zF : w.frames.filter (·.o == t) = [] :=
      filter_o_nil (fun q hq => by have := (hW.frames q hq).1; omega)
    have zS : (⟨t, lazyReg (s1.g.re + 1), vq, fq⟩ :: ⟨t, lazyReg s1.g.re, vp, fP⟩ :: ridersS t rs).filter
        (·.o == t) = ⟨t, lazyReg (s1.g.re + 1), vq, fq⟩ :: ⟨t, lazyReg s1.g.re, vp, fP⟩ :: ridersS t rs := by
      rw [← eS t]
      refine List.filter_eq_self.2 (fun q hq => ?_)
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      simp [atO]
    rw [List.filter_append, List.filter_append, zS, zE, zF, List.append_nil, List.append_nil]
    have hfs := hsome t
    cases hf : fills w.store (⟨t, lazyReg (s1.g.re + 1), vq, fq⟩ :: ⟨t, lazyReg s1.g.re, vp, fP⟩ ::
        ridersS t rs) with
    | none => rw [hf] at hfs; cases hfs
    | some regs2 => rw [blockStep_imm_don _ _ _ _ _ _ _ _ regs2 _ hf]; rfl
  rw [e0, stepA]
  by_cases hv : vp = vq
  · have hc : eqCode vp vq = A 0 := by simp [eqCode, hv]
    rw [hc]
    exact stepB s1.g.bo (A 0) _ (Nat.le_refl _) (Nat.le_succ _) (doneS_blk0 hokA)
      (fun m2 h1 h2 => by simp [finStep, read, h1, h2, hv, jmp0])
  · have hc : eqCode vp vq = A 1 := by simp [eqCode, hv]
    rw [hc]
    exact stepB (s1.g.bo + 1) (A 1) _ (Nat.le_succ _) (Nat.le_refl _) (doneS_blk1 hokA)
      (fun m2 h1 h2 => by simp [finStep, read, h1, h2, hv, jmp0])

/-- **`[%5 p q]` toward `%done`**, from the laws of `p` and `q` toward `%next`. -/
theorem five_done (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 (s1.g.bo + 2))) region (fiveS s1) =
      some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ Post s1 sb CGoalL.done region nex ∧
      RunEqA ans gul env code sup (Nomm.n5 p q) CGoalL.done s1 sb nex ∧ Ents E sb nex.laz := by
  have X0 := fiveS_ext hok region
  have hokA : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  have hre3 : (fiveS s1).g.re = s1.g.re + 1 + 1 + 1 + 1 := rfl
  have hso3 : (fiveS s1).soft = s1.soft := rfl
  have hco3 : (fiveS s1).g.cond = s1.g.cond := rfl
  have rQ : ∀ r, r ∈ flattenNeed (lazyReg (s1.g.re + 1) : Sure LS).ned → r = s1.g.re + 1 := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  have hG3 : GoalN (fiveS s1) (ofSure (lazyReg (s1.g.re + 1))) (jmp0 (s1.g.bo + 2)) := by
    refine ⟨rfl, ⟨_, fiveS_blk hok, rfl⟩, ?_, fun x hx => (by cases hx), fun r hr => ?_, ?_, fun r hr => ?_,
      fun r hr => ?_, OwnG.ofSure _ ((Own.of_ge hok (Nat.le_add_right _ 2)).same hso3),
      CelG.ofSure _ (CelLab.emitS_new (doneS (reS (reS s1))) opsCel_nil)⟩
    rotate_right 1
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr]
      exact fiveS_keep hok (NoDef.of_ge hok (Nat.le_succ _)) (by omega)
    · show HoonMap.get (fiveS s1).soft (s1.g.bo + 2) = none
      rw [hso3]; exact hok.soft_none (by omega)
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hre3]; omega
    · rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hco3]; exact cond_none_of_ge hok (Nat.le_succ _)
  obtain ⟨VT, hpb, PP, gb, RUN, PN0, JT⟩ := pairB_core_core (gul := gul) env code hpre hE rp rq p q hp hq region (fun o h => unpM_lt hok h) X0
    (hpre.same hso3 hp1) s1.g.re (s1.g.re + 1) (s1.g.bo + 2) (Nat.le_succ _) (Nat.le_refl _) (by rw [hre3]; omega)
    (by omega) (by rw [hco3]; exact cond_none_of_ge hok (Nat.le_refl _))
    (fiveS_keep hok (NoDef.of_ge hok (Nat.le_refl _)) (by omega)) hG3 h4 h5 h6 h7
    (fun _ => (Own.of_ge hok (show s1.g.bo ≤ s1.g.bo + 2 by omega)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  refine ⟨hpb, (PP Sure.bunt ⟨[], s1.g.bo⟩ (fun t ht _ hj => by
      unfold fiveS doneS
      exact (((hj.same (s' := reS (reS (reS (reS s1)))) rfl rfl).emit _ (by simp [finTargets])).emit _
        (by simp [finTargets])).emit _ (by simp [finTargets, jmp0]; omega))
    (fun x hx _ h => fiveS_keep hok h (by omega))
    (fun h => absurd (show s1.g.bo + 2 < s1.g.bo from h) (by omega))
    (EJ.news hok.elt rfl (fun o ho => by
        simp only [fiveS, doneS, emitS, reS, HoonMap.get_put]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) (fun o b ho hb t ht => by
        simp only [fiveS, doneS, emitS, reS, HoonMap.get_put] at hb
        split at hb
        · cases hb; simp [finTargets, jmp0] at ht; exact Or.inl (by omega)
        · split at hb
          · cases hb; simp [finTargets] at ht
          · split at hb
            · cases hb; simp [finTargets] at ht
            · have := (hok.lab o b hb).1; omega))
    (fun _ => by
      unfold fiveS doneS
      exact ((((NoJmp.of_ge hok (show s1.g.bo ≤ s1.g.bo + 2 from Nat.le_add_right _ _)).same
        (s' := reS (reS (reS (reS s1)))) rfl rfl).emit _ (by simp [finTargets])).emit _
        (by simp [finTargets])).emit _ (by simp [finTargets, jmp0]))
    (fun hs => BornP.same hs (by rfl) _) (fiveS_famX hok _) (fiveS_names hok _ _) (fun _ hok' hG' => (GoalN.no_fake hok' hG' rfl).elim)).toFlat _
    -- the flat view: the two blocks of `%done` from no head (`VwH.immDon2`), the block of the test from their
    -- labels (`VwF.finBlock`), then the view of the pair's ending from behind the three
    (fun hT => by
      have V3 := VT hT
      have hokR : StOK (reS (reS (reS (reS s1)))) := StOK_re (StOK_re hokA)
      have ok1 : StOK (emitS (reS (reS (reS (reS s1))))
          ⟨[], [Pole.imm (A 0) (s1.g.re + 1 + 1)], Termin.don (s1.g.re + 1 + 1)⟩) :=
        StOK_emit hokR _ (by intro t ht; simp [finTargets] at ht)
          (by
            intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; rw [hx]
            show s1.g.re + 1 + 1 < s1.g.re + 1 + 1 + 1 + 1; omega)
          (by
            intro x hx; simp [Opt.poleRegs, Opt.finRegs] at hx; rw [hx]
            show s1.g.re + 1 + 1 < s1.g.re + 1 + 1 + 1 + 1; omega)
          (by intro t ht; simp [finTargets] at ht)
      have H1 : Total.VwH s1 (doneS (reS (reS s1))) [] [s1.g.bo, s1.g.bo + 1] :=
        Total.VwH.immDon2 (s1 := s1) (s0 := reS (reS (reS (reS s1)))) (A 0) (A 1) (s1.g.re + 1 + 1)
          (s1.g.re + 1 + 1 + 1) rfl rfl rfl rfl rfl hokR ok1
      have L : Total.VwF (doneS (reS (reS s1))) (fiveS s1) [s1.g.bo, s1.g.bo + 1]
          ⟨ofSure ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩,
            jmp0 (s1.g.bo + 2)⟩ :=
        Total.VwF.finBlock (s1 := doneS (reS (reS s1))) (s0 := doneS (reS (reS s1))) rfl rfl rfl rfl rfl
          (doneS_ext hokA region).ok
          (by intro t ht; simp [finTargets, jmp0] at ht; show t < s1.g.bo + 1 + 1; omega)
          (by intro j hj; simp [Opt.getJmps, jmp0] at hj; rcases hj with rfl | rfl <;> rfl)
          (by
            intro x hx
            have hx' : x = s1.g.re ∨ x = s1.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
            rcases hx' with rfl | rfl
            · rw [show unproxy (doneS (reS (reS s1))).g.cond s1.g.re = s1.g.re from
                unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))]
              simp [flattenNeed]
            · rw [show unproxy (doneS (reS (reS s1))).g.cond (s1.g.re + 1) = s1.g.re + 1 from
                unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))]
              simp [flattenNeed])
          (by intro t ht; simp [finTargets, jmp0] at ht; simpa using ht)
      have L' : Total.VwHG s1 (fiveS s1) [] [] (s1.g.bo + 2) [s1.g.re + 1, s1.g.re] :=
        Total.VwF.toHG (H1.then L (by show s1.g.bo ≤ s1.g.bo + 1 + 1; omega)
          (by show s1.g.re ≤ s1.g.re + 1 + 1 + 1 + 1; omega))
      exact Total.VwHG.toF (L'.then V3 (by show s1.g.bo ≤ s1.g.bo + 1 + 1 + 1; omega)
        (by show s1.g.re ≤ s1.g.re + 1 + 1 + 1 + 1; omega) (fun q hq => by cases hq)
        (fun r hr => by
          have h := Total.mem_sideRegs_nil.1 hr
          simp at h
          omega))), ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hDR hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.five
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        tbind (nommA libT gul ans n w.trace subj q) fun y => some (Tone.zero (eqCode x y)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fq, fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp hFq
    (fun r hr => (ridesOn_five env.cod p q r.1 r.2.1 (hR r hr)).1)
    (fun r hr => (ridesOn_five env.cod p q r.1 r.2.1 (hR r hr)).2) hSp
    (fun vp hvp => by rw [hvp] at hS; exact tbind_isSome _ _ hS)
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) with
      | some (Tone.zero u) => KS (gul := gul) w s1 CGoalL.done u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := tbind_isSome _ _ hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE1
        cases tq with
        | one x => exact hE1
        | two x => exact hE1
        | zero vq =>
          refine hE1.trans ?_
          exact congrArg RunSpec.blur (eqq_done_run hok w vq vp fq fP rs hW hN hRA (hDR rfl))

/-- **(RUN) for `[%5 p q]` toward every goal without a need, `mono` `|`** (`runLCS2`), whatever soft calls are
open: from the laws of `p` and `q` toward `%next`.  The half `flat` of the law of `[%5 p q]`; the half `next` is
not proved (SPEC-CASES 8.9, 8.10). -/
theorem five_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    RunLawGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n5 p q)) env code sup (Nomm.n5 p q) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o => exact five_pickS (gul := gul) env snd code sup p q hE hp hq z o region sa sb nex h hps hok hG
  | done =>
    rw [runLCS2] at h
    obtain ⟨rP, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨rQ, s2', h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨ob, s3, h3, h⟩ := bind_some h
    obtain ⟨⟨o0, o1⟩, s2d, hd, h3⟩ := bind_some h3
    obtain ⟨hx, rfl⟩ := doneBlocks_some (StOK_re (StOK_re hok)) hd
    cases hx
    cases (emit_eq (doneS (reS (reS sa))) _ hok.nodrop).symm.trans h3
    obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
    obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
    obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
    exact five_done (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps h4 h5 h6
      ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7)

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem five_flatH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    RunLawGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n5 p q)) env code sup (Nomm.n5 p q) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o => exact five_pickH (gul := gul) env snd code sup p q hE hp hq z o region sa sb nex h hps hok hG
  | done =>
    have h : liftS (runLCHR env snd true sup (Nomm.n5 p q) CGoalL.done region) sa = some (nex, sb) := h
    simp only [runLCHR, runLCHG, runLCX] at h
    obtain ⟨rP, s2, h1, h⟩ := liftS_bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨rQ, s2', h2, h⟩ := liftS_bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨ob, s3, h3, h⟩ := liftS_bind_some h
    obtain ⟨⟨o0, o1⟩, s2d, hd, h3⟩ := liftS_bind_some h3
    obtain ⟨hx, rfl⟩ := doneBlocks_some (StOK_re (StOK_re hok)) hd
    cases hx
    cases (emit_eq (doneS (reS (reS sa))) _ hok.nodrop).symm.trans h3
    obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
    obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
    obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
    exact five_done (gul := gul) env code PreOK.none hE (runH env snd sup p) (runH env snd sup q) p q hp hq region hok hps
      h4 h5 h6 h7

end Formalization.SkaModel.RunSpec
