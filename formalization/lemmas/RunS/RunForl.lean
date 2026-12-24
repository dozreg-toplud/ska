import lemmas.RunS.RunInc

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+forl` (Hoon line 6230): a loobean into a register, from two blocks
Track RN1, 2026-12-17 (Fable), SPEC-CASES section 8.2 ((FORL)).
```
++  forl
  |=  [r=@uvre o=@uwoo]
  =^  r0  gen  re
  =^  r1  gen  re
  =^  barg  gen  (emit ~[r] ~ %hop ~ o)
  =^  if0   gen  (emit ~ [%imm 0 r0]~ %hop [~ r0]~ barg)
  =^  if1   gen  (emit ~ [%imm 1 r1]~ %hop [~ r1]~ barg)
  [[if0 if1] gen]
```
Contents: `runSoft_viaBJ`, `runSoft_viaB2`, `RunS_viaB2`, `RunS_viaB2_at` (a run across TWO new blocks, the second
entered with arguments, to an old block), the steps of the blocks of `+forl`, `forlS`, `forl_some`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. A run across two new blocks -/

/-- `runSoft_viaB` for a block entered by any jump (the block may have parameters). -/
theorem runSoft_viaBJ {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (j : Jmp) (t : Nat) (bo b : Blob) (ho : HoonMap.get bl' j.there = some bo) (hXo : X'.Inert j.there)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m' : Regs) (trace : Trace) (m2 : Regs)
    (hstep : blockStep O scry bo (rq'.filter (·.o == j.there)) st m' trace j =
      some (.inr (st, m2, trace, ⟨[], t⟩)))
    (hT : fills m2 (rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m' trace j = runSoft O bl X rq scry st m trace ⟨[], t⟩ := by
  rw [runSoft_eq, runSoft_eq (bl := bl)]
  dsimp only
  simp only [ho, hb, Option.bind_some]
  rw [stepX_inert (j := j) hXo, hstep]
  simp only [Option.bind_some, runCont]
  rw [runSoft_eq, hb']
  simp only [Option.bind_some]
  rw [stepX_same (j := ⟨[], t⟩) hXt, stepX_enter_congr hpar hT]
  cases hx : stepX O scry X b (rq.filter (·.o == t)) st m trace ⟨[], t⟩ with
  | none => rfl
  | some x =>
    cases x with
    | inl r => rfl
    | inr y =>
      obtain ⟨st', regs', tr', j'⟩ := y
      simp only [Option.bind_some, runCont]
      refine runSoft_frame C hbl hrq hX hcl hXc st' regs' tr' j' ?_
      cases stepX_target hx with
      | inl ht => exact hsucc _ ht
      | inr hj => obtain ⟨st0, m0, tr0, hj⟩ := hj; exact hsuccX _ _ _ _ _ _ _ hj

/-- **Two blocks in a row, the second entered by the jump `j2` of the first, then a jump into a block**, in
`runSoft`. -/
theorem runSoft_viaB2 {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (o : Nat) (j2 : Jmp) (t : Nat) (bo b2 b : Blob) (ho : HoonMap.get bl' o = some bo) (hXo : X'.Inert o)
    (ho2 : HoonMap.get bl' j2.there = some b2) (hXo2 : X'.Inert j2.there)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m' : Regs) (trace : Trace) (m1 m2 : Regs)
    (hstep : blockStep O scry bo (rq'.filter (·.o == o)) st m' trace ⟨[], o⟩ =
      some (.inr (st, m1, trace, j2)))
    (hstep2 : blockStep O scry b2 (rq'.filter (·.o == j2.there)) st m1 trace j2 =
      some (.inr (st, m2, trace, ⟨[], t⟩)))
    (hT : fills m2 (rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m' trace ⟨[], o⟩ = runSoft O bl X rq scry st m trace ⟨[], t⟩ := by
  rw [runSoft_eq]
  dsimp only
  simp only [ho, Option.bind_some]
  rw [stepX_inert (j := ⟨[], o⟩) hXo, hstep]
  simp only [Option.bind_some, runCont]
  exact runSoft_viaBJ C hbl hrq hX hcl hXc j2 t b2 b ho2 hXo2 hb hb' hpar hXt hsucc hsuccX st m m1 trace m2
    hstep2 hT

/-- **`RunS` across two new blocks that end in a jump to an old block** (`RunS_viaB` with one more block). -/
theorem RunS_viaB2 {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o : Nat) (j2 : Jmp) (t : Nat) (bo b2 b : Blob) (ho : HoonMap.get (unpM s'.g) o = some bo)
    (hso : HoonMap.get s'.soft o = none)
    (ho2 : HoonMap.get (unpM s'.g) j2.there = some b2) (hso2 : HoonMap.get s'.soft j2.there = none)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w.frames) (rq ++ w.frames) x)
    (m1 m2 : Regs)
    (hstep : blockStep w.O gul bo ((rq' ++ w.frames).filter (·.o == o)) w.st w.store w.trace ⟨[], o⟩ =
      some (.inr (w.st, m1, w.trace, j2)))
    (hstep2 : blockStep w.O gul b2 ((rq' ++ w.frames).filter (·.o == j2.there)) w.st m1 w.trace j2 =
      some (.inr (w.st, m2, w.trace, ⟨[], t⟩)))
    (hT : fills m2 ((rq' ++ w.frames).filter (·.o == t)) = fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    RunS (gul := gul) w s' ⟨[], o⟩ rq' = RunS (gul := gul) w s ⟨[], t⟩ rq := by
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have ht := unpM_targets hok rank hrank hb
  rw [RunS_eq, RunS_eq]
  congr 1
  exact runSoft_viaB2 (fun x => x < s.g.bo ∧ rank x < rank t)
    (fun x hx => hfr x hx.1)
    (fun x hx m => hrq x hx.1 (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) m)
    (fun x hx => (hX x hx.1).same _ _)
    (fun x b' hx hb' y hy => by
      have := (unpM_targets hok rank hrank hb').2 y hy
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    (fun x hx st m tr st' m' tr' j' h => by
      have := softX_target hok rank hrankS h
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    o j2 t bo b2 b ho (softX_inert hso) ho2 (softX_inert hso2) hb (by rw [hfr t ht.1]; exact hb) hpar
    ((hX t ht.1).same _ _)
    (fun y hy => ht.2 y hy)
    (fun st m tr st' m' tr' j' h => softX_target hok rank hrankS h)
    w.st w.store w.store w.trace m1 m2 hstep hstep2 hT

/-- **Two new blocks in a row that end in a jump to an old block**: the requests `S` honoured at the first on the
one side (none at the second), and on the other the requests `S2` at the target, which leave the store that the
two blocks leave; the other requests `E` and those of the other frames at old blocks. -/
theorem RunS_viaB2_at {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (o : Nat) (ho1 : s.g.bo ≤ o) (j2 : Jmp) (ho2' : s.g.bo ≤ j2.there) (hne : o ≠ j2.there)
    (bo b2 : Blob) (ho : HoonMap.get (unpM s'.g) o = some bo) (ho2 : HoonMap.get (unpM s'.g) j2.there = some b2)
    (t : Nat) (b : Blob) (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (S S2 E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo)
    (m1 m2 : Regs)
    (hstep : blockStep w.O gul bo (S.map (atO o)) w.st w.store w.trace ⟨[], o⟩ =
      some (.inr (w.st, m1, w.trace, j2)))
    (hstep2 : blockStep w.O gul b2 [] w.st m1 w.trace j2 = some (.inr (w.st, m2, w.trace, ⟨[], t⟩)))
    (hm2 : fills w.store S2 = some m2) :
    RunS (gul := gul) w s' ⟨[], o⟩ (S.map (atO o) ++ E) = RunS (gul := gul) w s ⟨[], t⟩ (S2.map (atO t) ++ E) := by
  have ht : t < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have zE : ∀ x, s.g.bo ≤ x → E.filter (·.o == x) = [] := fun x hx =>
    filter_o_nil (fun q hq => by have := hE q hq; omega)
  have zF : ∀ x, s.g.bo ≤ x → w.frames.filter (·.o == x) = [] := fun x hx =>
    filter_o_nil (fun q hq => by have := hF q hq; omega)
  have l1 : labs s (S.map (atO o)) = [] :=
    labs_nil_of (fun q hq => by obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq; exact hok.sofp_none ho1)
  have l2 : labs s (S2.map (atO t)) = [] :=
    labs_nil_of (fun q hq => by
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      exact hok.not_label (o := t) (by rw [hb]; rfl))
  have hot : o ≠ t := by omega
  refine RunS_viaB2 (s' := s') hok hfr o j2 t bo b2 b ho (by rw [hsoft]; exact hok.soft_none ho1) ho2
    (by rw [hsoft]; exact hok.soft_none ho2') hb hpar w _ _
    (fun x _ => HSame.of_labs hsoft hsofp hcond (by show labs s _ = labs s _; simp only [labs_append, l1, l2]) x)
    m1 m2 ?_ ?_ ?_ ?_
  · simpa only [List.filter_append, filter_atO_self, zE o ho1, zF o ho1, List.append_nil] using hstep
  · simpa only [List.filter_append, filter_atO_ne hne, zE _ ho2', zF _ ho2', List.append_nil] using hstep2
  · simp only [List.filter_append, filter_atO_self, filter_atO_ne hot, List.nil_append]
    simp only [fills_append, fills_atO, hm2, Option.bind_some]
  · intro x hx hxt m
    simp only [List.filter_append, filter_atO_ne (show o ≠ x by omega), filter_atO_ne (Ne.symm hxt)]

/-! ## 2. The blocks of `+forl` -/

/-- The step of the block `[~ [%imm k x]~ %hop [~ x]~ t]` when its requests can be honoured. -/
theorem blockStep_imm_hopArg (O : Oracle σ) (scry : Noun) (k : Noun) (x t o : Nat) (rqs : List Req) (st : σ)
    (regs regs2 : Regs) (trace : Trace) (h : fills regs rqs = some regs2) :
    blockStep O scry ⟨[], [Pole.imm k x], Termin.hop ⟨[some x], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      some (.inr (st, HoonMap.put regs2 x (some k), trace, ⟨[some x], t⟩)) := by
  have h' : rqs.foldlM fillReq regs = some regs2 := h
  simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, finStep, read, store,
    HoonMap.get_put]

/-- The step of the block `[~[r] ~ %hop ~ t]` entered with the argument `d`, with no request at it: the noun of
`d` in `r`. -/
theorem blockStep_arg_hop (O : Oracle σ) (scry : Noun) (r d t o : Nat) (st : σ) (m : Regs) (trace : Trace)
    (v : Noun) (hd : HoonMap.get m d = some (some v)) (hne : d ≠ r) :
    blockStep O scry ⟨[r], [], Termin.hop ⟨[], t⟩⟩ [] st m trace ⟨[some d], o⟩ =
      some (.inr (st, HoonMap.put m r (some v), trace, ⟨[], t⟩)) := by
  simp [blockStep, evalPass, evalPassLoop, move, hd, hne, runOps, finStep]

/-! ## 3. (FORL) -/

/-- The state after `+forl`: two registers, the block `barg` with the parameter `r` that hops to `o`, the blocks
`if0` and `if1` that put 0 and 1 into their register and hop to `barg` with it. -/
def forlS (s : GenSf TM) (r o : Nat) : GenSf TM :=
  emitS (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
    ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩)
    ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩

theorem forl_some {s s2 : GenSf TM} {x : Nat × Nat} {r o : Nat} (hok : StOK s)
    (h : liftS (forl r o) s = some (x, s2)) : x = (s.g.bo + 1, s.g.bo + 2) ∧ s2 = forlS s r o := by
  unfold forl at h
  obtain ⟨r0, t1, h1, h⟩ := liftS_bind_some h
  cases (re_eq s).symm.trans h1
  obtain ⟨r1, t2, h2, h⟩ := liftS_bind_some h
  cases (re_eq (reS s)).symm.trans h2
  obtain ⟨barg, t3, h3, h⟩ := liftS_bind_some h
  cases (emit_eq (reS (reS s)) _ hok.nodrop).symm.trans h3
  obtain ⟨if0, t4, h4, h⟩ := liftS_bind_some h
  cases (emit_eq (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩) _ hok.nodrop).symm.trans h4
  obtain ⟨if1, t5, h5, h⟩ := liftS_bind_some h
  cases (emit_eq (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
    ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩) _ hok.nodrop).symm.trans h5
  have h' : some (((s.g.bo + 1, s.g.bo + 2) : Nat × Nat), forlS s r o) = some (x, s2) := h
  cases h'; exact ⟨rfl, rfl⟩

/-- The three blocks of `+forl`. -/
theorem forlS_blk {s : GenSf TM} (hok : StOK s) (r o : Nat) (hrc : HoonMap.get s.g.cond r = none) :
    HoonMap.get (unpM (forlS s r o).g) s.g.bo = some ⟨[r], [], Termin.hop (jmp0 o)⟩ ∧
    HoonMap.get (unpM (forlS s r o).g) (s.g.bo + 1) =
      some ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ ∧
    HoonMap.get (unpM (forlS s r o).g) (s.g.bo + 2) =
      some ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩ := by
  have hu0 : unproxy s.g.cond s.g.re = s.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s.g.cond (s.g.re + 1) = s.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hur : unproxy s.g.cond r = r := unproxy_fix hrc
  refine ⟨?_, ?_, ?_⟩
  · rw [forlS, get_unpM_emitS, if_neg (by show s.g.bo ≠ s.g.bo + 1 + 1; omega), get_unpM_emitS,
      if_neg (by show s.g.bo ≠ s.g.bo + 1; omega), get_unpM_emitS]
    show (if s.g.bo = s.g.bo then some (⟨[unproxy s.g.cond r], [], Termin.hop (jmp0 o)⟩ : Blob) else _) = _
    rw [if_pos rfl, hur]
  · rw [forlS, get_unpM_emitS, if_neg (by show s.g.bo + 1 ≠ s.g.bo + 1 + 1; omega), get_unpM_emitS]
    show (if s.g.bo + 1 = s.g.bo + 1 then some (⟨[], [Pole.imm (A 0) (unproxy s.g.cond s.g.re)],
      Termin.hop ⟨[some (unproxy s.g.cond s.g.re)], s.g.bo⟩⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0]
  · rw [forlS, get_unpM_emitS]
    show (if s.g.bo + 2 = s.g.bo + 2 then some (⟨[], [Pole.imm (A 1) (unproxy s.g.cond (s.g.re + 1))],
      Termin.hop ⟨[some (unproxy s.g.cond (s.g.re + 1))], s.g.bo⟩⟩ : Blob) else _) = _
    rw [if_pos rfl, hu1]

/-- (FORL) for one of the two blocks: the block `j` that puts `c` into the new register `ri` and hops to `barg`
with it. -/
theorem forl_run_aux {s : GenSf TM} (hok : StOK s) (r o : Nat) (b : Blob)
    (hb : HoonMap.get (unpM s.g) o = some b) (hpar : b.par = []) (hso : HoonMap.get s.soft o = none)
    (hr : r < s.g.re) (hrc : HoonMap.get s.g.cond r = none)
    (j ri : Nat) (c : Noun) (hj : s.g.bo < j) (hri : s.g.re ≤ ri)
    (hblk : HoonMap.get (unpM (forlS s r o).g) j =
      some ⟨[], [Pole.imm c ri], Termin.hop ⟨[some ri], s.g.bo⟩⟩)
    (w : World σ) (S E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    RunS (gul := gul) w (forlS s r o) ⟨[], j⟩ (S.map (atO j) ++ E) =
      RunS (gul := gul) w s ⟨[], o⟩ ((S ++ [(⟨0, ⟨Need.pair (Need.this ri) (Need.this r), HoonSet.empty⟩, Noun.cell c c,
        whole⟩ : Req)]).map (atO o) ++ E) := by
  have hfr : ∀ x, x < s.g.bo → HoonMap.get (unpM (forlS s r o).g) x = HoonMap.get (unpM s.g) x := by
    intro x hx
    rw [forlS, get_unpM_emitS, if_neg (by show x ≠ s.g.bo + 1 + 1; omega), get_unpM_emitS,
      if_neg (by show x ≠ s.g.bo + 1; omega), get_unpM_emitS, if_neg (by show x ≠ s.g.bo; omega)]
    rfl
  cases hf : fills w.store S with
  | none =>
    have hsj : HoonMap.get (forlS s r o).soft j = none := hok.soft_none (Nat.le_of_lt hj)
    have zE : E.filter (·.o == j) = [] := filter_o_nil (fun q hq => by have := hE q hq; omega)
    have zF : w.frames.filter (·.o == j) = [] := filter_o_nil (fun q hq => by have := hF q hq; omega)
    rw [RunS_entry_crash w j _ _ hblk rfl hsj (by
        simp only [List.filter_append, filter_atO_self, zE, zF, List.append_nil, fills_atO, hf]),
      RunS_entry_crash w o b _ hb hpar hso (by
        simp only [List.filter_append, filter_atO_self, fills_append, fills_atO, hf, Option.bind_none])]
  | some m1 =>
    refine RunS_viaB2_at hok hfr rfl rfl rfl j (Nat.le_of_lt hj) ⟨[some ri], s.g.bo⟩ (Nat.le_refl _)
      (by show j ≠ s.g.bo; omega) _ _ hblk (forlS_blk hok r o hrc).1 o b hb hpar w S _ E hE hF
      (HoonMap.put m1 ri (some c)) (HoonMap.put (HoonMap.put m1 ri (some c)) r (some c)) ?_ ?_ ?_
    · exact blockStep_imm_hopArg _ _ c ri s.g.bo j _ _ _ m1 _ (by rw [fills_atO]; exact hf)
    · exact blockStep_arg_hop _ _ r ri o s.g.bo _ _ _ c (by rw [HoonMap.get_put, if_pos rfl]) (by omega)
    · rw [fills_append, hf]
      show fills m1 [_] = _
      rw [fills_cons, fillReq_two]
      rfl

/-- **(FORL)** (SPEC-CASES 8.2; executed as row `forlR` of H25).  The run of the state after `+forl` from the
block `if_i`, under requests `S` at it, is the run of the state before from the target `o` under `S` and then
one request that puts `i` into the new register of `if_i` and into `r`.  Whether or not `S` can be honoured. -/
theorem forl_run {s : GenSf TM} (hok : StOK s) (r o : Nat) (b : Blob)
    (hb : HoonMap.get (unpM s.g) o = some b) (hpar : b.par = []) (hso : HoonMap.get s.soft o = none)
    (hr : r < s.g.re) (hrc : HoonMap.get s.g.cond r = none)
    (w : World σ) (S E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    RunS (gul := gul) w (forlS s r o) ⟨[], s.g.bo + 1⟩ (S.map (atO (s.g.bo + 1)) ++ E) =
        RunS (gul := gul) w s ⟨[], o⟩ ((S ++ [(⟨0, ⟨Need.pair (Need.this s.g.re) (Need.this r), HoonSet.empty⟩,
          Noun.cell (A 0) (A 0), whole⟩ : Req)]).map (atO o) ++ E) ∧
      RunS (gul := gul) w (forlS s r o) ⟨[], s.g.bo + 2⟩ (S.map (atO (s.g.bo + 2)) ++ E) =
        RunS (gul := gul) w s ⟨[], o⟩ ((S ++ [(⟨0, ⟨Need.pair (Need.this (s.g.re + 1)) (Need.this r), HoonSet.empty⟩,
          Noun.cell (A 1) (A 1), whole⟩ : Req)]).map (atO o) ++ E) :=
  ⟨forl_run_aux hok r o b hb hpar hso hr hrc _ _ _ (by omega) (Nat.le_refl _) (forlS_blk hok r o hrc).2.1
      w S E hE hF,
    forl_run_aux hok r o b hb hpar hso hr hrc _ _ _ (by omega) (Nat.le_succ _) (forlS_blk hok r o hrc).2.2
      w S E hE hF⟩

/-- **(NAMES) across the three blocks of `+forl`**: they name only their own two new registers (the register
`r` is a parameter of the first block, named by no op and no end of a block). -/
theorem forlS_names {sa s : GenSf TM} {R E : Nat → Prop} (h : Names sa s R E) (hre : sa.g.re ≤ s.g.re)
    (hbo : sa.g.bo ≤ s.g.bo) (hok : StOK s) (r o : Nat) (ho : o < s.g.bo)
    (hso : HoonMap.get s.soft o = none) (hr : r < s.g.re) : Names sa (forlS s r o) R E := by
  have X1 : StOK (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩) := by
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
  have X2 : StOK (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩) := by
    refine StOK_emit X1 _ ?_ ?_ ?_ ?_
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
  have N0 : Names sa (reS (reS s)) R E := h.sameR rfl (fun _ => rfl) rfl
  have N1 := N0.emitAfter (StOK_re (StOK_re hok)) hbo ⟨[r], [], Termin.hop (jmp0 o)⟩
    (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx)
  have N2 := N1.emitAfter X1 (by show sa.g.bo ≤ s.g.bo + 1; omega)
    ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ (fun x hx => Or.inl (by
      have e : x = s.g.re := by simpa [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] using hx
      rw [e]; exact Nat.le_trans hre (Nat.le_of_eq (unproxy_ge hok (Nat.le_refl _)).symm)))
  exact N2.emitAfter X2 (by show sa.g.bo ≤ s.g.bo + 1 + 1; omega)
    ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩ (fun x hx => Or.inl (by
      have e : x = s.g.re + 1 := by simpa [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] using hx
      rw [e]; exact Nat.le_trans (Nat.le_succ_of_le hre) (Nat.le_of_eq (unproxy_ge hok (Nat.le_succ _)).symm)))

/-- The three blocks of `+forl` name new registers: a step of the families (thirty-eighth run). -/
theorem forlS_fam {s : GenSf TM} (hok : StOK s) (r o : Nat) (ho : o < s.g.bo)
    (hso : HoonMap.get s.soft o = none) (hr : r < s.g.re) (hH : FamHome s)
    (hrf : NoFam s r) (hrc : HoonMap.get s.g.cond r = none) :
    FamHome (forlS s r o) ∧ FamFr s (forlS s r o) ∧ FamKeep s (forlS s r o) := by
  have X1 : StOK (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩) := by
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
  have X2 : StOK (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩) := by
    refine StOK_emit X1 _ ?_ ?_ ?_ ?_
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
  obtain ⟨a1, f1, k1⟩ := hH.emitRe hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
    (by show s.g.re ≤ s.g.re + 1 + 1; omega) ⟨[r], [], Termin.hop (jmp0 o)⟩
    (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx)
    (fun x hx => by rw [List.mem_singleton.1 hx, unproxy_fix hrc]; exact Or.inr hrf)
  obtain ⟨a2, f2, k2⟩ := a1.emitRe X1 X1 rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ (fun x hx => Or.inr (by
      have e : x = s.g.re := by simpa [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] using hx
      rw [e]; exact k1.noFam (NoFam.unp_ge hok (Nat.le_refl _))))
  obtain ⟨a3, f3, k3⟩ := a2.emitRe X2 X2 rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩ (fun x hx => Or.inr (by
      have e : x = s.g.re + 1 := by simpa [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] using hx
      rw [e]; exact k2.noFam (k1.noFam (NoFam.unp_ge hok (Nat.le_succ _)))))
  exact ⟨a3, (f1.trans f2 (by show s.g.re ≤ s.g.re + 1 + 1; omega)).trans f3
    (by show s.g.re ≤ s.g.re + 1 + 1; omega), (k1.trans k2).trans k3⟩

/-- The two blocks of `+forl` that load the loobean have no parameters. -/
theorem forlS_noPar (s : GenSf TM) (r o : Nat) :
    NoPar (forlS s r o) (s.g.bo + 1) ∧ NoPar (forlS s r o) (s.g.bo + 2) :=
  ⟨(NoPar.self (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ rfl).emitS
      (by show s.g.bo + 1 < s.g.bo + 1 + 1; omega) _,
    NoPar.self (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩)
      ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩ rfl⟩

/-- The two blocks of `+forl` that load the loobean are guarded (run 46). -/
theorem forlS_cel (s : GenSf TM) (r o : Nat) :
    CelLab (forlS s r o) (s.g.bo + 1) ∧ CelLab (forlS s r o) (s.g.bo + 2) :=
  ⟨(CelLab.emitS_new (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      (b := ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩) (by ops_celO)).emitS_old
      (by show s.g.bo + 1 < s.g.bo + 1 + 1; omega) _,
    CelLab.emitS_new (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩)
      (b := ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩) (by ops_celO)⟩

/-- The state after `+forl` only adds blocks and registers. -/
theorem forlS_ext {s : GenSf TM} (hok : StOK s) (region : List Nat) (r o : Nat) (ho : o < s.g.bo)
    (hso : HoonMap.get s.soft o = none) (hr : r < s.g.re) (hob : NoPar s o)
    (hrc : HoonMap.get s.g.cond r = none) (hoc : CelLab s o) (hrf : DefFresh s [r]) :
    CallExt s (forlS s r o) region := by
  have N1 : NewOK (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩ :=
    newOK_hop (t := jmp0 o) (by simp) rfl (by simp [jmp0]) (jmpOK_nil rfl hob)
  have N2 : NewOK (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ :=
    newOK_hop (t := ⟨[some s.g.re], s.g.bo⟩) List.nodup_nil rfl (by simp)
      (jmpOK_blk (b2 := ⟨[r], [], Termin.hop (jmp0 o)⟩) (by simp [emitS, reS, HoonMap.get_put]) rfl)
  have N3 : NewOK (emitS (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩)
      ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩)
      ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩ :=
    newOK_hop (t := ⟨[some (s.g.re + 1)], s.g.bo⟩) List.nodup_nil rfl (by simp)
      (jmpOK_blk (b2 := ⟨[r], [], Termin.hop (jmp0 o)⟩) (by simp [emitS, reS, HoonMap.get_put]) rfl)
  have C1 : CelLab (emitS (reS (reS s)) ⟨[r], [], Termin.hop (jmp0 o)⟩) s.g.bo :=
    CelLab.emitS_new (reS (reS s)) opsCel_nil
  refine ((((CallExt.refl hok region).re.re).emit (hNew := N1) _ ?_ ?_ ?_ ?_
    (hp := fun d hd => by
      have e : d = r := by simpa [Opt.blockDefs] using hd
      rw [e]; exact hrc)
    (hcl := by
      intro t ht; simp [finTargets, jmp0] at ht
      rw [ht]; exact hoc.same rfl)
    (hfr := (hrf.same (s' := reS (reS s)) rfl).sub (fun x hx => by simpa [Opt.blockDefs] using hx))).emit
    (hNew := N2) _ ?_ ?_ ?_ ?_ (hp := by px_fresh hok)
    (hcl := by
      intro t ht; simp [finTargets] at ht
      rw [ht]; exact C1)
    (hfr := (((hok.defFresh (l := [s.g.re]) (by simp)).same (s' := reS (reS s)) rfl).emitS (by
      intro x hx
      rw [List.mem_singleton.1 hx]
      simp [Opt.blockDefs]; omega)).sub (fun x hx => by simpa [Opt.blockDefs, Opt.aliasDst] using hx))).emit
    (hNew := N3) _ ?_ ?_ ?_ ?_ (hp := by px_fresh hok)
    (hcl := by
      intro t ht; simp [finTargets] at ht
      rw [ht]; exact C1.emitS_old (show s.g.bo < s.g.bo + 1 from Nat.lt_succ_self _) _)
    (hfr := ((((hok.defFresh (l := [s.g.re + 1]) (by simp)).same (s' := reS (reS s)) rfl).emitS (by
      intro x hx
      rw [List.mem_singleton.1 hx]
      simp [Opt.blockDefs]; omega)).emitS (by
      intro x hx
      rw [List.mem_singleton.1 hx]
      simp [Opt.blockDefs, Opt.aliasDst])).sub (fun x hx => by simpa [Opt.blockDefs, Opt.aliasDst] using hx))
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
  · intro t ht
    simp [finTargets] at ht
    show t < s.g.bo + 1 + 1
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

end Formalization.SkaModel.RunSpec
