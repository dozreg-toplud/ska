import proofs.Sound.Run.RunHint
import proofs.Sound.Run.RunPair
import proofs.Sound.Run.RunCallN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The blocks of a hint: (PROL) and (EPIL)

The forms of `[%11 p q]` that emit ops of their own (Hoon lines 4965 to 4992) put one op in a block `[~ ~[op] %hop t]`
before the code of the hinted formula (the prologue) and one after it (the epilogue).  This file has the law of such a
block, for the requests of needs that have all their parts (the needs that ride over a hinted nomm have: `ridesOn`):

* `runSoft_viaBT`, `RunS_viaBT`, `RunS_viaBT_at`: `runSoft_viaB`, `RunS_viaB`, `RunS_viaB_at` of `RunNok.lean`
  for a block whose step changes the trace (`%hdp` pushes a frame, `%hde` pops one);
* `hint_block`: the run from the new block is the run from its target with the same riders, in the world with
  the trace that the op leaves.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- The world with another trace. -/
def World.tr (w : World σ) (t : Trace) : World σ := ⟨w.O, w.st, w.store, w.frames, t⟩

macro_rules
  | `(tactic| wold_good) => `(tactic| (dsimp only [World.tr]; assumption))

/-! ## 1. A new block whose step changes the trace -/

/-- `runSoft_viaB` for a block whose step leaves the trace `trace2`. -/
theorem runSoft_viaBT {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (o t : Nat) (bo b : Blob) (ho : HoonMap.get bl' o = some bo) (hXo : X'.Inert o)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m' : Regs) (trace trace2 : Trace) (m2 : Regs)
    (hstep : blockStep O scry bo (rq'.filter (·.o == o)) st m' trace ⟨[], o⟩ =
      some (.inr (st, m2, trace2, ⟨[], t⟩)))
    (hT : fills m2 (rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m' trace ⟨[], o⟩ = runSoft O bl X rq scry st m trace2 ⟨[], t⟩ := by
  rw [runSoft_eq, runSoft_eq (bl := bl)]
  dsimp only
  simp only [ho, hb, Option.bind_some]
  rw [stepX_inert (j := ⟨[], o⟩) hXo, hstep]
  simp only [Option.bind_some, runCont]
  rw [runSoft_eq, hb']
  simp only [Option.bind_some]
  rw [stepX_same (j := ⟨[], t⟩) hXt, stepX_enter_congr hpar hT]
  cases hx : stepX O scry X b (rq.filter (·.o == t)) st m trace2 ⟨[], t⟩ with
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

/-- `RunS_viaB` for a block whose step leaves the trace `tr2`: the run goes on in the world with that trace. -/
theorem RunS_viaBT {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (bo b : Blob) (ho : HoonMap.get (unpM s'.g) o = some bo)
    (hso : HoonMap.get s'.soft o = none)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w.frames) (rq ++ w.frames) x)
    (m2 : Regs) (tr2 : Trace)
    (hstep : blockStep w.O gul bo ((rq' ++ w.frames).filter (·.o == o)) w.st w.store w.trace ⟨[], o⟩ =
      some (.inr (w.st, m2, tr2, ⟨[], t⟩)))
    (hT : fills m2 ((rq' ++ w.frames).filter (·.o == t)) = fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    RunS (gul := gul) w s' ⟨[], o⟩ rq' = RunS (gul := gul) (w.tr tr2) s ⟨[], t⟩ rq := by
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have ht := unpM_targets hok rank hrank hb
  rw [RunS_eq, RunS_eq]
  congr 1
  exact runSoft_viaBT (fun x => x < s.g.bo ∧ rank x < rank t)
    (fun x hx => hfr x hx.1)
    (fun x hx m => hrq x hx.1 (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) m)
    (fun x hx => (hX x hx.1).same _ _)
    (fun x b' hx hb' y hy => by
      have := (unpM_targets hok rank hrank hb').2 y hy
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    (fun x hx st m tr st' m' tr' j' h => by
      have := softX_target hok rank hrankS h
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    o t bo b ho (softX_inert hso) hb (by rw [hfr t ht.1]; exact hb) hpar ((hX t ht.1).same _ _)
    (fun y hy => ht.2 y hy)
    (fun st m tr st' m' tr' j' h => softX_target hok rank hrankS h)
    w.st w.store w.store w.trace tr2 m2 hstep hT

/-- `RunS_viaB_at` for a block whose step leaves the trace `tr2`. -/
theorem RunS_viaBT_at {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (bo : Blob) (ho : HoonMap.get (unpM s'.g) s.g.bo = some bo)
    (t : Nat) (b : Blob) (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (S S2 E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo)
    (m2 : Regs) (tr2 : Trace)
    (hstep : blockStep w.O gul bo (S.map (atO s.g.bo)) w.st w.store w.trace ⟨[], s.g.bo⟩ =
      some (.inr (w.st, m2, tr2, ⟨[], t⟩)))
    (hm2 : fills w.store S2 = some m2) :
    RunS (gul := gul) w s' ⟨[], s.g.bo⟩ (S.map (atO s.g.bo) ++ E) = RunS (gul := gul) (w.tr tr2) s ⟨[], t⟩ (S2.map (atO t) ++ E) := by
  have ht : t < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have zE : E.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hE q hq))
  have zF : w.frames.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hF q hq))
  have l1 : labs s (S.map (atO s.g.bo)) = [] :=
    labs_nil_of (fun q hq => by obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq; exact hok.sofp_none (Nat.le_refl _))
  have l2 : labs s (S2.map (atO t)) = [] :=
    labs_nil_of (fun q hq => by
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      exact hok.not_label (o := t) (by rw [hb]; rfl))
  refine RunS_viaBT (s' := s') hok hfr s.g.bo t bo b ho (by rw [hsoft]; exact hok.soft_none (Nat.le_refl _)) hb hpar
    w _ _
    (fun x _ => HSame.of_labs hsoft hsofp hcond (by show labs s _ = labs s _; simp only [labs_append, l1, l2]) x)
    m2 tr2 ?_ ?_ ?_
  · simpa only [List.filter_append, filter_atO_self, zE, zF, List.append_nil] using hstep
  · simp only [List.filter_append, filter_atO_self, filter_atO_ne (Nat.ne_of_gt ht), List.nil_append]
    simp only [fills_append, fills_atO, hm2, Option.bind_some]
  · intro x hx hxt m
    simp only [List.filter_append, filter_atO_ne (Nat.ne_of_gt hx), filter_atO_ne (Ne.symm hxt)]

/-! ## 2. (PROL), (EPIL): the block of one op -/

set_option maxHeartbeats 1600000 in
/-- **The block `[~ ~[op] %hop t]` of a hint**.  In the state after the block is emitted, the run from the block with
riders that have all their parts is the run of the state before from `t` with the same riders, in the world with the
trace `tr2` that the op leaves.  The premise `hop` is the step of the op on the store that the sure parts of the
riders leave: it returns, and changes neither the store nor the state of the oracle. -/
theorem hint_block {s : GenSf TM} (hok : StOK s) (t : Nat)
    (ht : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = [])
    (op : Pole) (hren : renPole (unproxy s.g.cond) op = op)
    (w : World σ) (rs : List Rider) (tr2 : Trace)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1))) (hRA : RidersApart rs)
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (hop : ∀ m1, fills w.store (ridersS s.g.bo rs) = some m1 →
      execPole libT w.O gul w.st op m1 w.trace = some (Tone.zero (A 0), m1, tr2, w.st))
    (hd : Opt.aliasDst op = none := by assumption) :
    RunS (gul := gul) w (emitS s ⟨[], [op], Termin.hop (jmp0 t)⟩) (jmp0 s.g.bo) (riders s.g.bo rs) =
      RunS (gul := gul) (w.tr tr2) s (jmp0 t) (riders t rs) := by
  have hpl : op.partsOf = none := by cases op <;> first | rfl | cases hd
  obtain ⟨bt, hbt, hpt⟩ := ht
  have n1 : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get s.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have hEl : ∀ q ∈ ridersE rs, q.o < s.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
  have hblk : HoonMap.get (unpM (emitS s ⟨[], [op], Termin.hop (jmp0 t)⟩).g) s.g.bo =
      some ⟨[], [op], Termin.hop ⟨[], t⟩⟩ := by
    rw [get_unpM_emitS, ite_eq_left rfl]
    simp only [renBlob, renFin, renJmp, jmp0, List.map, hren]
  have hfr : ∀ x, x < s.g.bo →
      HoonMap.get (unpM (emitS s ⟨[], [op], Termin.hop (jmp0 t)⟩).g) x = HoonMap.get (unpM s.g) x :=
    fun x hx => by rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt hx)]
  have hsome := fills_ridersS_isSome s.g.bo rs w.store hH
  cases hm1 : fills w.store (ridersS s.g.bo rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : ∀ x, fills w.store (ridersS x rs) = some m1 := fun x => by
    rw [← ridersS_atO x s.g.bo, fills_atO]; exact hm1
  have hst : blockStep w.O gul ⟨[], [op], Termin.hop ⟨[], t⟩⟩ (ridersS s.g.bo rs) w.st w.store w.trace
      ⟨[], s.g.bo⟩ = some (.inr (w.st, m1, tr2, ⟨[], t⟩)) := by
    have h' : (ridersS s.g.bo rs).foldlM fillReq w.store = some m1 := hm1
    simp [blockStep, evalPass, evalPassLoop, h', runOps_cons_plain _ _ _ _ _ hpl, runOps_nil, hop m1 hm1, finStep]
  have stepA : RunS (gul := gul) w (emitS s ⟨[], [op], Termin.hop (jmp0 t)⟩) (jmp0 s.g.bo) (riders s.g.bo rs) =
      RunS (gul := gul) w (emitS s ⟨[], [op], Termin.hop (jmp0 t)⟩) ⟨[], s.g.bo⟩ (ridersS s.g.bo rs ++ ridersE rs) := by
    refine RunS_reqEq w _ (riders_split _ rs hRA) ?_
    show labs s (riders s.g.bo rs) = labs s (ridersS s.g.bo rs ++ ridersE rs)
    rw [labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [stepA]
  have stepB := RunS_viaBT_at (gul := gul) hok hfr rfl rfl rfl _ hblk t bt hbt hpt w (ridersS 0 rs) (ridersS 0 rs)
    (ridersE rs) hEl hFl m1 tr2 (by rw [ridersS_atO]; exact hst) (hS1 0)
  rw [ridersS_atO, ridersS_atO] at stepB
  rw [stepB]
  refine RunS_reqEq (w.tr tr2) _ (riders_split _ rs hRA).symm ?_
  show labs s (ridersS t rs ++ ridersE rs) = labs s (riders t rs)
  rw [labs_riders n2, labs_append, labs_ridersS n2, List.nil_append]

end Formalization.SkaModel.RunSpec
