import proofs.Sound.Run.RunEpiPath
import proofs.Sound.Run.RunCallN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The direct call at `mono` `&`: the two blocks of the call and `+mono-try-call`

Hoon lines 4735 to 4775 and 8465 to 8500.

```
=^  merged   gen  re
=^  sub-pes  gen  re
=^  merge    gen  (emit ~[merged] [%mov merged pro]~ %hop ~ out)
=^  pro-opt  gen  re
=^  pro-pes  gen  re
=^  opt      gen  (emit ~ ~[(call-op ~ pro-opt)] %hop ~[`pro-opt] merge)
=^  pes      gen  (emit ~ ~[(call-op `sub-pes pro-pes)] %hop ~[`pro-pes] merge)
...
=^  o=@uwoo  gen  (mono-try-call sub-ned call-blocks)
```

At `mono` `&` no call is soft.  The need of the call is one register, `sub-pes`, which receives the product of
the subject part whole.  The blocks of `+mono-try-call` test it cell by cell (`%clq`) against the callee's need
and take it apart into the registers of that need.  When it has every part they go to the block `opt`, which
calls with the arguments, and at the first atom where the need has a cell they go to the block `pes`, which
calls the subject version of the callee with `sub-pes`.  Both hop to the block `merge` WITH the product as an
argument, and `merge` has one parameter.

The run lemmas of the tower so far are for a jump without arguments into a block without parameters, with the
store given by the requests honoured.  The blocks of this file are run in the code of the final state, one
block at a time (`runSoft_stepI`), along a path that ends at an old block (`RunS_enter_at`), and what the path
leaves in registers that nothing reads afterwards is dropped by `RunS_agreeQ`.

Contents: section 1, a path of new blocks that ends at an old block; section 2, the steps of the blocks;
section 3, `+mono-try-call` (`trim`, `MonoExt`, `mono_loop`); section 4, the blocks of the call.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. A path of new blocks that ends at an old block -/

/-- One block of `runSoft` at which the hook does nothing. -/
theorem runSoft_stepI {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {j : Jmp} {b : Blob}
    (hb : HoonMap.get bl j.there = some b) (hX : X.Inert j.there) (st : σ) (m : Regs) (tr : Trace) :
    runSoft O bl X rq scry st m tr j =
      (blockStep O scry b (rq.filter (·.o == j.there)) st m tr j).bind (runCont (runSoft O bl X rq scry)) := by
  rw [runSoft_eq, hb]
  simp only [Option.bind_some]
  rw [stepX_inert hX]

/-- **Entering an old block from the new code is entering it from the old code**, when the requests at it give
the same store on both sides (the second half of `runSoft_viaB`). -/
theorem runSoft_enter {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (t : Nat) (b : Blob)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m2 : Regs) (trace : Trace)
    (hT : fills m2 (rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m2 trace ⟨[], t⟩ = runSoft O bl X rq scry st m trace ⟨[], t⟩ := by
  rw [runSoft_eq, runSoft_eq (bl := bl)]
  dsimp only
  simp only [hb, hb', Option.bind_some]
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

/-- **The end of a path of new blocks at an old block `t`.**  `s'` has the blocks of `s` and new ones.  The run
of `s'` entered at a new block `o` under the requests `S`, when it reaches the old block `t` with the store
`m2`, goes on as the run of `s` from `t` under requests `S2` that give that store. -/
theorem RunS_enter_at {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (o : Nat) (ho : s.g.bo ≤ o)
    (t : Nat) (b : Blob) (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (S S2 E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo)
    (m2 : Regs) (hm2 : fills w.store S2 = some m2) :
    (runSoft w.O (unpM s'.g) (softX w.O gul s' ((S.map (atO o) ++ E) ++ w.frames))
        ((S.map (atO o) ++ E) ++ w.frames) gul w.st m2 w.trace ⟨[], t⟩).map (·.1) =
      RunS (gul := gul) w s ⟨[], t⟩ (S2.map (atO t) ++ E) := by
  have ht : t < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have l1 : labs s (S.map (atO o)) = [] :=
    labs_nil_of (fun q hq => by obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq; exact hok.sofp_none ho)
  have l2 : labs s (S2.map (atO t)) = [] :=
    labs_nil_of (fun q hq => by
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      exact hok.not_label (o := t) (by rw [hb]; rfl))
  have hX : ∀ x, x < s.g.bo → HSame s' s ((S.map (atO o) ++ E) ++ w.frames) ((S2.map (atO t) ++ E) ++ w.frames) x :=
    fun x _ => HSame.of_labs hsoft hsofp hcond (by show labs s _ = labs s _; simp only [labs_append, l1, l2]) x
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htt := unpM_targets hok rank hrank hb
  rw [RunS_eq]
  congr 1
  refine runSoft_enter (fun x => x < s.g.bo ∧ rank x < rank t)
    (fun x hx => hfr x hx.1)
    (fun x hx m => ?_)
    (fun x hx => (hX x hx.1).same _ _)
    (fun x b' hx hb' y hy => by
      have := (unpM_targets hok rank hrank hb').2 y hy
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    (fun x hx st m tr st' m' tr' j' h => by
      have := softX_target hok rank hrankS h
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    t b hb (by rw [hfr t ht]; exact hb) hpar ((hX t ht).same _ _)
    (fun y hy => htt.2 y hy)
    (fun st m tr st' m' tr' j' h => softX_target hok rank hrankS h)
    w.st w.store m2 w.trace ?_
  · have hxt : x ≠ t := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
    have hxo : o ≠ x := fun e => by have := hx.1; omega
    simp only [List.filter_append, filter_atO_ne hxo, filter_atO_ne (Ne.symm hxt)]
  · have hot : o ≠ t := fun e => by omega
    simp only [List.filter_append, filter_atO_self, filter_atO_ne hot, List.nil_append]
    simp only [fills_append, fills_atO, hm2, Option.bind_some]

/-- A request at a block that is no soft label is not pending at any block of a bond. -/
theorem pend_append_none {s : GenSf TM} : ∀ (Q : List Req), (∀ q ∈ Q, HoonMap.get s.sofp q.o = none) →
    ∀ (L : List Req) (j : Nat), pend s (Q ++ L) j = pend s L j
  | [], _, _, _ => rfl
  | q :: Q, h, L, j => by
    rw [List.cons_append, pend_cons_none (h q List.mem_cons_self)]
    exact pend_append_none Q (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) L j

set_option maxHeartbeats 800000 in
/-- **The requests honoured on entry to a block may be replaced by others that give a store that agrees below
`re-gen`** (`RunS_drop_freshN` for two lists): the run reads no register at or above `re-gen`. -/
theorem RunS_agreeQ {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (Q Q' L : List Req) (hQ : ∀ q ∈ Q, q.o = t) (hQ' : ∀ q ∈ Q', q.o = t)
    (hq : FRel s.g.re (fills w.store Q) (fills w.store Q'))
    (hreg : ∀ e ∈ L ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    RunS (gul := gul) w s (jmp0 t) (Q' ++ L) = RunS (gul := gul) w s (jmp0 t) (Q ++ L) := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have hnl : HoonMap.get s.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have hql : ∀ q ∈ Q, HoonMap.get s.sofp q.o = none := fun q h => by rw [hQ q h]; exact hnl
  have hql' : ∀ q ∈ Q', HoonMap.get s.sofp q.o = none := fun q h => by rw [hQ' q h]; exact hnl
  have fQ : ∀ x, x ≠ t → Q.filter (·.o == x) = [] := fun x hx =>
    filter_o_nil (fun q h => by rw [hQ q h]; exact fun e => hx e.symm)
  have fQ' : ∀ x, x ≠ t → Q'.filter (·.o == x) = [] := fun x hx =>
    filter_o_nil (fun q h => by rw [hQ' q h]; exact fun e => hx e.symm)
  have gQ : Q.filter (·.o == t) = Q := List.filter_eq_self.2 (fun q h => by simp [hQ q h])
  have gQ' : Q'.filter (·.o == t) = Q' := List.filter_eq_self.2 (fun q h => by simp [hQ' q h])
  refine RunS_prepX (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun _ _ => rfl) (fun x => ?_) t
    ⟨bt, hbt, hpt⟩ hso w (Q ++ L) (Q' ++ L) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O gul he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk) (fun _ _ _ _ _ _ => trivial) J hJ
    · intro a a' hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a') =
          e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1, List.append_assoc, List.append_assoc, pend_append_none Q hql, pend_append_none Q' hql']
      exact TakenR.refl _ _ _ _
  · intro x hxt hx st tr a a' hA _
    refine entryRel_nil w.O gul st tr _ a' _ ?_
    simp only [List.append_assoc, List.filter_append, fQ x hxt, fQ' x hxt, List.nil_append]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O gul w.st w.trace _ w.store _ ?_
    simp only [List.append_assoc, List.filter_append, gQ, gQ']
    rw [fills_append w.store Q, fills_append w.store Q']
    cases e1 : fills w.store Q <;> cases e2 : fills w.store Q' <;> rw [e1, e2] at hq
    · trivial
    · exact hq.elim
    · exact hq.elim
    · exact FRel.fills _ hq

/-! ## 2. The steps of the blocks -/

/-- The block `[~ ~ %clq r z o]` with no request at it: to `z` on a cell, to `o` on an atom. -/
theorem blockStep_clq (O : Oracle σ) (scry : Noun) (r : Nat) (z o : Jmp) (st : σ) (m : Regs) (tr : Trace) (t : Nat)
    (x : Noun) (hr : read r m = some x) :
    blockStep O scry ⟨[], [], Termin.clq r z o⟩ [] st m tr ⟨[], t⟩ =
      some (.inr (st, m, tr, match x with | Noun.cell _ _ => z | Noun.atom _ => o)) := by
  cases x <;> simp [blockStep, evalPass, evalPassLoop, runOps, finStep, hr]

/-- The block `[~ ~[[%hed r rh] [%tal r rt]] %hop j]` with no request at it, on a cell. -/
theorem blockStep_split (O : Oracle σ) (scry : Noun) (r rh rt : Nat) (j : Jmp) (st : σ) (m : Regs) (tr : Trace)
    (t : Nat) (a b : Noun) (hr : read r m = some (Noun.cell a b)) (hne : r ≠ rh) :
    blockStep O scry ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop j⟩ [] st m tr ⟨[], t⟩ =
      some (.inr (st, HoonMap.put (HoonMap.put m rh (some a)) rt (some b), tr, j)) := by
  have hr2 : read r (HoonMap.put m rh (some a)) = some (Noun.cell a b) := by
    rw [read_put_ne _ _ _ _ hne]; exact hr
  simp [blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, hr, hr2, store]

/-- The block `[~ ~[[%hed r rh] [%tal r rt] [%mov r rn]] %hop j]` with no request at it, on a cell. -/
theorem blockStep_split3 (O : Oracle σ) (scry : Noun) (r rh rt rn : Nat) (j : Jmp) (st : σ) (m : Regs)
    (tr : Trace) (t : Nat) (a b : Noun) (hr : read r m = some (Noun.cell a b)) (hne : r ≠ rh) (hne2 : r ≠ rt) :
    blockStep O scry ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop j⟩ [] st m tr ⟨[], t⟩ =
      some (.inr (st, HoonMap.put (HoonMap.put (HoonMap.put m rh (some a)) rt (some b)) rn
        (some (Noun.cell a b)), tr, j)) := by
  have hr2 : read r (HoonMap.put m rh (some a)) = some (Noun.cell a b) := by
    rw [read_put_ne _ _ _ _ hne]; exact hr
  have hg : HoonMap.get (HoonMap.put (HoonMap.put m rh (some a)) rt (some b)) r = some (some (Noun.cell a b)) := by
    rw [HoonMap.get_put, ite_eq_right hne2, HoonMap.get_put, ite_eq_right hne]
    unfold read at hr
    cases e : HoonMap.get m r with
    | none => rw [e] at hr; cases hr
    | some u =>
      rw [e] at hr
      cases u with
      | none => cases hr
      | some v => cases hr; rfl
  simp [blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, hr, hr2, store, move, hg]

/-- The block `[~ [%mov r rn]~ %hop j]` with no request at it. -/
theorem blockStep_mov (O : Oracle σ) (scry : Noun) (r rn : Nat) (j : Jmp) (st : σ) (m : Regs) (tr : Trace)
    (t : Nat) (x : Noun) (hr : read r m = some x) :
    blockStep O scry ⟨[], [Pole.mov r rn], Termin.hop j⟩ [] st m tr ⟨[], t⟩ =
      some (.inr (st, HoonMap.put m rn (some x), tr, j)) := by
  have hg : HoonMap.get m r = some (some x) := by
    unfold read at hr
    cases e : HoonMap.get m r with
    | none => rw [e] at hr; cases hr
    | some u =>
      rw [e] at hr
      cases u with
      | none => cases hr
      | some v => cases hr; rfl
  simp [blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, move, hg]

/-- A block without parameters entered without arguments: its requests first, then the block from the store
that they leave. -/
theorem blockStep_fills (O : Oracle σ) (scry : Noun) (b : Blob) (hpar : b.par = []) (rqs : List Req) (st : σ)
    (m0 m : Regs) (tr : Trace) (t : Nat) (h : fills m0 rqs = some m) :
    blockStep O scry b rqs st m0 tr ⟨[], t⟩ = blockStep O scry b [] st m tr ⟨[], t⟩ := by
  have h' : rqs.foldlM fillReq m0 = some m := h
  simp [blockStep, hpar, evalPass, evalPassLoop, h']

/-! ## 3. `+mono-try-call` -/

/-- **The part of a need that `+mono-try-call` has put into registers** when it has taken the noun `x` apart as
far as it goes: the whole need when `x` has every part, and else the need up to the first atom where the need
has a cell, in the order of the blocks (head before tail). -/
def trim : Need → Noun → Need
  | Need.pair h t, Noun.cell a b => Need.pair (trim h a) (if fits h a then trim t b else Need.none)
  | Need.pair _ _, Noun.atom _ => Need.none
  | Need.both r h t, Noun.cell a b => Need.both r (trim h a) (if fits h a then trim t b else Need.none)
  | Need.both _ _ _, Noun.atom _ => Need.none
  | n, _ => n

theorem trim_fits : ∀ (n : Need) (x : Noun), fits n x = true → trim n x = n
  | Need.none, _, _ => by simp [trim]
  | Need.this _, _, _ => by simp [trim]
  | Need.lax _ _ _ _, _, _ => by simp [trim]
  | Need.pair h t, Noun.cell a b, hf => by
    have hf' : fits h a = true ∧ fits t b = true := by simpa [fits] using hf
    simp [trim, hf'.1, trim_fits h a hf'.1, trim_fits t b hf'.2]
  | Need.pair _ _, Noun.atom _, hf => by simp [fits] at hf
  | Need.both r h t, Noun.cell a b, hf => by
    have hf' : fits h a = true ∧ fits t b = true := by simpa [fits] using hf
    simp [trim, hf'.1, trim_fits h a hf'.1, trim_fits t b hf'.2]
  | Need.both _ _ _, Noun.atom _, hf => by simp [fits] at hf

theorem fits_trim : ∀ (n : Need) (x : Noun), fits (trim n x) x = true
  | Need.none, _ => by simp [trim, fits]
  | Need.this _, _ => by simp [trim, fits]
  | Need.lax _ _ _ _, _ => by simp [trim, fits]
  | Need.pair h t, Noun.cell a b => by
    by_cases hf : fits h a = true
    · simp [trim, fits, hf, fits_trim h a, fits_trim t b]
    · simp [trim, fits, hf, fits_trim h a]
  | Need.pair _ _, Noun.atom _ => by simp [trim, fits]
  | Need.both r h t, Noun.cell a b => by
    by_cases hf : fits h a = true
    · simp [trim, fits, hf, fits_trim h a, fits_trim t b]
    · simp [trim, fits, hf, fits_trim h a]
  | Need.both _ _ _, Noun.atom _ => by simp [trim, fits]

theorem trim_regs : ∀ (n : Need) (x : Noun), ∀ k ∈ flattenNeed (trim n x), k ∈ flattenNeed n
  | Need.none, _, k, hk => by simpa [trim] using hk
  | Need.this _, _, k, hk => by simpa [trim] using hk
  | Need.lax _ _ _ _, _, k, hk => by simpa [trim] using hk
  | Need.pair h t, Noun.cell a b, k, hk => by
    by_cases hf : fits h a = true
    · simp only [trim, hf, ite_true, flattenNeed, List.mem_append] at hk ⊢
      rcases hk with hk | hk
      · exact Or.inl (trim_regs h a k hk)
      · exact Or.inr (trim_regs t b k hk)
    · simp only [trim, hf, flattenNeed, List.mem_append] at hk ⊢
      rcases hk with hk | hk
      · exact Or.inl (trim_regs h a k hk)
      · simp [flattenNeed] at hk
  | Need.pair _ _, Noun.atom _, k, hk => by simp [trim, flattenNeed] at hk
  | Need.both r h t, Noun.cell a b, k, hk => by
    by_cases hf : fits h a = true
    · simp only [trim, hf, ite_true, flattenNeed, List.mem_cons, List.mem_append] at hk ⊢
      rcases hk with hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl (trim_regs h a k hk))
      · exact Or.inr (Or.inr (trim_regs t b k hk))
    · simp only [trim, hf, flattenNeed, List.mem_cons, List.mem_append] at hk ⊢
      rcases hk with hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl (trim_regs h a k hk))
      · simp [flattenNeed] at hk
  | Need.both _ _ _, Noun.atom _, k, hk => by simp [trim, flattenNeed] at hk

/-- A need filled on a store that agrees below `N` with another, on which it can be filled. -/
theorem fillNeed_agree_some {N : Nat} (f : Form) (n : Need) (v : Noun) {m m' a' : Regs} (h : Agree N m m')
    (h' : fillNeed f n v m' = some a') : ∃ a, fillNeed f n v m = some a ∧ Agree N a a' := by
  have := fillNeed_agree f n v m m' h
  rw [h'] at this
  cases e : fillNeed f n v m with
  | none => rw [e] at this; exact this.elim
  | some a => rw [e] at this; exact ⟨a, rfl, this⟩

/-- **The state after blocks were emitted and registers made, with no soft call opened and no proxy made**:
well formed, and nothing old is changed. -/
structure MonoExt (s s' : GenSf TM) : Prop where
  ok : StOK s'
  bo_le : s.g.bo ≤ s'.g.bo
  re_le : s.g.re ≤ s'.g.re
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  cond : s'.g.cond = s.g.cond
  tags : s'.g.tags = s.g.tags
  frame : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o

theorem MonoExt.refl {s : GenSf TM} (h : StOK s) : MonoExt s s :=
  ⟨h, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem MonoExt.trans {s s' s'' : GenSf TM} (h1 : MonoExt s s') (h2 : MonoExt s' s'') : MonoExt s s'' :=
  ⟨h2.ok, Nat.le_trans h1.bo_le h2.bo_le, Nat.le_trans h1.re_le h2.re_le, h2.soft.trans h1.soft,
    h2.sofp.trans h1.sofp, h2.cond.trans h1.cond, h2.tags.trans h1.tags,
    fun o ho => (h2.frame o (Nat.lt_of_lt_of_le ho h1.bo_le)).trans (h1.frame o ho)⟩

theorem MonoExt.re {s : GenSf TM} (h : StOK s) : MonoExt s (reS s) :=
  ⟨StOK_re h, Nat.le_refl _, Nat.le_succ _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A block at or above `bo-gen` is no block of a bond. -/
theorem soft_none_of_ge {s : GenSf TM} (h : StOK s) {o : Nat} (ho : s.g.bo ≤ o) : HoonMap.get s.soft o = none := by
  cases e : HoonMap.get s.soft o with
  | none => rfl
  | some c => exact absurd (h.w.key_lt e) (Nat.not_lt.mpr ho)

/-- `MonoExt.emit` with other soft calls open: the targets of the block are no blocks of a bond. -/
theorem MonoExt.emit' {s : GenSf TM} (h : StOK s) (b : Blob) (hnb : ∀ t ∈ finTargets b.fin, HoonMap.get s.soft t = none)
    (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo) (hd : ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re) : MonoExt s (emitS s b) :=
  ⟨StOK_emit h b hb hd hu hnb, Nat.le_succ _, Nat.le_refl _, rfl, rfl, rfl, rfl, fun o ho => by
    rw [get_unpM_emitS]
    show (if o = s.g.bo then _ else _) = _
    rw [ite_eq_right (Nat.ne_of_lt ho)]⟩

theorem MonoExt.emit {s : GenSf TM} (h : StOK s) (hsn : ∀ t, HoonMap.get s.soft t = none) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (hd : ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re) : MonoExt s (emitS s b) :=
  ⟨StOK_emit h b hb hd hu (fun t _ => hsn t), Nat.le_succ _, Nat.le_refl _, rfl, rfl, rfl, rfl, fun o ho => by
    rw [get_unpM_emitS]
    show (if o = s.g.bo then _ else _) = _
    rw [ite_eq_right (Nat.ne_of_lt ho)]⟩

/-- The two halves of a cell, after the block that took it apart: the blocks of the head, then those of the
tail.  The laws of the two halves are premises (`Hh`, `Ht`); `mB` is the store that the need is filled on in
the statement, `m1` the store of the run, which has the two halves in the registers `rh` and `rt` besides. -/
theorem mono_seq {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req}
    {h t : Need} {N Nh Nt rh rt oh ot o fail : Nat} (hNh : N ≤ Nh) (hNt : N ≤ Nt) (hrt : rt < Nh)
    (hrth : rt ∉ flattenNeed h)
    (Hh : ∀ (st : σ) (m : Regs) (tr : Trace) (x : Noun), read rh m = some x →
      ∃ m' mF, runSoft O bl X rq scry st m tr ⟨[], oh⟩ =
          runSoft O bl X rq scry st m' tr ⟨[], if fits h x = true then ot else fail⟩ ∧
        fillNeed whole (trim h x) x m = some mF ∧ Agree Nh mF m')
    (Ht : ∀ (st : σ) (m : Regs) (tr : Trace) (x : Noun), read rt m = some x →
      ∃ m' mF, runSoft O bl X rq scry st m tr ⟨[], ot⟩ =
          runSoft O bl X rq scry st m' tr ⟨[], if fits t x = true then o else fail⟩ ∧
        fillNeed whole (trim t x) x m = some mF ∧ Agree Nt mF m')
    (st : σ) (mB m1 : Regs) (tr : Trace) (a b : Noun) (hA : Agree N mB m1)
    (hra : read rh m1 = some a) (hrb : read rt m1 = some b) :
    ∃ m' mF, runSoft O bl X rq scry st m1 tr ⟨[], oh⟩ =
        runSoft O bl X rq scry st m' tr ⟨[], if (fits h a && fits t b) = true then o else fail⟩ ∧
      (fillNeed whole (trim h a) a mB).bind
        (fillNeed whole (if fits h a = true then trim t b else Need.none) b) = some mF ∧ Agree N mF m' := by
  obtain ⟨m2, mFh, e1, f1, A1⟩ := Hh st m1 tr a hra
  obtain ⟨mF0, f0, A0⟩ := fillNeed_agree_some whole (trim h a) a hA f1
  have A02 : Agree N mF0 m2 := Agree.trans A0 (A1.le hNh)
  by_cases hf : fits h a = true
  · rw [hf, ite_eq_left rfl] at e1
    have hrb2 : read rt m2 = some b := by
      rw [read_agree A1 hrt, read_congr (fillNeed_get whole (trim h a) a m1 mFh f1 rt
        (fun hk => hrth (trim_regs h a rt hk)))]
      exact hrb
    obtain ⟨m3, mFt, e2, f2, A2⟩ := Ht st m2 tr b hrb2
    obtain ⟨mF1, f3, A3⟩ := fillNeed_agree_some whole (trim t b) b A02 f2
    refine ⟨m3, mF1, ?_, ?_, Agree.trans A3 (A2.le hNt)⟩
    · rw [e1, e2, hf, Bool.true_and]
    · rw [f0, hf, ite_eq_left rfl]
      exact f3
  · have hf' : fits h a = false := by simpa using hf
    rw [hf', ite_eq_right (by decide)] at e1
    refine ⟨m2, mF0, ?_, ?_, A02⟩
    · rw [e1, hf', Bool.false_and, ite_eq_right (by decide)]
    · rw [f0, hf', ite_eq_right (by decide)]
      rfl

/-- A hop block of non-proxy registers in the open code of the state that has just emitted it. -/
theorem get_unpM_emit_self (s : GenSf TM) (b : Blob) (h : renBlob (unproxy s.g.cond) b = b) :
    HoonMap.get (unpM (emitS s b).g) s.g.bo = some b := by
  rw [get_unpM_emitS]
  show (if s.g.bo = s.g.bo then some (renBlob (unproxy s.g.cond) b) else _) = _
  rw [ite_eq_left rfl, h]

/-- A block in the open code of the state that has just emitted it: its registers read through `cond.gen`. -/
theorem get_unpM_emit_self' (s : GenSf TM) (b b' : Blob) (h : renBlob (unproxy s.g.cond) b = b') :
    HoonMap.get (unpM (emitS s b).g) s.g.bo = some b' := by
  rw [get_unpM_emitS]
  show (if s.g.bo = s.g.bo then some (renBlob (unproxy s.g.cond) b) else _) = _
  rw [ite_eq_left rfl, h]

theorem get_unpM_emit_old (s : GenSf TM) (b : Blob) {o : Nat} (h : o < s.g.bo) :
    HoonMap.get (unpM (emitS s b).g) o = HoonMap.get (unpM s.g) o := by
  rw [get_unpM_emitS]
  show (if o = s.g.bo then _ else _) = _
  rw [ite_eq_right (Nat.ne_of_lt h)]

/-! ### Induction along `+mono-try-call`

`mono_ind`: a property `P ned r o s o' s'` of the calls `(mono-try-call ned o [r fail])` from `s` to `s'` with the
result `o'` holds when it holds for `%none`, for one register, and for a cell from its two halves.  A pair and a
`%both` are one case (`cellNeed`), and what every such proof needs of the fresh registers and labels is `MonoStep`. -/

/-- What a call of the loop needs of its state. -/
structure MonoPre (fail : Nat) (ned : Need) (r o : Nat) (s : GenSf TM) : Prop where
  ok : StOK s
  sn : HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none
  r_lt : r < s.g.re
  reg : ∀ k ∈ flattenNeed ned, k < s.g.re
  cn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none
  o_lt : o < s.g.bo
  fail_lt : fail < s.g.bo

/-- A pair, or with a register the `%both` of it. -/
@[reducible] def cellNeed (rm : Option Nat) (h t : Need) : Need :=
  match rm with
  | none => Need.pair h t
  | some rn => Need.both rn h t

/-- The body of the block that takes a cell apart. -/
@[reducible] def cellOps (r re : Nat) (rm : Option Nat) : List Pole :=
  match rm with
  | none => [Pole.hed r (re + 1), Pole.tal r re]
  | some rn => [Pole.hed r (re + 1), Pole.tal r re, Pole.mov r rn]

/-- The block that takes the cell apart is emitted at `bo-gen`, the test for a cell after it. -/
@[reducible] def cellS (sH : GenSf TM) (r re : Nat) (rm : Option Nat) (oh : Nat) : GenSf TM :=
  emitS sH ⟨[], cellOps r re rm, Termin.hop (jmp0 oh)⟩
@[reducible] def cellEnd (sH : GenSf TM) (r re : Nat) (rm : Option Nat) (oh fail : Nat) : GenSf TM :=
  emitS (cellS sH r re rm oh) ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩

/-- The result of a call: the block given, when the need is `%none`, or a new block without parameters. -/
def MonoRes (ned : Need) (o : Nat) (s : GenSf TM) (o' : Nat) (s' : GenSf TM) : Prop :=
  (o' = o ∧ ned = Need.none) ∨
    (s.g.bo ≤ o' ∧ o' < s'.g.bo ∧ ∃ b, HoonMap.get (unpM s'.g) o' = some b ∧ b.par = [])

/-- The facts at a cell: the tail is taken from `s` with two new registers to `sT`, the head from there to `sH`. -/
structure MonoStep (fail : Nat) (rm : Option Nat) (h t : Need) (r o : Nat) (s : GenSf TM) (ot : Nat) (sT : GenSf TM)
    (oh : Nat) (sH : GenSf TM) : Prop where
  pre : MonoPre fail (cellNeed rm h t) r o s
  ne : ∀ rn, rm = some rn → r ≠ rn
  preT : MonoPre fail t s.g.re o (reS (reS s))
  runT : liftS (monoTryLoop fail t s.g.re o) (reS (reS s)) = some (ot, sT)
  XT : MonoExt (reS (reS s)) sT
  DT : MonoRes t o (reS (reS s)) ot sT
  preH : MonoPre fail h (s.g.re + 1) ot sT
  runH : liftS (monoTryLoop fail h (s.g.re + 1) ot) sT = some (oh, sH)
  XH : MonoExt sT sH
  DH : MonoRes h ot sT oh sH
  oh_lt : oh < sH.g.bo
  cH : sH.g.cond = s.g.cond
  XS : MonoExt sH (cellS sH r s.g.re rm oh)
  XC : MonoExt (cellS sH r s.g.re rm oh) (cellEnd sH r s.g.re rm oh fail)
  rh_lt : ∀ k ∈ flattenNeed h, k < s.g.re
  rt_lt : ∀ k ∈ flattenNeed t, k < s.g.re
  re_le : s.g.re + 2 ≤ sT.g.re
  re_le' : sT.g.re ≤ sH.g.re
  bo_le : s.g.bo ≤ sT.g.bo
  bo_le' : sT.g.bo ≤ sH.g.bo

theorem MonoRes.lt {ned : Need} {o o' : Nat} {s s' : GenSf TM} (D : MonoRes ned o s o' s') (ho : o < s.g.bo)
    (X : MonoExt s s') : o' < s'.g.bo := by
  rcases D with ⟨e, _⟩ | ⟨_, h, _⟩
  · have := X.bo_le; omega
  · exact h

theorem MonoRes.soft {ned : Need} {o o' : Nat} {s s' : GenSf TM} (D : MonoRes ned o s o' s') (hok : StOK s)
    (ho : HoonMap.get s.soft o = none) (X : MonoExt s s') : HoonMap.get s'.soft o' = none := by
  rw [X.soft]
  rcases D with ⟨e, _⟩ | ⟨h, _⟩
  · rw [e]; exact ho
  · exact soft_none_of_ge hok h

theorem mono_ind_ext {fail : Nat} {P : Need → Nat → Nat → GenSf TM → Nat → GenSf TM → Prop}
    (hnone : ∀ r o s, MonoPre fail Need.none r o s → P Need.none r o s o s)
    (hthis : ∀ rn r o s, MonoPre fail (Need.this rn) r o s → r ≠ rn →
      P (Need.this rn) r o s s.g.bo (emitS s ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩))
    (hcell : ∀ rm h t r o s ot sT oh sH, MonoStep fail rm h t r o s ot sT oh sH →
      P t s.g.re o (reS (reS s)) ot sT → P h (s.g.re + 1) ot sT oh sH →
      P (cellNeed rm h t) r o s (sH.g.bo + 1) (cellEnd sH r s.g.re rm oh fail)) :
    ∀ (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat),
      liftS (monoTryLoop fail ned r o) s = some (o', s') → MonoPre fail ned r o s →
      P ned r o s o' s' ∧ MonoExt s s' ∧ MonoRes ned o s o' s' := by
  have cell : ∀ (rm : Option Nat) (h t : Need) (r o : Nat) (s s' : GenSf TM) (o' ot : Nat) (sT : GenSf TM) (oh : Nat)
      (sH : GenSf TM), MonoPre fail (cellNeed rm h t) r o s → (∀ rn, rm = some rn → r ≠ rn) →
      liftS (monoTryLoop fail t s.g.re o) (reS (reS s)) = some (ot, sT) →
      liftS (monoTryLoop fail h (s.g.re + 1) ot) sT = some (oh, sH) →
      (MonoPre fail t s.g.re o (reS (reS s)) → P t s.g.re o (reS (reS s)) ot sT ∧ MonoExt (reS (reS s)) sT ∧
        MonoRes t o (reS (reS s)) ot sT) →
      (MonoPre fail h (s.g.re + 1) ot sT → P h (s.g.re + 1) ot sT oh sH ∧ MonoExt sT sH ∧ MonoRes h ot sT oh sH) →
      liftS (emit ⟨[], cellOps r s.g.re rm, Termin.hop (jmp0 oh)⟩ >>= fun os =>
        emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩) sH = some (o', s') →
      P (cellNeed rm h t) r o s o' s' ∧ MonoExt s s' ∧ MonoRes (cellNeed rm h t) o s o' s' := by
    intro rm h t r o s s' o' ot sT oh sH hp hne rT rH iT iH hrun
    have mh : ∀ k ∈ flattenNeed h, k ∈ flattenNeed (cellNeed rm h t) := by
      intro k hk; cases rm <;> simp [flattenNeed, hk]
    have mt : ∀ k ∈ flattenNeed t, k ∈ flattenNeed (cellNeed rm h t) := by
      intro k hk; cases rm <;> simp [flattenNeed, hk]
    have hrh := fun k hk => hp.reg k (mh k hk)
    have hrt := fun k hk => hp.reg k (mt k hk)
    have hr := hp.r_lt
    have ho := hp.o_lt
    have hfl := hp.fail_lt
    have eB : (reS (reS s)).g.re = s.g.re + 2 := rfl
    have pT : MonoPre fail t s.g.re o (reS (reS s)) :=
      ⟨StOK_re (StOK_re hp.ok), hp.sn, by rw [eB]; omega, fun k hk => by rw [eB]; have := hrt k hk; omega,
        fun k hk => hp.cn k (mt k hk), ho, hfl⟩
    obtain ⟨PT, XT, DT⟩ := iT pT
    have hreT : s.g.re + 2 ≤ sT.g.re := XT.re_le
    have hboT : s.g.bo ≤ sT.g.bo := XT.bo_le
    have hcT : sT.g.cond = s.g.cond := XT.cond
    have hsfT : HoonMap.get sT.soft fail = none := by rw [XT.soft]; exact hp.sn.2
    have pH : MonoPre fail h (s.g.re + 1) ot sT :=
      ⟨XT.ok, ⟨DT.soft pT.ok pT.sn.1 XT, hsfT⟩, by omega, fun k hk => by have := hrh k hk; omega,
        fun k hk => by rw [hcT]; exact hp.cn k (mh k hk), DT.lt ho XT, by omega⟩
    obtain ⟨PH, XH, DH⟩ := iH pH
    have hreH : sT.g.re ≤ sH.g.re := XH.re_le
    have hboH : sT.g.bo ≤ sH.g.bo := XH.bo_le
    have hoh : oh < sH.g.bo := DH.lt pH.o_lt XH
    have hsoh := DH.soft pH.ok pH.sn.1 XH
    have XS : MonoExt sH (cellS sH r s.g.re rm oh) := MonoExt.emit' XH.ok _
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsoh)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by
        intro x hx
        cases rm with
        | none => simp [Opt.blockDefs, Opt.aliasDst] at hx; omega
        | some rn =>
          have := hp.reg rn (by simp [flattenNeed])
          simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
      (by
        intro x hx
        cases rm with
        | none => simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega
        | some rn =>
          have := hp.reg rn (by simp [flattenNeed])
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega)
    have XC : MonoExt (cellS sH r s.g.re rm oh) (cellEnd sH r s.g.re rm oh fail) := MonoExt.emit' XS.ok _
      (by
        intro t ht
        simp [finTargets, jmp0] at ht
        rcases ht with e | e
        · rw [e]; exact soft_none_of_ge XH.ok (Nat.le_refl _)
        · rw [e]; show HoonMap.get sH.soft fail = none; rw [XH.soft]; exact hsfT)
      (by
        intro t ht
        simp [finTargets, jmp0] at ht
        show t < sH.g.bo + 1
        omega)
      (by intro x hx; simp [Opt.blockDefs] at hx)
      (by
        intro x hx
        simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        show x < sH.g.re
        omega)
    obtain ⟨os, sO, he, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq sH _ XH.ok.nodrop).symm.trans he
    cases (emit_eq _ _ XS.ok.nodrop).symm.trans hrun
    refine ⟨hcell rm h t r o s ot sT oh sH ⟨hp, hne, pT, rT, XT, DT, pH, rH, XH, DH, hoh, XH.cond.trans hcT, XS, XC, hrh, hrt,
        hreT, hreH, hboT, hboH⟩ PT PH,
      (MonoExt.re hp.ok).trans ((MonoExt.re (StOK_re hp.ok)).trans (XT.trans (XH.trans (XS.trans XC)))),
      Or.inr ⟨by show s.g.bo ≤ sH.g.bo + 1; omega, Nat.lt_succ_self _, _, get_unpM_emit_self' _ _ _ rfl, rfl⟩⟩
  intro ned
  induction ned with
  | none =>
    intro r o s s' o' hrun hp
    have h' : some (o, s) = some (o', s') := hrun
    cases h'
    exact ⟨hnone r o s hp, MonoExt.refl hp.ok, Or.inl ⟨rfl, rfl⟩⟩
  | lax _ _ _ _ =>
    intro r o s s' o' hrun _
    simp [monoTryLoop, liftS, crashM] at hrun
  | this rn =>
    intro r o s s' o' hrun hp
    by_cases hrn : r = rn
    · simp [monoTryLoop, hrn, liftS, crashM] at hrun
    have hrun' : liftS (emit ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩) s = some (o', s') := by
      simpa [monoTryLoop, hrn] using hrun
    cases (emit_eq s _ hp.ok.nodrop).symm.trans hrun'
    have h1 := hp.reg rn (by simp [flattenNeed])
    have h2 := hp.r_lt
    have h3 := hp.o_lt
    exact ⟨hthis rn r o s hp hrn, MonoExt.emit' hp.ok _
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hp.sn.1)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega),
      Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _, _, get_unpM_emit_self' _ _ _ rfl, rfl⟩⟩
  | pair h t ih iht =>
    intro r o s s' o' hrun hp
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (re_eq s).symm.trans h1
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (re_eq (reS s)).symm.trans h2
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    exact cell none h t r o s s' o' ot sT oh sH hp (by simp) hlt hlh (iht _ _ _ _ _ hlt) (ih _ _ _ _ _ hlh) hrun
  | both rn h t ih iht =>
    intro r o s s' o' hrun hp
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (re_eq s).symm.trans h1
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (re_eq (reS s)).symm.trans h2
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    by_cases hrn : r = rn
    · simp [hrn, liftS, crashM] at hrun
    rw [ite_eq_right hrn] at hrun
    exact cell (some rn) h t r o s s' o' ot sT oh sH hp (by simpa using hrn) hlt hlh
      (iht _ _ _ _ _ hlt) (ih _ _ _ _ _ hlh) hrun

/-- **Induction along `+mono-try-call`.** -/
theorem mono_ind {fail : Nat} (P : Need → Nat → Nat → GenSf TM → Nat → GenSf TM → Prop)
    (hnone : ∀ r o s, MonoPre fail Need.none r o s → P Need.none r o s o s)
    (hthis : ∀ rn r o s, MonoPre fail (Need.this rn) r o s → r ≠ rn →
      P (Need.this rn) r o s s.g.bo (emitS s ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩))
    (hcell : ∀ rm h t r o s ot sT oh sH, MonoStep fail rm h t r o s ot sT oh sH →
      P t s.g.re o (reS (reS s)) ot sT → P h (s.g.re + 1) ot sT oh sH →
      P (cellNeed rm h t) r o s (sH.g.bo + 1) (cellEnd sH r s.g.re rm oh fail))
    {ned : Need} {r o : Nat} {s s' : GenSf TM} {o' : Nat}
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hp : MonoPre fail ned r o s) : P ned r o s o' s' :=
  (mono_ind_ext hnone hthis hcell ned r o s s' o' hrun hp).1

theorem cellNeed_left {rm : Option Nat} {h t : Need} {k : Nat} (hk : k ∈ flattenNeed h) :
    k ∈ flattenNeed (cellNeed rm h t) := by cases rm <;> simp [flattenNeed, hk]
theorem cellNeed_right {rm : Option Nat} {h t : Need} {k : Nat} (hk : k ∈ flattenNeed t) :
    k ∈ flattenNeed (cellNeed rm h t) := by cases rm <;> simp [flattenNeed, hk]
theorem cellNeed_mid {rn : Nat} {rm : Option Nat} {h t : Need} (e : rm = some rn) :
    rn ∈ flattenNeed (cellNeed rm h t) := by subst e; simp [flattenNeed]

section
variable {fail : Nat} {rm : Option Nat} {h t : Need} {r o ot oh : Nat} {s sT sH : GenSf TM}

/-- The new registers of a cell are no proxies. -/
theorem MonoStep.c0 (S : MonoStep fail rm h t r o s ot sT oh sH) : HoonMap.get s.g.cond s.g.re = none :=
  cond_none_of_ge S.pre.ok (Nat.le_refl _)
theorem MonoStep.c1 (S : MonoStep fail rm h t r o s ot sT oh sH) : HoonMap.get s.g.cond (s.g.re + 1) = none :=
  cond_none_of_ge S.pre.ok (Nat.le_succ _)

/-- A register that the blocks of a cell write: a new one, or the one of the `%both`. -/
theorem cellOps_dst {re : Nat} {rm : Option Nat} {q : Pole} {d : Nat} (hq : q ∈ cellOps r re rm)
    (hd : Opt.aliasDst q = some d) : d = re + 1 ∨ d = re ∨ rm = some d := by
  cases rm <;> simp at hq
  · rcases hq with rfl | rfl <;> simp [Opt.aliasDst] at hd <;> omega
  · rcases hq with rfl | rfl | rfl <;> simp [Opt.aliasDst] at hd <;> simp <;> omega

theorem MonoStep.dst_ne (S : MonoStep fail rm h t r o s ot sT oh sH) :
    ∀ q ∈ cellOps r s.g.re rm, Opt.aliasDst q ≠ some r := by
  intro q hq e
  have := S.pre.r_lt
  rcases cellOps_dst hq e with e | e | e
  · omega
  · omega
  · exact S.ne r e rfl

theorem MonoStep.bodyAt (S : MonoStep fail rm h t r o s ot sT oh sH) : MonoBodyAt r (cellOps r s.g.re rm) := by
  have := S.pre.r_lt
  cases rm with
  | none => exact monoBodyAt_two r _ _ (by omega) (by omega) (by omega)
  | some rn => exact monoBodyAt_three r _ _ rn (by omega) (by omega) (by omega) (S.ne rn rfl).symm

/-- A register that the blocks of a cell write, read through the proxies, is itself. -/
theorem MonoStep.unp (S : MonoStep fail rm h t r o s ot sT oh sH) {y : Nat}
    (hy : y = s.g.re + 1 ∨ y = s.g.re ∨ rm = some y) : HoonMap.get s.g.cond y = none := by
  rcases hy with rfl | rfl | e
  · exact S.c1
  · exact S.c0
  · exact S.pre.cn y (cellNeed_mid e)

/-- It is no old register but one of the need. -/
theorem MonoStep.unp_ne (S : MonoStep fail rm h t r o s ot sT oh sH) {x y : Nat} (hx : x < s.g.re)
    (hxn : x ∉ flattenNeed (cellNeed rm h t)) (hy : y = s.g.re + 1 ∨ y = s.g.re ∨ rm = some y) :
    unproxy s.g.cond y ≠ x := by
  rw [unproxy_fix (S.unp hy)]
  rintro rfl
  rcases hy with e | e | e
  · omega
  · omega
  · exact hxn (cellNeed_mid e)
end

/-- The block that takes the cell apart, as the open code reads it. -/
theorem MonoStep.blkS {fail : Nat} {rm : Option Nat} {h t : Need} {r o ot oh : Nat} {s sT sH : GenSf TM}
    (S : MonoStep fail rm h t r o s ot sT oh sH) : HoonMap.get (unpM (cellS sH r s.g.re rm oh).g) sH.g.bo =
      some ⟨[], cellOps (unproxy s.g.cond r) s.g.re rm, Termin.hop ⟨[], oh⟩⟩ :=
  get_unpM_emit_self' sH _ _ (by
    rw [S.cH]
    cases rm with
    | none => simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, unproxy_fix S.c0, unproxy_fix S.c1]
    | some rn => simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, unproxy_fix S.c0, unproxy_fix S.c1,
        unproxy_fix (S.unp (y := rn) (Or.inr (Or.inr rfl)))])

/-- The test for a cell, as the open code reads it. -/
theorem MonoStep.blkC {fail : Nat} {rm : Option Nat} {h t : Need} {r o ot oh : Nat} {s sT sH : GenSf TM}
    (S : MonoStep fail rm h t r o s ot sT oh sH) :
    HoonMap.get (unpM (cellEnd sH r s.g.re rm oh fail).g) (sH.g.bo + 1) =
      some ⟨[], [], Termin.clq (unproxy s.g.cond r) ⟨[], sH.g.bo⟩ ⟨[], fail⟩⟩ :=
  get_unpM_emit_self' (cellS sH r s.g.re rm oh) _ _ (by
    simp only [renBlob, renFin, renJmp, jmp0, List.map]
    rw [show (cellS sH r s.g.re rm oh).g.cond = sH.g.cond from rfl, S.cH])

/-- **The law of `+mono-try-call`**.  `(mono-try-call ned opt [r fail])` from the state `s` gives the state `s'` and
the block `o'`.  Nothing old is changed (`MonoExt`).  `o'` is a new block without parameters, or it is `o` when the
need is `%none`.  And in any code `bl` that has the new blocks, with no hook and no request at them but at `o'`: the
run from `o'`, with the noun `x` in the register `r` once the requests at `o'` are honoured, is the run from `o` when
`x` has every part of the need, and from `fail` otherwise, with a store `m'` that agrees below `re-gen` of `s` with
the need filled as far as the blocks went (`trim`).

The general form: other soft calls may be open, only `o` and `fail` are no blocks of a bond; and `r` may be a proxy:
the blocks of the open code read `unproxy cond r`, so that is where `x` is. -/
theorem mono_loopU (fail : Nat) (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat)
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hok : StOK s)
    (hsn : HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none) (hr : r < s.g.re)
    (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re) (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none)
    (ho : o < s.g.bo) (hfl : fail < s.g.bo) :
    (MonoExt s s' ∧ Jmps s s' (fun t => t = o ∨ t = fail)) ∧
    ((o' = o ∧ ned = Need.none) ∨
      (s.g.bo ≤ o' ∧ o' < s'.g.bo ∧ ∃ b, HoonMap.get (unpM s'.g) o' = some b ∧ b.par = [])) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        (y ≠ o' → rq.filter (·.o == y) = [])) →
      ∀ (st : σ) (m0 m : Regs) (tr : Trace) (x : Noun),
        (o' = o → m0 = m) → (o' ≠ o → fills m0 (rq.filter (·.o == o')) = some m) → read (unproxy s.g.cond r) m = some x →
        ∃ m' mF, runSoft O bl X rq scry st m0 tr ⟨[], o'⟩ =
            runSoft O bl X rq scry st m' tr ⟨[], if fits ned x = true then o else fail⟩ ∧
          fillNeed whole (trim ned x) x m = some mF ∧ Agree s.g.re mF m' := by
  refine (fun k => ⟨⟨k.2.1, k.1.1⟩, k.2.2, k.1.2⟩ : _ ∧ _ → _) (mono_ind_ext (P := fun ned r o s o' s' => Jmps s s' (fun t => t = o ∨ t = fail) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        (y ≠ o' → rq.filter (·.o == y) = [])) →
      ∀ (st : σ) (m0 m : Regs) (tr : Trace) (x : Noun),
        (o' = o → m0 = m) → (o' ≠ o → fills m0 (rq.filter (·.o == o')) = some m) → read (unproxy s.g.cond r) m = some x →
        ∃ m' mF, runSoft O bl X rq scry st m0 tr ⟨[], o'⟩ =
            runSoft O bl X rq scry st m' tr ⟨[], if fits ned x = true then o else fail⟩ ∧
          fillNeed whole (trim ned x) x m = some mF ∧ Agree s.g.re mF m')
    ?_ ?_ ?_ ned r o s s' o' hrun ⟨hok, hsn, hr, hreg, hcn, ho, hfl⟩)
  · intro r o s _
    refine ⟨Jmps.refl _ _, fun O scry bl X rq _ st m0 m tr x h0 _ _ =>
      ⟨m0, m, by simp [fits], by simp [trim, fillNeed], ?_⟩⟩
    rw [h0 rfl]
    exact Agree.refl _ _
  · intro rn r o s hp _
    refine ⟨Jmps.emit _ _ (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr (Or.inl ht)), ?_⟩
    intro σ O scry bl X rq H st m0 m tr x _ h1 hx
    obtain ⟨hb, hI, _⟩ := H s.g.bo (Nat.le_refl _) (Nat.lt_succ_self _)
    rw [get_unpM_emit_self' s _ ⟨[], [Pole.mov (unproxy s.g.cond r) rn], Termin.hop ⟨[], o⟩⟩ (by
      simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map,
        unproxy_fix (hp.cn rn (by simp [flattenNeed]))])] at hb
    refine ⟨HoonMap.put m rn (some x), HoonMap.put m rn (some x), ?_, by simp [trim, fillNeed], Agree.refl _ _⟩
    rw [runSoft_stepI (j := ⟨[], s.g.bo⟩) hb hI, blockStep_fills _ _ _ rfl _ _ _ _ _ _ (h1 (Nat.ne_of_gt hp.o_lt)),
      blockStep_mov _ _ _ _ _ _ _ _ _ _ hx]
    simp [runCont, fits, jmp0]
  · intro rm h t r o s ot sT oh sH S ⟨Jt, Pt⟩ ⟨Jh, Ph⟩
    have eBo : (reS (reS s)).g.bo = s.g.bo := rfl
    have hur : unproxy s.g.cond r < s.g.re := unproxy_lt' S.pre.ok S.pre.r_lt
    have := S.bo_le; have := S.bo_le'; have := S.re_le; have := S.re_le'; have := S.pre.o_lt; have := S.pre.fail_lt
    have hoh := S.oh_lt
    have hot := S.preH.o_lt
    refine ⟨fun x hx hnT hj => ?_, ?_⟩
    · have hxot : x ≠ ot := by
        rcases S.DT with ⟨e, _⟩ | ⟨h', _, _⟩
        · intro e'; exact hnT (Or.inl (e'.trans e))
        · have h'' : s.g.bo ≤ ot := h'
          omega
      have j2 : NoJmp sH x := Jh x (by omega) (fun h' => h'.elim hxot (fun e => hnT (Or.inr e)))
        (Jt x hx hnT (hj.same rfl rfl))
      have hxoh : x ≠ oh := by
        rcases S.DH with ⟨e, _⟩ | ⟨h', _, _⟩
        · rw [e]; exact hxot
        · omega
      exact (j2.emit _ (by simp [finTargets, jmp0]; exact hxoh)).emit _ (by
        simp [finTargets, jmp0]; exact ⟨by omega, fun e => hnT (Or.inr e)⟩)
    intro σ O scry bl X rq H st m0 m tr x _ h1 hx
    have eE : (cellEnd sH r s.g.re rm oh fail).g.bo = sH.g.bo + 1 + 1 := rfl
    rw [eE] at H
    obtain ⟨hbC, hIC, _⟩ := H (sH.g.bo + 1) (by omega) (Nat.lt_succ_self _)
    rw [S.blkC] at hbC
    obtain ⟨hbS, hIS, hfS⟩ := H sH.g.bo (by omega) (by omega)
    rw [get_unpM_emit_old _ _ (Nat.lt_succ_self _), S.blkS] at hbS
    have hfS' := hfS (by omega)
    rw [runSoft_stepI (j := ⟨[], sH.g.bo + 1⟩) hbC hIC, blockStep_fills _ _ _ rfl _ _ _ _ _ _ (h1 (by omega)),
      blockStep_clq _ _ _ _ _ _ _ _ _ x hx]
    cases x with
    | atom k => exact ⟨m, m, by cases rm <;> simp [runCont, fits], by cases rm <;> simp [trim, fillNeed], Agree.refl _ _⟩
    | cell a b =>
      -- the store that the need is filled on, and the store of the run behind the block that takes the cell apart
      obtain ⟨mB, m1, hstep, hA, ha, hb, hfill, hfit⟩ : ∃ mB m1 : Regs, runSoft O bl X rq scry st m tr ⟨[], sH.g.bo⟩ =
            runSoft O bl X rq scry st m1 tr ⟨[], oh⟩ ∧ Agree s.g.re mB m1 ∧ read (s.g.re + 1) m1 = some a ∧
          read s.g.re m1 = some b ∧
          fillNeed whole (trim (cellNeed rm h t) (Noun.cell a b)) (Noun.cell a b) m =
            (fillNeed whole (trim h a) a mB).bind
              (fillNeed whole (if fits h a = true then trim t b else Need.none) b) ∧
          fits (cellNeed rm h t) (Noun.cell a b) = (fits h a && fits t b) := by
        cases rm with
        | none =>
          refine ⟨m, HoonMap.put (HoonMap.put m (s.g.re + 1) (some a)) s.g.re (some b), ?_,
            Agree.put_right (Agree.put_right (Agree.refl _ _) _ _ (Nat.le_succ _)) _ _ (Nat.le_refl _),
            ?_, read_put _ _ _, rfl, rfl⟩
          · rw [runSoft_stepI (j := ⟨[], sH.g.bo⟩) hbS hIS, hfS',
              blockStep_split _ _ _ _ _ _ _ _ _ _ a b hx (by omega)]
            rfl
          · rw [read_put_ne _ _ _ _ (Nat.succ_ne_self _)]; exact read_put _ _ _
        | some rn =>
          have hrnlt := S.pre.reg rn (cellNeed_mid rfl)
          refine ⟨HoonMap.put m rn (some (Noun.cell a b)), HoonMap.put (HoonMap.put (HoonMap.put m (s.g.re + 1) (some a))
            s.g.re (some b)) rn (some (Noun.cell a b)), ?_, fun k hk => ?_, ?_, ?_, rfl, rfl⟩
          · rw [runSoft_stepI (j := ⟨[], sH.g.bo⟩) hbS hIS, hfS',
              blockStep_split3 _ _ _ _ _ _ _ _ _ _ _ a b hx (by omega) (by omega)]
            rfl
          · have k1 : k ≠ s.g.re := by omega
            have k2 : k ≠ s.g.re + 1 := by omega
            simp only [HoonMap.get_put, k1, k2, ite_false]
          · rw [read_put_ne _ _ _ _ (by omega), read_put_ne _ _ _ _ (Nat.succ_ne_self _)]; exact read_put _ _ _
          · rw [read_put_ne _ _ _ _ (by omega)]; exact read_put _ _ _
      obtain ⟨m', mF, e, f, A⟩ := mono_seq (O := O) (scry := scry) (bl := bl) (X := X) (rq := rq) (N := s.g.re) (h := h)
        (t := t) (rh := s.g.re + 1) (rt := s.g.re) (oh := oh) (ot := ot) (o := o) (fail := fail) (Nh := sT.g.re)
        (Nt := (reS (reS s)).g.re) (by omega) (by show s.g.re ≤ s.g.re + 2; omega)
        (by omega : s.g.re < sT.g.re) (fun hk => Nat.lt_irrefl _ (S.rh_lt _ hk))
        (fun st m tr x hx => Ph O scry bl X rq (fun y hy1 hy2 => by
            obtain ⟨g1, g2, g3⟩ := H y (by omega) (by omega)
            exact ⟨g1.trans ((S.XS.trans S.XC).frame y hy2), g2, fun _ => g3 (by omega)⟩)
          st m m tr x (fun _ => rfl) (fun hno => by
            rcases S.DH with ⟨e, _⟩ | ⟨hge, hlt', _⟩
            · exact (hno e).elim
            · rw [(H oh (by omega) (by omega)).2.2 (by omega)]
              rfl) (by rw [S.XT.cond]; exact (congrArg (read · m) (unproxy_fix S.c1)).trans hx))
        (fun st m tr x hx => Pt O scry bl X rq (fun y hy1 hy2 => by
            obtain ⟨g1, g2, g3⟩ := H y (by rw [eBo] at hy1; exact hy1) (by omega)
            exact ⟨g1.trans ((S.XH.trans (S.XS.trans S.XC)).frame y hy2), g2, fun _ => g3 (by omega)⟩)
          st m m tr x (fun _ => rfl) (fun hno => by
            rcases S.DT with ⟨e, _⟩ | ⟨hge, hlt', _⟩
            · exact (hno e).elim
            · rw [eBo] at hge
              rw [(H ot hge (by omega)).2.2 (by omega)]
              rfl) ((congrArg (read · m) (unproxy_fix S.c0)).trans hx))
        st mB m1 tr a b hA ha hb
      refine ⟨m', mF, ?_, hfill.trans f, A⟩
      rw [hfit]
      exact hstep.trans e

set_option maxHeartbeats 1600000 in
/-- **The law of `+mono-try-call` with no soft call open and a source that is no proxy**: `mono_loopU` where `soft` is
empty and `unproxy cond r = r`. -/
theorem mono_loop (fail : Nat) : ∀ (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat),
    liftS (monoTryLoop fail ned r o) s = some (o', s') → StOK s → (∀ t, HoonMap.get s.soft t = none) →
    r < s.g.re →
    (∀ k ∈ flattenNeed ned, k < s.g.re) → HoonMap.get s.g.cond r = none →
    (∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) → o < s.g.bo → fail < s.g.bo →
    (MonoExt s s' ∧ Jmps s s' (fun t => t = o ∨ t = fail)) ∧
    ((o' = o ∧ ned = Need.none) ∨
      (s.g.bo ≤ o' ∧ o' < s'.g.bo ∧ ∃ b, HoonMap.get (unpM s'.g) o' = some b ∧ b.par = [])) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        (y ≠ o' → rq.filter (·.o == y) = [])) →
      ∀ (st : σ) (m0 m : Regs) (tr : Trace) (x : Noun),
        (o' = o → m0 = m) → (o' ≠ o → fills m0 (rq.filter (·.o == o')) = some m) → read r m = some x →
        ∃ m' mF, runSoft O bl X rq scry st m0 tr ⟨[], o'⟩ =
            runSoft O bl X rq scry st m' tr ⟨[], if fits ned x = true then o else fail⟩ ∧
          fillNeed whole (trim ned x) x m = some mF ∧ Agree s.g.re mF m' := by
  intro ned r o s s' o' hrun hok hsn hr hreg hcr hcn ho hfl
  have h := mono_loopU fail ned r o s s' o' hrun hok ⟨hsn o, hsn fail⟩ hr hreg hcn ho hfl
  rw [unproxy_fix hcr] at h
  exact h

/-! ### (M), (G), (K) across `+mono-try-call`: the writer of the mono blocks

`mono_loop_monoC`: `monoTryLoop fail ned r o`, where the blocks at `o` (the optimistic call block) and at `fail`
(the pessimistic one) are guarded and `r` is no proxy, keeps (M); the block it returns is guarded (it is `o`, a
`[%mov r rn]` block, or the test `%clq`, whose body is empty), and (K) holds across it. -/

/-- **(M), (G) of the block handed back, and (K), across `+mono-try-call`.** -/
theorem mono_loop_monoC (fail : Nat) (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat)
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hok : StOK s)
    (hsn : HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none) (hr : r < s.g.re)
    (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re) (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none)
    (ho : o < s.g.bo) (hfl : fail < s.g.bo) :
    HoonMap.get s.g.cond r = none → CelLab s o → CelLab s fail →
    (MonoC s → MonoC s') ∧ CelLab s' o' ∧ CelKeep s s' := by
  refine mono_ind (fun _ r o s o' s' => HoonMap.get s.g.cond r = none → CelLab s o → CelLab s fail →
    (MonoC s → MonoC s') ∧ CelLab s' o' ∧ CelKeep s s')
    (fun r o s _ _ hco _ => ⟨id, hco, CelKeep.refl s⟩)
    (fun rn r o s _ _ _ hco _ => ⟨fun hM => hM.emitS_noSplit (by simp [splitOf])
        (fun t ht => by simp only [finTargets, jmp0, List.mem_singleton] at ht; subst ht; exact hco),
      CelLab.emitS_noSplit s (by simp [splitOf]), CelKeep.emitS s _⟩)
    (fun rm h t r o s ot sT oh sH S iT iH hcr hco hcf => ?_) hrun ⟨hok, hsn, hr, hreg, hcn, ho, hfl⟩
  obtain ⟨MT, CT, KT⟩ := iT S.c0 (hco.same rfl) (hcf.same rfl)
  have hcfT := KT fail S.pre.fail_lt (hcf.same rfl)
  obtain ⟨MH, CH, KH⟩ := iH (by rw [S.XT.cond]; exact S.c1) CT hcfT
  have := S.bo_le; have := S.bo_le'; have := S.preH.fail_lt
  exact ⟨fun hM => (MH (MT (hM.same rfl rfl))).emitTry S.XH.ok.lab S.bodyAt S.dst_ne (by rw [S.cH]; exact hcr) CH
      S.oh_lt (KH fail S.preH.fail_lt hcfT) (by omega), CelLab.emitS_new _ opsCel_nil,
    (((CelKeep.trans (CelKeep.same rfl : CelKeep s (reS (reS s))) KT (Nat.le_refl _)).trans KH S.bo_le).trans
      (CelKeep.emitS sH _) (by omega)).trans (CelKeep.emitS _ _) (by show s.g.bo ≤ sH.g.bo + 1; omega)⟩

/-! ### (BLK-SHAPE) across `+mono-try-call` -/

theorem MonoExt.noPar {s s' : GenSf TM} (X : MonoExt s s') {o : Nat} (ho : o < s.g.bo) (h : NoPar s o) :
    NoPar s' o := h.ofFrame (X.frame o ho)

/-- The last two blocks of a step of `+mono-try-call`: the block that takes the cell apart and hops to the block
of the head, and the block that tests for a cell. -/
theorem mono_tail_shape {sH : GenSf TM} (hok : StOK sH) (hS : BlkShape sH) (body : List Pole) {oh fail : Nat}
    (r : Nat) (hoh : oh < sH.g.bo) (hfl : fail < sH.g.bo) (hpo : NoPar sH oh) (hpf : NoPar sH fail)
    (hc : BodyCel sH body) (hp : NoPx sH.g.cond (opDsts body))
    (hmb : MonoBodyAt r body) (hw : ∀ q ∈ body, Opt.aliasDst q ≠ some r)
    (hcr : HoonMap.get sH.g.cond r = none) (hco : CelLab sH oh) (hcf : CelLab sH fail)
    (hon : (opDsts body).Nodup) (hfr : DefFresh sH (opDsts body)) :
    BlkShape (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
      ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩) := by
  have h1 : BlkShape (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩) :=
    hS.emitHopM hok.toLab body rfl hoh hpo (fun hs => (hS.monoC hs).emitMono hok.lab hmb hw hcr hco hoh) hc hp
      (hon := hon) (hfr := hfr)
  have L1 : Lab (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩) :=
    hok.toLab.emitS (fun t ht => by simp only [finTargets, jmp0, List.mem_singleton] at ht; subst ht; exact hoh)
  exact h1.emitTwoM L1 [] (Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)) (z := jmp0 sH.g.bo) (o := jmp0 fail) rfl rfl rfl
    (by show sH.g.bo < sH.g.bo + 1; omega) (by show fail < sH.g.bo + 1; omega)
    (NoPar.self sH _ rfl) (hpf.emitS hfl _)
    (fun hs => (hS.monoC hs).emitTry hok.lab hmb hw hcr hco hoh hcf hfl)

/-- A need that `+mono-try-call` takes apart with a `%hed` and a `%tal`. -/
def SplitsNeed : Need → Prop
  | Need.pair _ _ => True
  | Need.both _ _ _ => True
  | _ => False

theorem MonoRes.noPar {ned : Need} {o o' : Nat} {s s' : GenSf TM} (D : MonoRes ned o s o' s') (ho : o < s.g.bo)
    (X : MonoExt s s') (h : NoPar s o) : NoPar s' o' := by
  rcases D with ⟨e, _⟩ | ⟨_, _, _, hb, hp⟩
  · rw [e]; exact X.noPar ho h
  · exact par_nil_of_unp ⟨_, hb, hp⟩

/-- **`+mono-try-call` keeps the shape of the blocks** when `o` and `fail` are no blocks with parameters: every
block it writes has no parameters and jumps without arguments, to `o`, to `fail`, or to a block of its own.

(The field `cel` of `BlkShape`:) a block that takes a register apart is a body of `+mono-try-call` (`MonoBody`), which
the field allows in a state with the mark of a call by subject (`BySub`).  So the need is a pair or a `%both` only in
a state with the mark, and the loop keeps the mark. -/
theorem mono_loop_shape (fail : Nat) (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat)
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hok : StOK s)
    (hsn : HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none) (hr : r < s.g.re)
    (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re) (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none)
    (ho : o < s.g.bo) (hfl : fail < s.g.bo) :
    NoPar s o → NoPar s fail → BlkShape s → (SplitsNeed ned → BySub s) →
    HoonMap.get s.g.cond r = none → CelLab s o → CelLab s fail →
    (flattenNeed ned).Nodup → DefFresh s (flattenNeed ned) →
    BlkShape s' ∧ (BySub s → BySub s') ∧ DefsIn s s' (flattenNeed ned) := by
  refine mono_ind (fun ned r o s _ s' => NoPar s o → NoPar s fail → BlkShape s → (SplitsNeed ned → BySub s) →
    HoonMap.get s.g.cond r = none → CelLab s o → CelLab s fail →
    (flattenNeed ned).Nodup → DefFresh s (flattenNeed ned) →
    BlkShape s' ∧ (BySub s → BySub s') ∧ DefsIn s s' (flattenNeed ned))
    (fun _ _ _ _ _ _ hS _ _ _ _ _ _ => ⟨hS, id, DefsIn.refl _ _⟩)
    (fun rn r o s hp _ hpo _ hS _ _ hco _ _ hfN => ⟨hS.emitHop hp.ok.toLab _ rfl hp.o_lt hpo hco (hp := fun d hd => by
          have e : d = rn := by simpa [opDsts, Opt.aliasDst] using hd
          rw [e]; exact hp.cn rn (by simp [flattenNeed]))
          (hfr := hfN.sub (fun d hd => by simpa [opDsts, Opt.aliasDst, flattenNeed] using hd)),
        fun hb => hb.emitS (fun o b h0 => (hp.ok.toLab o b h0).1) _,
        (DefsIn.refl s _).emitS (fun d hd => Or.inl (by simpa [Opt.blockDefs, Opt.aliasDst, flattenNeed] using hd))⟩)
    (fun rm h t r o s ot sT oh sH S iT iH hpo hpf hS hmk hcr hco hcf hnd hfN => ?_) hrun
    ⟨hok, hsn, hr, hreg, hcn, ho, hfl⟩
  have hbs : BySub s := hmk (by cases rm <;> trivial)
  obtain ⟨hndp, hrnn⟩ : (flattenNeed h ++ flattenNeed t).Nodup ∧
      ∀ rn, rm = some rn → rn ∉ flattenNeed h ++ flattenNeed t := by
    cases rm with
    | none => exact ⟨hnd, by simp⟩
    | some rn => exact ⟨(List.nodup_cons.1 hnd).2, fun _ e => by cases e; exact (List.nodup_cons.1 hnd).1⟩
  obtain ⟨hndh, hndt, hdis⟩ := List.nodup_append.1 hndp
  obtain ⟨hST, bT, dT⟩ := iT hpo hpf (hS.same rfl) (fun _ => hbs.same rfl) S.c0 (hco.same rfl) (hcf.same rfl) hndt
    ((hfN.sub (fun _ => cellNeed_right)).same rfl)
  obtain ⟨-, CT, KT⟩ := mono_loop_monoC fail t _ _ _ _ _ S.runT S.preT.ok S.preT.sn S.preT.r_lt S.preT.reg S.preT.cn
    S.preT.o_lt S.preT.fail_lt S.c0 (hco.same rfl) (hcf.same rfl)
  have hcfT := KT fail S.pre.fail_lt (hcf.same rfl)
  have hcrT : HoonMap.get sT.g.cond (s.g.re + 1) = none := by rw [S.XT.cond]; exact S.c1
  have hpoT : NoPar sT ot := S.DT.noPar S.preT.o_lt S.XT hpo
  have hpfT : NoPar sT fail := S.XT.noPar S.preT.fail_lt hpf
  have hbsT : BySub sT := bT (hbs.same rfl)
  obtain ⟨hSH, bH, dH⟩ := iH hpoT hpfT hST (fun _ => hbsT) hcrT CT hcfT
    hndh (dT.fresh ((hfN.sub (fun _ => cellNeed_left)).same rfl) (fun k hk => ⟨fun hkt => hdis k hk k hkt rfl, by
      show k < s.g.re + 2
      have := S.rh_lt k hk
      omega⟩))
  obtain ⟨-, CH, KH⟩ := mono_loop_monoC fail h _ _ _ _ _ S.runH S.preH.ok S.preH.sn S.preH.r_lt S.preH.reg S.preH.cn
    S.preH.o_lt S.preH.fail_lt hcrT CT hcfT
  have hbsH : BySub sH := bH hbsT
  have dA : DefsIn (reS (reS s)) sH (flattenNeed h ++ flattenNeed t) :=
    dT.trans dH S.XT.re_le (fun d hd => List.mem_append_right _ hd) (fun d hd => List.mem_append_left _ hd)
  have hlA : ∀ k ∈ flattenNeed h ++ flattenNeed t, k < s.g.re := fun k hk =>
    (List.mem_append.1 hk).elim (S.rh_lt k) (S.rt_lt k)
  have := S.pre.r_lt; have := S.preH.fail_lt; have := S.bo_le'
  have hdst : ∀ d ∈ opDsts (cellOps r s.g.re rm), d = s.g.re + 1 ∨ d = s.g.re ∨ rm = some d := fun d hd => by
    cases rm <;> simpa [opDsts, Opt.aliasDst, eq_comm] using hd
  refine ⟨mono_tail_shape S.XH.ok hSH _ r S.oh_lt (by omega) (S.DH.noPar S.preH.o_lt S.XH hpoT)
      (S.XH.noPar S.preH.fail_lt hpfT) (BodyCel.ofMono ⟨r, s.g.re + 1, s.g.re, by omega, by omega, by omega, ?_⟩ hbsH)
      (fun d hd => by rw [S.cH]; exact S.unp (hdst d hd)) S.bodyAt S.dst_ne (by rw [S.cH]; exact hcr) CH
      (KH fail S.preH.fail_lt hcfT) ?_
      (dA.fresh (s := reS (reS s)) ?_ (fun k hk => ⟨fun hm => ?_, ?_⟩)),
    fun _ => (hbsH.emitS (fun o b h0 => (S.XH.ok.toLab o b h0).1) _).emitS (fun o b h0 => (S.XS.ok.toLab o b h0).1) _,
    ((DefsIn.wide (dA.base (s0 := s) rfl (by show s.g.re ≤ s.g.re + 2; omega))
      (m := flattenNeed (cellNeed rm h t)) (fun d hd => (List.mem_append.1 hd).elim cellNeed_left cellNeed_right)).emitS
        (fun d hd => ?_)).emitS (fun d hd => by simp [Opt.blockDefs] at hd)⟩
  · cases rm with
    | none => exact Or.inl rfl
    | some rn => exact Or.inr ⟨rn, (S.ne rn rfl).symm, rfl⟩
  · cases rm with
    | none => simp [opDsts, Opt.aliasDst]
    | some rn =>
      have := S.pre.reg rn (cellNeed_mid rfl)
      simp [opDsts, Opt.aliasDst] <;> omega
  · refine ((DefFresh.append (l := [s.g.re + 1, s.g.re]) (l' := rm.toList)
      ((S.pre.ok.defFresh (by intro k hk; simp at hk; omega)).same rfl) ((hfN.sub ?_).same rfl))).sub ?_
    · intro k hk; exact cellNeed_mid (by simpa using hk)
    · intro d hd; have := hdst d hd; simpa using this
  · rcases hdst k hk with e | e | e
    · have := hlA k hm; omega
    · have := hlA k hm; omega
    · exact hrnn k e hm
  · show k < s.g.re + 2
    rcases hdst k hk with e | e | e
    · omega
    · omega
    · have := S.pre.reg k (cellNeed_mid e); omega
  · have hd' : d = s.g.re + 1 ∨ d = s.g.re ∨ rm = some d := by
      cases rm <;> simpa [Opt.blockDefs, Opt.aliasDst, eq_comm] using hd
    rcases hd' with e | e | e
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (cellNeed_mid e)

/-- The frame of the edges across the last two blocks of a step of `+mono-try-call`: the block that takes the cell
apart and hops to the block of the head, and the block that tests for a cell. -/
theorem mono_pairE {s sT sH : GenSf TM} {o ot oh fail r : Nat} (body : List Pole) (hokH : StOK sH)
    (hokS : StOK (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩))
    (hboT : s.g.bo ≤ sT.g.bo) (hboH : sT.g.bo ≤ sH.g.bo) (ho : o < s.g.bo) (hfl : fail < s.g.bo)
    (hoh : oh < sH.g.bo) (Lt : ot < s.g.bo → ot = o) (Nt : s.g.bo ≤ ot → NoJmp sT ot)
    (e1 : EJ s.g.bo s sT (fun t => t = o ∨ t = fail)) (e2 : EJ sT.g.bo sT sH (fun t => t = ot ∨ t = fail))
    (Rh : (oh = ot ∧ sH = sT) ∨ (sT.g.bo ≤ oh ∧ NoJmp sH oh)) :
    EJ s.g.bo s (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
        ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩) (fun t => t = o ∨ t = fail) ∧
      NoJmp (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
        ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩) (sH.g.bo + 1) := by
  have Lh : oh < s.g.bo → oh = o := fun h => by
    rcases Rh with ⟨e, _⟩ | ⟨h', _⟩
    · subst e; exact Lt h
    · omega
  have Nh : s.g.bo ≤ oh → NoJmp sH oh := fun h => by
    rcases Rh with ⟨e, e'⟩ | ⟨_, h'⟩
    · subst e; subst e'; exact Nt h
    · exact h'
  have a2 : EJ s.g.bo s sH (fun t => t = o ∨ t = fail) := e1.trans e2 hboT (fun t h => by
    rcases h with e | e
    · rcases Nat.lt_or_ge ot s.g.bo with a | a
      · exact Or.inl ⟨by omega, Or.inl (e.trans (Lt a))⟩
      · exact Or.inr ⟨by omega, by rw [e]; exact (Nt a).noEdge⟩
    · exact Or.inl ⟨by omega, Or.inr e⟩)
  have a3 : EJ s.g.bo s (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩) (fun t => t = o ∨ t = fail) :=
    a2.trans (EJ.emit hokH _ (T := fun t => t = oh) (fun t ht => by
      simp [finTargets, jmp0] at ht; exact Or.inr ht)) (by omega) (fun t h => by
    have e : t = oh := h
    rcases Nat.lt_or_ge oh s.g.bo with a | a
    · exact Or.inl ⟨by omega, Or.inl (e.trans (Lh a))⟩
    · exact Or.inr ⟨by omega, by rw [e]; exact (Nh a).noEdge⟩)
  have nS : NoJmp (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩) sH.g.bo :=
    (NoJmp.of_ge hokH (Nat.le_refl _)).emit _ (by simp [finTargets, jmp0]; omega)
  refine ⟨a3.trans (EJ.emit hokS _ (T := fun t => t = sH.g.bo ∨ t = fail) (fun t ht => by
      simp [finTargets, jmp0] at ht; exact Or.inr ht)) (by show s.g.bo ≤ sH.g.bo + 1; omega) (fun t h => by
    rcases h with e | e
    · exact Or.inr ⟨by omega, by rw [e]; exact nS.noEdge⟩
    · exact Or.inl ⟨by omega, Or.inr e⟩), ?_⟩
  exact (NoJmp.of_ge hokS (show (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩).g.bo ≤ sH.g.bo + 1 from
    Nat.le_refl _)).emit _ (by simp [finTargets, jmp0]; omega)

/-- **(EPI-DOM) of `+mono-try-call`**, by the recursion of `mono_loopU`: the frame of the edges toward the block `o`
and the block `fail`; and the block handed back is `o` with nothing done, or a new block that nothing jumps to. -/
theorem mono_loopE (fail : Nat) (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat)
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hok : StOK s)
    (hsn : HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none) (hr : r < s.g.re)
    (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re) (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none)
    (ho : o < s.g.bo) (hfl : fail < s.g.bo) :
    EJ s.g.bo s s' (fun t => t = o ∨ t = fail) ∧ ((o' = o ∧ s' = s) ∨ (s.g.bo ≤ o' ∧ NoJmp s' o')) := by
  refine mono_ind (fun _ _ o s o' s' => EJ s.g.bo s s' (fun t => t = o ∨ t = fail) ∧
      ((o' = o ∧ s' = s) ∨ (s.g.bo ≤ o' ∧ NoJmp s' o')))
    (fun _ _ _ hp => ⟨EJ.refl hp.ok.elt _, Or.inl ⟨rfl, rfl⟩⟩)
    (fun rn r o s hp _ => ⟨EJ.emit hp.ok _ (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr (Or.inl ht)),
      Or.inr ⟨Nat.le_refl _, (NoJmp.of_ge hp.ok (Nat.le_refl _)).emit _ (by
        have := hp.o_lt; simp [finTargets, jmp0]; omega)⟩⟩)
    (fun rm h t r o s ot sT oh sH S iT iH => ?_) hrun ⟨hok, hsn, hr, hreg, hcn, ho, hfl⟩
  obtain ⟨Et, Rt⟩ := iT
  obtain ⟨Eh, Rh⟩ := iH
  have := S.bo_le; have := S.bo_le'; have := S.pre.o_lt
  obtain ⟨E, N⟩ := mono_pairE _ S.XH.ok S.XS.ok S.bo_le S.bo_le' S.pre.o_lt S.pre.fail_lt S.oh_lt
    (fun a => Rt.elim (fun e => e.1) (fun e => absurd (show s.g.bo ≤ ot from e.1) (by omega)))
    (fun a => Rt.elim (fun e => by have := e.1; omega) (fun e => e.2))
    (show EJ s.g.bo s sT _ from Et.base rfl rfl) Eh Rh
  exact ⟨E, Or.inr ⟨by show s.g.bo ≤ sH.g.bo + 1; omega, N⟩⟩

/-- **(DEFS) of `+mono-try-call`**: the blocks write the registers of the need and new registers only.  A
register `x` below `re-gen` that is no register of the need and that nothing writes in `s` is written by nothing
in `s'`. -/
theorem mono_loop_nodef (fail : Nat) (x : Nat) (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat)
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hok : StOK s) (hsn : ∀ t, HoonMap.get s.soft t = none)
    (hr : r < s.g.re) (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re) (_hcr : HoonMap.get s.g.cond r = none)
    (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) (ho : o < s.g.bo) (hfl : fail < s.g.bo) :
    x < s.g.re → x ∉ flattenNeed ned → NoDef s x → NoDef s' x := by
  refine mono_ind (fun ned _ _ s _ s' => x < s.g.re → x ∉ flattenNeed ned → NoDef s x → NoDef s' x)
    (fun _ _ _ _ _ _ hN => hN)
    (fun rn r o s hp _ _ hxn hN => hN.emit _ (fun d hd e => ?_))
    (fun rm h t r o s ot sT oh sH S iT iH hx hxn hN => ?_) hrun ⟨hok, ⟨hsn o, hsn fail⟩, hr, hreg, hcn, ho, hfl⟩
  · have hd' : d = rn := by simpa [Opt.blockDefs, Opt.aliasDst] using hd
    rw [hd', unproxy_fix (hp.cn rn (by simp [flattenNeed]))] at e
    exact hxn (by rw [← e]; simp [flattenNeed])
  · have := S.re_le
    have Nh := iH (by omega) (fun hk => hxn (cellNeed_left hk))
      (iT (by show x < s.g.re + 2; omega) (fun hk => hxn (cellNeed_right hk)) (hN.same rfl rfl rfl))
    refine (Nh.emit _ (fun d hd e => ?_)).emit _ (by simp [Opt.blockDefs])
    rw [S.cH] at e
    refine S.unp_ne hx hxn ?_ e
    cases rm <;> simpa [cellOps, Opt.blockDefs, Opt.aliasDst, eq_comm] using hd

/-! ## (NAMES) of `+mono-try-call` -/

/-- (QUIET) across `+emit` of a block that, as the open code reads it, does not name the register. -/
theorem Quiet.emitL {s : GenSf TM} {ep x : Nat} (h : Quiet s ep x) (hok : StOK s) (hep : ep < s.g.bo) (b : Blob)
    (hb : ∀ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, unproxy s.g.cond y ≠ x) :
    Quiet (emitS s b) ep x :=
  h.emit hok hep b (fun hm => by
    obtain ⟨y, hy, e⟩ := mem_regs_ren hm
    exact hb y hy e.symm)

/-- **(NAMES) of `+mono-try-call`**: the blocks name the source `r`, the registers of the need and new registers
only.  A register `x` below `re-gen` that is neither the source nor a register of the need, quiet at an old
block, is quiet there behind the walk. -/
theorem mono_loop_quiet (fail : Nat) (x ep : Nat) (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat)
    (hrun : liftS (monoTryLoop fail ned r o) s = some (o', s')) (hok : StOK s) (hsn : ∀ t, HoonMap.get s.soft t = none)
    (hr : r < s.g.re) (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re) (hcr : HoonMap.get s.g.cond r = none)
    (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) (ho : o < s.g.bo) (hfl : fail < s.g.bo) :
    x < s.g.re → x ≠ r → x ∉ flattenNeed ned → ep < s.g.bo → Quiet s ep x → Quiet s' ep x := by
  refine mono_ind (fun ned r _ s _ s' => HoonMap.get s.g.cond r = none → x < s.g.re → x ≠ r → x ∉ flattenNeed ned →
      ep < s.g.bo → Quiet s ep x → Quiet s' ep x)
    (fun _ _ _ _ _ _ _ _ _ hQ => hQ)
    (fun rn r o s hp _ hcr _ hxr hxn hep hQ => hQ.emitL hp.ok hep _ (fun y hy e => ?_))
    (fun rm h t r o s ot sT oh sH S iT iH hcr hx hxr hxn hep hQ => ?_) hrun
    ⟨hok, ⟨hsn o, hsn fail⟩, hr, hreg, hcn, ho, hfl⟩ hcr
  · have hy' : y = r ∨ y = rn := by simpa [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] using hy
    rcases hy' with rfl | rfl
    · rw [unproxy_fix hcr] at e; exact hxr e.symm
    · rw [unproxy_fix (hp.cn y (by simp [flattenNeed]))] at e
      exact hxn (by rw [← e]; simp [flattenNeed])
  · have := S.re_le; have := S.bo_le; have := S.bo_le'
    have Qh := iH (by rw [S.XT.cond]; exact S.c1) (by omega) (by omega) (fun hk => hxn (cellNeed_left hk)) (by omega)
      (iT S.c0 (by show x < s.g.re + 2; omega) (by omega) (fun hk => hxn (cellNeed_right hk)) hep
        (hQ.sameU rfl (fun _ => rfl) rfl))
    refine (Qh.emitL S.XH.ok (by omega) _ (fun y hy e => ?_)).emitL S.XS.ok
      (Nat.lt_succ_of_lt (by omega : ep < sH.g.bo)) _ (fun y hy e => ?_)
    · rw [S.cH] at e
      have hy' : y = r ∨ y = s.g.re + 1 ∨ y = s.g.re ∨ rm = some y := by
        cases rm <;> simp [cellOps, Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hy <;> simp <;> omega
      rcases hy' with rfl | hy'
      · rw [unproxy_fix hcr] at e; exact hxr e.symm
      · exact S.unp_ne hx hxn hy' e
    · have e' : unproxy s.g.cond y = x := by rw [← S.cH]; exact e
      have hy' : y = r := by simpa [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] using hy
      rw [hy', unproxy_fix hcr] at e'; exact hxr e'.symm

end Formalization.SkaModel.RunSpec
