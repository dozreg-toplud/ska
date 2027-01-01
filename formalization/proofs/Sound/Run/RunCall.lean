import proofs.Sound.Run.RunDirect
import proofs.Sound.Run.RunSpread

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The block of a direct call that is not soft: `[~ [(call-op ~ pro)]~ %hop ~ out]`

```
=^  o  gen  (emit ~ ~[(call-op ~ pro)] %hop ~ out)
```

The block of the call is entered with the need of the callee, `sub-ned` with its new registers, requested about
a noun `x`, and with the riders.

* When `x` has the parts of the need and every rider has its parts, the registers of the need hold the parts of
  `x` in the order of `+flatten-need`, which are the arguments that `split` gives (`fill_split`), the call op
  hands them to the oracle, and on a product `v` the run goes on from `out` with `v` in `pro` (`call_block`).  The
  request of the need stays among the riders on that side: its registers are read by nothing after the block,
  and it is dropped where the registers are new, in the state before `+need-ord-alloc-regs`.
* When `x` lacks a part, or a rider lacks one, the block crashes on entry with the trace that it was entered
  with (`call_block_crash`).

What the oracle answers is a premise here (`hO`), from the clause of the oracle for the direct call (`OracleAtA.args`).

Contents: `fill_split`, `fills_ridersS_none`, `RunS_entry_crash`, `blockStep_call`, `call_ext`, `call_blk`,
`call_block`, `call_block_crash`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The registers of a need that is filled hold what `split` gives -/

/-- **A need without `%lax` that is filled with a noun**: its registers, in the order of `+flatten-need`, hold
the parts of the noun that `split` gives for the shape of the need. -/
theorem fill_split (f : Form) : ∀ (n : Need) (v : Noun) (m m1 : Regs), ordNoLax (needToOrd n) = true →
    (flattenNeed n).Nodup → fillNeed f n v m = some m1 →
    ∃ vals, split (needToOrd n) v = some vals ∧ (flattenNeed n).mapM (fun r => read r m1) = some vals
  | Need.none, v, m, m1, _, _, _ => ⟨[], by cases v <;> rfl, rfl⟩
  | Need.this r, v, m, m1, _, _, h => by
    rw [fillNeed_this] at h
    cases h
    refine ⟨[v], by cases v <;> rfl, ?_⟩
    show ([r] : List Nat).mapM (fun r => read r (HoonMap.put m r (some v))) = some [v]
    simp [read_put]
  | Need.pair p q, Noun.cell a b, m, m1, hl, hnd, h => by
    have hl' : ordNoLax (needToOrd p) = true ∧ ordNoLax (needToOrd q) = true := by
      simpa [needToOrd, ordNoLax] using hl
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    obtain ⟨np, nq, hdj⟩ := List.nodup_append.1 hnd'
    simp only [fillNeed] at h
    cases hp : fillNeed f p a m with
    | none => rw [hp] at h; cases h
    | some m' =>
      rw [hp] at h
      have hq : fillNeed f q b m' = some m1 := h
      obtain ⟨va, sa, ra⟩ := fill_split f p a m m' hl'.1 np hp
      obtain ⟨vb, sb, rb⟩ := fill_split f q b m' m1 hl'.2 nq hq
      have ra' : (flattenNeed p).mapM (fun r => read r m1) = some va := by
        rw [← ra]
        exact mapM_congr_mem (fun y hy => read_congr (fillNeed_get f q b m' m1 hq y (fun hy' => hdj y hy y hy' rfl)))
      refine ⟨va ++ vb, by simp [needToOrd, split, sa, sb], ?_⟩
      show (flattenNeed p ++ flattenNeed q).mapM (fun r => read r m1) = some (va ++ vb)
      rw [List.mapM_append, ra', rb]
      rfl
  | Need.pair _ _, Noun.atom _, _, _, _, _, h => by simp [fillNeed] at h
  | Need.both r hh t, Noun.cell a b, m, m1, hl, hnd, h => by
    have hl' : ordNoLax (needToOrd hh) = true ∧ ordNoLax (needToOrd t) = true := by
      simpa [needToOrd, ordNoLax] using hl
    have hnd' : (r :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd
    obtain ⟨hr, hrest⟩ := List.nodup_cons.1 hnd'
    obtain ⟨np, nq, hdj⟩ := List.nodup_append.1 hrest
    simp only [fillNeed] at h
    cases hp : fillNeed f hh a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rw [hp] at h; cases h
    | some m' =>
      rw [hp] at h
      have hq : fillNeed f t b m' = some m1 := h
      obtain ⟨va, sa, ra⟩ := fill_split f hh a _ m' hl'.1 np hp
      obtain ⟨vb, sb, rb⟩ := fill_split f t b m' m1 hl'.2 nq hq
      have ra' : (flattenNeed hh).mapM (fun r => read r m1) = some va := by
        rw [← ra]
        exact mapM_congr_mem (fun y hy => read_congr (fillNeed_get f t b m' m1 hq y (fun hy' => hdj y hy y hy' rfl)))
      have rr : read r m1 = some (Noun.cell a b) := by
        rw [read_congr (fillNeed_get f t b m' m1 hq r (fun hx => hr (List.mem_append_right _ hx))),
          read_congr (fillNeed_get f hh a _ m' hp r (fun hx => hr (List.mem_append_left _ hx)))]
        exact read_put _ _ _
      refine ⟨Noun.cell a b :: (va ++ vb), by simp [needToOrd, split, sa, sb, C], ?_⟩
      show (r :: (flattenNeed hh ++ flattenNeed t)).mapM (fun r => read r m1) = some (Noun.cell a b :: (va ++ vb))
      rw [List.mapM_cons, rr, List.mapM_append, ra', rb]
      rfl
  | Need.both _ _ _, Noun.atom _, _, _, _, _, h => by simp [fillNeed] at h
  | Need.lax _ _ _ _, _, _, _, hl, _, _ => by simp [needToOrd, ordNoLax] at hl

/-- The sure parts of the riders cannot all be honoured when the noun of one lacks a part. -/
theorem fills_ridersS_none (o : Nat) : ∀ (rs : List Rider) (m : Regs),
    (∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) → fills m (ridersS o rs) = none
  | [], _, h => by obtain ⟨r, hr, _⟩ := h; cases hr
  | r :: rs, m, h => by
    simp only [ridersS, List.map_cons, fills_cons]
    cases hf : fillReq m ⟨o, r.1.sure, r.2.1, r.2.2⟩ with
    | none => rfl
    | some m1 =>
      have hr : hasParts r.1.sure r.2.1 = true := by
        unfold hasParts
        rw [fillReq_isSome HoonMap.empty m 0 o _ _ whole r.2.2, hf]
        rfl
      obtain ⟨r', hr', hno⟩ := h
      rcases List.mem_cons.1 hr' with rfl | hin
      · rw [hr] at hno; cases hno
      · exact fills_ridersS_none o rs m1 ⟨r', hin, hno⟩

/-- **A block without parameters, no block of a bond, whose requests cannot be honoured**: the run from it is a
crash with the trace of the entry. -/
theorem RunS_entry_crash {s : GenSf TM} (w : World σ) (t : Nat) (b : Blob) (rq : List Req)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = []) (hso : HoonMap.get s.soft t = none)
    (hf : fills w.store ((rq ++ w.frames).filter (·.o == t)) = none) :
    RunS (gul := gul) w s ⟨[], t⟩ rq = some (Tone.two w.trace) := by
  rw [RunS_block w t b rq hb hso, blockStep_nopar w.O gul b hpar]
  unfold blockRest
  unfold fills at hf
  rw [hf]
  rfl

/-! ## 2. The block -/

/-- **The call op of a direct call** (Hoon lines 4698 to 4712): on the registers `v` of the need of the call
(`%cal`, `%caf` with a ring, `%cam` with a memo key that is an atom), or, in the subject version (`md` true), on
the one register that holds the subject whole (`%csl`, `%csf` with a ring, `%csm` with a memo key).  The run
does the same with the three ops of a version. -/
def CallOp (pl : Pole) (a : Bell) (v : List Nat) (d : Nat) : Bool → Prop
  | false => pl = Pole.cal a v d ∨ (∃ n, pl = Pole.caf a v d n) ∨ ∃ k, pl = Pole.cam a v d k
  | true => ∃ s, v = [s] ∧ (pl = Pole.csl a s d ∨ (∃ n, pl = Pole.csf a s d n) ∨ ∃ k, pl = Pole.csm a s d k)

/-- A call op is no `%hed` / `%tal` (for the field `cel` of `BlkShape`). -/
theorem CallOp.noSplit {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (h : CallOp pl a v d md) :
    splitOf pl = none := by
  cases md with
  | false => rcases h with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> rfl
  | true =>
    obtain ⟨s, rfl, h⟩ := h
    rcases h with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> rfl

/-- A call op defines its product register. -/
theorem CallOp.dsts {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (h : CallOp pl a v d md) :
    opDsts [pl] = [d] := by
  cases md with
  | false => rcases h with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> rfl
  | true =>
    obtain ⟨s, rfl, h⟩ := h
    rcases h with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> rfl

theorem CallOp.bodyCel {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (h : CallOp pl a v d md)
    (s : GenSf TM) : BodyCel s [pl] :=
  BodyCel.ofOps _ (OpsCel.of_noSplit (fun p hp => by rw [List.mem_singleton.1 hp]; exact h.noSplit))

/-- A call op is no `%hed` / `%tal` (for the evidence `ho` of the emit lemmas of `BlkShape`). -/
theorem CallOp.opsCel {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (h : CallOp pl a v d md) :
    OpsCel [pl] :=
  OpsCel.of_noSplit (fun p hp => by rw [List.mem_singleton.1 hp]; exact h.noSplit)

theorem CallOp.noPx {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (h : CallOp pl a v d md)
    {c : TM (Nat × List Nat)} (hd : HoonMap.get c d = none) : NoPx c (opDsts [pl]) := by
  rw [h.dsts]
  intro x hx
  rw [List.mem_singleton.1 hx]
  exact hd

/-- The step of the block `[~ [op]~ %hop t]` for a call op with arguments, `%cal` or `%caf`, when its requests
can be honoured and its argument registers hold nouns: the oracle's answer.  A callee that a `%cal` or a `%caf`
calls returns one noun (`hR`). -/
theorem blockStep_call (O : Oracle σ) (scry : Noun) (pl : Pole) (a : Bell) (v : List Nat) (d o t : Nat)
    (rqs : List Req) (st st' : σ) (regs m1 : Regs) (trace : Trace) (vs : List Noun) (ton : Tone)
    {md : Bool} (hpl : CallOp pl a v d md)
    (h : fills regs rqs = some m1) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a md vs trace scry = some (ton, st'))
    (hR : pl.partsOf ≠ none → ∀ p, ton = Tone.zero p → (O.rets st' a).getD Rets.one = Rets.one) :
    blockStep O scry ⟨[], [pl], Termin.hop ⟨[], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      match ton with
      | Tone.zero p => some (.inr (st', store d p m1, trace, ⟨[], t⟩))
      | Tone.one b => some (.inl (Tone.one b, st'))
      | Tone.two tr => some (.inl (Tone.two tr, st')) := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> cases ton
    case inl.zero p | inr.inl.zero p =>
      have hR' := hR (fun h => by cases h) p rfl
      simp [blockStep, evalPass, evalPassLoop, h', runOps_cons, runOps_nil, takeParts, takeCall_one,
        hR', execPole, hv, hO, afterCall, finStep]
    all_goals
      simp [blockStep, evalPass, evalPassLoop, h', runOps_cons, runOps_nil, takeParts, execPole, hv, hO,
        afterCall, finStep]
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    obtain ⟨x, hx, rfl⟩ : ∃ x, read s m1 = some x ∧ vs = [x] := by
      cases hx : read s m1 with
      | none => simp [List.mapM_cons, hx] at hv
      | some x =>
        simp [List.mapM_cons, List.mapM_nil, hx] at hv
        exact ⟨x, rfl, hv.symm⟩
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> cases ton <;>
      simp [blockStep, evalPass, evalPassLoop, h', runOps_cons, runOps_nil, takeParts, execPole, hx, hO, afterCall,
        finStep]

/-- (DEFS) of the block of a call: it defines the register of the product, and nothing else. -/
theorem callOp_defs {pl : Pole} {bl : Bell} {v : List Nat} {pro : Nat} {md : Bool} (hpl : CallOp pl bl v pro md)
    (fin : Termin) : ∀ x ∈ ([] : List Nat) ++ Opt.blockDefs ⟨[], [pl], fin⟩, x = pro := by
  intro x hx
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [Opt.blockDefs, Opt.aliasDst] at hx <;> exact hx
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [Opt.blockDefs, Opt.aliasDst] at hx <;> exact hx

/-- The block of the call in the open code: no register of it is a proxy. -/
theorem call_blk {s1 : GenSf TM} (out pro : Nat) (bl : Bell) (pl : Pole) (subNed : Need)
    {md : Bool} (hpl : CallOp pl bl (flattenNeed subNed) pro md)
    (hpc : HoonMap.get s1.g.cond pro = none) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none) :
    HoonMap.get (unpM (emitS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩).g) s1.g.bo =
      some ⟨[], [pl], Termin.hop ⟨[], out⟩⟩ := by
  have hu3 : unproxy s1.g.cond pro = pro := unproxy_fix hpc
  have huv : (flattenNeed subNed).map (unproxy s1.g.cond) = flattenNeed subNed := by
    have e : ∀ l : List Nat, (∀ r ∈ l, HoonMap.get s1.g.cond r = none) → l.map (unproxy s1.g.cond) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h
        rw [List.map_cons, unproxy_fix (h a List.mem_cons_self), ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    exact e _ hsc
  rw [get_unpM_emitS]
  show (if s1.g.bo = s1.g.bo then some (renBlob (unproxy s1.g.cond) ⟨[], [pl], Termin.hop (jmp0 out)⟩) else _) = _
  rw [ite_eq_left rfl]
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, hu3, huv]
  | true =>
    obtain ⟨s, hs, hpl⟩ := hpl
    have hus : unproxy s1.g.cond s = s := unproxy_fix (hsc s (by rw [hs]; exact List.mem_cons_self))
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, hu3, hus]

/-! ## 3. The ops of a direct call that receive the product in parts -/

/-- **The ops of a direct call** whose callee returns in the parts of `ret`: the call op into the first of the
registers `regs`, and an `%rtl` for each other one.  Only `%cal` and `%caf` receive parts.  With `ret` the shape `~`
this is the call op alone (`CallOp.ops`). -/
def CallOps (K : List Pole) (a : Bell) (v regs : List Nat) (md : Bool) (ret : Rets) : Prop :=
  ∃ pl r0 rest, K = pl :: rtls rest ∧ regs = r0 :: rest ∧ CallOp pl a v r0 md ∧ regs.length = ret.size ∧
    (pl.partsOf = none → ret = Rets.one)

theorem CallOp.ops {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (h : CallOp pl a v d md) :
    CallOps [pl] a v [d] md Rets.one :=
  ⟨pl, d, [], rfl, rfl, h, rfl, fun _ => rfl⟩

theorem mem_rtlsFrom : ∀ (rest : List Nat) (i : Nat) {p : Pole}, p ∈ rtlsFrom i rest → ∃ j, ∃ r ∈ rest, p = Pole.rtl j r
  | [], _, p, h => by cases h
  | r :: rest, i, p, h => by
    rcases List.mem_cons.1 h with h | h
    · exact ⟨i, r, List.mem_cons_self, h⟩
    · obtain ⟨j, x, hx, e⟩ := mem_rtlsFrom rest (i + 1) h
      exact ⟨j, x, List.mem_cons_of_mem _ hx, e⟩

theorem rtlsFrom_dsts : ∀ (rest : List Nat) (i : Nat), (rtlsFrom i rest).filterMap Opt.aliasDst = rest
  | [], _ => rfl
  | r :: rest, i => by
    show (Pole.rtl i r :: rtlsFrom (i + 1) rest).filterMap Opt.aliasDst = _
    rw [List.filterMap_cons, rtlsFrom_dsts rest (i + 1)]
    rfl

/-- No op of a direct call is a `%hed` / `%tal`. -/
theorem CallOps.noSplit {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool} {ret : Rets}
    (h : CallOps K a v regs md ret) : ∀ p ∈ K, splitOf p = none := by
  obtain ⟨pl, r0, rest, rfl, rfl, hpl, _, _⟩ := h
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hpl.noSplit
  · obtain ⟨j, r, _, rfl⟩ := mem_rtlsFrom rest 1 hp
    rfl

theorem CallOps.opsCel {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool} {ret : Rets}
    (h : CallOps K a v regs md ret) : OpsCel K := OpsCel.of_noSplit h.noSplit

/-- The ops of a direct call define the registers of the product. -/
theorem CallOps.dsts {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool} {ret : Rets}
    (h : CallOps K a v regs md ret) : K.filterMap Opt.aliasDst = regs := by
  obtain ⟨pl, r0, rest, rfl, rfl, hpl, _, _⟩ := h
  have e : opDsts [pl] = [r0] := hpl.dsts
  have e' : [pl].filterMap Opt.aliasDst = [r0] := e
  show ([pl] ++ rtls rest).filterMap Opt.aliasDst = _
  rw [List.filterMap_append, e', show (rtls rest).filterMap Opt.aliasDst = rest from rtlsFrom_dsts rest 1]
  rfl

theorem CallOps.defs {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool} {ret : Rets}
    (h : CallOps K a v regs md ret) (fin : Termin) : Opt.blockDefs ⟨[], K, fin⟩ = regs := by
  show ([] : List Nat) ++ K.filterMap Opt.aliasDst = regs
  rw [List.nil_append, h.dsts]

/-- The registers of a call op: its destination and its arguments. -/
theorem CallOp.regs {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    ∀ x ∈ Opt.poleRegs pl, x = d ∨ x ∈ v := by
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
      exact fun x hx => by simp [Opt.poleRegs] at hx; rcases hx with h | h <;> simp [h]
  | true =>
    obtain ⟨s, rfl, rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩⟩ := hpl <;>
      exact fun x hx => by simp [Opt.poleRegs] at hx; rcases hx with h | h <;> simp [h]

/-- The registers of the ops of a direct call: those of the product and the arguments. -/
theorem CallOps.regs {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool} {ret : Rets}
    (h : CallOps K a v regs md ret) : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ regs ∨ x ∈ v := by
  obtain ⟨pl, r0, rest, rfl, rfl, hpl, _, _⟩ := h
  intro p hp x hx
  rcases List.mem_cons.1 hp with rfl | hp
  · exact (hpl.regs x hx).imp (fun e => by rw [e]; exact List.mem_cons_self) id
  · obtain ⟨j, r, hr, rfl⟩ := mem_rtlsFrom rest 1 hp
    have e : x = r := by simpa [Opt.poleRegs] using hx
    rw [e]; exact Or.inl (List.mem_cons_of_mem _ hr)

/-- The ops of a direct call whose registers are no proxies are the same in the open code. -/
theorem CallOps.ren {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool} {ret : Rets}
    (h : CallOps K a v regs md ret) (u : Nat → Nat) (hd : ∀ x ∈ regs, u x = x) (hv : ∀ x ∈ v, u x = x) (out : Nat) :
    renBlob u ⟨[], K, Termin.hop (jmp0 out)⟩ = ⟨[], K, Termin.hop ⟨[], out⟩⟩ := by
  have e : K.map (renPole u) = K := by
    have : ∀ L : List Pole, (∀ p ∈ L, p ∈ K) → L.map (renPole u) = L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons p L ih =>
        intro hL
        rw [List.map_cons, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)),
          renPole_id u p (fun x hx => (h.regs p (hL p List.mem_cons_self) x hx).elim (hd x) (hv x))]
    exact this K (fun _ h => h)
  show (⟨[], K.map (renPole u), Termin.hop (renJmp u (jmp0 out))⟩ : Blob) = _
  rw [e]; rfl

/-- The ops of a direct call, run: the oracle's answer, and on a product the registers receive its parts.  The
entry of `rets.cache` in the state that the call leaves is the shape (`hR`). -/
theorem runOps_calls (O : Oracle σ) (scry : Noun) {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool}
    {ret : Rets} (hK : CallOps K a v regs md ret) (st st' : σ) (m1 : Regs) (trace : Trace) (vs : List Noun)
    (ton : Tone) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a md vs trace scry = some (ton, st'))
    (hR : md = false → ∀ p, ton = Tone.zero p → (O.rets st' a).getD Rets.one = ret ∨ ret = Rets.one ∧
      ∀ pl ∈ K, pl.partsOf = none)
    (hp : ∀ p, ton = Tone.zero p → (ret.parts p).isSome = true) :
    runOps O scry st m1 trace K =
      match ton with
      | Tone.zero p => some (Tone.zero (A 0), storeParts regs ((ret.parts p).getD []) m1, trace, st')
      | Tone.one b => some (Tone.one b, m1, trace, st')
      | Tone.two tr => some (Tone.two tr, m1, trace, st') := by
  obtain ⟨pl, r0, rest, rfl, rfl, hpl, hl, hno⟩ := hK
  -- the call op alone
  have hx : execPole libT O scry st pl m1 trace = afterCall st' m1 trace r0 ton := by
    cases md with
    | false => rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [execPole, hv, hO]
    | true =>
      obtain ⟨s, rfl, hpl⟩ := hpl
      obtain ⟨x, hx, rfl⟩ : ∃ x, read s m1 = some x ∧ vs = [x] := by
        cases hx : read s m1 with
        | none => simp [List.mapM_cons, hx] at hv
        | some x =>
          simp [List.mapM_cons, List.mapM_nil, hx] at hv
          exact ⟨x, rfl, hv.symm⟩
      rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [execPole, hx, hO]
  rw [runOps_cons, hx]
  cases ton with
  | one b => rfl
  | two tr => rfl
  | zero p =>
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 (hp p rfl)
    show (takeParts (O.rets st') pl (store r0 p m1) (rtls rest)).bind _ = some (Tone.zero (A 0), _, trace, st')
    have ht : takeParts (O.rets st') pl (store r0 p m1) (rtls rest) = some (storeParts (r0 :: rest) ws m1, []) := by
      by_cases hpo : pl.partsOf = none
      · have h1 := hno hpo
        subst h1
        rw [takeParts_none _ hpo]
        exact takeCall_rtls hws r0 rest hl m1
      · cases md with
        | true =>
          obtain ⟨s, _, rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩⟩ := hpl <;> exact absurd rfl hpo
        | false =>
          have hR' := (hR rfl p rfl).resolve_right (fun h => hpo (h.2 pl List.mem_cons_self))
          rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
          · show takeCall ((O.rets st' a).getD Rets.one) r0 _ _ = _
            rw [hR']; exact takeCall_rtls hws r0 rest hl m1
          · show takeCall ((O.rets st' a).getD Rets.one) r0 _ _ = _
            rw [hR']; exact takeCall_rtls hws r0 rest hl m1
          · exact absurd rfl hpo
    rw [ht, hws, Option.bind_some, runOps_nil]
    rfl

/-- The step of the block `[~ ops %hop t]` for the ops of a direct call, when its requests can be honoured and its
argument registers hold nouns. -/
theorem blockStep_calls (O : Oracle σ) (scry : Noun) {K : List Pole} {a : Bell} {v regs : List Nat} {md : Bool}
    {ret : Rets} (hK : CallOps K a v regs md ret) (o t : Nat) (rqs : List Req) (st st' : σ) (m m1 : Regs)
    (trace : Trace) (vs : List Noun) (ton : Tone) (h : fills m rqs = some m1)
    (hv : v.mapM (fun r => read r m1) = some vs) (hO : O.call st a md vs trace scry = some (ton, st'))
    (hR : md = false → ∀ p, ton = Tone.zero p → (O.rets st' a).getD Rets.one = ret ∨ ret = Rets.one ∧
      ∀ pl ∈ K, pl.partsOf = none)
    (hp : ∀ p, ton = Tone.zero p → (ret.parts p).isSome = true) :
    blockStep O scry ⟨[], K, Termin.hop ⟨[], t⟩⟩ rqs st m trace ⟨[], o⟩ =
      match ton with
      | Tone.zero p => some (.inr (st', storeParts regs ((ret.parts p).getD []) m1, trace, ⟨[], t⟩))
      | Tone.one b => some (.inl (Tone.one b, st'))
      | Tone.two tr => some (.inl (Tone.two tr, st')) := by
  have h' : rqs.foldlM fillReq m = some m1 := h
  have hr := runOps_calls O scry hK st st' m1 trace vs ton hv hO hR hp
  cases ton <;> simp [blockStep, evalPass, evalPassLoop, h', hr, finStep]

/-- The state after the block of the call: well formed, and nothing old is changed. -/
theorem call_ext {s1 : GenSf TM} (hok : StOK s1) (out : Nat) (regs : List Nat) (hout : out < s1.g.bo)
    (hpro : ∀ r ∈ regs, r < s1.g.re) (hnd : regs.Nodup)
    (K : List Pole) (bl : Bell) (v : List Nat) (hv : ∀ x ∈ v, x < s1.g.re)
    {md : Bool} {ret : Rets} (hpl : CallOps K bl v regs md ret) (region : List Nat)
    (houts : HoonMap.get s1.soft out = none)
    (houtb : ∀ b2, HoonMap.get s1.g.blocks out = some b2 → b2.par = [])
    (hpc : ∀ r ∈ regs, HoonMap.get s1.g.cond r = none) (houtc : CelLab s1 out) (hpf : DefFresh s1 regs) :
    CallExt s1 (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) region := by
  have hcl : BodyCel s1 K := BodyCel.ofOps _ hpl.opsCel
  have hnp : NoPx s1.g.cond (opDsts K) := fun x hx => hpc x (by
    have hx' : x ∈ K.filterMap Opt.aliasDst := hx
    rw [hpl.dsts] at hx'; exact hx')
  have ok3 : StOK (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) := by
    refine StOK_emit hok _ ?_ ?_ ?_
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact houts)
    · intro t ht
      simp [finTargets, jmp0] at ht
      rw [ht]; exact hout
    · intro x hx
      have hx' : x ∈ Opt.blockDefs ⟨[], K, Termin.hop (jmp0 out)⟩ := by simpa [Opt.blockDefs] using hx
      rw [hpl.defs] at hx'
      exact hpro x hx'
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
        exact (hpl.regs p hp x hx).elim (hpro x) (hv x)
      · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
  exact
    { ok := ok3
      shape := fun hS => hS.emitHop hok.toLab _ rfl hout houtb houtc
        (hc := hcl) (hp := hnp) (ho := hpl.opsCel)
        (hon := by
          show (K.filterMap Opt.aliasDst).Nodup
          rw [hpl.dsts]; exact hnd)
        (hfr := hpf.sub (fun r hr => by
          have hr' : r ∈ K.filterMap Opt.aliasDst := hr
          rw [hpl.dsts] at hr'; exact hr'))
      celKeep := CelKeep.emitS _ _
      parKeep := ParKeep.emitS _ _
      bo_le := Nat.le_succ _
      re_le := Nat.le_refl _
      frame := fun o ho => by
        rw [get_unpM_emitS]
        show (if o = s1.g.bo then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt ho)]
      soft_old := fun _ _ => rfl
      sofp_old := fun _ _ => rfl
      cond_old := fun _ _ => rfl
      cond := fun _ _ h => Or.inl h
      tags := fun _ _ => rfl
      owns := Owns.sameF rfl (BFr.emit hok _) }

/-- The block of a call whose product is received in parts, in the open code. -/
theorem calls_blk {s1 : GenSf TM} (out : Nat) {regs v : List Nat} {bl : Bell} {K : List Pole} {md : Bool}
    {ret : Rets} (hpl : CallOps K bl v regs md ret)
    (hpc : ∀ r ∈ regs, HoonMap.get s1.g.cond r = none) (hsc : ∀ r ∈ v, HoonMap.get s1.g.cond r = none) :
    HoonMap.get (unpM (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩).g) s1.g.bo = some ⟨[], K, Termin.hop ⟨[], out⟩⟩ := by
  rw [get_unpM_emitS]
  show (if s1.g.bo = s1.g.bo then some (renBlob (unproxy s1.g.cond) ⟨[], K, Termin.hop (jmp0 out)⟩) else _) = _
  rw [ite_eq_left rfl, hpl.ren _ (fun x hx => unproxy_fix (hpc x hx)) (fun x hx => unproxy_fix (hsc x hx))]

set_option maxHeartbeats 1600000 in
/-- **(CALL), the block of a direct call when every request at it can be honoured.**  In the state after the
block is emitted, the run from the block with the need of the callee requested about `x` and the riders, when
the oracle answers the call with the arguments of `x` by `ton` and leaves its state as it was: on a product `v`,
the run of the state before from `out` with the parts of `v` in the registers of `pn`, the request of the need, and the riders. Otherwise the
block or the crash that the oracle answers. -/
theorem call_block {s1 : GenSf TM} (hok : StOK s1) (out : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = [])
    {pn : Need} {ret : Rets} (hpn : NedOf ret pn) (hpc : ∀ r ∈ flattenNeed pn, HoonMap.get s1.g.cond r = none)
    (bl : Bell) (K : List Pole) (subNed : Need)
    {md : Bool} (hpl : CallOps K bl (flattenNeed subNed) (flattenNeed pn) md ret)
    (hnl : ordNoLax (needToOrd subNed) = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (w : World σ) (x : Noun) (fP f : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA : RidersApart ((ofSure ⟨pn, HoonSet.empty⟩, A 0, whole) ::
      (ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs))
    (hfx : fits subNed x = true) (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (ton : Tone)
    (hO : ∀ vals, split (needToOrd subNed) x = some vals →
      w.O.call w.st bl md vals w.trace gul = some (ton, w.st))
    (hR : md = false → ∀ v, ton = Tone.zero v → (w.O.rets w.st bl).getD Rets.one = ret ∨ ret = Rets.one ∧
      ∀ pl ∈ K, pl.partsOf = none)
    (hp : ∀ v, ton = Tone.zero v → (ret.parts v).isSome = true) :
    RunS (gul := gul) w (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) =
      match ton with
      | Tone.zero v => RunS (gul := gul) w s1 (jmp0 out)
          (riders out ((ofSure ⟨pn, HoonSet.empty⟩, v, f) ::
            (ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs))
      | Tone.one b => some (Tone.one b)
      | Tone.two tr => some (Tone.two tr) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have hRA2 : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) := (List.pairwise_cons.1 hRA).2
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA2).2
  have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get s1.sofp out = none := hok.not_label (by rw [hbt]; rfl)
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hblk := calls_blk (s1 := s1) out hpl hpc hsc
  have hfr : ∀ y, y < s1.g.bo → HoonMap.get (unpM (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩).g) y =
      HoonMap.get (unpM s1.g) y := fun y hy => by
    rw [get_unpM_emitS]
    show (if y = s1.g.bo then _ else HoonMap.get (unpM s1.g) y) = _
    rw [ite_eq_right (Nat.ne_of_lt hy)]
  have eS : ∀ y, ((⟨0, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS 0 rs).map (atO y) =
      ⟨y, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS y rs := by
    intro y; rw [List.map_cons, ridersS_atO]; rfl
  -- the requests at the block: the need of the callee, then the sure parts of the riders
  have hfs : (fillNeed fP subNed x w.store).isSome = true := by rw [fillNeed_isSome]; exact hfx
  cases hm0 : fillNeed fP subNed x w.store with
  | none => rw [hm0] at hfs; cases hfs
  | some m0 =>
  have hsome := fills_ridersS_isSome s1.g.bo rs m0 hH
  cases hm1 : fills m0 (ridersS s1.g.bo rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : ∀ y, fills w.store (⟨y, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS y rs) = some m1 := by
    intro y
    rw [fills_cons, fillReq_nolook, hm0, Option.bind_some, ← ridersS_atO y s1.g.bo, fills_atO]
    exact hm1
  obtain ⟨vals, hsp, hrd0⟩ := fill_split fP subNed x w.store m0 hnl hnd hm0
  have noR : ∀ q ∈ ridersS s1.g.bo rs, ∀ r ∈ flattenNeed subNed, r ∉ flattenNeed q.sur.ned := by
    intro q hq r hr hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    exact (List.pairwise_cons.1 hRA2).1 rd hrd r (by rw [lazyRegs_ofSure]; exact hr) (mem_lazyRegs.2 (Or.inl hin))
  have hrd : (flattenNeed subNed).mapM (fun r => read r m1) = some vals := by
    rw [← hrd0]
    exact mapM_congr_mem (fun r hr => read_congr (fills_get _ _ _ hm1 r (fun q hq => noR q hq r hr)))
  have hst := blockStep_calls w.O gul hpl s1.g.bo out
    (⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs)
    w.st w.st w.store m1 w.trace vals ton (hS1 _) hrd (hO vals hsp) hR hp
  -- the sure parts first, then the entries
  have stepA : RunS (gul := gul) w (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS (gul := gul) w (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) ⟨[], s1.g.bo⟩
        ((⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ (L := [⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ riders s1.g.bo rs)
      (L' := [⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ (ridersS s1.g.bo rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s1 ([_] ++ riders s1.g.bo rs) = labs s1 ([_] ++ (ridersS s1.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [stepA]
  have hf : (((⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS s1.g.bo rs) ++ ridersE rs ++
        w.frames).filter (·.o == s1.g.bo) =
      ⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs := by
    rw [← eS, List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => Nat.ne_of_lt (hEl q hq)), filter_o_nil (fun q hq => Nat.ne_of_lt (hFl q hq)),
      List.append_nil, List.append_nil]
  cases ton with
  | zero v =>
    have stepB := RunS_viaB_at (gul := gul) hok hfr rfl rfl rfl _ hblk out bt hbt hpt w
      ((⟨0, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS 0 rs)
      (((⟨0, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS 0 rs) ++
        [⟨0, ⟨pn, HoonSet.empty⟩, v, f⟩])
      (ridersE rs) hEl hFl (storeParts (flattenNeed pn) ((ret.parts v).getD []) m1) (by rw [eS]; exact hst)
      (by
        obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 (hp v rfl)
        rw [fills_append, hS1, Option.bind_some, fills_cons, fillReq_nolook, fillNeed_ret f m1 hpn hws, hws]
        rfl)
    have hpa := (List.pairwise_cons.1 hRA).1
    have hap : Apart ((⟨out, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS out rs)
        [⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] := by
      intro q hq e he r hr hr'
      rw [List.mem_singleton.1 he] at hr'
      have hrp : r ∈ flattenNeed pn := hr'
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hpa _ List.mem_cons_self r (by rw [lazyRegs_ofSure]; exact hrp) (by rw [lazyRegs_ofSure]; exact hr)
      · simp only [ridersS, List.mem_map] at hq
        obtain ⟨rd, hrd, rfl⟩ := hq
        exact hpa rd (List.mem_cons_of_mem _ hrd) r (by rw [lazyRegs_ofSure]; exact hrp)
          (mem_lazyRegs.2 (Or.inl hr))
    have zq : labs s1 [(⟨out, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req)] = [] :=
      labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact n2)
    have zp : labs s1 [(⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩ : Req)] = [] :=
      labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact n2)
    have stepC : RunS (gul := gul) w s1 ⟨[], out⟩
          ((([⟨out, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ ridersS out rs) ++
            [⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩]) ++ ridersE rs) =
        RunS (gul := gul) w s1 ⟨[], out⟩
          ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++
            ([⟨out, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ riders out rs)) := by
      refine RunS_reqEq w _ ?_ ?_
      · refine ((ReqEq.swap hap).append (ReqEq.refl (ridersE rs))).trans ?_
        show ReqEq ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++
            ([⟨out, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ (ridersS out rs ++ ridersE rs)))
          ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++
            ([⟨out, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ riders out rs))
        exact (ReqEq.refl _).append ((ReqEq.refl _).append (riders_split _ rs hRA').symm)
      · simp only [labs_append, zq, zp, labs_ridersS n2, labs_riders n2, List.nil_append, List.append_nil]
    rw [eS, List.map_append, eS] at stepB
    exact stepB.trans stepC
  | one b =>
    rw [RunS_block w s1.g.bo _ _ hblk (hok.soft_none (Nat.le_refl _)), hf, hst]
    rfl
  | two tr =>
    rw [RunS_block w s1.g.bo _ _ hblk (hok.soft_none (Nat.le_refl _)), hf, hst]
    rfl

/-- **The block of a direct call when a request at it cannot be honoured**: the noun lacks a part of the need of
the callee, or the noun of a rider lacks a part of its sure need.  The run is a crash with the trace of the
entry, and the call is not made. -/
theorem call_block_crash {s1 : GenSf TM} (hok : StOK s1) (out : Nat)
    {pn : Need} {ret : Rets} (hpc : ∀ r ∈ flattenNeed pn, HoonMap.get s1.g.cond r = none)
    (bl : Bell) (K : List Pole) (subNed : Need)
    {md : Bool} (hpl : CallOps K bl (flattenNeed subNed) (flattenNeed pn) md ret)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA' : RidersApart rs)
    (hfail : fits subNed x = false ∨ ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    RunS (gul := gul) w (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) = some (Tone.two w.trace) := by
  have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hblk := calls_blk (s1 := s1) out hpl hpc hsc
  have eS : ∀ y, ((⟨0, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS 0 rs).map (atO y) =
      ⟨y, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS y rs := by
    intro y; rw [List.map_cons, ridersS_atO]; rfl
  have stepA : RunS (gul := gul) w (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure ⟨subNed, HoonSet.empty⟩, x, fP) :: rs)) =
      RunS (gul := gul) w (emitS s1 ⟨[], K, Termin.hop (jmp0 out)⟩) ⟨[], s1.g.bo⟩
        ((⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ (L := [⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ riders s1.g.bo rs)
      (L' := [⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++ (ridersS s1.g.bo rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s1 ([_] ++ riders s1.g.bo rs) = labs s1 ([_] ++ (ridersS s1.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [stepA]
  refine RunS_entry_crash w s1.g.bo _ _ hblk rfl (hok.soft_none (Nat.le_refl _)) ?_
  have hf : (((⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) :: ridersS s1.g.bo rs) ++ ridersE rs ++
        w.frames).filter (·.o == s1.g.bo) =
      ⟨s1.g.bo, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersS s1.g.bo rs := by
    rw [← eS, List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => Nat.ne_of_lt (hEl q hq)), filter_o_nil (fun q hq => Nat.ne_of_lt (hFl q hq)),
      List.append_nil, List.append_nil]
  rw [hf, fills_cons, fillReq_nolook]
  cases hm0 : fillNeed fP subNed x w.store with
  | none => rfl
  | some m0 =>
    show fills m0 (ridersS s1.g.bo rs) = none
    rcases hfail with hx | hr
    · have hs := fillNeed_isSome fP subNed x w.store
      rw [hm0, hx] at hs
      cases hs
    · exact fills_ridersS_none s1.g.bo rs m0 hr

end Formalization.SkaModel.RunSpec
