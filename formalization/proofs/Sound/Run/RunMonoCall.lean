import proofs.Sound.Run.RunMono
import proofs.Sound.Run.RunCallN
import proofs.Sound.Run.RunCallVw
import proofs.Sound.Run.RunVwTry
import proofs.Sound.Run.RunMonoParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The direct call at `mono` `&`: the blocks of the call, from `+mono-try-call` to the block of `+kerf`

The blocks are those of the model `monoBlocksR` (`proofs/Model/Ska/CompRingCall.lean`), where `ret` is the shape in
which the callee returns its product:

```
merged, sub-pes   new registers
merge             the block  [merged]  [%mov merged pro]  hop to out
pro-pes           a new register
regs              the registers of the product (+rets-regs of ret); r0 is the first, rest the others
[kon pro-opt]     the ops that cons the product from regs (+whole-of)
opt               the block  (call-op ~ r0), a %rtl for each of rest, then kon   hop to merge with pro-opt
pes               the block  (call-op `sub-pes pro-pes)                         hop to merge with pro-pes
o                 +mono-try-call on the need, opt and [sub-pes pes]
```

The run from the block `o` with the noun `x` in `sub-pes` (`mono_loop` of `RunMono.lean`) goes to `opt` when `x`
has every part of the callee's need and to `pes` otherwise.  Each calls and hops WITH the product as an argument
to `merge`, a block with one parameter, which moves it to `pro` and hops to `out`, the block of `+kerf`.  What
the blocks leave in registers made after `+kerf` is read by nothing from `out` on: the run from `out` with the
store that the blocks leave is the run with the requests of `pro`, of the part of the callee's need that the
blocks filled (`trim`), and of the riders (`RunS_agreeW`, two stores that agree below `re-gen`).

Contents: section 1, the run with two stores that agree below `re-gen`; section 2, the steps of the blocks
`opt`, `pes` and `merge`; section 3, the law of the blocks (`mono_block`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. Two stores that agree below `re-gen` -/

/-- `RunS_prepX` for two worlds that differ in the store only. -/
theorem RunS_prepW {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hKp : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → endsPlain (K x) = true)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (a' : Regs) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → K x = [] ∧ ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.Resp s.g.re P J (softX w.O gul s (L ++ w.frames)) (softX w.O gul s' (L' ++ w.frames)) x)
    (hE : ∀ x, x ≠ o → (HoonMap.get (unpM s.g) x).isSome = true → ∀ (st : σ) (tr : Trace) (a a2 : Regs),
      Agree s.g.re a a2 → P a2 →
      EntryRel w.O gul s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a2
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      a' ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) { w with store := a' } s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prepB hP (fun x => x < s.g.bo ∧ rank x < rank o) K o (fun x _ => hKp x) bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (hX o hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ w.st w.store a' w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx hbx st tr a a2 hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) hbx st tr a a2 hA hp
  · intro x hx
    cases he : HoonMap.get s.soft x with
    | none => exact Or.inl ⟨softX_inert he, softX_inert (hX x he)⟩
    | some e =>
      obtain ⟨hK, hRe⟩ := hR x e he
      exact Or.inr ⟨hK, hRe _ (fun hk => ⟨⟨hok.soft.out x e he hk, Nat.lt_trans (hrankS x e he hk) hx.2⟩, rfl⟩)⟩

set_option maxHeartbeats 800000 in
/-- **The run from an old block with a store that agrees below `re-gen` with the store that some requests at it
give** (`RunS_agreeQ` of `RunMono.lean` for two stores): the run reads no register at or above `re-gen`. -/
theorem RunS_agreeW {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (a' : Regs) (Q Q' L : List Req) (hQ : ∀ q ∈ Q, q.o = t) (hQ' : ∀ q ∈ Q', q.o = t)
    (hq : FRel s.g.re (fills w.store Q) (fills a' Q'))
    (hreg : ∀ e ∈ L ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    RunS (gul := gul) { w with store := a' } s (jmp0 t) (Q' ++ L) = RunS (gul := gul) w s (jmp0 t) (Q ++ L) := by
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
  refine RunS_prepW (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun _ _ => rfl) (fun x => ?_) t
    ⟨bt, hbt, hpt⟩ hso w a' (Q ++ L) (Q' ++ L) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O gul he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.pros x e he hk).1) (fun _ _ _ _ _ _ => trivial) J hJ
    · intro a a2 hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a2) =
          e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1, List.append_assoc, List.append_assoc, pend_append_none Q hql, pend_append_none Q' hql']
      exact TakenR.refl _ _ _ _
  · intro x hxt hx st tr a a2 hA _
    refine entryRel_nil w.O gul st tr _ a2 _ ?_
    simp only [List.append_assoc, List.filter_append, fQ x hxt, fQ' x hxt, List.nil_append]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O gul w.st w.trace _ a' _ ?_
    simp only [List.append_assoc, List.filter_append, gQ, gQ']
    rw [fills_append w.store Q, fills_append a' Q']
    cases e1 : fills w.store Q <;> cases e2 : fills a' Q' <;> rw [e1, e2] at hq
    · trivial
    · exact hq.elim
    · exact hq.elim
    · exact FRel.fills _ hq

/-! ## 2. The steps of the blocks `opt`, `pes` and `merge` -/

/-- The step of the block `[~ [op]~ %hop ~[`d] t]` for a call op: the oracle's answer, and on a product the hop
with the register of the product as the argument. -/
theorem blockStep_callArg (O : Oracle σ) (scry : Noun) (pl : Pole) (a : Bell) (v : List Nat) (d o t : Nat)
    (rqs : List Req) (st st' : σ) (regs m1 : Regs) (trace : Trace) (vs : List Noun) (ton : Tone)
    (hpl : CallOp pl a v d true)
    (h : fills regs rqs = some m1) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a true vs trace scry = some (ton, st')) :
    blockStep O scry ⟨[], [pl], Termin.hop ⟨[some d], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      match ton with
      | Tone.zero p => some (.inr (st', store d p m1, trace, ⟨[some d], t⟩))
      | Tone.one b => some (.inl (Tone.one b, st'))
      | Tone.two tr => some (.inl (Tone.two tr, st')) := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  obtain ⟨s, rfl, hpl⟩ := hpl
  obtain ⟨x, hx, rfl⟩ : ∃ x, read s m1 = some x ∧ vs = [x] := by
    cases hx : read s m1 with
    | none => simp [List.mapM_cons, hx] at hv
    | some x =>
      simp [List.mapM_cons, List.mapM_nil, hx] at hv
      exact ⟨x, rfl, hv.symm⟩
  rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> cases ton <;>
    simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, hx, hO, afterCall, finStep]

/-- The step of the block `[~[mg] [%mov mg pro]~ %hop ~ t]` entered with the argument `d`, with no request at
it: the noun of `d` in `mg` and in `pro`. -/
theorem blockStep_merge (O : Oracle σ) (scry : Noun) (mg pro d t o : Nat) (st : σ) (m : Regs) (trace : Trace)
    (v : Noun) (hd : read d m = some v) (hne : d ≠ mg) :
    blockStep O scry ⟨[mg], [Pole.mov mg pro], Termin.hop ⟨[], t⟩⟩ [] st m trace ⟨[some d], o⟩ =
      some (.inr (st, HoonMap.put (HoonMap.put m mg (some v)) pro (some v), trace, ⟨[], t⟩)) := by
  have hg : HoonMap.get m d = some (some v) := by
    unfold read at hd
    cases e : HoonMap.get m d with
    | none => rw [e] at hd; cases hd
    | some u =>
      rw [e] at hd
      cases u with
      | none => cases hd
      | some v' => cases hd; rfl
  have hg2 : HoonMap.get (HoonMap.put m mg (some v)) mg = some (some v) := by
    rw [HoonMap.get_put, ite_eq_left rfl]
  simp [blockStep, evalPass, evalPassLoop, move, hg, hne, runOps, execPole, localPole, finStep, hg2]

/-! ## 3. The blocks of the call after `+kerf` -/

/-- **The blocks of the call at `mono` `&` after `+kerf`** (Hoon lines 4753 to 4776): the registers `merged` and
`sub-pes`, the block `merge`, the register `pro-pes`, the registers of the parts of the product (`+rets-regs`), the
conses of the parts (`+whole-of`), the block `opt` with the call op `plO`, the `%rtl` ops and the conses, the block `pes` with the call op `plP sub-pes pro-pes`, then `+mono-try-call`.  Gives `sub-pes` and the block that
`+mono-try-call` hands back. -/
def monoMidG (plO : Nat → Pole) (plP : Nat → Nat → Pole) (subNed : Need) (ret : Rets) (out pro : Nat) :
    CM TM (Nat × Nat) := do
  let merged ← re
  let subPes ← re
  let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
  let proPes ← re
  let regs ← retsRegs ret
  let (r0, rest) ← lest regs
  let (kon, proOpt) ← wholeOf ret regs
  let opt ← emit ⟨[], plO r0 :: (rtls rest ++ kon), Termin.hop ⟨[some proOpt], merge⟩⟩
  let pes ← emit ⟨[], [plP subPes proPes], Termin.hop ⟨[some proPes], merge⟩⟩
  let o ← monoTryCall subNed opt subPes pes
  pure (subPes, o)

/-- The registers of a call op: the product register and the argument registers. -/
theorem callOp_regs {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    Opt.aliasDst pl = some d ∧ ∀ x ∈ Opt.poleRegs pl, x = d ∨ x ∈ v := by
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      refine ⟨rfl, fun x hx => ?_⟩ <;> simpa [Opt.poleRegs] using hx
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      refine ⟨rfl, fun x hx => ?_⟩ <;> simp [Opt.poleRegs] at hx ⊢ <;> omega

/-- A call op whose registers are no proxies is its own renaming. -/
theorem callOp_ren {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md)
    (u : Nat → Nat) (hd : u d = d) (hv : ∀ x ∈ v, u x = x) : renPole u pl = pl := by
  have hm : v.map u = v := by
    conv => rhs; rw [← List.map_id v]
    exact List.map_congr_left hv
  cases md with
  | false => rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp only [renPole, hm, hd]
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    have hs : u s = s := hv s List.mem_cons_self
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp only [renPole, hs, hd]

/-- The state after the blocks `merge`, `opt` and `pes` were emitted and the registers made: `merged`,
`sub-pes`, `pro-pes`, and `k` for the parts of the product and their conses. -/
def monoS2 (KO : List Pole) (dO k : Nat) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) : GenSf TM :=
  emitS (emitS (reMore (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k)
    ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩)
    ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩

theorem monoS2_cond (KO : List Pole) (dO k : Nat) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) :
    (monoS2 KO dO k plP s1 out pro).g.cond = s1.g.cond := rfl

/-- (JUMPS) of the three blocks of the call: they hop to `out` and to the first of them. -/
theorem monoS2_jmps (KO : List Pole) (dO k : Nat) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) :
    Jmps s1 (monoS2 KO dO k plP s1 out pro) (fun t => t = out) := by
  intro t ht hn hj
  have j0 : NoJmp (reS (reS s1)) t := hj.same rfl rfl
  have j1 := j0.emit ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩
    (by simp [finTargets, jmp0]; exact hn)
  have j2 : NoJmp (reMore (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro],
      Termin.hop (jmp0 out)⟩)) k) t := j1.same rfl rfl
  exact (j2.emit _ (by simp [finTargets]; omega)).emit _ (by simp [finTargets]; omega)

/-- (EPI-DOM) of the three blocks of the call: new blocks that hop to `out` and to the first of them. -/
theorem monoS2_ej {s1 : GenSf TM} (hok : StOK s1) (KO : List Pole) (dO k : Nat) (plP : Nat → Nat → Pole) (out pro : Nat) :
    EJ s1.g.bo s1 (monoS2 KO dO k plP s1 out pro) (fun t => t = out) := by
  refine EJ.news hok.elt rfl (fun o ho => ?_) (fun o b ho hb t ht => ?_)
  · simp only [monoS2, emitS, reS, reMore, HoonMap.get_put]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [monoS2, emitS, reS, reMore, HoonMap.get_put] at hb
    split at hb
    · cases hb; simp [finTargets] at ht; omega
    · split at hb
      · cases hb; simp [finTargets] at ht; omega
      · split at hb
        · cases hb; simp [finTargets, jmp0] at ht; exact Or.inr ht
        · have := (hok.lab o b hb).1; omega

/-- Nothing jumps to the blocks `opt` and `pes`, nor to a label behind them. -/
theorem monoS2_noJmp {s1 : GenSf TM} (hok : StOK s1) (KO : List Pole) (dO k : Nat) (plP : Nat → Nat → Pole) {out : Nat}
    (pro : Nat) (hout : out < s1.g.bo) {t : Nat} (ht : s1.g.bo + 1 ≤ t) : NoJmp (monoS2 KO dO k plP s1 out pro) t := by
  have j0 : NoJmp (reS (reS s1)) t := (NoJmp.of_ge hok (by omega)).same rfl rfl
  have j1 := j0.emit ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩
    (by simp [finTargets, jmp0]; omega)
  have j2 : NoJmp (reMore (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro],
      Termin.hop (jmp0 out)⟩)) k) t := j1.same rfl rfl
  exact (j2.emit _ (by simp [finTargets]; omega)).emit _ (by simp [finTargets]; omega)

/-- (DEFS) of the three blocks of the call: they write `pro` and three of the four new registers, not
`sub-pes`. -/
theorem monoS2_nodef {s1 : GenSf TM} (hok : StOK s1) {bl : Bell} {KO : List Pole} {dO k : Nat}
    {plP : Nat → Nat → Pole} {subV : List Nat} {mdO : Bool} {ret : Rets} {np : Prop}
    (W : OptOps KO dO (s1.g.re + 3) (s1.g.re + 3 + k) bl subV mdO ret np)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true) {out pro x : Nat}
    (hpc : HoonMap.get s1.g.cond pro = none) (hN : NoDef s1 x) (hxp : x ≠ pro)
    (hx : x < s1.g.re ∨ x = s1.g.re + 1) : NoDef (monoS2 KO dO k plP s1 out pro) x := by
  have n0 : NoDef (reS (reS s1)) x := hN.same rfl rfl rfl
  have n1 := n0.emit ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩ (fun d hd e => by
    have e' : unproxy s1.g.cond d = x := e
    have hd' : d = s1.g.re ∨ d = pro := by
      simp [Opt.blockDefs, Opt.aliasDst] at hd
      omega
    rcases hd' with hd' | hd'
    · rw [hd', unproxy_ge hok (Nat.le_refl _)] at e'; omega
    · rw [hd', unproxy_fix hpc] at e'; exact hxp e'.symm)
  have n2 : NoDef (reMore (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro],
      Termin.hop (jmp0 out)⟩)) k) x := n1.same rfl rfl rfl
  refine (n2.emit _ (fun d hd e => ?_)).emit _ (fun d hd e => ?_)
  · have e' : unproxy s1.g.cond d = x := e
    have hd' := W.dst d (by simpa [Opt.blockDefs] using hd)
    rw [unproxy_ge hok (by omega)] at e'; omega
  · have e' : unproxy s1.g.cond d = x := e
    rw [callOp_defs (hplP _ _) _ d hd, unproxy_ge hok (by omega)] at e'; omega

set_option maxHeartbeats 1600000 in
/-- **The state of the blocks of the call**: `monoMidG` from `s1` is the three blocks, then `+mono-try-call` from
`monoS2`.  Nothing old is changed, and in the open code of `monoS2` the three blocks are as emitted. -/
theorem monoMid_cases {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets} (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3)) :
    subPes = s1.g.re + 1 ∧ ∃ KO dO k, OptOps KO dO (s1.g.re + 3) (s1.g.re + 3 + k) bl (flattenNeed subNed) mdO ret
        (∀ d, (plO d).partsOf = none) ∧
      MonoExt s1 (monoS2 KO dO k plP s1 out pro) ∧
      liftS (monoTryLoop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1)) (monoS2 KO dO k plP s1 out pro) =
        some (o, s3) ∧
      HoonMap.get (unpM (monoS2 KO dO k plP s1 out pro).g) s1.g.bo =
        some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ ∧
      HoonMap.get (unpM (monoS2 KO dO k plP s1 out pro).g) (s1.g.bo + 1) =
        some ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩ ∧
      HoonMap.get (unpM (monoS2 KO dO k plP s1 out pro).g) (s1.g.bo + 2) =
        some ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ := by
  unfold monoMidG at h
  obtain ⟨mg, sA, hA, h⟩ := liftS_bind_some h
  cases (re_eq s1).symm.trans hA
  obtain ⟨sp, sB, hB, h⟩ := liftS_bind_some h
  cases (re_eq (reS s1)).symm.trans hB
  obtain ⟨me, sC, hC, h⟩ := liftS_bind_some h
  have okB : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  cases (emit_eq (reS (reS s1)) _ okB.nodrop).symm.trans hC
  have XM := MonoExt.emit okB hsn0 ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩
    (by intro t ht; simp [finTargets, jmp0] at ht; show t < s1.g.bo; omega)
    (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; show x < s1.g.re + 2; omega)
    (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; show x < s1.g.re + 2; omega)
  obtain ⟨pp, sD, hD, h⟩ := liftS_bind_some h
  cases (re_eq _).symm.trans hD
  have okD := StOK_re XM.ok
  obtain ⟨regs, sE, hE, h⟩ := liftS_bind_some h
  cases (liftS_retsRegs ret _).symm.trans hE
  obtain ⟨⟨r0, rest⟩, sL, hL, h⟩ := liftS_bind_some h
  obtain ⟨hr, rfl⟩ := lest_inv hL
  obtain ⟨⟨kon, dO⟩, sW, hW, h⟩ := liftS_bind_some h
  have hlo : ∀ r ∈ flattenNeed subNed, r < s1.g.re + 3 := fun r hr => Nat.lt_of_lt_of_le (hsr r hr) (by omega)
  obtain ⟨c, rfl, C⟩ := liftS_wholeOf hW (by exact List.length_range') (fun x hx => by
    rw [List.mem_range'_1] at hx; exact hx.2)
  have W0 : OptOps (plO r0 :: (rtls rest ++ kon)) dO (s1.g.re + 3) (s1.g.re + 3 + (ret.size + c)) bl
      (flattenNeed subNed) mdO ret ((plO r0).partsOf = none) :=
    OptOps.mk' (hplO r0) (hno r0) hr hlo (by omega) (by rw [← hr]; exact C)
  have W : OptOps (plO r0 :: (rtls rest ++ kon)) dO (s1.g.re + 3) (s1.g.re + 3 + (ret.size + c)) bl
      (flattenNeed subNed) mdO ret (∀ d, (plO d).partsOf = none) := W0.weaken (fun h => h r0)
  dsimp only at h
  generalize hKO : plO r0 :: (rtls rest ++ kon) = KO at h W
  generalize ret.size + c = k at h W
  have hkp := W.dO_mem
  have XR := MonoExt.more okD k
  have okE := XR.ok
  obtain ⟨op, sF, hF, h⟩ := liftS_bind_some h
  cases (emit_eq _ _ okE.nodrop).symm.trans hF
  have rP := callOp_regs (hplP (s1.g.re + 1) (s1.g.re + 2))
  have XO := MonoExt.emit okE hsn0 ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩
    (by intro t ht; simp [finTargets] at ht; show t < s1.g.bo + 1; omega)
    (by
      intro x hx
      exact (W.dst x (by simpa [Opt.blockDefs] using hx)).2)
    (by
      intro x hx
      show x < s1.g.re + 3 + k
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
        rcases W.regs p hp x hx with h1 | h1
        · have := hsr x h1; omega
        · exact (W.dst x h1).2
      · simp [Opt.finRegs, Opt.jmpRegs] at hx; omega)
  obtain ⟨pe, sG, hG, h⟩ := liftS_bind_some h
  cases (emit_eq _ _ XO.ok.nodrop).symm.trans hG
  have XP := MonoExt.emit XO.ok hsn0 ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩
    (by intro t ht; simp [finTargets] at ht; show t < s1.g.bo + 2; omega)
    (by
      intro x hx
      simp [Opt.blockDefs, rP.1] at hx
      show x < s1.g.re + 3 + k; omega)
    (by
      intro x hx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Opt.finRegs, Opt.jmpRegs,
        List.mem_append] at hx
      show x < s1.g.re + 3 + k
      rcases hx with hx | hx
      · rcases rP.2 x hx with h1 | h1
        · omega
        · simp at h1; omega
      · simp at hx; omega)
  obtain ⟨o', sH, hH, h⟩ := liftS_bind_some h
  have h' : some ((s1.g.re + 1, o'), sH) = some ((subPes, o), s3) := h
  cases h'
  have c1 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have c2 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (by omega))
  have c3 : unproxy s1.g.cond (s1.g.re + 2) = s1.g.re + 2 := unproxy_fix (cond_none_of_ge hok (by omega))
  have cD : ∀ x, s1.g.re + 3 ≤ x → unproxy s1.g.cond x = x := fun x hx =>
    unproxy_fix (cond_none_of_ge hok (by omega))
  have cp : unproxy s1.g.cond pro = pro := unproxy_fix hpc
  refine ⟨rfl, KO, dO, k, W, (MonoExt.re hok).trans ((MonoExt.re (StOK_re hok)).trans (XM.trans ((MonoExt.re XM.ok).trans
    (XR.trans (XO.trans XP))))), hH, ?_, ?_, ?_⟩ <;> unfold monoS2
  · rw [get_unpM_emit_old _ _ (by show s1.g.bo < s1.g.bo + 2; omega),
      get_unpM_emit_old _ _ (by show s1.g.bo < s1.g.bo + 1; omega)]
    refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s1.g.cond) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩ = _
    simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, c1, cp]
  · rw [get_unpM_emit_old _ _ (by show s1.g.bo + 1 < s1.g.bo + 2; omega)]
    refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s1.g.cond) ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩ = _
    show (⟨[], KO.map (renPole (unproxy s1.g.cond)), Termin.hop ⟨[some (unproxy s1.g.cond dO)], s1.g.bo⟩⟩ : Blob) = _
    rw [W.ren _ cD (fun x hx => unproxy_fix (hsc x hx)), cD dO hkp.1]
  · refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s1.g.cond) ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)],
      Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ = _
    simp only [renBlob, renFin, renJmp, List.map, Option.map, c3,
      callOp_ren (hplP (s1.g.re + 1) (s1.g.re + 2)) _ c3 (fun x hx => by simp at hx; rw [hx]; exact c2)]

/-! ## 4. The law of the blocks of the call -/

/-- The requests of riders at a block honoured on a store do not depend on the block. -/
theorem fills_ridersS_at (o t : Nat) (rs : List Rider) (m : Regs) :
    fills m (ridersS o rs) = fills m (ridersS t rs) := by
  rw [← ridersS_atO o t rs, fills_atO]

set_option maxHeartbeats 6400000 in
/-- **(MONO), the blocks of a direct call at `mono` `&`**.  In the state after the blocks (`monoMidG` from `s1`, the
state after `+kerf`), the run from the block that `+mono-try-call` hands back, with the noun `x` requested in
`sub-pes` and the riders, when every rider's noun has its parts: if `x` has every part of the callee's need, the block
`opt` calls with them (the oracle answers `tonO`), and otherwise the block `pes` calls with `x` whole (`tonP`).  On a
product `v`, the run of `s1` from `out` with `v` in `pro`, the part of the need that the blocks of `+mono-try-call`
filled (`trim`), and the riders; otherwise the block or the crash that the oracle answers. -/
theorem mono_block {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) (out pro : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hsout : HoonMap.get s1.soft out = none)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    (bl : Bell) (plO : Nat → Pole) (plP : Nat → Nat → Pole) (subNed : Need) {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets}
    (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one) (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hnl : ordNoLax (needToOrd subNed) = true) (hnd : (flattenNeed subNed).Nodup)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA : RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, A 0, whole) ::
      (ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs))
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (tonO tonP : Tone)
    (hO : fits subNed x = true → ∀ vals, split (needToOrd subNed) x = some vals →
      w.O.call w.st bl mdO vals w.trace gul = some (tonO, w.st))
    (hR : fits subNed x = true → ∀ v, tonO = Tone.zero v →
      ((∀ d, (plO d).partsOf = none) ∨ w.O.rets w.st bl = some ret) ∧ (ret.parts v).isSome = true)
    (hP : fits subNed x = false → w.O.call w.st bl true [x] w.trace gul = some (tonP, w.st)) :
    RunS (gul := gul) w s3 (jmp0 o) (riders o ((ofSure (lazyReg subPes), x, fP) :: rs)) =
      match (if fits subNed x = true then tonO else tonP) with
      | Tone.zero v => RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
          (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs))
      | Tone.one b => some (Tone.one b)
      | Tone.two tr => some (Tone.two tr) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have hout : out < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, hbM, hbO, hbP⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  have e2bo : (monoS2 KO dO k plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  obtain ⟨⟨XL, JL⟩, DL, PL⟩ := mono_loop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  have X3 : MonoExt s1 s3 := X2.trans XL
  have hok3 : StOK s3 := X3.ok
  have hso3 : ∀ y, s1.g.bo ≤ y → HoonMap.get s3.soft y = none := fun y hy => by
    rw [X3.soft]; exact hok.soft_none hy
  have hfr3 : ∀ y, y < s1.g.bo + 3 → HoonMap.get (unpM s3.g) y = HoonMap.get (unpM (monoS2 KO dO k plP s1 out pro).g) y :=
    fun y hy => XL.frame y (by rw [e2bo]; exact hy)
  have hoge : s1.g.bo + 1 ≤ o := by
    rcases DL with ⟨e, _⟩ | ⟨h1, _, _⟩
    · omega
    · rw [e2bo] at h1; omega
  have hbo : ∃ b, HoonMap.get (unpM s3.g) o = some b ∧ b.par = [] := by
    rcases DL with ⟨e, _⟩ | ⟨_, _, hb⟩
    · rw [e, hfr3 _ (by omega), hbO]; exact ⟨_, rfl, rfl⟩
    · exact hb
  have hRA2 : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) := (List.pairwise_cons.1 hRA).2
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA2).2
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hrl : ∀ r ∈ rs, ∀ y ∈ flattenNeed r.1.sure.ned, y < s1.g.re := hN.sure_lt
  -- the requests at the block of `+mono-try-call`: `sub-pes`, then the sure parts of the riders
  let S : List Req := ⟨0, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩ :: ridersS 0 rs
  let E : List Req := ridersE rs
  have eS : S.map (atO o) = ⟨o, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩ :: ridersS o rs := by
    show (_ :: ridersS 0 rs).map (atO o) = _
    rw [List.map_cons, ridersS_atO]; rfl
  have n1 : HoonMap.get s3.sofp o = none := by rw [X3.sofp]; exact hok.sofp_none (by omega)
  have stepA : RunS (gul := gul) w s3 (jmp0 o) (riders o ((ofSure (lazyReg (s1.g.re + 1)), x, fP) :: rs)) =
      RunS (gul := gul) w s3 ⟨[], o⟩ (S.map (atO o) ++ E) := by
    rw [eS]
    refine RunS_reqEq w _ (L := [⟨o, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩] ++ riders o rs)
      (L' := [⟨o, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩] ++ (ridersS o rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s3 ([_] ++ riders o rs) = labs s3 ([_] ++ (ridersS o rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [show (lazyReg (s1.g.re + 1) : Sure LS) = lazyReg (s1.g.re + 1) from rfl, stepA, RunS_eq]
  let RQ : List Req := (S.map (atO o) ++ E) ++ w.frames
  have hfo : RQ.filter (·.o == o) = S.map (atO o) := by
    show ((S.map (atO o) ++ E) ++ w.frames).filter (·.o == o) = _
    rw [List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => by have := hEl q hq; omega), filter_o_nil (fun q hq => by have := hFl q hq; omega),
      List.append_nil, List.append_nil]
  have hfy : ∀ y, s1.g.bo ≤ y → y ≠ o → RQ.filter (·.o == y) = [] := by
    intro y hy hyo
    show ((S.map (atO o) ++ E) ++ w.frames).filter (·.o == y) = _
    rw [List.filter_append, List.filter_append, filter_atO_ne (Ne.symm hyo),
      filter_o_nil (fun q hq => by have := hEl q hq; omega), filter_o_nil (fun q hq => by have := hFl q hq; omega)]
    rfl
  -- the store after the requests at the block of `+mono-try-call`
  have hsome := fills_ridersS_isSome 0 rs (HoonMap.put w.store (s1.g.re + 1) (some x)) hH
  cases hm1 : fills (HoonMap.put w.store (s1.g.re + 1) (some x)) (ridersS 0 rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : fills w.store (S.map (atO o)) = some m1 := by
    rw [fills_atO]
    show fills w.store (_ :: ridersS 0 rs) = _
    rw [fills_cons, fillReq_this, Option.bind_some]
    exact hm1
  have noR : ∀ q ∈ ridersS 0 rs, ∀ y, s1.g.re ≤ y → y ∉ flattenNeed q.sur.ned := by
    intro q hq y hy hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hrl rd hrd y hin
    omega
  have hrx : read (s1.g.re + 1) m1 = some x := by
    rw [read_congr (fills_get _ _ _ hm1 (s1.g.re + 1) (fun q hq => noR q hq _ (by omega)))]
    exact read_put _ _ _
  -- `+mono-try-call`: to `opt` or `pes`, with the need filled as far as the blocks went
  obtain ⟨m0', m', mF, J1, hf0, hmF, AF⟩ : ∃ m0' m' mF,
      runSoft w.O (unpM s3.g) (softX w.O gul s3 RQ) RQ gul w.st w.store w.trace ⟨[], o⟩ =
        runSoft w.O (unpM s3.g) (softX w.O gul s3 RQ) RQ gul w.st m0' w.trace
          ⟨[], if fits subNed x = true then s1.g.bo + 1 else s1.g.bo + 2⟩ ∧
      fills m0' (RQ.filter (·.o == if fits subNed x = true then s1.g.bo + 1 else s1.g.bo + 2)) = some m' ∧
      fillNeed whole (trim subNed x) x m1 = some mF ∧ Agree (s1.g.re + 3 + k) mF m' := by
    rcases DL with ⟨e, hn⟩ | ⟨h1, h2, _⟩
    · subst hn
      refine ⟨w.store, m1, m1, ?_, ?_, by simp [trim, fillNeed], Agree.refl _ _⟩
      · simp only [fits, ite_true]; rw [e]
      · simp only [fits, ite_true]; rw [← e, hfo]; exact hS1
    · rw [e2bo] at h1
      obtain ⟨m', mF, J, hmF, AF⟩ := PL w.O gul (unpM s3.g) (softX w.O gul s3 RQ) RQ
        (fun y hy1 hy2 => ⟨rfl, softX_inert (hso3 y (by rw [e2bo] at hy1; omega)),
          fun hyo => hfy y (by rw [e2bo] at hy1; omega) hyo⟩)
        w.st w.store m1 w.trace x (fun e => by omega) (fun _ => by rw [hfo]; exact hS1) hrx
      refine ⟨m', m', mF, J, ?_, hmF, AF⟩
      rw [hfy _ (by split <;> omega) (by split <;> omega)]
      rfl
  rw [J1]
  -- the store that the goal side asks for at `out`: the riders, the part of the need, the product
  have hsome2 := fills_ridersS_isSome out rs w.store hH
  cases hmR : fills w.store (ridersS out rs) with
  | none => rw [hmR] at hsome2; cases hsome2
  | some mR =>
  have AR : Agree s1.g.re mR m1 := by
    have := fills_agree (N := s1.g.re) (ridersS 0 rs) w.store (HoonMap.put w.store (s1.g.re + 1) (some x))
      (Agree.put_right (Agree.refl _ _) _ _ (by omega))
    rw [fills_ridersS_at 0 out rs w.store, hmR, hm1] at this
    exact this
  have hmT := fillNeed_agree (N := s1.g.re) whole (trim subNed x) x mR m1 AR
  rw [hmF] at hmT
  cases hmT' : fillNeed whole (trim subNed x) x mR with
  | none => rw [hmT'] at hmT; exact hmT.elim
  | some mT =>
  rw [hmT'] at hmT
  have AT : Agree s1.g.re mT m' := hmT.trans (AF.le (by omega))
  have hrq : ∀ e ∈ ridersE rs ++ w.frames, ∀ y ∈ flattenNeed e.sur.ned, y < s1.g.re := by
    intro e he y hy
    rcases List.mem_append.1 he with he | he
    · obtain ⟨rd, hrd, hall⟩ := ridersE_regs he
      exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 y (hall y hy)
    · exact ((hW.frames e he).2 y hy).1
  have hpa := (List.pairwise_cons.1 hRA).1
  have hsa := (List.pairwise_cons.1 hRA2).1
  have hRAR : ∀ v0 : Noun, RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v0, whole) ::
      (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs) := by
    intro v0
    refine List.pairwise_cons.2 ⟨fun y hy z hz hz' => ?_, List.pairwise_cons.2 ⟨fun y hy z hz hz' => ?_, hRA'⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · have hz2 : z ∈ lazyRegs (ofSure (⟨trim subNed x, HoonSet.empty⟩ : Sure LS)) := hz'
        rw [lazyRegs_ofSure] at hz2
        exact hpa _ List.mem_cons_self z hz (by rw [lazyRegs_ofSure]; exact trim_regs _ _ z hz2)
      · exact hpa y (List.mem_cons_of_mem _ hy) z hz hz'
    · have hz2 : z ∈ lazyRegs (ofSure (⟨trim subNed x, HoonSet.empty⟩ : Sure LS)) := hz
      rw [lazyRegs_ofSure] at hz2
      exact hsa y hy z (by rw [lazyRegs_ofSure]; exact trim_regs _ _ z hz2) hz'
  -- the run from a block of the call: its step, the hop to `merge`, the hop to `out`
  have core : ∀ (T pr : Nat) (KB : List Pole) (ton : Tone),
      HoonMap.get (unpM s3.g) T = some ⟨[], KB, Termin.hop ⟨[some pr], s1.g.bo⟩⟩ →
      s1.g.bo + 1 ≤ T → s1.g.re + 2 ≤ pr →
      (match ton with
        | Tone.zero v => ∃ m2, blockStep w.O gul ⟨[], KB, Termin.hop ⟨[some pr], s1.g.bo⟩⟩ [] w.st m' w.trace ⟨[], T⟩ =
              some (.inr (w.st, m2, w.trace, ⟨[some pr], s1.g.bo⟩)) ∧ read pr m2 = some v ∧
            ∀ x, x < s1.g.re → HoonMap.get m2 x = HoonMap.get m' x
        | Tone.one b => blockStep w.O gul ⟨[], KB, Termin.hop ⟨[some pr], s1.g.bo⟩⟩ [] w.st m' w.trace ⟨[], T⟩ =
            some (.inl (Tone.one b, w.st))
        | Tone.two tr => blockStep w.O gul ⟨[], KB, Termin.hop ⟨[some pr], s1.g.bo⟩⟩ [] w.st m' w.trace ⟨[], T⟩ =
            some (.inl (Tone.two tr, w.st))) →
      fills m0' (RQ.filter (·.o == T)) = some m' →
      (runSoft w.O (unpM s3.g) (softX w.O gul s3 RQ) RQ gul w.st m0' w.trace ⟨[], T⟩).map (·.1) =
        match ton with
        | Tone.zero v => RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
            (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs))
        | Tone.one b => some (Tone.one b)
        | Tone.two tr => some (Tone.two tr) := by
    intro T pr KB ton hbT hT1 hpr1 hst hfT
    rw [runSoft_stepI hbT (softX_inert (hso3 T (by omega))), blockStep_fills _ _ _ rfl _ _ _ _ _ _ hfT]
    cases ton with
    | one b => rw [show blockStep w.O gul _ [] w.st m' w.trace _ = _ from hst]; rfl
    | two tr => rw [show blockStep w.O gul _ [] w.st m' w.trace _ = _ from hst]; rfl
    | zero v =>
    obtain ⟨m2, hstep, hrd, hold⟩ := hst
    rw [hstep]
    simp only [Option.bind_some, runCont]
    have hbM3 : HoonMap.get (unpM s3.g) s1.g.bo =
        some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
      rw [hfr3 _ (by omega)]; exact hbM
    rw [runSoft_stepI (j := ⟨[some pr], s1.g.bo⟩) hbM3 (softX_inert (hso3 _ (Nat.le_refl _))),
      hfy s1.g.bo (Nat.le_refl _) (by omega),
      blockStep_merge w.O gul s1.g.re pro pr out s1.g.bo w.st m2 w.trace v hrd (by omega)]
    simp only [Option.bind_some, runCont]
    -- the store at `out`
    let mo : Regs := HoonMap.put (HoonMap.put m2 s1.g.re (some v)) pro (some v)
    have J3 : (runSoft w.O (unpM s3.g) (softX w.O gul s3 RQ) RQ gul w.st mo w.trace ⟨[], out⟩).map (·.1) =
        RunS (gul := gul) { w with store := mo } s1 ⟨[], out⟩ (([] : List Req).map (atO out) ++ E) :=
      RunS_enter_at (gul := gul) (s' := s3) hok X3.frame X3.soft X3.sofp X3.cond o (by omega) out bt hbt hpt
        { w with store := mo } S [] E hEl hFl mo rfl
    refine J3.trans ?_
    let Q : List Req := ridersS out rs ++
      [⟨out, ⟨trim subNed x, HoonSet.empty⟩, x, whole⟩, ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩]
    have hQ : fills w.store Q = some (HoonMap.put mT pro (some v)) := by
      show fills w.store (ridersS out rs ++ _) = _
      rw [fills_append, hmR, Option.bind_some, fills_cons, fillReq_nolook, hmT', Option.bind_some, fills_cons,
        fillReq_this]
      rfl
    have J4 := RunS_agreeW (gul := gul) hok out ⟨bt, hbt, hpt⟩ hsout w mo Q [] E
      (fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · simp only [ridersS, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; rfl
        · simp at hq; rcases hq with rfl | rfl <;> rfl)
      (fun q hq => by cases hq) (by
        rw [hQ]
        show Agree s1.g.re (HoonMap.put mT pro (some v)) mo
        exact (((AT.trans hold).put_right s1.g.re _ (Nat.le_refl _)).put pro (some v))) hrq
    refine J4.trans ?_
    have n2 : HoonMap.get s1.sofp out = none := hok.not_label (by rw [hbt]; rfl)
    refine RunS_reqEq w _ ?_ ?_
    · have hap1 : Apart (ridersS out rs) [⟨out, ⟨trim subNed x, HoonSet.empty⟩, x, whole⟩,
          ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩] := by
        intro q hq e he z hz hz'
        simp only [ridersS, List.mem_map] at hq
        obtain ⟨rd, hrd, rfl⟩ := hq
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (List.pairwise_cons.1 (List.pairwise_cons.1 (hRAR v)).2).1 rd hrd z (by rw [lazyRegs_ofSure]; exact hz')
            (mem_lazyRegs.2 (Or.inl hz))
        · exact (List.pairwise_cons.1 (hRAR v)).1 rd (List.mem_cons_of_mem _ hrd) z (by rw [lazyRegs_ofSure]; exact hz')
            (mem_lazyRegs.2 (Or.inl hz))
      have hap2 : Apart [(⟨out, ⟨trim subNed x, HoonSet.empty⟩, x, whole⟩ : Req)]
          [⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩] := by
        intro q hq e he z hz hz'
        rw [List.mem_singleton.1 hq] at hz
        rw [List.mem_singleton.1 he] at hz'
        exact (List.pairwise_cons.1 (hRAR v)).1 _ List.mem_cons_self z (by rw [lazyRegs_ofSure]; exact hz')
          (by rw [lazyRegs_ofSure]; exact hz)
      refine (((ReqEq.swap hap1).trans ((ReqEq.swap hap2).append (ReqEq.refl _))).append (ReqEq.refl E)).trans ?_
      refine ReqEq.trans ?_ (riders_split out _ (hRAR v)).symm
      show ReqEq _ (_ :: _ :: ridersS out rs ++ (entries v (ofSure _) whole ++ (entries x (ofSure _) whole ++ E)))
      rw [entries_ofSure, entries_ofSure]
      exact ReqEq.refl _
    · rw [labs_riders n2, labs_append, labs_nil_of (fun q hq => ?_), List.nil_append]
      · rfl
      · rcases List.mem_append.1 hq with hq | hq
        · simp only [ridersS, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; exact n2
        · simp at hq; rcases hq with rfl | rfl <;> exact n2
  have hbO3 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) =
      some ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩ := by
    rw [hfr3 _ (by omega)]; exact hbO
  have hbP3 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) =
      some ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ := by
    rw [hfr3 _ (by omega)]; exact hbP
  cases hfx : fits subNed x with
  | true =>
    rw [hfx] at hf0
    simp only [↓reduceIte] at hf0 ⊢
    rw [trim_fits subNed x hfx] at hmF
    obtain ⟨vals, hsp, hrv⟩ := fill_split whole subNed x m1 mF hnl hnd hmF
    have hrv' : (flattenNeed subNed).mapM (fun r => read r m') = some vals := by
      rw [mapM_read_agree AF (flattenNeed subNed) (fun y hy => by have := hsr y hy; omega)]; exact hrv
    refine core (s1.g.bo + 1) dO KO tonO hbO3 (Nat.le_refl _) (by omega) ?_ hf0
    have hs := W.step w.O gul (s1.g.bo + 1) s1.g.bo w.st w.st m' w.trace vals tonO hrv' (hO hfx vals hsp)
      (fun p hp => (hR hfx p hp).1) (fun p hp => (hR hfx p hp).2)
    cases tonO with
    | one b => exact hs
    | two tr => exact hs
    | zero v =>
      obtain ⟨m2, e1, e2, e3⟩ := hs
      exact ⟨m2, e1, e2, fun x hx => e3 x (by omega)⟩
  | false =>
    rw [hfx] at hf0
    simp only [Bool.false_eq_true, ↓reduceIte] at hf0 ⊢
    have hrx' : read (s1.g.re + 1) m' = some x := by
      rw [read_agree AF (by omega), read_congr (fillNeed_get whole _ _ _ _ hmF (s1.g.re + 1)
        (fun hk => by have := hsr _ (trim_regs _ _ _ hk); omega))]
      exact hrx
    refine core (s1.g.bo + 2) (s1.g.re + 2) [plP (s1.g.re + 1) (s1.g.re + 2)] tonP hbP3 (by omega) (by omega) ?_ hf0
    have hs := blockStep_callArg w.O gul _ bl _ (s1.g.re + 2) (s1.g.bo + 2) s1.g.bo [] w.st w.st m' m' w.trace [x] tonP
      (hplP (s1.g.re + 1) (s1.g.re + 2)) rfl (by simp [List.mapM_cons, hrx']) (hP hfx)
    cases tonP with
    | one b => exact hs
    | two tr => exact hs
    | zero v =>
      exact ⟨_, hs, read_put _ _ _, fun y hy => by
        show HoonMap.get (HoonMap.put m' _ _) y = _
        rw [HoonMap.get_put, ite_eq_right (by omega)]⟩

/-- **A rider that lacks a part, at the blocks of the call at `mono` `&`**: the run from the block that
`+mono-try-call` hands back crashes on entry, with the trace of the entry. -/
theorem mono_block_crash {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) (out pro : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = [])
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    (bl : Bell) (plO : Nat → Pole) (plP : Nat → Nat → Pole) (subNed : Need) {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets}
    (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one) (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hex : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    RunS (gul := gul) w s3 (jmp0 o) (riders o ((ofSure (lazyReg subPes), x, fP) :: rs)) = some (Tone.two w.trace) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have hout : out < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, hbM, hbO, hbP⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  have e2bo : (monoS2 KO dO k plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  obtain ⟨⟨XL, JL⟩, DL, _⟩ := mono_loop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  have X3 : MonoExt s1 s3 := X2.trans XL
  have hfr3 : ∀ y, y < s1.g.bo + 3 → HoonMap.get (unpM s3.g) y = HoonMap.get (unpM (monoS2 KO dO k plP s1 out pro).g) y :=
    fun y hy => XL.frame y (by rw [e2bo]; exact hy)
  have hoge : s1.g.bo + 1 ≤ o := by
    rcases DL with ⟨e, _⟩ | ⟨h1, _, _⟩
    · omega
    · rw [e2bo] at h1; omega
  have hbo : ∃ b, HoonMap.get (unpM s3.g) o = some b ∧ b.par = [] := by
    rcases DL with ⟨e, _⟩ | ⟨_, _, hb⟩
    · rw [e, hfr3 _ (by omega), hbO]; exact ⟨_, rfl, rfl⟩
    · exact hb
  obtain ⟨r, hr, hno⟩ := hex
  exact RunS_rider_crash (gul := gul) o hbo (by rw [X3.soft]; exact hok.soft_none (by omega)) w _
    ⟨r, List.mem_cons_of_mem _ hr, hno⟩

/-! ## 5. The call at `mono` `&` from the blocks of the call on -/

/-- The frame facts of `MonoExt` are those of `CallExt`: nothing in the conditions is new. -/
theorem MonoExt.callExt {s s' : GenSf TM} (X : MonoExt s s') (hok : StOK s) (region : List Nat)
    (hSh : BlkShape s → BlkShape s') (hK : CelKeep s s') : CallExt s s' region where
  ok := X.ok
  shape := hSh
  celKeep := hK
  parKeep := fun _ ho h => X.noPar ho h
  bo_le := X.bo_le
  re_le := X.re_le
  frame := X.frame
  soft_old := fun o _ => by rw [X.soft]
  sofp_old := fun l _ => by rw [X.sofp]
  cond_old := fun k _ => by rw [X.cond]
  cond := fun k e h => Or.inl (by rw [X.cond] at h; exact h)
  tags := fun o _ => by rw [X.tags]
  owns := Owns.sameF X.soft (BFr.of_lt hok X.frame) X.sofp

/-- **The blocks of the call at `mono` `&`, as the ending of a direct call sees them**: `sub-pes` is the
register after the one of the merge, the frame facts hold from `s1`, and the block handed back by
`+mono-try-call` has no parameters. -/
theorem monoMid_ext {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets} (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3)) :
    subPes = s1.g.re + 1 ∧ MonoExt s1 s3 ∧ s1.g.re + 3 ≤ s3.g.re ∧ s1.g.bo + 1 ≤ o ∧
      (∃ b, HoonMap.get (unpM s3.g) o = some b ∧ b.par = []) ∧ Jmps s1 s3 (fun t => t = out) ∧
      EJ s1.g.bo s1 s3 (fun t => t = out) ∧ NoJmp s3 o ∧
      ∀ x, NoDef s1 x → x ≠ pro → x ∉ flattenNeed subNed → (x < s1.g.re ∨ x = s1.g.re + 1) → NoDef s3 x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, _, hbO, _⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  have e2bo : (monoS2 KO dO k plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  have N3 : ∀ x, NoDef s1 x → x ≠ pro → x ∉ flattenNeed subNed → (x < s1.g.re ∨ x = s1.g.re + 1) →
      NoDef s3 x := fun x hN hxp hxn hx =>
    mono_loop_nodef (s1.g.bo + 2) x subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok
      (fun t => by rw [X2.soft]; exact hsn0 t)
      (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
      (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega))
      (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
      (by rw [e2re]; omega) hxn (monoS2_nodef hok W hplP hpc hN hxp hx)
  obtain ⟨⟨XL, JL⟩, DL, _⟩ := mono_loop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  obtain ⟨EL, RL⟩ := mono_loopE (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok
    ⟨by rw [X2.soft]; exact hsn0 _, by rw [X2.soft]; exact hsn0 _⟩
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  refine ⟨rfl, X2.trans XL, by have := XL.re_le; omega, ?_, ?_,
    (monoS2_jmps KO dO k plP s1 out pro).trans JL (by rw [e2bo]; omega) (fun t ht h' => by
      rcases h' with e | e <;> omega),
    (monoS2_ej hok KO dO k plP out pro).trans EL (by rw [e2bo]; omega) (fun t h' => Or.inr ⟨by
      rcases h' with e | e <;> omega, (monoS2_noJmp hok KO dO k plP pro hout (by
      rcases h' with e | e <;> omega)).noEdge⟩),
    (by
      rcases RL with ⟨e, e'⟩ | ⟨_, h'⟩
      · rw [e, e']; exact monoS2_noJmp hok KO dO k plP pro hout (Nat.le_refl _)
      · exact h'), N3⟩
  · rcases DL with ⟨e, _⟩ | ⟨h1, _, _⟩
    · omega
    · rw [e2bo] at h1; omega
  · rcases DL with ⟨e, _⟩ | ⟨_, _, hb⟩
    · rw [e, XL.frame _ (by rw [e2bo]; omega), hbO]; exact ⟨_, rfl, rfl⟩
    · exact hb

/-- **The view across the blocks of the call at `mono` `&`** ((TRY-N)): the three view clauses between the side `([],
out, [pro])` before, read from the state with `re-gen` set back to any `R` not above, and the side `([], o,
[sub-pes])` behind the blocks `merge`, `opt`, `pes` and the loop of `+mono-try-call`.  By `Total.tryN_vwP`
(`RunMonoParts.lean`) on the blocks of `monoMid_cases`; no scaffold. -/
theorem mono_mid_vw {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets} (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    {R : Nat} (hR : R ≤ s1.g.re) :
    Total.VwG (rew s1 R) s3 [] out [pro] [] o [subPes] := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨_, _, _, _, _, _, _, NJ3, _⟩ := monoMid_ext hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, hbM, hbO, hbP⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  exact (Total.tryN_vwP hok hsn0 hout hpro X2 rfl (by rw [e2re]; omega) hsr hsc hlt hbM hbO hbP
    W.dO_def (by omega) (Nat.lt_add_of_pos_right (by decide)) W.reads
    (callOp_dstV (hplP _ _)) (fun x hx => List.mem_singleton.1 (callOp_reads (hplP _ _) x hx)) NJ3).rewBase
    rfl rfl rfl rfl rfl hR

/-- The blocks `merge`, `opt` and `pes` define new registers and the register of the product. -/
theorem monoS2_defsIn {KO : List Pole} {dO k : Nat} {plP : Nat → Nat → Pole} (s1 : GenSf TM) (out pro : Nat) {bl : Bell}
    {subV : List Nat} {mdO : Bool} {ret : Rets} {np : Prop}
    (W : OptOps KO dO (s1.g.re + 3) (s1.g.re + 3 + k) bl subV mdO ret np)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true) : DefsIn s1 (monoS2 KO dO k plP s1 out pro) [pro] := by
  have a0 : DefsIn s1 (reS (reS s1)) [pro] := (DefsIn.refl s1 [pro]).same rfl
  have a1 := a0.emitS (b := ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩) (fun d hd => by
    have hd' : d = s1.g.re ∨ d = pro := by simpa [Opt.blockDefs, Opt.aliasDst] using hd
    rcases hd' with e | e
    · exact Or.inr (by omega)
    · exact Or.inl (by rw [e]; exact List.mem_singleton_self _))
  have a2 : DefsIn s1 (reMore (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k) [pro] := a1.same rfl
  have a3 := a2.emitS (b := ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩) (fun d hd => by
    have hd' := W.dst d (by simpa [Opt.blockDefs] using hd)
    exact Or.inr (by omega))
  exact a3.emitS (fun d hd => by
    have hd' : d = s1.g.re + 2 := by
      simpa [Opt.blockDefs, (callOp_regs' (hplP (s1.g.re + 1) (s1.g.re + 2))).1] using hd
    exact Or.inr (by omega))

/-- (BLK-SHAPE) `merge = [~[merged] [%mov merged pro]~ %hop ~ out]` under the fresh label, then the two blocks of the
call that hop to it with their product.  Owed by the caller: `out` is below `bo-gen` and is no block with parameters.
((RAW-ONCE):) no block defines the register of the product. -/
theorem monoS2_shape {s1 : GenSf TM} (h : BlkShape s1) (hok : Lab s1) (KO : List Pole) (dO k : Nat)
    (plP : Nat → Nat → Pole) (out pro : Nat) (ho : out < s1.g.bo) (hob : NoPar s1 out)
    (hst : StOK s1) (hpc : HoonMap.get s1.g.cond pro = none) {bl : Bell} {subV : List Nat} {mdO : Bool}
    {ret : Rets} {np : Prop}
    (W : OptOps KO dO (s1.g.re + 3) (s1.g.re + 3 + k) bl subV mdO ret np) (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hoc : CelLab s1 out) (hpro : pro < s1.g.re) (hpf : DefFresh s1 [pro]) :
    BlkShape (monoS2 KO dO k plP s1 out pro) := by
  have L0 : Lab (reS (reS s1)) := hok
  have h0 : BlkShape (reS (reS s1)) := h.same rfl
  have hkp := W.dO_mem
  have eP : ∀ s d, opDsts [plP s d] = [d] := fun s d => by simp [opDsts, (callOp_regs' (hplP s d)).1]
  have fM : ∀ x, s1.g.re < x → DefFresh (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩) [x] := fun x hx =>
    ((hst.defFresh (l := [x]) (by intro r hr; rw [List.mem_singleton.1 hr]; omega)).same (s' := reS (reS s1))
      rfl).emitS (by
        intro r hr; rw [List.mem_singleton.1 hr]; simp [Opt.blockDefs, Opt.aliasDst]; omega)
  have h1 := h0.emitJoin L0 [s1.g.re] (by simp) [Pole.mov s1.g.re pro] (th := jmp0 out) rfl ho hob
    (hoc.same rfl) (fun d hd => by
      have hd' : d = s1.g.re ∨ d = pro := by simpa [opDsts, Opt.aliasDst] using hd
      rcases hd' with e | e
      · rw [e]; exact cond_none_of_ge hst (Nat.le_refl _)
      · rw [e]; exact hpc)
    ⟨by simp [Opt.aliasDst], fun r hr hm => by simp [Opt.aliasDst] at hr hm; omega⟩
    (DefFresh.append (l := [s1.g.re]) ((hst.defFresh (by simp)).same rfl)
      ((hpf.same rfl).sub (fun r hr => by simpa [opDsts, Opt.aliasDst] using hr)))
  have L1 := L0.emitS (b := ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)
    (fun t ht => by simp only [finTargets, jmp0, List.mem_singleton] at ht; subst ht; exact ho)
  have h2 : BlkShape (reMore (reS (emitS (reS (reS s1))
      ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k) := h1.same rfl
  have L2 : Lab (reMore (reS (emitS (reS (reS s1))
      ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k) := L1
  have gM : HoonMap.get (reMore (reS (emitS (reS (reS s1))
      ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k).g.blocks s1.g.bo =
      some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩ := by
    simp [emitS, reS, reMore, HoonMap.get_put]
  have h3 := h2.emitArg L2 KO [dO] gM rfl (by ops_celO) (hc := BodyCel.ofOps _ W.opsCel)
    (hp := fun x hx => cond_none_of_ge hst (by have := (W.dst x hx).1; omega)) (ho := W.opsCel)
    (hon := W.nodup) (hfr := fun x hx => (DefFresh.same (fM x (by have := (W.dst x hx).1; omega)) rfl) x
      (List.mem_singleton_self x))
  have L3 := L2.emitS (b := ⟨[], KO, Termin.hop ⟨[dO].map some, s1.g.bo⟩⟩)
    (fun t ht => by
      simp only [finTargets, List.mem_singleton] at ht; subst ht
      show s1.g.bo < s1.g.bo + 1; omega)
  have gM' := (get_emitS_lt _ ⟨[], KO, Termin.hop ⟨[dO].map some, s1.g.bo⟩⟩
    (show s1.g.bo < (reMore (reS (emitS (reS (reS s1))
      ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k).g.bo from by
        show s1.g.bo < s1.g.bo + 1; omega)).trans gM
  exact h3.emitArg L3 [plP (s1.g.re + 1) (s1.g.re + 2)] [s1.g.re + 2] gM' rfl (by ops_celO)
    (hc := (hplP _ _).bodyCel _)
    (hp := (hplP _ _).noPx (cond_none_of_ge hst (by omega))) (ho := (hplP _ _).opsCel)
    (hon := by rw [eP]; simp)
    (hfr := by
      rw [eP]
      refine DefFresh.emitS (DefFresh.same (fM _ (by omega)) rfl) ?_
      intro r hr
      rw [List.mem_singleton.1 hr]
      intro hm
      have := (W.dst _ (by simpa [Opt.blockDefs] using hm)).1
      omega)

/-- **(K) and (G) across the blocks of the call at `mono` `&`**: an old guarded block stays guarded, and the block
handed back (the optimistic call block, a `[%mov]` block or the test of `+mono-try-call`) is guarded. -/
theorem monoMid_cel {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets} (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3)) :
    CelKeep s1 s3 ∧ CelLab s3 o := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, _, hbO, hbP⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  have e2bo : (monoS2 KO dO k plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  have cO : CelLab (monoS2 KO dO k plP s1 out pro) (s1.g.bo + 1) :=
    CelLab.of_get (b := ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩)
      (by simp [monoS2, emitS, reS, reMore, HoonMap.get_put]) W.opsCel
  have cP : CelLab (monoS2 KO dO k plP s1 out pro) (s1.g.bo + 2) :=
    CelLab.of_get (b := ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩)
      (by simp [monoS2, emitS, reS, reMore, HoonMap.get_put]) (hplP _ _).opsCel
  have K2 : CelKeep s1 (monoS2 KO dO k plP s1 out pro) := fun o ho hc =>
    (((((hc.same (s' := reS (reS s1)) rfl).emitS_old ho
      ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩).same
        (s' := reMore (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)) k) rfl).emitS_old
      (by show o < s1.g.bo + 1; omega) _).emitS_old (by show o < s1.g.bo + 1 + 1; omega) _)
  obtain ⟨_, CL, KL⟩ := mono_loop_monoC (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok
    ⟨by rw [X2.soft]; exact hsn0 _, by rw [X2.soft]; exact hsn0 _⟩
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega)) cO cP
  exact ⟨K2.trans KL (by rw [e2bo]; omega), CL⟩

/-- **(BLK-SHAPE) across the blocks of the call at `mono` `&`**: the three blocks, then `+mono-try-call` toward
`opt` with `pes` as the way out. -/
theorem monoMid_shape {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets} (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    (hmk : SplitsNeed subNed → ∀ s d, SubOp (plP s d))
    (hob : NoPar s1 out) (hoc : CelLab s1 out)
    (hsnd : (flattenNeed subNed).Nodup) (hpf : DefFresh s1 [pro]) (hsf : DefFresh s1 (flattenNeed subNed))
    (hpn : pro ∉ flattenNeed subNed) (hS : BlkShape s1) : BlkShape s3 := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, _, hbO, hbP⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  have e2bo : (monoS2 KO dO k plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  have cO : CelLab (monoS2 KO dO k plP s1 out pro) (s1.g.bo + 1) :=
    CelLab.of_get (b := ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩)
      (by simp [monoS2, emitS, reS, reMore, HoonMap.get_put]) W.opsCel
  have cP : CelLab (monoS2 KO dO k plP s1 out pro) (s1.g.bo + 2) :=
    CelLab.of_get (b := ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩)
      (by simp [monoS2, emitS, reS, reMore, HoonMap.get_put]) (hplP _ _).opsCel
  exact (mono_loop_shape (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok
    ⟨by rw [X2.soft]; exact hsn0 _, by rw [X2.soft]; exact hsn0 _⟩
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
    (par_nil_of_unp ⟨_, hbO, rfl⟩) (par_nil_of_unp ⟨_, hbP, rfl⟩)
    (monoS2_shape hS hok.toLab KO dO k plP out pro hout hob hok hpc W hplP hoc hpro hpf)
    (fun hsp => BySub.ofOp (o := s1.g.bo + 2)
      (b := ⟨[], [plP (s1.g.re + 1) (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩)
      (by simp [monoS2, emitS, reS, reMore, HoonMap.get_put]) (List.mem_singleton.2 rfl) (hmk hsp _ _))
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega)) cO cP hsnd
    ((monoS2_defsIn s1 out pro W hplP).fresh hsf
      (fun k hk => ⟨fun h1 => hpn ((List.mem_singleton.1 h1) ▸ hk), hsr k hk⟩))).1

/-- **(NAMES) of the blocks of the call at `mono` `&`**: the blocks name `pro`, the registers of the need of the call
and new registers only. -/
theorem monoMid_quiet {s1 s3 : GenSf TM} (hok : StOK s1) (hsn0 : SoftNone s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) {ret : Rets} (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3)) :
    ∀ x ep, x < s1.g.re → x ≠ pro → x ∉ flattenNeed subNed → ep < s1.g.bo → Quiet s1 ep x → Quiet s3 ep x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, KO, dO, k, W, X2, hlt, hbM, hbO, hbP⟩ := monoMid_cases hok hsn0 hout hpro hpc hplO hno hplP hsr hsc h
  have e2re : (monoS2 KO dO k plP s1 out pro).g.re = s1.g.re + 3 + k := rfl
  have hkp := W.dO_mem
  have e2bo : (monoS2 KO dO k plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  intro x ep hx hxp hxn hep hQ
  have Q2 : Quiet (monoS2 KO dO k plP s1 out pro) ep x := by
    refine hQ.newBlocks hok hep X2.soft X2.cond X2.frame (fun y b hy hb hm => ?_)
    have hlt3 : y < s1.g.bo + 3 := unpM_lt X2.ok (by rw [hb]; rfl)
    have hy3 : y = s1.g.bo ∨ y = s1.g.bo + 1 ∨ y = s1.g.bo + 2 := by omega
    rcases hy3 with rfl | rfl | rfl
    · rw [hbM] at hb; cases hb
      simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs] at hm; omega
    · rw [hbO] at hb; cases hb
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 hm
        rcases W.regs p hp x hm with h1 | h1
        · exact hxn h1
        · have := (W.dst x h1).1; omega
      · simp [Opt.finRegs, Opt.jmpRegs] at hm; omega
    · rw [hbP] at hb; cases hb
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Opt.finRegs, Opt.jmpRegs,
        List.mem_append] at hm
      rcases hm with hm | hm
      · rcases (callOp_regs (hplP (s1.g.re + 1) (s1.g.re + 2))).2 x hm with h1 | h1
        · omega
        · simp at h1; omega
      · simp at hm; omega
  exact mono_loop_quiet (s1.g.bo + 2) x ep subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok
    (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
    (by rw [e2re]; omega) (by omega) hxn (by rw [e2bo]; omega) Q2

/-- **What the proof of the call at `mono` `&` takes of the need of the call and of the op of its first block**
(the block `opt`, entered when the product of the subject part has the parts of the need).  `md` false: the op
is on the registers of the need `bNed`, the callee's need (`%cal`, `%caf`, `%cam`).  `md` true: the op hands the
subject whole to the subject version of the callee, and `bNed` is `this` (`%csm` of a memo key that is a cell).
The fields: the need holds no `%lax`, and the oracle answers the op as the code table does on a subject that
fits the bell and has the parts.  The second block (`pes`) calls the subject version on the subject whole, which
(ORACLE-S) answers on every subject that fits the bell. -/
structure MonoNeedOKA (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (md : Bool) (bNed : NeedOrd) :
    Prop where
  nolax : ordNoLax bNed = true
  oracle : ∀ {σ : Type} (O : Oracle σ) (n : Nat), OracleAtA O ans gul code env (n + 1) 0 → ∀ st nb x vals t r, code b = some nb →
    SkaModel.Fits b.less x → split bNed x = some vals → ans.ask n t x b = some r → traceG t →
    sameAnswer (O.call st b md vals t gul) (some (r, st))

/-- The op on the registers of the callee's need. -/
theorem MonoNeedOKA.ofNeed {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hen : EnvOK (gul := gul) env snd code) {b : Bell} {bNed : NeedOrd} (hbn : env.need b = some bNed) :
    MonoNeedOKA ans gul env code b false bNed where
  nolax := hen.nolax b bNed hbn
  oracle := fun O n hO st nb x vals t r hnb hfit hv hr =>
    hO.args st b nb x vals t r n (Nat.lt_succ_self n) hnb hfit (by rw [hbn]; exact hv) hr

/-- The op of the subject version on the subject whole: (ORACLE-S). -/
theorem MonoNeedOKA.whole {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} :
    MonoNeedOKA ans gul env code b true NeedOrd.this where
  nolax := rfl
  oracle := fun O n hO st nb x vals t r hnb hfit hv hr => by
    have e : vals = [x] := by cases hv; rfl
    rw [e]
    exact hO.subj st b nb x t r n (by omega) hnb hfit hr

set_option maxHeartbeats 3200000 in
/-- **The direct call at `mono` `&`, from the blocks of the call on** (Hoon lines 4730 to 4778 and the ending
4178 to 4193), from a state with no soft call open: the blocks `merge`, `opt`, `pes` and those of
`+mono-try-call` in the state `s1` (`monoMidG`), then the ending shared by the paths of a direct call
(`direct_tail`) toward the need `this sub-pes`.  `sa` is the state before `+need-ord-alloc-regs`.  (RUN) is in
the form of `call_mid`, and the product of the subject part rides on toward `out` with the part of the need of
the call that it has (`trim`): the call is made whether or not it has every part, by `opt` on the registers of
the need, by `pes` on the subject whole.  No (SOUND) and no (SURE) is used.  A rider that lacks a part of its
need rides on a call that is not hinted only, whose callee returns ((PURE)). -/
theorem mono_mid (env : CallEnv) (code : Bell → Option Nomm) (hc : CodeOK libT code) (hpu : PureOK (gul := gul) env code)
    (hrs : EnvRets env.rets code gul)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) SoftNone rp env code p) (hq : RunLawNGA ans gul (Ents E) SoftNone rq env code q)
    (region : List Nat) {sa s1 s3 s4 s5 s6 sb : GenSf TM} {M : Nat} (hok : StOK sa)
    {bNed : NeedOrd} {mdO : Bool} (hmn : MonoNeedOKA ans gul env code b mdO bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    {out pro : Nat} (MID : CallMid sa M s1 out [pro]) (hp1 : SoftNone s1)
    (plO : Nat → Pole) (plP : Nat → Nat → Pole)
    (hplO : ∀ d, CallOp (plO d) b (flattenNeed subNed) d mdO) {ret : Rets}
    (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hrt : (∀ d, (plO d).partsOf = none) ∨ mdO = false ∧ env.rets b = some ret)
    (hplP : ∀ s d, CallOp (plP s d) b [s] d true)
    (hmk : SplitsNeed subNed → ∀ s d, SubOp (plP s d))
    {subPes o : Nat} (h3 : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 o⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg subPes)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    SoftNone sb ∧ PostN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region nex ∧
      (Total.VwTodo → Total.VwN (rew s1 sa.g.re) sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) nex) ∧
      Ents E sb nex.laz ∧
      ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
        (Kont : Noun → Option Tone),
        WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs →
        OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code (Nomm.n2 p q (some (b, key, ka))) subj →
        (∀ r ∈ rs, ridesOn env.cod (Nomm.n2 p q (some (b, key, ka))) r.1 r.2.1 = true) →
        (nommA libT gul ans fuel w.trace subj (Nomm.n2 p q (some (b, key, ka)))).isSome = true →
        (∀ v x, (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
          RunSpec.blur (RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
            (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs))) = RunSpec.blur (Kont v)) →
        ((∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) → ∀ v, Kont v = some (Tone.two w.trace)) →
        RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
            | some (Tone.zero v) => Kont v
            | x => x) := by
  have hbo1 : sa.g.bo ≤ s1.g.bo := MID.bo
  have hprM : M ≤ pro := MID.pro_ge pro List.mem_cons_self
  have hre1 : pro < s1.g.re := MID.pro_lt pro List.mem_cons_self
  have hok1 : StOK s1 := MID.ok
  have hpc : HoonMap.get s1.g.cond pro = none := MID.ncond pro List.mem_cons_self
  obtain ⟨bo', hbo', hpo'⟩ := MID.blk
  have hout : out < s1.g.bo := unpM_lt hok1 (by rw [hbo']; rfl)
  have hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none := fun r hr' => by
    rw [MID.cond_old r (hreg r hr').2]
    exact cond_none_of_ge hok (hreg r hr').1
  have hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re := fun r hr' => by have := (hreg r hr').2; omega
  have hnl : ordNoLax (needToOrd subNed) = true := by rw [hord]; exact hmn.nolax
  obtain ⟨eP, X3, hre3, hoge, hbo, J3, E3, NJ3, N3⟩ := monoMid_ext hok1 hp1 hout hre1 hpc hplO hno hplP hsr hsc h3
  subst eP
  obtain ⟨KM, CM⟩ := monoMid_cel hok1 hp1 hout hre1 hpc hplO hno hplP hsr hsc h3
  have X : CallExt (rew s1 sa.g.re) s3 region := (X3.callExt hok1 region
    (monoMid_shape hok1 hp1 hout hre1 hpc hplO hno hplP hsr hsc h3 hmk (par_nil_of_unp MID.blk) MID.cel_o hnd
      (DefFresh.of_noDef fun r hr => by rw [List.mem_singleton.1 hr]; exact ⟨MID.pro_nodef pro List.mem_cons_self, MID.ncond pro List.mem_cons_self⟩)
      (DefFresh.of_noDef fun r hr => ⟨MID.nodef r (hreg r hr).1 (hreg r hr).2, hsc r hr⟩)
      (fun hm => by have h1 := (hreg pro hm).2; omega))
    KM).rew (by omega)
  have hp3 : SoftNone s3 := PreOK.none.same X3.soft hp1
  obtain ⟨hpb, PP, gb, RUN⟩ := direct_tail (gul := gul) env code PreOK.none hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X hp3 (thA := jmp0 o) rfl
    hbo (hp3 o) CM (surP := lazyReg (s1.g.re + 1))
    (fun r hr' => by
      have e : r = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hr'
      subst e; exact ⟨by show sa.g.re ≤ _; omega, by omega⟩)
    (by simp [lazyReg, flattenNeed])
    (fun r hr' => by
      have e : r = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hr'
      subst e; rw [X3.cond]; exact cond_none_of_ge hok1 (by omega))
    (fun r hr' => by
      have e : r = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hr'
      subst e
      exact N3 _ (NoDef.of_ge hok1 (by omega)) (by omega) (fun hk => by have := hsr _ hk; omega) (Or.inr rfl))
    (by simp [lazyReg, NoPNN]) (by simp [lazyReg, laxIn]) (by simp [lazyReg, NoBNN]) h4 h5 h6 h7
    (fun h => absurd (show o < s1.g.bo from h) (by omega))
    (fun _ h => Bool.noConfusion (show true = false from h))
    (fun _ => (Own.of_ge hok1 (show s1.g.bo ≤ o by omega)).same X3.soft) (fun hs => ChainN.ofSame hs X3.soft)
  have VT := direct_tail_vw (gul := gul) env code PreOK.none hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun o h => unpM_lt hok1 h) X hp3 (thA := jmp0 o) rfl
    hbo (hp3 o) CM (surP := lazyReg (s1.g.re + 1))
    (fun r hr' => by
      have e : r = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hr'
      subst e; exact ⟨by show sa.g.re ≤ _; omega, by omega⟩)
    (by simp [lazyReg, flattenNeed])
    (fun r hr' => by
      have e : r = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hr'
      subst e; rw [X3.cond]; exact cond_none_of_ge hok1 (by omega))
    (fun r hr' => by
      have e : r = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hr'
      subst e
      exact N3 _ (NoDef.of_ge hok1 (by omega)) (by omega) (fun hk => by have := hsr _ hk; omega) (Or.inr rfl))
    (by simp [lazyReg, NoPNN]) (by simp [lazyReg, laxIn]) (by simp [lazyReg, NoBNN]) h4 h5 h6 h7
    (fun h => absurd (show o < s1.g.bo from h) (by omega))
    (fun _ h => Bool.noConfusion (show true = false from h))
    (fun _ => (Own.of_ge hok1 (show s1.g.bo ≤ o by omega)).same X3.soft) (fun hs => ChainN.ofSame hs X3.soft)
  -- the form of the blocks `merge`, `opt`, `pes` and of the loop of `+mono-try-call`: `mono_mid_vw`
  have hOp : Total.VwTodo → Total.VwG (rew s1 sa.g.re) s3 [] out [pro] [] o [s1.g.re + 1] :=
    fun _ => mono_mid_vw hok1 hp1 hout hre1 hpc hplO hno hplP hsr hsc h3 (R := sa.g.re) (by omega)
  refine ⟨hpb, PP ⟨Need.this pro, HoonSet.empty⟩ (jmp0 out) (J3.base (sa := rew s1 sa.g.re) (Nat.le_refl _) rfl rfl)
    (fun x hx hn hN => N3 x (hN.same rfl rfl rfl)
      (fun e => hn (by rw [lazyRegs_ofSure]; simp [flattenNeed, e]))
      (fun hk => by have h1 := (hreg x hk).1; have h2 : x < sa.g.re := hx; omega)
      (Or.inl (by have h2 : x < sa.g.re := hx; omega)))
    (fun h => absurd (show o < s1.g.bo from h) (by omega)) (E3.base (sa := rew s1 sa.g.re) rfl rfl)
    (fun _ => NJ3) (fun hs => BornP.same (s := rew s1 sa.g.re) hs X3.soft _)
    (FamX.ofNone (s1 := rew s1 sa.g.re) hp1 hp3 (fun e he => by cases he))
    (fun x ep hx hr hep _ hq =>
      monoMid_quiet hok1 hp1 hout hre1 hpc hplO hno hplP hsr hsc h3 x ep
        (Nat.lt_of_lt_of_le hx (Nat.le_trans hM (Nat.le_trans hprM (Nat.le_of_lt hre1))))
        (fun e => hr (by rw [lazyRegs_ofSure]; simp [flattenNeed, e]))
        (fun hk => by have h1 := (hreg x hk).1; have h2 : x < sa.g.re := hx; omega) hep
        (Quiet.reSet.2 hq)) (fun hT _ _ => hOp hT),
    (fun hT => Total.VwG.toN (laz := ofSure ⟨Need.this pro, HoonSet.empty⟩) (th := jmp0 out)
      ((hOp hT).then (VT hT) X3.bo_le (by show sa.g.re ≤ s3.g.re; have := X3.re_le; omega)
        (fun q hq => by cases hq) (fun l _ h => by rw [X3.sofp] at h; exact h)
        (fun x hx => Or.inl (by
          have hx' := Total.mem_sideRegs_nil.1 hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          show sa.g.re ≤ x
          omega)))), gb, ?_⟩
  -- (RUN)
  intro σ w subj rs fuel f Kont hW hN hRA' hO hF hR hS e1 e2
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct (ka := ka) env.cod p q b key
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sa.g.re := fun l hl => (hN l hl).1
  have hWr : WOld w (rew s1 sa.g.re) (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨by have := (hW.frames e he).1; show e.o < s1.g.bo; omega, (hW.frames e he).2⟩, by wold_good⟩
  have hNr : NeedsOK (rew s1 sa.g.re) (rs.map (·.1)) := fun l hl =>
    ⟨(hN l hl).1, fun e he => by have := (hN l hl).2 e he; show e.o < s1.g.bo; omega⟩
  have hW1 : WOld w s1 (rs.map (·.1)) :=
    ⟨fun k x hk => by have := hW.store k x hk; omega, fun e he =>
      ⟨by have := (hW.frames e he).1; omega, fun r hr' =>
        ⟨by have := ((hW.frames e he).2 r hr').1; omega, ((hW.frames e he).2 r hr').2⟩⟩, by wold_good⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun e he => by have := (hN l hl).2 e he; omega⟩
  -- the need of the call, one register, rides on every run of `q`
  have hrq : ∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (ofSure (lazyReg (s1.g.re + 1))) vp = true := fun vp _ =>
    ridesOn_parts env.cod q _ vp (hasParts_fits (Need.this (s1.g.re + 1)) vp (by simp [fits]))
  obtain ⟨fP, hE1⟩ := RUN w subj rs n f hWr hNr hRA' hO.pred hFp hFq hfol
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr'))
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr'))
    hrq (tbind_isSome2 _ _ _ hS)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | two x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
          some (Tone.two x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace vp b).isSome = true := hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hS2; cases hS2
      | some tq =>
        rw [hqv] at hE1 hS2
        cases tq with
        | one x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | two x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | zero g =>
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) = some r := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w s3 (jmp0 o)
                  (riders o ((ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs))) := hE1
            rw [e2', hE1']
            have hbfit := hfit _ w.trace vp (nommA_prod hO hpv).choose_spec
            by_cases hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true
            · -- every request at the blocks can be honoured: the oracle is asked, on `opt` or on `pes`
              have hRAc : RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, A 0, whole) ::
                  (ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) := by
                refine List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_,
                  List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_, hRA'⟩⟩
                · have e1 := mem_regs_thisS hx
                  rcases List.mem_cons.1 hy with rfl | hy
                  · have hx' : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx'
                    rw [lazyRegs_ofSure] at hx'
                    have := (hreg x hx').2; omega
                  · have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega
                · have hx : x ∈ lazyRegs (ofSure (⟨subNed, HoonSet.empty⟩ : Sure LS)) := hx
                  rw [lazyRegs_ofSure] at hx
                  have := (hreg x hx).1
                  have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega
              obtain ⟨tonR, hcR, hcP, hrR, hbl⟩ : ∃ tonR, (∀ vals, fits subNed vp = true →
                  split (needToOrd subNed) vp = some vals → w.O.call w.st b mdO vals w.trace gul =
                    some (tonR, w.st)) ∧ (fits subNed vp = false →
                  w.O.call w.st b true [vp] w.trace gul = some (tonR, w.st)) ∧
                  (fits subNed vp = true → ∀ v, tonR = Tone.zero v →
                    (∀ d, (plO d).partsOf = none) ∨ w.O.rets w.st b = some ret) ∧
                  RunSpec.blur (some tonR) = RunSpec.blur (some r) := by
                cases hfx : fits subNed vp with
                | true =>
                  obtain ⟨m1, hm1⟩ : ∃ m1, fillNeed whole subNed vp HoonMap.empty = some m1 := by
                    have := fillNeed_isSome whole subNed vp HoonMap.empty
                    rw [hfx] at this
                    cases hf : fillNeed whole subNed vp HoonMap.empty with
                    | none => rw [hf] at this; cases this
                    | some m1 => exact ⟨m1, rfl⟩
                  obtain ⟨vals, hvals, _⟩ := fill_split whole subNed vp HoonMap.empty m1 hnl hnd hm1
                  obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
                    (hmn.oracle w.O n hO w.st nb vp vals w.trace r hnb hbfit (by rw [← hord]; exact hvals) hcv (by wold_good))
                  exact ⟨ton, fun vals' _ hv' => by rw [hvals] at hv'; cases hv'; exact hcall,
                    fun h => (by cases h), fun _ v hv => hrt.imp id (fun h => by
                      obtain ⟨hmd, hrb⟩ := h
                      subst hmd; subst hv
                      exact hO.rets _ _ _ _ _ _ _ hcall hrb), hbl⟩
                | false =>
                  obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some (hO.subj w.st b nb vp w.trace r n (by omega) hnb hbfit hcv (by wold_good))
                  exact ⟨ton, fun _ h => (by cases h), fun _ => hcall, fun h => (by cases h), hbl⟩
              -- a product of the callee has the parts of its shape
              have hpar : ∀ v, tonR = Tone.zero v → (ret.parts v).isSome = true := fun v hv => by
                rcases hrt with h | ⟨_, h⟩
                · rw [hno 0 (h 0)]; cases v <;> rfl
                · have hr : r = Tone.zero v := by
                    rcases blur_cases hbl with ⟨v', e1', e2'⟩ | ⟨v', e1', e2'⟩ | ⟨t, t', e1', e2'⟩
                    · rw [hv] at e1'; cases e1'; exact e2'
                    · rw [hv] at e1'; cases e1'
                    · rw [hv] at e1'; cases e1'
                  rw [hr] at hcv
                  obtain ⟨nb', m', hnb', hrun⟩ := hO.prod _ _ _ _ _ hcv
                  exact hrs b ret h nb' hnb' vp hbfit m' _ v hrun
              have hMB := mono_block (gul := gul) hok1 hp1 out pro ⟨bo', hbo', hpo'⟩ (hp1 out) hre1 hpc b plO plP subNed hplO hno hplP
                hnl hnd hsr hsc h3 w vp fP rs hW1 hN1 hRAc hH tonR tonR (fun hfx vals hv => hcR vals hfx hv)
                (fun hfx v hv => ⟨hrR hfx v hv, hpar v hv⟩) hcP
              rw [hMB, ite_self]
              rcases blur_cases hbl with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
              · exact e1 v vp hH
              · rfl
              · exact hbl
            · -- a rider lacks a part of its need: the first block crashes on entry; the call is not hinted,
              -- so the callee returns ((PURE)), and the rider crashes where the goal takes the product
              have hex : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false := by
                refine Classical.byContradiction fun hne => hH (fun y hy => ?_)
                cases hy' : hasParts y.1.sure y.2.1 with
                | true => rfl
                | false => exact (hne ⟨y, hy, hy'⟩).elim
              rw [mono_block_crash hok1 hp1 out pro ⟨bo', hbo', hpo'⟩ hre1 hpc b plO plP subNed hplO hno hplP hsr hsc h3
                w vp fP rs hex]
              obtain ⟨y, hy, hyf⟩ := hex
              have hnh : hinted env.cod (Nomm.n2 p q (some (b, key, ka))) = some false := by
                have := hR y hy
                simpa [ridesOn, hyf] using this
              obtain ⟨v, rfl⟩ := hO.pure hpu n b nb (Or.inr (hinted_direct_cod env.cod p q b key hnh)) hnb vp hbfit w.trace r hcv
              show _ = RunSpec.blur (Kont v)
              rw [e2 ⟨y, hy, hyf⟩ v]

/-! ## 6. Toward a goal with a need, and toward a goal without one -/

set_option maxHeartbeats 1600000 in
/-- **The direct call at `mono` `&` toward a goal with a need**, from the state `sa` before
`+need-ord-alloc-regs`: the registers of the need of the call up to `M`, `+kerf` from there (`KF`), then
`mono_mid`.  On a product, `+kerf` hands it to the goal's need, and the request of the trimmed need of the
call is dropped in the state `sa`, where its registers are new. -/
theorem mono_core (env : CallEnv) (code : Bell → Option Nomm) (hc : CodeOK libT code) (hpu : PureOK (gul := gul) env code)
    (hrs : EnvRets env.rets code gul)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) SoftNone rp env code p) (hq : RunLawNGA ans gul (Ents E) SoftNone rq env code q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {sa s1 s3 s4 s5 s6 sb : GenSf TM} {M : Nat}
    (hok : StOK sa) (hps : SoftNone sa) (hG : GoalN sa laz th)
    {bNed : NeedOrd} {mdO : Bool} (hmn : MonoNeedOKA ans gul env code b mdO bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    {out pro : Nat} (KF : KerfPostS (gul := gul) (rew sa M) s1 laz th out pro)
    (plO : Nat → Pole) (plP : Nat → Nat → Pole)
    (hplO : ∀ d, CallOp (plO d) b (flattenNeed subNed) d mdO) {ret : Rets}
    (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hrt : (∀ d, (plO d).partsOf = none) ∨ mdO = false ∧ env.rets b = some ret)
    (hplP : ∀ s d, CallOp (plP s d) b [s] d true)
    (hmk : SplitsNeed subNed → ∀ s d, SubOp (plP s d))
    {subPes o : Nat} (h3 : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 o⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg subPes)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    SoftNone sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  have hp1 : SoftNone s1 := fun o => KF.soft_keys o (hps o)
  obtain ⟨hpb, PP, VP, gb, RUN⟩ := mono_mid (gul := gul) env code hc hpu hrs hE rp rq p q b key hp hq region hok hmn
    hM hnd hreg hord (CallMid.of_kerf KF (StOK_rew hok hM) hok hG.regs) hp1 plO plP hplO hno hrt hplP hmk h3 h4 h5 h6 h7
  refine ⟨hpb, kerf_then_rew hM KF PP VP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hRAl : ∀ r ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs r.1 := (List.pairwise_cons.1 hRA).1
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sa.g.re := fun l hl => (hN l hl).1
  have hWs : WOld w sa (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  refine ⟨whole, ?_⟩
  refine RUN w subj rs fuel f (fun v => KS (gul := gul) w sa (CGoalL.next laz th) v whole rs) hWs hN hRA' hO hF hR hS
    (fun v vp _ => ?_) (fun hex v => KS_rider_crash (gul := gul) hG w v whole rs hex)
  -- a product: `+kerf`, and the request of the trimmed need of the call is dropped where its registers are new
  have hreg' : ∀ x ∈ flattenNeed (trim subNed vp), sa.g.re ≤ x ∧ x < M := fun x hx => hreg x (trim_regs _ _ x hx)
  have hW0 : WOld w (rew sa M) (laz ::
      (((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs : List Rider).map (·.1))) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hM, fun e he => by
      obtain ⟨heo, hrg⟩ := hW.frames e he
      refine ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, fun l hl => ?_⟩⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with rfl | rfl | hl
      · exact (hrg y hy).2 _ List.mem_cons_self
      · intro hx; rw [lazyRegs_ofSure] at hx
        have := (hreg' y hx).1; have := (hrg y hy).1; omega
      · exact (hrg y hy).2 l (List.mem_cons_of_mem _ hl), by wold_good⟩
  have hN0 : NeedsOK (rew sa M)
      (((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs : List Rider).map (·.1)) := fun l hl => by
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · refine ⟨fun y hy => ?_, fun e he => by cases he⟩
      rw [lazyRegs_ofSure] at hy
      exact (hreg' y hy).2
    · exact ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  have hRA0 : RidersApart ((laz, A 0, whole) :: (ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) := by
    refine List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_,
      List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_, hRA'⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · have hx' : x ∈ lazyRegs (ofSure (⟨trim subNed vp, HoonSet.empty⟩ : Sure LS)) := hx'
        rw [lazyRegs_ofSure] at hx'
        have := (hreg' x hx').1; have := hG.regs x hx; omega
      · exact hRAl y hy x hx hx'
    · have hx : x ∈ lazyRegs (ofSure (⟨trim subNed vp, HoonSet.empty⟩ : Sure LS)) := hx
      rw [lazyRegs_ofSure] at hx
      have := (hreg' x hx).1
      have := rlt y.1 (List.mem_map_of_mem hy) x hx'; omega
  have J : RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
        (ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs)) =
      RunS (gul := gul) w sa th (riders th.there ((laz, v, whole) ::
        (ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs)) :=
    KF.run w v whole ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) hW0 hN0 hRA0 hLA
  rw [J]
  exact congrArg RunSpec.blur
    (KS_drop_new hok hG w v whole (trim subNed vp) vp whole rs hW hN (fun y hy => (hreg' y hy).1)
      (fits_trim subNed vp))

set_option maxHeartbeats 3200000 in
/-- **The direct call at `mono` `&` toward a goal without a need** (`%pick`, or `%done` with a memo key), from
the state `sa` before `+need-ord-alloc-regs`: `+simple-next` toward the goal, `+kerf`, then `mono_mid`.  On a
product the block of `+simple-next` hands it to the goal, and the request of the trimmed need of the call is
dropped. -/
theorem mono_flat (env : CallEnv) (code : Bell → Option Nomm) (hc : CodeOK libT code) (hpu : PureOK (gul := gul) env code)
    (hrs : EnvRets env.rets code gul)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) SoftNone rp env code p) (hq : RunLawNGA ans gul (Ents E) SoftNone rq env code q)
    {goal : CGoalL LS} (hflat : Flat goal) (region : List Nat) {sa sx s1 s3 s4 s5 s6 sb : GenSf TM} {M : Nat}
    (hok : StOK sa) (hps : SoftNone sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region)
    {bNed : NeedOrd} {mdO : Bool} (hmn : MonoNeedOKA ans gul env code b mdO bNed)
    {subNed : Need} (hM : sa.g.re ≤ M) (hnd : (flattenNeed subNed).Nodup)
    (hreg : ∀ x ∈ flattenNeed subNed, sa.g.re ≤ x ∧ x < M) (hord : needToOrd subNed = bNed)
    {nz : NextL LS} (hsn : liftS (simpleNextL goal) (rew sa M) = some (nz, sx))
    {out pro : Nat} (hk : liftS (kerf nz) sx = some ((out, pro), s1))
    (plO : Nat → Pole) (plP : Nat → Nat → Pole)
    (hplO : ∀ d, CallOp (plO d) b (flattenNeed subNed) d mdO) {ret : Rets}
    (hno : ∀ d, (plO d).partsOf = none → ret = Rets.one)
    (hrt : (∀ d, (plO d).partsOf = none) ∨ mdO = false ∧ env.rets b = some ret)
    (hplP : ∀ s d, CallOp (plP s d) b [s] d true)
    (hmk : SplitsNeed subNed → ∀ s d, SubOp (plP s d))
    {subPes o : Nat} (h3 : liftS (monoMidG plO plP subNed ret out pro) s1 = some ((subPes, o), s3))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 o⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg subPes)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    SoftNone sb ∧ Post sa sb goal region nex ∧
      RunEqA ans gul env code (Nomm.n2 p q (some (b, key, ka))) goal sa sb nex ∧ Ents E sb nex.laz := by
  -- `+simple-next` toward the goal, as the case `[%0 1]`
  have hz : zeroRun 1 goal (rew sa M) = some (nz, sx) := by
    unfold zeroRun
    rw [ite_eq_right (by decide), cms_bind_some _ hsn, ite_eq_left rfl]
    rfl
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hps0 : SoftNone (rew sa M) := hps
  have hG0 : GoalOK (rew sa M) goal := by cases goal <;> exact hG
  obtain ⟨hpx, Pq, Eq, _⟩ := zero_flat (gul := gul) (G := Ents E) (fun s sur => Ents.ofSure E s sur) PreOK.none
    env code 1 goal region (rew sa M) sx nz hz hflat hps0 hok0 hG0 ⟨hst.norm, hst.keys, hst.laxB⟩
  have hGz : GoalN sx nz.laz nz.th := Pq.goalN hok0 hG0
  have hns : NoSoftEnt sx nz.laz := NoSoftEnt.of_none Pq.ok hpx nz.laz
  have KF := (kerf_law (gul := gul) hk Pq.ok hGz hns).toS hns Pq.ok hGz hpx (kerf_names hk Pq.ok hGz hns)
  have hp1 : SoftNone s1 := fun o => KF.soft_keys o (hpx o)
  -- the state in which the blocks of the call are emitted
  have hbox : sa.g.bo ≤ sx.g.bo := Pq.bo_le
  have hrex : M ≤ sx.g.re := Pq.re_le
  have hbo1 : s1.g.bo = sx.g.bo + 1 := KF.bo
  have hpro : pro = sx.g.re := KF.r_eq
  have hre1 : sx.g.re < s1.g.re := KF.re_lt
  have MID : CallMid sa M s1 out [pro] :=
    { ok := KF.ok
      pro_nodef := fun r hr => by rw [List.mem_singleton.1 hr]; exact KF.nodef
      nodef := fun r h1 h2 => KF.defs r (by omega) (fun hl => by have h3 : M ≤ r := (Pq.regs r hl).1; omega)
        (Pq.defs r h2 (fun h => h) (NoDef.same (s := sa) (s' := rew sa M) (NoDef.of_ge hok h1) rfl rfl rfl))
      bo := by omega
      re := by omega
      blk := KF.blk
      cel_o := KF.cel_o
      pro_ge := fun r hr => by rw [List.mem_singleton.1 hr]; omega
      pro_lt := fun r hr => by rw [List.mem_singleton.1 hr]; omega
      pro_nd := by simp
      ncond := fun r hr => by rw [List.mem_singleton.1 hr]; exact KF.ncond
      cond_old := fun k hk => by
        rw [KF.cond_old k (by omega)]
        exact Pq.cond_old k hk
      nsoft := by rw [KF.o_eq]; exact KF.soft_keys _ (Pq.ok.soft_none (Nat.le_refl _)) }
  obtain ⟨hpb, PP, VP, gb, RUN⟩ := mono_mid (gul := gul) env code hc hpu hrs hE rp rq p q b key hp hq region hok hmn
    hM hnd hreg hord MID hp1 plO plP hplO hno hrt hplP hmk h3 h4 h5 h6 h7
  have Pk : PostN (rew sx sa.g.re) sb nz.laz nz.th region nex := by
    exact kerf_then_rew (gul := gul) (sa := rew sx sa.g.re) (M := sx.g.re) (Nat.le_trans hM hrex) KF PP VP
  refine ⟨hpb, Post.then_rew hM Pq Pk (fun hT =>
    -- the view of `+kerf` then the case toward its register, from the state of `+simple-next` with `re-gen` set
    -- back (`kerf_then_vw`)
    kerf_then_vw (gul := gul) (sa := rew sx sa.g.re) (s := sx) (s1' := rew s1 sa.g.re) KF Pq.ok hGz (VP hT)
      rfl rfl rfl rfl rfl (Nat.le_trans hM hrex) rfl rfl rfl rfl (by show sx.g.bo ≤ s1.g.bo; omega)
      (Nat.le_refl _)), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  refine ⟨whole, ?_⟩
  refine RUN w subj rs fuel f (fun v => KS (gul := gul) w sa goal v whole rs) hW hN hRA hO hF hR hS
    (fun v vp _ => ?_) (fun hex v => KS_flat_crash (gul := gul) hflat hG w v whole rs hD hex)
  have hreg' : ∀ x ∈ flattenNeed (trim subNed vp), sa.g.re ≤ x ∧ x < M := fun x hx => hreg x (trim_regs _ _ x hx)
  have hfx := fits_trim subNed vp
  obtain ⟨hW0, hN0, hRA0⟩ := new_rider_old hM hreg' w rs vp whole hW hN hRA
  -- `+kerf` hands the product to the register of `+simple-next`
  have hW1 : WOld w sx (nz.laz ::
      ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs : List Rider).map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW0.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW0.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have h1 : M ≤ r := (Pq.regs r hx).1; have h2 : r < M := hlt; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK sx (((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs : List Rider).map (·.1)) :=
    fun l hl => ⟨fun r hr => Nat.lt_of_lt_of_le ((hN0 l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN0 l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nz.laz, A 0, whole) :: (ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun y hy x hx hx' => by
      have a : x < M := (hN0 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)).1 x hx'
      have c : M ≤ x := (Pq.regs x hx).1
      omega, hRA0⟩
  have hL1 : LabApart sx nz.laz
      (ridersE ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) ++ w.frames) :=
    fun e he _ x hx hxe => by
      have h1 : sa.g.bo ≤ e.o := (Pq.ent e he).1
      rcases List.mem_append.1 hx with hx | hx
      · have h2 : x.o < sa.g.bo := hN0.ridersE_lt hok0 x hx
        omega
      · have h2 : x.o < sa.g.bo := (hW0.frames x hx).1
        omega
  have J : RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
        (ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs)) =
      RunNexS (gul := gul) w sx nz v whole (riders nz.th.there ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs)) := by
    have J0 := KF.run w v whole ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) hW1 hN1 hA1 hL1
    rw [riders_cons nz.th.there nz.laz] at J0
    exact J0
  -- the block of `+simple-next` hands it to the goal
  have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
    nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
  obtain ⟨f', hqE0⟩ := Eq w v ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) 1 whole hW0 hN0 hRA0
    (fun e r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hasParts_fits (trim subNed vp) vp hfx
      · exact hD e r hr) (hO.oneS hS) (Fits.simple code 1 v) (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
  have hqE : RunSpec.blur (RunNexS (gul := gul) w sx nz v whole
        (riders nz.th.there ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs))) =
      RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
        | some (Tone.zero u) => KS (gul := gul) w (rew sa M) goal u f'
            ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs)
        | r => r) := hqE0
  rw [hz1] at hqE
  rw [J, hqE]
  -- the request of the trimmed need of the call is dropped at the goal
  have hd : KS (gul := gul) w (rew sa M) goal v f' ((ofSure ⟨trim subNed vp, HoonSet.empty⟩, vp, whole) :: rs) =
      KS (gul := gul) w sa goal v whole rs :=
    (KS_rew (gul := gul) w sa M goal v f' _).trans
      (KS_flat_drop hok hflat hG w v f' whole (trim subNed vp) vp whole rs hW hN (fun y hy => (hreg' y hy).1) hfx)
  exact congrArg RunSpec.blur hd

/-! ## 7. The model `callDMR`: the call made by blocks that merge -/

/-- **`monoBlocksR` when the call is no tail call** (a memo key, a goal other than `%done`, or a callee that
returns in parts): `+simple-next`,
`+kerf`, then the blocks of `monoMidG` with the ops `callOpR` of `~` and of `sub-pes`. -/
theorem monoBlocksR_mid (b : Bell) (rin : Option Ring) (key : Option Noun) (subNed : Need) (goal : CGoalL LS)
    (ret : Rets) (h : ¬ (key = none ∧ goal = CGoalL.done ∧ ret = Rets.one)) :
    (monoBlocksR b rin key subNed goal ret : CM TM (Nat × Nat)) =
      (simpleNextL goal >>= fun nex => kerf nex >>= fun (out, pro) =>
        monoMidG (fun d => callOpR b rin key none (flattenNeed subNed) d)
          (fun s d => callOpR b rin key (some s) (flattenNeed subNed) d) subNed ret out pro) := by
  cases key with
  | none =>
    cases goal with
    | done =>
      cases ret with
      | one => exact (h ⟨rfl, rfl, rfl⟩).elim
      | pair a c => rfl
    | next laz th => rfl
    | pick z o => rfl
  | some k => rfl

/-- The op of `pes`: the subject version on `sub-pes` (`%csl`, `%csf`, `%csm`). -/
theorem callOpR_pes (b : Bell) (rin : Option Ring) (key : Option Noun) (subV : List Nat) (s d : Nat) :
    CallOp (callOpR b rin key (some s) subV d) b [s] d true := by
  refine ⟨s, rfl, ?_⟩
  cases key with
  | none =>
    cases rin with
    | none => exact Or.inl rfl
    | some u => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | some k => exact Or.inr (Or.inr ⟨k, by cases k <;> rfl⟩)

/-- **The op of `pes` is the mark of a call by subject when the need of the call is taken apart**:
`%csl` with no key and no ring, `%csf` with a ring, `%csm` with an atom key; with a cell key the
need of the callee is `this` (`memoNeed`), which `+mono-try-call` does not take apart. -/
theorem callOpR_pes_sub (b : Bell) (rin : Option Ring) (key : Option Noun) {need : Option NeedOrd} {bNed : NeedOrd}
    (hbn : memoNeed key need = some bNed) {subNed : Need} (hord : needToOrd subNed = bNed)
    (hsp : SplitsNeed subNed) (subV : List Nat) (s d : Nat) : SubOp (callOpR b rin key (some s) subV d) := by
  cases key with
  | none =>
    cases rin with
    | none => exact Or.inl ⟨_, _, _, rfl⟩
    | some u => exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)
  | some k =>
    cases k with
    | atom a => exact Or.inr (Or.inr ⟨_, _, _, a, rfl⟩)
    | cell x y =>
      have e : NeedOrd.this = bNed := by simpa [memoNeed] using hbn
      rw [← e] at hord
      cases subNed <;> simp [needToOrd, SplitsNeed] at hord hsp

/-- The op of `opt` with no memo key: `%cal`, or `%caf` with a ring. -/
theorem callOpR_opt_none (b : Bell) (rin : Option Ring) (subV : List Nat) (d : Nat) :
    CallOp (callOpR b rin none none subV d) b subV d false := by
  cases rin with
  | none => exact Or.inl rfl
  | some u => exact Or.inr (Or.inl ⟨_, rfl⟩)

/-- The op of `opt` with a memo key that is an atom: `%cam` on the registers of the need. -/
theorem callOpR_opt_atom (b : Bell) (rin : Option Ring) (a : Nat) (subV : List Nat) (d : Nat) :
    CallOp (callOpR b rin (some (Noun.atom a)) none subV d) b subV d false :=
  Or.inr (Or.inr ⟨_, rfl⟩)

/-- The op of `opt` with a memo key that is a cell: `%csm` on the one register of the need `this`. -/
theorem callOpR_opt_cell (b : Bell) (rin : Option Ring) (kh kt : Noun) (l : Need) (hl : needToOrd l = NeedOrd.this)
    (d : Nat) : CallOp (callOpR b rin (some (Noun.cell kh kt)) none (flattenNeed l) d) b (flattenNeed l) d true := by
  obtain ⟨r, rfl⟩ := need_of_ord_this hl
  exact ⟨r, rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩

set_option maxHeartbeats 1600000 in
/-- **The direct call at `mono` `&` toward a goal with a need, not dropped** (the model `callDMR`, lifted), from
a state with no soft call open: `+need-ord-alloc-regs`, then `mono_core`. -/
theorem two_monoH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rp g r)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} {mdO : Bool} (hbn : memoNeed key (env.need b) = some bNed)
    (hmn : MonoNeedOKA ans gul env code b mdO bNed)
    (hopt : ∀ l : Need, needToOrd l = bNed → ∀ d,
      CallOp (callOpR b (env.ring b) key none (flattenNeed l) d) b (flattenNeed l) d mdO)
    (hret : ∀ ret, calleeRets env b key = some ret →
      (∀ l : Need, ∀ d, (callOpR b (env.ring b) key none (flattenNeed l) d).partsOf = none → ret = Rets.one) ∧
      ((∀ l : Need, ∀ d, (callOpR b (env.ring b) key none (flattenNeed l) d).partsOf = none) ∨
        mdO = false ∧ env.rets b = some ret))
    (hdrop : (env.pure b && noneEquivalentL laz) = false)
    (h : liftS (callDMR env rp rq p q b key (CGoalL.next laz th) region) sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) (hG : GoalN sa laz th) :
    SoftNone sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callDMR at h
  simp only [hdrop, hbn, Bool.false_eq_true, ite_false] at h
  obtain ⟨subNed, s0, ha, h⟩ := liftS_bind_some h
  obtain ⟨M, rfl, hM, hnd, hreg, hord, _⟩ := alloc_rew' ha
  obtain ⟨ret, s0', hr0, h⟩ := liftS_bind_some h
  obtain ⟨hr1, rfl⟩ := liftO_inv hr0
  obtain ⟨hno, hrt⟩ := hret ret hr1
  obtain ⟨⟨subPes, callBlock⟩, s3, hcb, h⟩ := liftS_bind_some h
  rw [monoBlocksR_mid b (env.ring b) key subNed _ ret (fun h' => by cases h'.2.1)] at hcb
  obtain ⟨nz, sx, hsn, hcb⟩ := liftS_bind_some hcb
  have hsn' : some ((⟨laz, th⟩ : NextL LS), rew sa M) = some (nz, sx) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := liftS_bind_some hcb
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hns : NoSoftEnt (rew sa M) laz := NoSoftEnt.of_none hok0 hps laz
  have KF := (kerf_law (gul := gul) hk hok0 (hG.rew hM) hns).toS hns hok0 (hG.rew hM) hps (kerf_names hk hok0 (hG.rew hM) hns)
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  refine mono_core env code hc hen.pure hen.rets hE (fun g r => liftS (rp g r)) (fun g r => liftS (rq g r)) p q b key
    hp hq region hok hps hG hmn hM hnd hreg hord KF _ _ (hopt subNed hord) (hno subNed)
    (hrt.imp (fun h => h subNed) id) (callOpR_pes b (env.ring b) key _)
    (fun hsp s d => callOpR_pes_sub b (env.ring b) key hbn hord hsp _ s d) hcb
    ?_ h5 h6 h7
  by_cases hs : safeFolFol q = true
  · rw [ite_eq_left hs] at h4 ⊢
    exact h4
  · rw [ite_eq_right hs] at h4 ⊢
    exact h4

set_option maxHeartbeats 1600000 in
/-- **The direct call at `mono` `&` toward a goal without a need, no tail call** (the model `callDMR`, lifted;
`%pick`, or `%done` with a memo key), from a state with no soft call open: `+need-ord-alloc-regs`, then
`mono_flat`. -/
theorem two_monoH_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rp g r)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code q)
    {goal : CGoalL LS} (hflat : Flat goal) 
    (htail : ∀ ret, calleeRets env b key = some ret → ¬ (key = none ∧ goal = CGoalL.done ∧ ret = Rets.one))
    {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} {mdO : Bool} (hbn : memoNeed key (env.need b) = some bNed)
    (hmn : MonoNeedOKA ans gul env code b mdO bNed)
    (hopt : ∀ l : Need, needToOrd l = bNed → ∀ d,
      CallOp (callOpR b (env.ring b) key none (flattenNeed l) d) b (flattenNeed l) d mdO)
    (hret : ∀ ret, calleeRets env b key = some ret →
      (∀ l : Need, ∀ d, (callOpR b (env.ring b) key none (flattenNeed l) d).partsOf = none → ret = Rets.one) ∧
      ((∀ l : Need, ∀ d, (callOpR b (env.ring b) key none (flattenNeed l) d).partsOf = none) ∨
        mdO = false ∧ env.rets b = some ret))
    (h : liftS (callDMR env rp rq p q b key goal region) sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) (hG : GoalOK sa goal) (hst : StatPre sa goal region) :
    SoftNone sb ∧ Post sa sb goal region nex ∧
      RunEqA ans gul env code (Nomm.n2 p q (some (b, key, ka))) goal sa sb nex ∧ Ents E sb nex.laz := by
  have hnd' : ∀ laz th, goal ≠ CGoalL.next laz th := fun laz th e => by rw [e] at hflat; exact hflat
  have h' : liftS (match memoNeed key (env.need b) with
      | some bNed => (do
        let subNed ← needOrdAllocRegs bNed
        let ret ← liftO (calleeRets env b key)
        let (subPes, callBlock) ← monoBlocksR b (env.ring b) key subNed goal ret
        let nexArg : NextL LS := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM TM (NextL LS))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz : CM TM (NextL LS))
      | Option.none => fun _ => Option.none) sa = some (nex, sb) := by
    unfold callDMR at h
    cases goal with
    | next laz th => exact (hnd' laz th rfl).elim
    | done => exact h
    | pick z o => exact h
  rw [hbn] at h'
  obtain ⟨subNed, s0, ha, h⟩ := liftS_bind_some h'
  obtain ⟨M, rfl, hM, hnd, hreg, hord, _⟩ := alloc_rew' ha
  obtain ⟨ret, s0', hr0, h⟩ := liftS_bind_some h
  obtain ⟨hr1, rfl⟩ := liftO_inv hr0
  obtain ⟨hno, hrt⟩ := hret ret hr1
  obtain ⟨⟨subPes, callBlock⟩, s3, hcb, h⟩ := liftS_bind_some h
  rw [monoBlocksR_mid b (env.ring b) key subNed _ ret (htail ret hr1)] at hcb
  obtain ⟨nz, sx, hsn, hcb⟩ := liftS_bind_some hcb
  obtain ⟨⟨out, pro⟩, s1, hk, hcb⟩ := liftS_bind_some hcb
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  refine mono_flat env code hc hen.pure hen.rets hE (fun g r => liftS (rp g r)) (fun g r => liftS (rq g r)) p q b key
    hp hq hflat region hok hps hG hst hmn hM hnd hreg hord hsn hk _ _ (hopt subNed hord)
    (hno subNed) (hrt.imp (fun h => h subNed) id) (callOpR_pes b (env.ring b) key _) (fun hsp s d => callOpR_pes_sub b (env.ring b) key hbn hord hsp _ s d)
    hcb ?_ h5 h6 h7
  by_cases hs : safeFolFol q = true
  · rw [ite_eq_left hs] at h4 ⊢
    exact h4
  · rw [ite_eq_right hs] at h4 ⊢
    exact h4

/-! ## 8. The tail call at `mono` `&`: toward `%done` with no memo key -/

/-- **The tail blocks of the call at `mono` `&`** (Hoon lines 4730 to 4750 under `%done` with no memo key): the
register `sub-pes`, the block `opt` that is the jump op on the registers of the need, the block `pes` that is
the jump op of the subject version on `sub-pes`, then `+mono-try-call`. -/
def monoTailG (b : Bell) (rin : Option Ring) (subNed : Need) : CM TM (Nat × Nat) := do
  let subPes ← re
  let opt ← emit ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩
  let pes ← emit ⟨[], [], jumpOpR b rin (some subPes) (flattenNeed subNed)⟩
  let o ← monoTryCall subNed opt subPes pes
  pure (subPes, o)

theorem monoBlocksR_tail (b : Bell) (rin : Option Ring) (subNed : Need) :
    (monoBlocksR (S := LS) b rin none subNed CGoalL.done : CM TM (Nat × Nat)) = monoTailG b rin subNed := rfl

/-- The state after the blocks `opt` and `pes` of the tail call. -/
def monoT2 (b : Bell) (rin : Option Ring) (subNed : Need) (s0 : GenSf TM) : GenSf TM :=
  emitS (emitS (reS s0) ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩)
    ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩

theorem jumpOpR_some_cases (b : Bell) (rin : Option Ring) (s : Nat) (subV : List Nat) :
    jumpOpR b rin (some s) subV = Termin.jsp b s ∨ ∃ n, jumpOpR b rin (some s) subV = Termin.jsf b s n := by
  cases rin with
  | none => exact Or.inl rfl
  | some u => exact Or.inr ⟨_, rfl⟩

/-- (JUMPS) of the two tail blocks: they end in jump ops, which have no target. -/
theorem monoT2_jmps (b : Bell) (rin : Option Ring) (subNed : Need) (s0 : GenSf TM) :
    Jmps s0 (monoT2 b rin subNed s0) NoT := by
  intro t ht hn hj
  have j0 : NoJmp (reS s0) t := hj.same rfl rfl
  have e1 : finTargets (jumpOpR b rin none (flattenNeed subNed)) = [] := by
    rcases jumpOpR_cases b rin (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl
  have e2 : finTargets (jumpOpR b rin (some s0.g.re) (flattenNeed subNed)) = [] := by
    rcases jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl
  have j1 := j0.emit ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩ (by
    show t ∉ finTargets (jumpOpR b rin none (flattenNeed subNed))
    rw [e1]; simp)
  exact j1.emit ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩ (by
    show t ∉ finTargets (jumpOpR b rin (some s0.g.re) (flattenNeed subNed))
    rw [e2]; simp)

/-- The tail blocks in the open code, and `+mono-try-call` after them. -/
theorem monoTail_cases {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) {b : Bell} {rin : Option Ring} {subNed : Need}
    (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG b rin subNed) s0 = some ((subPes, o), s3)) :
    subPes = s0.g.re ∧ MonoExt s0 (monoT2 b rin subNed s0) ∧
      liftS (monoTryLoop (s0.g.bo + 1) subNed s0.g.re s0.g.bo) (monoT2 b rin subNed s0) = some (o, s3) ∧
      HoonMap.get (unpM (monoT2 b rin subNed s0).g) s0.g.bo =
        some ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩ ∧
      HoonMap.get (unpM (monoT2 b rin subNed s0).g) (s0.g.bo + 1) =
        some ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩ := by
  unfold monoTailG at h
  obtain ⟨sp, sA, hA, h⟩ := liftS_bind_some h
  cases (re_eq s0).symm.trans hA
  have okA : StOK (reS s0) := StOK_re hok
  obtain ⟨op, sB, hB, h⟩ := liftS_bind_some h
  cases (emit_eq (reS s0) _ okA.nodrop).symm.trans hB
  have hfO := jumpOpR_cases b rin (flattenNeed subNed)
  have hfP := jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed)
  have XO := MonoExt.emit okA hsn0 ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩
    (by intro t ht; rcases hfO with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht)
    (by intro x hx; simp [Opt.blockDefs] at hx)
    (by
      intro x hx
      show x < s0.g.re + 1
      rcases hfO with e | ⟨n, e⟩ <;> rw [e] at hx <;> simp [Opt.finRegs] at hx <;> (have := hsr x hx; omega))
  obtain ⟨pe, sC, hC, h⟩ := liftS_bind_some h
  cases (emit_eq _ _ XO.ok.nodrop).symm.trans hC
  have XP := MonoExt.emit XO.ok hsn0 ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩
    (by intro t ht; rcases hfP with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht)
    (by intro x hx; simp [Opt.blockDefs] at hx)
    (by
      intro x hx
      show x < s0.g.re + 1
      rcases hfP with e | ⟨n, e⟩ <;> rw [e] at hx <;> simp [Opt.finRegs] at hx <;> omega)
  obtain ⟨o', sD, hD, h⟩ := liftS_bind_some h
  have h' : some ((s0.g.re, o'), sD) = some ((subPes, o), s3) := h
  cases h'
  have c0 : unproxy s0.g.cond s0.g.re = s0.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have huv : (flattenNeed subNed).map (unproxy s0.g.cond) = flattenNeed subNed := by
    have e : ∀ l : List Nat, (∀ r ∈ l, HoonMap.get s0.g.cond r = none) → l.map (unproxy s0.g.cond) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h
        rw [List.map_cons, unproxy_fix (h a List.mem_cons_self), ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    exact e _ hsc
  refine ⟨rfl, (MonoExt.re hok).trans (XO.trans XP), hD, ?_, ?_⟩ <;> unfold monoT2
  · rw [get_unpM_emit_old _ _ (by show s0.g.bo < s0.g.bo + 1; omega)]
    refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s0.g.cond) ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩ = _
    rcases hfO with e | ⟨n, e⟩ <;> rw [e] <;> simp only [renBlob, renFin, List.map, huv]
  · refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s0.g.cond) ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩ = _
    rcases hfP with e | ⟨n, e⟩ <;> rw [e] <;> simp only [renBlob, renFin, List.map, c0]

/-- The step of the block `[~ ~ jump-op]` for a jump op of the subject version, `%jsp` or `%jsf`, when its
requests can be honoured and its register holds a noun: the oracle's answer is the outcome. -/
theorem blockStep_jumpS (O : Oracle σ) (scry : Noun) (fin : Termin) (a : Bell) (r : Nat) (o : Nat)
    (rqs : List Req) (st st' : σ) (regs m1 : Regs) (trace : Trace) (x : Noun) (ton : Tone)
    (hfin : fin = Termin.jsp a r ∨ ∃ n, fin = Termin.jsf a r n)
    (h : fills regs rqs = some m1) (hv : read r m1 = some x)
    (hO : O.call st a true [x] trace scry = some (ton, st')) :
    blockStep O scry ⟨[], [], fin⟩ rqs st regs trace ⟨[], o⟩ = some (.inl (ton, st')) := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  rcases hfin with rfl | ⟨n, rfl⟩ <;>
    simp [blockStep, evalPass, evalPassLoop, h', runOps, hv, hO, finStep]

set_option maxHeartbeats 6400000 in
/-- **(MONO) at the tail call, `mono` `&`.**  In the state after the tail blocks (`monoTailG` from `s0`), the run
from the block that `+mono-try-call` hands back, with the noun `x` requested in `sub-pes` and the riders, when
every rider's noun has its parts: if `x` has every part of the callee's need, the block `opt` jumps with them
and the oracle's answer `tonO` is the outcome; otherwise the block `pes` jumps with `x` whole, and `tonP` is the
outcome. -/
theorem mono_tail_block {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) (bl : Bell) (rin : Option Ring) (subNed : Need)
    (hnl : ordNoLax (needToOrd subNed) = true) (hnd : (flattenNeed subNed).Nodup)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG bl rin subNed) s0 = some ((subPes, o), s3))
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s0 (rs.map (·.1))) (hN : NeedsOK s0 (rs.map (·.1))) (hRA' : RidersApart rs)
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (tonO tonP : Tone)
    (hO : fits subNed x = true → ∀ vals, split (needToOrd subNed) x = some vals →
      w.O.call w.st bl false vals w.trace gul = some (tonO, w.st))
    (hP : fits subNed x = false → w.O.call w.st bl true [x] w.trace gul = some (tonP, w.st)) :
    RunS (gul := gul) w s3 (jmp0 o) (riders o ((ofSure (lazyReg subPes), x, fP) :: rs)) =
      some (if fits subNed x = true then tonO else tonP) := by
  obtain ⟨rfl, X2, hlt, hbO, hbP⟩ := monoTail_cases hok hsn0 hsr hsc h
  have e2re : (monoT2 bl rin subNed s0).g.re = s0.g.re + 1 := rfl
  have e2bo : (monoT2 bl rin subNed s0).g.bo = s0.g.bo + 2 := rfl
  have e2c : (monoT2 bl rin subNed s0).g.cond = s0.g.cond := rfl
  obtain ⟨⟨XL, JL⟩, DL, PL⟩ := mono_loop (s0.g.bo + 1) subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [e2c]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  have X3 : MonoExt s0 s3 := X2.trans XL
  have hso3 : ∀ y, s0.g.bo ≤ y → HoonMap.get s3.soft y = none := fun y hy => by
    rw [X3.soft]; exact hok.soft_none hy
  have hfr3 : ∀ y, y < s0.g.bo + 2 → HoonMap.get (unpM s3.g) y = HoonMap.get (unpM (monoT2 bl rin subNed s0).g) y :=
    fun y hy => XL.frame y (by rw [e2bo]; exact hy)
  have hoge : s0.g.bo ≤ o := by
    rcases DL with ⟨e, _⟩ | ⟨h1, _, _⟩
    · omega
    · rw [e2bo] at h1; omega
  have hEl : ∀ q ∈ ridersE rs, q.o < s0.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s0.g.bo := fun q hq => (hW.frames q hq).1
  have hrl : ∀ r ∈ rs, ∀ y ∈ flattenNeed r.1.sure.ned, y < s0.g.re := hN.sure_lt
  let S : List Req := ⟨0, ⟨Need.this s0.g.re, HoonSet.empty⟩, x, fP⟩ :: ridersS 0 rs
  let E : List Req := ridersE rs
  have eS : S.map (atO o) = ⟨o, ⟨Need.this s0.g.re, HoonSet.empty⟩, x, fP⟩ :: ridersS o rs := by
    show (_ :: ridersS 0 rs).map (atO o) = _
    rw [List.map_cons, ridersS_atO]; rfl
  have n1 : HoonMap.get s3.sofp o = none := by rw [X3.sofp]; exact hok.sofp_none (by omega)
  have stepA : RunS (gul := gul) w s3 (jmp0 o) (riders o ((ofSure (lazyReg s0.g.re), x, fP) :: rs)) =
      RunS (gul := gul) w s3 ⟨[], o⟩ (S.map (atO o) ++ E) := by
    rw [eS]
    refine RunS_reqEq w _ (L := [⟨o, ⟨Need.this s0.g.re, HoonSet.empty⟩, x, fP⟩] ++ riders o rs)
      (L' := [⟨o, ⟨Need.this s0.g.re, HoonSet.empty⟩, x, fP⟩] ++ (ridersS o rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s3 ([_] ++ riders o rs) = labs s3 ([_] ++ (ridersS o rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [show (lazyReg s0.g.re : Sure LS) = lazyReg s0.g.re from rfl, stepA, RunS_eq]
  let RQ : List Req := (S.map (atO o) ++ E) ++ w.frames
  have hfo : RQ.filter (·.o == o) = S.map (atO o) := by
    show ((S.map (atO o) ++ E) ++ w.frames).filter (·.o == o) = _
    rw [List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => by have := hEl q hq; omega), filter_o_nil (fun q hq => by have := hFl q hq; omega),
      List.append_nil, List.append_nil]
  have hfy : ∀ y, s0.g.bo ≤ y → y ≠ o → RQ.filter (·.o == y) = [] := by
    intro y hy hyo
    show ((S.map (atO o) ++ E) ++ w.frames).filter (·.o == y) = _
    rw [List.filter_append, List.filter_append, filter_atO_ne (Ne.symm hyo),
      filter_o_nil (fun q hq => by have := hEl q hq; omega), filter_o_nil (fun q hq => by have := hFl q hq; omega)]
    rfl
  have hsome := fills_ridersS_isSome 0 rs (HoonMap.put w.store s0.g.re (some x)) hH
  cases hm1 : fills (HoonMap.put w.store s0.g.re (some x)) (ridersS 0 rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : fills w.store (S.map (atO o)) = some m1 := by
    rw [fills_atO]
    show fills w.store (_ :: ridersS 0 rs) = _
    rw [fills_cons, fillReq_this, Option.bind_some]
    exact hm1
  have noR : ∀ q ∈ ridersS 0 rs, ∀ y, s0.g.re ≤ y → y ∉ flattenNeed q.sur.ned := by
    intro q hq y hy hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hrl rd hrd y hin
    omega
  have hrx : read s0.g.re m1 = some x := by
    rw [read_congr (fills_get _ _ _ hm1 s0.g.re (fun q hq => noR q hq _ (Nat.le_refl _)))]
    exact read_put _ _ _
  obtain ⟨m0', m', mF, J1, hf0, hmF, AF⟩ : ∃ m0' m' mF,
      runSoft w.O (unpM s3.g) (softX w.O gul s3 RQ) RQ gul w.st w.store w.trace ⟨[], o⟩ =
        runSoft w.O (unpM s3.g) (softX w.O gul s3 RQ) RQ gul w.st m0' w.trace
          ⟨[], if fits subNed x = true then s0.g.bo else s0.g.bo + 1⟩ ∧
      fills m0' (RQ.filter (·.o == if fits subNed x = true then s0.g.bo else s0.g.bo + 1)) = some m' ∧
      fillNeed whole (trim subNed x) x m1 = some mF ∧ Agree (s0.g.re + 1) mF m' := by
    rcases DL with ⟨e, hn⟩ | ⟨h1, h2, _⟩
    · subst hn
      refine ⟨w.store, m1, m1, ?_, ?_, by simp [trim, fillNeed], Agree.refl _ _⟩
      · simp only [fits, ite_true]; rw [e]
      · simp only [fits, ite_true]; rw [← e, hfo]; exact hS1
    · rw [e2bo] at h1
      obtain ⟨m', mF, J, hmF, AF⟩ := PL w.O gul (unpM s3.g) (softX w.O gul s3 RQ) RQ
        (fun y hy1 hy2 => ⟨rfl, softX_inert (hso3 y (by rw [e2bo] at hy1; omega)),
          fun hyo => hfy y (by rw [e2bo] at hy1; omega) hyo⟩)
        w.st w.store m1 w.trace x (fun e => by omega) (fun _ => by rw [hfo]; exact hS1) hrx
      refine ⟨m', m', mF, J, ?_, hmF, AF⟩
      rw [hfy _ (by split <;> omega) (by split <;> omega)]
      rfl
  rw [J1]
  have hbO3 : HoonMap.get (unpM s3.g) s0.g.bo = some ⟨[], [], jumpOpR bl rin none (flattenNeed subNed)⟩ := by
    rw [hfr3 _ (by omega)]; exact hbO
  have hbP3 : HoonMap.get (unpM s3.g) (s0.g.bo + 1) =
      some ⟨[], [], jumpOpR bl rin (some s0.g.re) (flattenNeed subNed)⟩ := by
    rw [hfr3 _ (by omega)]; exact hbP
  cases hfx : fits subNed x with
  | true =>
    rw [hfx] at hf0
    simp only [↓reduceIte] at hf0 ⊢
    rw [trim_fits subNed x hfx] at hmF
    obtain ⟨vals, hsp, hrv⟩ := fill_split whole subNed x m1 mF hnl hnd hmF
    have hrv' : (flattenNeed subNed).mapM (fun r => read r m') = some vals := by
      rw [mapM_read_agree AF (flattenNeed subNed) (fun y hy => by have := hsr y hy; omega)]; exact hrv
    rw [runSoft_stepI hbO3 (softX_inert (hso3 s0.g.bo (Nat.le_refl _))),
      blockStep_jump w.O gul _ bl (flattenNeed subNed) s0.g.bo _ w.st w.st m0' m' w.trace vals tonO
        (jumpOpR_cases bl rin (flattenNeed subNed)) hf0 hrv' (hO hfx vals hsp)]
    rfl
  | false =>
    rw [hfx] at hf0
    simp only [Bool.false_eq_true, ↓reduceIte] at hf0 ⊢
    have hrx' : read s0.g.re m' = some x := by
      rw [read_agree AF (by omega), read_congr (fillNeed_get whole _ _ _ _ hmF s0.g.re
        (fun hk => by have := hsr _ (trim_regs _ _ _ hk); omega))]
      exact hrx
    rw [runSoft_stepI hbP3 (softX_inert (hso3 (s0.g.bo + 1) (by omega))),
      blockStep_jumpS w.O gul _ bl s0.g.re (s0.g.bo + 1) _ w.st w.st m0' m' w.trace x tonP
        (jumpOpR_some_cases bl rin s0.g.re (flattenNeed subNed)) hf0 hrx' (hP hfx)]
    rfl

/-- (EPI-DOM) of the two tail blocks: new blocks with no target. -/
theorem monoT2_ej {s0 : GenSf TM} (hok : StOK s0) (b : Bell) (rin : Option Ring) (subNed : Need) :
    EJ s0.g.bo s0 (monoT2 b rin subNed s0) NoT := by
  have e1 : finTargets (jumpOpR b rin none (flattenNeed subNed)) = [] := by
    rcases jumpOpR_cases b rin (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl
  have e2 : finTargets (jumpOpR b rin (some s0.g.re) (flattenNeed subNed)) = [] := by
    rcases jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl
  refine EJ.news hok.elt rfl (fun o ho => ?_) (fun o bk ho hb t ht => ?_)
  · simp only [monoT2, emitS, reS, HoonMap.get_put]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [monoT2, emitS, reS, HoonMap.get_put] at hb
    split at hb
    · cases hb
      have ht' : t ∈ finTargets (jumpOpR b rin (some s0.g.re) (flattenNeed subNed)) := ht
      rw [e2] at ht'; cases ht'
    · split at hb
      · cases hb
        have ht' : t ∈ finTargets (jumpOpR b rin none (flattenNeed subNed)) := ht
        rw [e1] at ht'; cases ht'
      · have := (hok.lab o bk hb).1; omega

/-- Nothing jumps to the two tail blocks, nor to a label behind them. -/
theorem monoT2_noJmp {s0 : GenSf TM} (hok : StOK s0) (b : Bell) (rin : Option Ring) (subNed : Need) {t : Nat}
    (ht : s0.g.bo ≤ t) : NoJmp (monoT2 b rin subNed s0) t := by
  have e1 : finTargets (jumpOpR b rin none (flattenNeed subNed)) = [] := by
    rcases jumpOpR_cases b rin (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl
  have e2 : finTargets (jumpOpR b rin (some s0.g.re) (flattenNeed subNed)) = [] := by
    rcases jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl
  have j0 : NoJmp (reS s0) t := (NoJmp.of_ge hok ht).same rfl rfl
  exact (j0.emit ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩ (fun hm => by
    have hm' : t ∈ finTargets (jumpOpR b rin none (flattenNeed subNed)) := hm
    rw [e1] at hm'; cases hm')).emit ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩ (fun hm => by
    have hm' : t ∈ finTargets (jumpOpR b rin (some s0.g.re) (flattenNeed subNed)) := hm
    rw [e2] at hm'; cases hm')

/-- The tail blocks as the ending of a direct call sees them. -/
theorem monoTail_ext {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) {b : Bell} {rin : Option Ring} {subNed : Need}
    (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG b rin subNed) s0 = some ((subPes, o), s3)) :
    subPes = s0.g.re ∧ MonoExt s0 s3 ∧ s0.g.re + 1 ≤ s3.g.re ∧ s0.g.bo ≤ o ∧
      (∃ bk, HoonMap.get (unpM s3.g) o = some bk ∧ bk.par = []) ∧ Jmps s0 s3 NoT ∧
      EJ s0.g.bo s0 s3 NoT ∧ NoJmp s3 o ∧
      ∀ x, NoDef s0 x → x ∉ flattenNeed subNed → x < s0.g.re + 1 → NoDef s3 x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, X2, hlt, hbO, _⟩ := monoTail_cases hok hsn0 hsr hsc h
  have e2re : (monoT2 b rin subNed s0).g.re = s0.g.re + 1 := rfl
  have e2bo : (monoT2 b rin subNed s0).g.bo = s0.g.bo + 2 := rfl
  have e2c : (monoT2 b rin subNed s0).g.cond = s0.g.cond := rfl
  have N3 : ∀ x, NoDef s0 x → x ∉ flattenNeed subNed → x < s0.g.re + 1 → NoDef s3 x := fun x hN hxn hx =>
    mono_loop_nodef (s0.g.bo + 1) x subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok
      (fun t => by rw [X2.soft]; exact hsn0 t)
      (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
      (by rw [e2c]; exact cond_none_of_ge hok (by omega))
      (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
      (by rw [e2re]; omega) hxn
      (((hN.same (s' := reS s0) rfl rfl rfl).emit _ (by simp [Opt.blockDefs])).emit _ (by simp [Opt.blockDefs]))
  obtain ⟨⟨XL, JL⟩, DL, _⟩ := mono_loop (s0.g.bo + 1) subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [e2c]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  obtain ⟨EL, RL⟩ := mono_loopE (s0.g.bo + 1) subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok
    ⟨by rw [X2.soft]; exact hsn0 _, by rw [X2.soft]; exact hsn0 _⟩
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  refine ⟨rfl, X2.trans XL, by have := XL.re_le; omega, ?_, ?_,
    (monoT2_jmps b rin subNed s0).trans JL (by rw [e2bo]; omega) (fun t ht h' => by
      rcases h' with e | e <;> omega),
    (monoT2_ej hok b rin subNed).trans EL (by rw [e2bo]; omega) (fun t h' => Or.inr ⟨by
      rcases h' with e | e <;> omega, (monoT2_noJmp hok b rin subNed (by
      rcases h' with e | e <;> omega)).noEdge⟩),
    (by
      rcases RL with ⟨e, e'⟩ | ⟨_, h'⟩
      · rw [e, e']; exact monoT2_noJmp hok b rin subNed (Nat.le_refl _)
      · exact h'), N3⟩
  · rcases DL with ⟨e, _⟩ | ⟨h1, _, _⟩
    · omega
    · rw [e2bo] at h1; omega
  · rcases DL with ⟨e, _⟩ | ⟨_, _, hb⟩
    · rw [e, XL.frame _ (by rw [e2bo]; omega), hbO]; exact ⟨_, rfl, rfl⟩
    · exact hb

/-- **The view across the tail blocks of the call at `mono` `&`** ((TRY-F)): the three view clauses from the flat side
with no head to the side `([], o, [sub-pes])` behind the blocks `opt`, `pes` (two jump ops) and the loop of
`+mono-try-call`.  By `Total.tryF_vw` (`RunVwTry.lean`) on the blocks of `monoTail_cases`; no scaffold. -/
theorem mono_tail_vw {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) {b : Bell} {rin : Option Ring}
    {subNed : Need} (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG b rin subNed) s0 = some ((subPes, o), s3)) :
    Total.VwHG s0 s3 [] [] o [subPes] := by
  obtain ⟨_, _, _, _, _, _, _, NJ3, _⟩ := monoTail_ext hok hsn0 hsr hsc h
  obtain ⟨rfl, X2, hlt, hbO, hbP⟩ := monoTail_cases hok hsn0 hsr hsc h
  exact Total.tryF_vw hok hsn0 X2 rfl rfl hsr hsc hlt hbO hbP
    (by rcases jumpOpR_cases b rin (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl)
    (fun x hx => by
      rcases jumpOpR_cases b rin (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] at hx <;> exact hx)
    (by rcases jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] <;> rfl)
    (fun x hx => by
      rcases jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] at hx <;>
        exact List.mem_singleton.1 hx)
    NJ3

/-- **(BLK-SHAPE) across the tail blocks at `mono` `&`**: the two blocks of the jump, then `+mono-try-call`. -/
theorem monoTail_shape {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) {b : Bell} {rin : Option Ring}
    {subNed : Need} (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG b rin subNed) s0 = some ((subPes, o), s3))
    (hsnd : (flattenNeed subNed).Nodup) (hsf : DefFresh s0 (flattenNeed subNed)) (hS : BlkShape s0) :
    BlkShape s3 := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, X2, hlt, hbO, hbP⟩ := monoTail_cases hok hsn0 hsr hsc h
  have cO : CelLab (monoT2 b rin subNed s0) s0.g.bo :=
    (CelLab.emitS_new (reS s0) (b := ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩) opsCel_nil).emitS_old
      (show s0.g.bo < s0.g.bo + 1 from Nat.lt_succ_self _) _
  have cP : CelLab (monoT2 b rin subNed s0) (s0.g.bo + 1) :=
    CelLab.emitS_new (emitS (reS s0) ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩)
      (b := ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩) opsCel_nil
  have e2re : (monoT2 b rin subNed s0).g.re = s0.g.re + 1 := rfl
  have e2bo : (monoT2 b rin subNed s0).g.bo = s0.g.bo + 2 := rfl
  have e2c : (monoT2 b rin subNed s0).g.cond = s0.g.cond := rfl
  have hfO := jumpOpR_cases b rin (flattenNeed subNed)
  have hfP := jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed)
  have L0 : Lab (reS s0) := hok.toLab
  have h1 : BlkShape (emitS (reS s0) ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩) :=
    (hS.same (s' := reS s0) rfl).emitEnd L0 _ _ (by rcases hfO with e | ⟨n, e⟩ <;> rw [e] <;> rfl)
  have L1 : Lab (emitS (reS s0) ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩) :=
    L0.emitS (fun t ht => by rcases hfO with e | ⟨n, e⟩ <;> rw [e] at ht <;> simp [finTargets] at ht)
  have h2 : BlkShape (monoT2 b rin subNed s0) :=
    h1.emitEnd L1 _ _ (by rcases hfP with e | ⟨n, e⟩ <;> rw [e] <;> rfl)
  exact (mono_loop_shape (s0.g.bo + 1) subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok
    ⟨by rw [X2.soft]; exact hsn0 _, by rw [X2.soft]; exact hsn0 _⟩
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
    (par_nil_of_unp ⟨_, hbO, rfl⟩) (par_nil_of_unp ⟨_, hbP, rfl⟩) h2
    (fun _ => ⟨s0.g.bo + 1, ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩,
      by simp [monoT2, emitS, reS, HoonMap.get_put], by
        rcases hfP with e | ⟨n, e⟩
        · exact Or.inl ⟨_, _, e⟩
        · exact Or.inr (Or.inl ⟨_, _, _, e⟩)⟩)
    (by rw [e2c]; exact cond_none_of_ge hok (Nat.le_refl _)) cO cP hsnd
    (((hsf.same (s' := reS s0) rfl).emitS (by intro r _; simp [Opt.blockDefs])).emitS
      (by intro r _; simp [Opt.blockDefs]))).1

/-- **(K) and (G) across the tail blocks at `mono` `&`**. -/
theorem monoTail_cel {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) {b : Bell} {rin : Option Ring}
    {subNed : Need} (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG b rin subNed) s0 = some ((subPes, o), s3)) :
    CelKeep s0 s3 ∧ CelLab s3 o := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨rfl, X2, hlt, hbO, hbP⟩ := monoTail_cases hok hsn0 hsr hsc h
  have e2re : (monoT2 b rin subNed s0).g.re = s0.g.re + 1 := rfl
  have e2bo : (monoT2 b rin subNed s0).g.bo = s0.g.bo + 2 := rfl
  have e2c : (monoT2 b rin subNed s0).g.cond = s0.g.cond := rfl
  have cO : CelLab (monoT2 b rin subNed s0) s0.g.bo :=
    (CelLab.emitS_new (reS s0) (b := ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩) opsCel_nil).emitS_old
      (show s0.g.bo < s0.g.bo + 1 from Nat.lt_succ_self _) _
  have cP : CelLab (monoT2 b rin subNed s0) (s0.g.bo + 1) :=
    CelLab.emitS_new (emitS (reS s0) ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩)
      (b := ⟨[], [], jumpOpR b rin (some s0.g.re) (flattenNeed subNed)⟩) opsCel_nil
  have K2 : CelKeep s0 (monoT2 b rin subNed s0) := fun o ho hc =>
    (((hc.same (s' := reS s0) rfl).emitS_old ho ⟨[], [], jumpOpR b rin none (flattenNeed subNed)⟩).emitS_old
      (by show o < s0.g.bo + 1; omega) _)
  obtain ⟨_, CL, KL⟩ := mono_loop_monoC (s0.g.bo + 1) subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok
    ⟨by rw [X2.soft]; exact hsn0 _, by rw [X2.soft]; exact hsn0 _⟩
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
    (by rw [e2c]; exact cond_none_of_ge hok (Nat.le_refl _)) cO cP
  exact ⟨K2.trans KL (by rw [e2bo]; omega), CL⟩

/-- **(NAMES) of the tail blocks of the call at `mono` `&`**: the blocks name the registers of the need of the call
and new registers only. -/
theorem monoTail_quiet {s0 s3 : GenSf TM} (hok : StOK s0) (hsn0 : SoftNone s0) {b : Bell} {rin : Option Ring}
    {subNed : Need}
    (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoTailG b rin subNed) s0 = some ((subPes, o), s3)) :
    ∀ x ep, x < s0.g.re → x ∉ flattenNeed subNed → ep < s0.g.bo → Quiet s0 ep x → Quiet s3 ep x := by
  obtain ⟨rfl, X2, hlt, hbO, hbP⟩ := monoTail_cases hok hsn0 hsr hsc h
  have e2re : (monoT2 b rin subNed s0).g.re = s0.g.re + 1 := rfl
  have e2bo : (monoT2 b rin subNed s0).g.bo = s0.g.bo + 2 := rfl
  have e2c : (monoT2 b rin subNed s0).g.cond = s0.g.cond := rfl
  intro x ep hx hxn hep hQ
  have Q2 : Quiet (monoT2 b rin subNed s0) ep x := by
    refine hQ.newBlocks hok hep X2.soft X2.cond X2.frame (fun y bk hy hb hm => ?_)
    have hlt3 : y < s0.g.bo + 2 := unpM_lt X2.ok (by rw [hb]; rfl)
    have hy3 : y = s0.g.bo ∨ y = s0.g.bo + 1 := by omega
    rcases hy3 with rfl | rfl
    · rw [hbO] at hb; cases hb
      rcases jumpOpR_cases b rin (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] at hm <;>
        simp [Opt.finRegs] at hm <;> exact hxn hm
    · rw [hbP] at hb; cases hb
      rcases jumpOpR_some_cases b rin s0.g.re (flattenNeed subNed) with e | ⟨n, e⟩ <;> rw [e] at hm <;>
        simp [Opt.finRegs] at hm <;> omega
  exact mono_loop_quiet (s0.g.bo + 1) x ep subNed s0.g.re s0.g.bo _ s3 o hlt X2.ok
    (fun t => by rw [X2.soft]; exact hsn0 t)
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [e2c]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [e2c]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
    (by rw [e2re]; omega) (by omega) hxn (by rw [e2bo]; omega) Q2

set_option maxHeartbeats 3200000 in
/-- **The direct call at `mono` `&` toward `%done` with no memo key** (the model `callDMR`, lifted; Hoon lines
4141 to 4156): the tail call.  The registers of the need of the call, the blocks `opt` and `pes` that are jump
ops, `+mono-try-call`, then the ending shared by the paths of a direct call.  The oracle's answer to the jump of
`opt` (when the product of the subject part has the parts of the callee's need) or of `pes` (when it does not)
is the outcome.  The riders of a run toward `%done` have their parts (`DoneRiders`).  No (SOUND), no (SURE),
no (PURE). -/
theorem two_monoH_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm) (b : Bell)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rp g r)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code q)
    {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS}
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hr1 : env.rets b = some Rets.one)
    (h : liftS (callDMR env rp rq p q b none CGoalL.done region) sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) :
    SoftNone sb ∧ Post sa sb CGoalL.done region nex ∧
      RunEqA ans gul env code (Nomm.n2 p q (some (b, none, ka))) CGoalL.done sa sb nex ∧ Ents E sb nex.laz := by
  have h' : liftS (match memoNeed none (env.need b) with
      | some bNed => (do
        let subNed ← needOrdAllocRegs bNed
        let ret ← liftO (calleeRets env b none)
        let (subPes, callBlock) ← monoBlocksR b (env.ring b) none subNed (CGoalL.done : CGoalL LS) ret
        let nexArg : NextL LS := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM TM (NextL LS))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz : CM TM (NextL LS))
      | Option.none => fun _ => Option.none) sa = some (nex, sb) := by
    unfold callDMR at h
    exact h
  rw [show memoNeed none (env.need b) = some bNed from hbn] at h'
  obtain ⟨subNed, s0, ha, h⟩ := liftS_bind_some h'
  obtain ⟨M, rfl, hM, hnd, hreg, hord, _⟩ := alloc_rew' ha
  obtain ⟨ret, s0', hr0, h⟩ := liftS_bind_some h
  obtain ⟨hr2, rfl⟩ := liftO_inv hr0
  have hone : ret = Rets.one := Option.some.inj ((show env.rets b = some ret from hr2).symm.trans hr1)
  subst hone
  obtain ⟨⟨subPes, callBlock⟩, s3, hcb, h⟩ := liftS_bind_some h
  rw [monoBlocksR_tail] at hcb
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hsr : ∀ r ∈ flattenNeed subNed, r < (rew sa M).g.re := fun r hr' => (hreg r hr').2
  have hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get (rew sa M).g.cond r = none := fun r hr' =>
    cond_none_of_ge hok (hreg r hr').1
  have hnl : ordNoLax (needToOrd subNed) = true := by rw [hord]; exact hen.nolax b bNed hbn
  obtain ⟨eP, X3, hre3, hoge, hbo, J3, E3, NJ3, N3⟩ := monoTail_ext hok0 hps hsr hsc hcb
  have eM : (rew sa M).g.re = M := rfl
  rw [eM] at eP
  subst eP
  obtain ⟨KM, CM⟩ := monoTail_cel hok0 hps hsr hsc hcb
  have X : CallExt sa s3 region := (X3.callExt hok0 region
    (monoTail_shape hok0 hps hsr hsc hcb hnd
      ((hok.defFresh (fun r hr => (hreg r hr).1)).same rfl)) KM).rew (N := sa.g.re) hM
  have hp3 : SoftNone s3 := PreOK.none.same X3.soft hps
  have h4' : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, jmp0 callBlock⟩ : CMS TM (NextL LS))
      else liftS (rq (CGoalL.next (ofSure Sure.bunt) (jmp0 callBlock)) region)) s3 = some (nexFol0, s4) := by
    by_cases hs : safeFolFol q = true
    · rw [ite_eq_left hs] at h4 ⊢
      exact h4
    · rw [ite_eq_right hs] at h4 ⊢
      exact h4
  obtain ⟨VT, hpb, PP, gb, RUN⟩ := direct_tail_core (gul := gul) env code PreOK.none hE (fun g r => liftS (rp g r))
    (fun g r => liftS (rq g r)) p q hp hq region
    (s1 := sa) (fun o h => unpM_lt hok h) X hp3 (thA := jmp0 callBlock) rfl
    hbo (hp3 callBlock) CM (surP := lazyReg subPes)
    (fun r hr' => by
      have e : r = subPes := by simpa [lazyReg, flattenNeed] using hr'
      subst e; exact ⟨hM, by have : (rew sa r).g.re = r := rfl; omega⟩)
    (by simp [lazyReg, flattenNeed])
    (fun r hr' => by
      have e : r = subPes := by simpa [lazyReg, flattenNeed] using hr'
      subst e; rw [X3.cond]; exact cond_none_of_ge hok hM)
    (fun r hr' => by
      have e : r = subPes := by simpa [lazyReg, flattenNeed] using hr'
      subst e
      exact N3 r (NoDef.of_ge hok0 (show (rew sa r).g.re ≤ r from Nat.le_refl _))
        (fun hk => Nat.lt_irrefl _ (hreg _ hk).2) (Nat.lt_succ_self _))
    (by simp [lazyReg, NoPNN]) (by simp [lazyReg, laxIn]) (by simp [lazyReg, NoBNN]) h4' h5 h6 h7
    (fun h => absurd (show callBlock < sa.g.bo from h) (by have h' : sa.g.bo ≤ callBlock := hoge; omega))
    (fun _ h => Bool.noConfusion (show true = false from h))
    (fun _ => (Own.of_ge hok (show sa.g.bo ≤ callBlock from hoge)).same X3.soft)
    (fun hs => ChainN.ofSame hs X3.soft)
  refine ⟨hpb, PostN.toFlat CGoalL.done (PP Sure.bunt ⟨[], sa.g.bo⟩
    ((J3.base (sa := sa) (Nat.le_refl _) rfl rfl).wide (fun _ _ h => h.elim))
    (fun x hx _ hN => N3 x (hN.same rfl rfl rfl)
      (fun hk => by have h1 := (hreg x hk).1; have h2 : x < sa.g.re := hx; omega)
      (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hx hM)))
    (fun h => absurd (show callBlock < sa.g.bo from h) (by have h' : sa.g.bo ≤ callBlock := hoge; omega))
    ((E3.base (sa := sa) rfl rfl).wide (fun _ _ h => h.elim)) (fun _ => NJ3)
    (fun hs => BornP.same (s := sa) hs X3.soft _)
    (FamX.ofNone hps hp3 (fun e he => by cases he))
    (fun x ep hx _ hep _ hq =>
      monoTail_quiet hok0 hps hsr hsc hcb x ep (Nat.lt_of_lt_of_le hx hM)
        (fun hk => by have h1 := (hreg x hk).1; have h2 : x < sa.g.re := hx; omega) hep
        (Quiet.reSet.1 hq)) (fun _ hok' hG' => (GoalN.no_fake hok' hG' rfl).elim))
    -- the flat view: the blocks `opt`, `pes` and the loop of `+mono-try-call`, from no head (`mono_tail_vw`), then
    -- the view of the tail
    (fun hT => Total.VwHG.toF
      (((mono_tail_vw hok0 hps hsr hsc hcb).base (sa := sa) rfl rfl rfl rfl rfl hM).then (VT hT)
        X3.bo_le (Nat.le_trans hM X3.re_le) (fun q hq => by cases hq)
        (fun r hr => by
          rw [List.mem_singleton.1 (Total.mem_sideRegs_nil.1 hr)]
          exact hM))), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := hD rfl
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct (ka := ka) env.cod p q b none
  have hW0 : WOld w (rew sa subPes) (rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hM, fun e he =>
      ⟨(hW.frames e he).1, fun r hr' =>
        ⟨Nat.lt_of_lt_of_le ((hW.frames e he).2 r hr').1 hM, ((hW.frames e he).2 r hr').2⟩⟩, by wold_good⟩
  have hN0 : NeedsOK (rew sa subPes) (rs.map (·.1)) := fun l hl =>
    ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
  have hrq : ∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
      ridesOn env.cod q (ofSure (lazyReg subPes)) vp = true := fun vp _ =>
    ridesOn_parts env.cod q _ vp (hasParts_fits (Need.this subPes) vp (by simp [fits]))
  obtain ⟨fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp hFq hfol
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr'))
    (fun r hr' => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr'))
    hrq (tbind_isSome2 _ _ _ hS)
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) with
      | some (Tone.zero u) => KS (gul := gul) w sa CGoalL.done u whole rs
      | r => r)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | two x =>
      have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
          some (Tone.two x) := by rw [hn2, hpv]; rfl
      rw [e2']
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace vp b).isSome = true := hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hS2; cases hS2
      | some tq =>
        rw [hqv] at hE1 hS2
        cases tq with
        | one x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | two x =>
          have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          rw [e2']
          exact hE1
        | zero g =>
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            have e2' : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, none, ka))) = some r := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w s3 (jmp0 callBlock) (riders callBlock ((ofSure (lazyReg subPes), vp, fP) :: rs))) :=
              hE1
            rw [e2', hE1']
            have hbfit := hfit _ w.trace vp (nommA_prod hO hpv).choose_spec
            obtain ⟨tonR, hcR, hcP, hbl⟩ : ∃ tonR, (∀ vals, fits subNed vp = true →
                split (needToOrd subNed) vp = some vals → w.O.call w.st b false vals w.trace gul =
                  some (tonR, w.st)) ∧ (fits subNed vp = false →
                w.O.call w.st b true [vp] w.trace gul = some (tonR, w.st)) ∧
                RunSpec.blur (some tonR) = RunSpec.blur (some r) := by
              cases hfx : fits subNed vp with
              | true =>
                obtain ⟨m1, hm1⟩ : ∃ m1, fillNeed whole subNed vp HoonMap.empty = some m1 := by
                  have := fillNeed_isSome whole subNed vp HoonMap.empty
                  rw [hfx] at this
                  cases hf : fillNeed whole subNed vp HoonMap.empty with
                  | none => rw [hf] at this; cases this
                  | some m1 => exact ⟨m1, rfl⟩
                obtain ⟨vals, hvals, _⟩ := fill_split whole subNed vp HoonMap.empty m1 hnl hnd hm1
                obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
                  ((MonoNeedOKA.ofNeed hen hbn).oracle w.O n hO w.st nb vp vals w.trace r hnb hbfit
                    (by rw [← hord]; exact hvals) hcv (by wold_good))
                exact ⟨ton, fun vals' _ hv' => by rw [hvals] at hv'; cases hv'; exact hcall,
                  fun h => (by cases h), hbl⟩
              | false =>
                obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some (hO.subj w.st b nb vp w.trace r n (by omega) hnb hbfit hcv (by wold_good))
                exact ⟨ton, fun _ h => (by cases h), fun _ => hcall, hbl⟩
            rw [mono_tail_block hok0 hps b (env.ring b) subNed hnl hnd hsr hsc hcb w vp fP rs hW0 hN0
              hRA hH tonR tonR (fun hfx vals hv => hcR vals hfx hv) hcP, ite_self]
            rcases blur_cases hbl with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
            · rfl
            · rfl
            · exact hbl

/-! ## 9. The law of the direct call at `mono` `&` -/

/-- With no need for the call (`b-ned` is `~`: the callee has no need in `env` and the key is not a cell), the
model fails unless the call is dropped. -/
theorem callDMR_noNeed (env : CallEnv) (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm) (b : Bell)
    (key : Option Noun) (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM)
    (hmb : memoNeed key (env.need b) = none)
    (hdrop : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false) :
    liftS (callDMR env rp rq p q b key goal region) sa = none := by
  unfold callDMR
  cases goal with
  | next laz th =>
    simp only [hdrop laz th rfl, Bool.false_eq_true, ite_false, hmb]
    rfl
  | done => simp only [hmb]; rfl
  | pick z o => simp only [hmb]; rfl

/-- The need of the call and the op of `opt` for every memo key, when `b-ned` is some need. -/
theorem mono_key (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (b : Bell) (key : Option Noun) {bNed : NeedOrd}
    (hmb : memoNeed key (env.need b) = some bNed) :
    ∃ mdO, MonoNeedOKA ans gul env code b mdO bNed ∧ (∀ l : Need, needToOrd l = bNed → ∀ d,
      CallOp (callOpR b (env.ring b) key none (flattenNeed l) d) b (flattenNeed l) d mdO) ∧
      ∀ ret, calleeRets env b key = some ret →
      (∀ l : Need, ∀ d, (callOpR b (env.ring b) key none (flattenNeed l) d).partsOf = none → ret = Rets.one) ∧
      ((∀ l : Need, ∀ d, (callOpR b (env.ring b) key none (flattenNeed l) d).partsOf = none) ∨
        mdO = false ∧ env.rets b = some ret) := by
  cases key with
  | none =>
    refine ⟨false, MonoNeedOKA.ofNeed hen hmb, fun l _ d => callOpR_opt_none b _ _ d, fun ret hr =>
      ⟨fun l d h => absurd h (callOpR_parts b _ _ d), Or.inr ⟨rfl, hr⟩⟩⟩
  | some k =>
    cases k with
    | atom a => exact ⟨false, MonoNeedOKA.ofNeed hen hmb, fun l _ d => callOpR_opt_atom b _ a _ d, fun ret hr =>
        ⟨fun _ _ _ => (Option.some.inj hr).symm, Or.inl fun _ _ => rfl⟩⟩
    | cell kh kt =>
      have e : bNed = NeedOrd.this := by simp only [memoNeed, Option.some.injEq] at hmb; exact hmb.symm
      subst e
      exact ⟨true, MonoNeedOKA.whole, fun l hl d => callOpR_opt_cell b _ kh kt l hl d, fun ret hr =>
        ⟨fun _ _ _ => (Option.some.inj hr).symm, Or.inl fun _ _ => rfl⟩⟩

set_option maxHeartbeats 1600000 in
/-- **The law of the direct call at `mono` `&`** (`[%2 p q ~ b key]`, every memo key), from a state with no soft
call open, in every class of needs given entry by entry: from the laws of `p` and `q`, `CodeOK` and `EnvOK`.
Toward a goal with a need the call is dropped when the callee is pure and the need asks nothing (`two_dropH`),
and made by the blocks `opt` and `pes` that merge otherwise (`two_monoH`); toward `%pick`, and toward `%done`
with a key, it is made the same way (`two_monoH_flat`); toward `%done` with no key it is the tail call
(`two_monoH_done`).  There is no condition on `env.sof`, on `env.need` or on the key: a callee with no need is
never called (the model fails), and the mode `&` does not look at `sof`. -/
theorem law_two_mono_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (p q : Nomm) (b : Bell)
    (key : Option Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd p) env code p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd q) env code q) :
    LawA ans gul (Ents E) SoftNone (runH env snd (Nomm.n2 p q (some (b, key, ka)))) env code
      (Nomm.n2 p q (some (b, key, ka))) := by
  have e : runH env snd (Nomm.n2 p q (some (b, key, ka))) = fun goal region =>
      liftS (callDMR env (runLCHR env snd true p) (runLCHR env snd true q) p q b key goal region) := by
    funext goal region
    simp only [runH, runLCHR, runLCHG, runLCX, callLMR]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · cases hmb : memoNeed key (env.need b) with
    | none =>
      have hr' : liftS (callDMR env (runLCHR env snd true p) (runLCHR env snd true q) p q b key goal region)
          sa = some (nex, sb) := hr
      rw [callDMR_noNeed env _ _ p q b key goal region sa hmb
        (fun laz th h => by rw [h] at hflat; exact hflat.elim)] at hr'
      cases hr'
    | some bNed =>
      obtain ⟨mdO, hmn, hopt, hret⟩ := mono_key (gul := gul) env snd code hen b key hmb
      cases goal with
      | next laz th => exact hflat.elim
      | done =>
        cases key with
        | none =>
          by_cases hr1 : env.rets b = some Rets.one
          · exact two_monoH_done (gul := gul) env snd code hc hen hE _ _ p q b hp.next hq.next hmb hr1 hr hps hok
          · -- the callee returns in parts: the product is received, consed and returned
            exact two_monoH_flat (gul := gul) env snd code hc hen hE _ _ p q b none hp.next hq.next
              (goal := CGoalL.done) trivial (fun ret h h' => hr1 (by rw [← h'.2.2]; exact h)) hmb hmn hopt hret hr hps hok
              hG hst
        | some k =>
          exact two_monoH_flat (gul := gul) env snd code hc hen hE _ _ p q b (some k) hp.next hq.next
            (goal := CGoalL.done) trivial (fun _ _ h => by cases h.1) hmb hmn hopt hret hr hps hok hG hst
      | pick z o =>
        exact two_monoH_flat (gul := gul) env snd code hc hen hE _ _ p q b key hp.next hq.next (goal := CGoalL.pick z o)
          trivial (fun _ _ h => by cases h.2.1) hmb hmn hopt hret hr hps hok hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropH (gul := gul) env snd code hc hen hE _ _ p q b key hp.next hq.next hd.1 hd.2 hr hps hok hG
    · have hd' : (env.pure b && noneEquivalentL laz) = false := Bool.not_eq_true _ ▸ hd
      cases hmb : memoNeed key (env.need b) with
      | none =>
        have hr' : liftS (callDMR env (runLCHR env snd true p) (runLCHR env snd true q) p q b key
            (CGoalL.next laz th) region) sa = some (nex, sb) := hr
        rw [callDMR_noNeed env _ _ p q b key _ region sa hmb (fun l t h => by cases h; exact hd')] at hr'
        cases hr'
      | some bNed =>
        obtain ⟨mdO, hmn, hopt, hret⟩ := mono_key (gul := gul) env snd code hen b key hmb
        exact two_monoH (gul := gul) env snd code hc hen hE _ _ p q b key hp.next hq.next hmb hmn hopt hret hd' hr hps hok hG

end Formalization.SkaModel.RunSpec
