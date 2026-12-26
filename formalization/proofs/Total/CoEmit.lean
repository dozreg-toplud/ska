import proofs.Total.CoView
import proofs.Total.KerfShape
import proofs.Total.ColCoerce
import proofs.Sound.Run.RunKernSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the arms of `+coerce-lazy` leave (`CoerceMid` part (b))

`+coerce-lazy` (`coerceLazyLS`, `proofs/Model/Ska/CoerceLazy.lean`) meets the need of the walk from the
registers of `ned-final`: it puts ops in FRONT of blocks (`+add-ops`) and files requests at soft calls
(`+soft-ask`).  For the path clauses of the view behind it (`CoView.lean`, `gInv_co`) the facts of one emission
are, as for `+kerf` (`KerfOps.lean`, `KerfShape.lean`, whose `dsts`, `RdP`, `addB`, `kernNeed_sh` and
`sureRequireLook_sh` are read here):

* **the state** (`SureSh blk sof s s' K Q F`): the block `blk` has the ops `K` in front, the soft call of the
  label (when the need is at a soft label) has the requests `Q` in front of its requests, nothing else moves but
  `re-gen`; `F` are new registers;
* **definitions**: the registers that `K` defines and the registers of the needs of `Q` are, counted, the
  registers of the target need and `F` (a permutation: every register of the target once);
* **reads** (`RdP`): an op of `K` reads a register of the need it is met from (`ned-final`), the register of
  `.up`, or a destination of an earlier op of `K`; the source of a request of `Q` is such a register.

Proved here:

* `laxOpenPath_sh`, `laxOpen_sh`: `+lax-open` puts fills in front (no reads); the registers of the need it
  returns and of its fills are, counted, the registers of the need it is given.
* `SureSh` with `SureSh.refl`, `SureSh.trans`, the steps `sureSh_addOps`, `sureSh_ask`, `sureSh_kern`.
* **`sureNoneS_sh`**, **`sureLoopS_sh`**: the loop `sure-loop` of `+coerce-sure`, every case.

Left for (b) (see the RESUME block of the track): `+coerce-sure` itself (`coerceLazyS`: `laxOpen_sh`,
`sureRequireLook_sh`, `sureLoopS_sh` in one statement), then the fold over the entries (`walkEntsS`,
`coerceLazyLS`) with a walk structure like `WSh` of `KerfShape.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Lazy

/-! ## `+lax-open` -/

theorem dsts_laxParts (g r : Nat) : dsts (laxPartsOps g r) = [g, r] := rfl

theorem noreads_laxParts (g r : Nat) : ∀ op ∈ laxPartsOps g r, aliasReads op = [] := by
  intro op hop
  simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> exact reads_imm _ _

/-- **One look of `+lax-open`**: fills in front of `lop`; the registers of the need returned and of the fills
are, counted, those of the need given. -/
theorem laxOpenPath_sh (ned tgt : Need) (axe : Nat) (lop : List Pole) :
    ∃ K, (laxOpenPath ned tgt axe lop).2 = K ++ lop ∧ (∀ op ∈ K, aliasReads op = []) ∧
      ∀ a, List.count a (flattenNeed (laxOpenPath ned tgt axe lop).1) + List.count a (dsts K) =
        List.count a (flattenNeed tgt) := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact ⟨[], rfl, fun _ h => (nomatch h), fun a => rfl⟩
  | case2 p q g r h t axe lop _ _ kl ih =>
    obtain ⟨K, e, hr, hc⟩ := ih
    refine ⟨K ++ laxPartsOps g r, ?_, fun op hop => ?_, fun a => ?_⟩
    · show kl.2 = _
      rw [e, List.append_assoc]
    · rcases List.mem_append.1 hop with c | c
      · exact hr op c
      · exact noreads_laxParts g r op c
    · have hca : List.count a (flattenNeed kl.1) + List.count a (dsts K) = List.count a (flattenNeed h) := hc a
      show List.count a (flattenNeed (consNeed kl.1 t)) + _ = List.count a (g :: r :: (flattenNeed h ++ flattenNeed t))
      rw [flatten_consNeedL, dsts_append, dsts_laxParts]
      simp only [List.count_append, count_cons', List.count_nil]
      omega
  | case3 p q g r h t axe lop _ _ kl ih =>
    obtain ⟨K, e, hr, hc⟩ := ih
    refine ⟨K ++ laxPartsOps g r, ?_, fun op hop => ?_, fun a => ?_⟩
    · show kl.2 = _
      rw [e, List.append_assoc]
    · rcases List.mem_append.1 hop with c | c
      · exact hr op c
      · exact noreads_laxParts g r op c
    · have hca : List.count a (flattenNeed kl.1) + List.count a (dsts K) = List.count a (flattenNeed t) := hc a
      show List.count a (flattenNeed (consNeed h kl.1)) + _ = List.count a (g :: r :: (flattenNeed h ++ flattenNeed t))
      rw [flatten_consNeedL, dsts_append, dsts_laxParts]
      simp only [List.count_append, count_cons', List.count_nil]
      omega
  | case4 => exact ⟨[], rfl, fun _ h => (nomatch h), fun a => rfl⟩
  | case5 p q tp tq axe lop _ _ kl ih =>
    obtain ⟨K, e, hr, hc⟩ := ih
    refine ⟨K, e, hr, fun a => ?_⟩
    have hca : List.count a (flattenNeed kl.1) + List.count a (dsts K) = List.count a (flattenNeed tp) := hc a
    show List.count a (flattenNeed (consNeed kl.1 tq)) + _ = List.count a (flattenNeed tp ++ flattenNeed tq)
    rw [flatten_consNeedL]
    simp only [List.count_append]
    omega
  | case6 p q tp tq axe lop _ _ kl ih =>
    obtain ⟨K, e, hr, hc⟩ := ih
    refine ⟨K, e, hr, fun a => ?_⟩
    have hca : List.count a (flattenNeed kl.1) + List.count a (dsts K) = List.count a (flattenNeed tq) := hc a
    show List.count a (flattenNeed (consNeed tp kl.1)) + _ = List.count a (flattenNeed tp ++ flattenNeed tq)
    rw [flatten_consNeedL]
    simp only [List.count_append]
    omega
  | case7 => exact ⟨[], rfl, fun _ h => (nomatch h), fun a => rfl⟩

theorem laxOpenFold_sh (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole),
    ∃ K, (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2 = K ++ acc.2 ∧
      (∀ op ∈ K, aliasReads op = []) ∧
      ∀ a, List.count a (flattenNeed (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1) +
        List.count a (dsts K) = List.count a (flattenNeed acc.1)
  | [], acc => ⟨[], rfl, fun _ h => (nomatch h), fun a => rfl⟩
  | x :: l, acc => by
    rw [List.foldl_cons]
    obtain ⟨K1, e1, hr1, hc1⟩ := laxOpenPath_sh ned acc.1 x acc.2
    obtain ⟨K2, e2, hr2, hc2⟩ := laxOpenFold_sh ned l (laxOpenPath ned acc.1 x acc.2)
    refine ⟨K2 ++ K1, ?_, fun op hop => ?_, fun a => ?_⟩
    · rw [e2, e1, List.append_assoc]
    · rcases List.mem_append.1 hop with c | c
      · exact hr2 op c
      · exact hr1 op c
    · have h1 := hc1 a
      have h2 := hc2 a
      rw [dsts_append, List.count_append]
      omega

/-- **`+lax-open`**: its ops are fills (they read nothing); the registers of the opened need and of the fills
are, counted, the registers of the need of the entry. -/
theorem laxOpen_sh (ned tgt : Need) (lok : List Nat) :
    (∀ op ∈ (laxOpen ned tgt lok).2, aliasReads op = []) ∧
      ∀ a, List.count a (flattenNeed (laxOpen ned tgt lok).1) + List.count a (dsts (laxOpen ned tgt lok).2) =
        List.count a (flattenNeed tgt) := by
  obtain ⟨K, e, hr, hc⟩ := laxOpenFold_sh ned lok (tgt, [])
  have e' : (laxOpen ned tgt lok).2 = K := by
    show (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) (tgt, [])).2 = K
    rw [e, List.append_nil]
  rw [e']
  exact ⟨hr, hc⟩

/-! ## The state across one emission -/

/-- Requests in front of the requests of a soft call. -/
def addQ (q : List (Nat × Need × Nat × Nat)) (c : SoftCall) : SoftCall := { c with req := q ++ c.req }

theorem map_addQ_nil (x : Option SoftCall) : x.map (addQ []) = x := by cases x <;> rfl

theorem map_addQ_addQ (p q : List (Nat × Need × Nat × Nat)) (x : Option SoftCall) :
    (x.map (addQ q)).map (addQ p) = x.map (addQ (p ++ q)) := by
  cases x with
  | none => rfl
  | some c => simp [addQ, List.append_assoc]

/-- The registers of the needs of a list of requests. -/
def reqRegs (Q : List (Nat × Need × Nat × Nat)) : List Nat := Q.flatMap fun q => flattenNeed q.2.1

theorem reqRegs_append (a b : List (Nat × Need × Nat × Nat)) : reqRegs (a ++ b) = reqRegs a ++ reqRegs b :=
  List.flatMap_append ..

/-- **What one emission of `+coerce-sure` leaves**: the ops `K` in front of the block `blk`; at a soft label
(`sof`) the requests `Q` in front of the requests of its call; the new registers `F`. -/
structure SureSh (blk : Nat) (sof : Option SoftPart) (s s' : GenSf TM) (K : List Pole)
    (Q : List (Nat × Need × Nat × Nat)) (F : List Nat) : Prop where
  blocks : ∀ k, HoonMap.get s'.g.blocks k =
    if k = blk then (HoonMap.get s.g.blocks k).map (addB K) else HoonMap.get s.g.blocks k
  soft : ∀ k, HoonMap.get s'.soft k =
    if sof.map (·.o) = some k then (HoonMap.get s.soft k).map (addQ Q) else HoonMap.get s.soft k
  noq : sof = Option.none → Q = []
  sofp : s'.sofp = s.sofp
  cond : s'.g.cond = s.g.cond
  drop : s'.g.drop = s.g.drop
  re : s.g.re ≤ s'.g.re
  nd : F.Nodup
  fresh : ∀ x ∈ F, s.g.re ≤ x ∧ x < s'.g.re

theorem SureSh.refl (blk : Nat) (sof : Option SoftPart) (s : GenSf TM) : SureSh blk sof s s [] [] [] :=
  ⟨fun k => by rw [map_addB_nil, ite_self], fun k => by rw [map_addQ_nil, ite_self], fun _ => rfl, rfl, rfl, rfl,
    Nat.le_refl _, List.nodup_nil, fun _ h => (nomatch h)⟩

theorem SureSh.trans {blk : Nat} {sof : Option SoftPart} {s s1 s2 : GenSf TM} {K1 K2 : List Pole}
    {Q1 Q2 : List (Nat × Need × Nat × Nat)} {F1 F2 : List Nat} (h1 : SureSh blk sof s s1 K1 Q1 F1)
    (h2 : SureSh blk sof s1 s2 K2 Q2 F2) : SureSh blk sof s s2 (K2 ++ K1) (Q2 ++ Q1) (F1 ++ F2) := by
  refine ⟨fun k => ?_, fun k => ?_, fun h => ?_, h2.sofp.trans h1.sofp, h2.cond.trans h1.cond,
    h2.drop.trans h1.drop, Nat.le_trans h1.re h2.re, ?_, fun x hx => ?_⟩
  · rw [h2.blocks k]
    by_cases hk : k = blk
    · rw [ite_eq_left hk, ite_eq_left hk, h1.blocks k, ite_eq_left hk, map_addB_addB]
    · rw [ite_eq_right hk, ite_eq_right hk, h1.blocks k, ite_eq_right hk]
  · rw [h2.soft k]
    by_cases hk : sof.map (·.o) = some k
    · rw [ite_eq_left hk, ite_eq_left hk, h1.soft k, ite_eq_left hk, map_addQ_addQ]
    · rw [ite_eq_right hk, ite_eq_right hk, h1.soft k, ite_eq_right hk]
  · rw [h1.noq h, h2.noq h]
    rfl
  · exact nodup_ranges (b := s1.g.re) h1.nd h2.nd (fun x hx => (h1.fresh x hx).2) (fun y hy => (h2.fresh y hy).1)
  · rcases List.mem_append.1 hx with c | c
    · exact ⟨(h1.fresh x c).1, Nat.lt_of_lt_of_le (h1.fresh x c).2 h2.re⟩
    · exact ⟨Nat.le_trans h1.re (h2.fresh x c).1, (h2.fresh x c).2⟩

theorem coBind {α β : Type} {x : CMS TM α} {f : α → CMS TM β} {s : GenSf TM} {r : β × GenSf TM}
    (h : (x >>= f) s = some r) : ∃ a s1, x s = some (a, s1) ∧ f a s1 = some r := by
  have h' : (x s).bind (fun p => f p.1 p.2) = some r := h
  cases hx : x s with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

theorem coLift {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : liftS m s = some (a, s')) :
    ∃ g', m s.g = some (a, g') ∧ s' = { s with g := g' } := by
  unfold liftS at h
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨p.2, hp, rfl⟩

/-- `+add-ops` at the block. -/
theorem sureSh_addOps {blk : Nat} (sof : Option SoftPart) {ops : List Pole} {s s' : GenSf TM} {u : Unit}
    (h : liftS (addOps blk ops) s = some (u, s')) (hd : s.g.drop = false) : SureSh blk sof s s' ops [] [] := by
  obtain ⟨g', hg, rfl⟩ := coLift h
  obtain ⟨b, hb, rfl⟩ := addOps_sh hg hd
  refine ⟨fun k => ?_, fun k => by rw [map_addQ_nil, ite_self], fun _ => rfl, rfl, rfl, rfl, Nat.le_refl _,
    List.nodup_nil, fun _ h => (nomatch h)⟩
  show HoonMap.get (HoonMap.put s.g.blocks blk (addB ops b)) k = _
  rw [HoonMap.get_put]
  by_cases hk : k = blk
  · rw [ite_eq_left hk, ite_eq_left hk, hk, hb]
    rfl
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- `+kern-need` and `+add-ops` at the block. -/
theorem sureSh_kern {blk r : Nat} {nd : Need} {s s' : GenSf TM} {u : Unit}
    (h : liftS (do let ops ← kernNeed r nd; addOps blk ops : CM TM Unit) s = some (u, s'))
    (hd : s.g.drop = false) :
    ∃ K F, SureSh blk Option.none s s' K [] F ∧ (dsts K).Perm (flattenNeed nd ++ F) ∧ RdP (· = r) K := by
  obtain ⟨g', hg, rfl⟩ := coLift h
  obtain ⟨ops, g1, e1, hg⟩ := bindC_some hg
  obtain ⟨eg1, hre, F, pm, nd', fr, rd⟩ := kernNeed_sh e1
  have hd1 : g1.drop = false := by rw [eg1]; exact hd
  obtain ⟨b, hb, rfl⟩ := addOps_sh hg hd1
  have hb0 : HoonMap.get s.g.blocks blk = some b := by rw [eg1] at hb; exact hb
  refine ⟨ops, F, ⟨fun k => ?_, fun k => by rw [map_addQ_nil, ite_self], fun _ => rfl, rfl, ?_, ?_, hre, nd', fr⟩,
    pm, rd⟩
  · show HoonMap.get (HoonMap.put g1.blocks blk (addB ops b)) k = _
    rw [HoonMap.get_put]
    by_cases hk : k = blk
    · rw [ite_eq_left hk, ite_eq_left hk, hk, hb0]
      rfl
    · rw [ite_eq_right hk, ite_eq_right hk, eg1]
  · show g1.cond = s.g.cond
    rw [eg1]
  · show g1.drop = s.g.drop
    rw [eg1]

/-- `+soft-ask` at a soft label. -/
theorem sureSh_ask {o blk src x : Nat} {nd : Need} {p : SoftPart} {s s' : GenSf TM} {u : Unit}
    (h : softAsk o src nd x s = some (u, s')) (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = some p) :
    ∃ node pre, SureSh blk (some p) s s' [] [(src, nd, node, pre)] [] := by
  obtain ⟨p', node, pre, c, hp', -, hc, rfl⟩ := softAsk_some h hd
  rw [hp] at hp'
  cases hp'
  refine ⟨node, pre, fun k => by rw [map_addB_nil, ite_self], fun k => ?_, fun h => (nomatch h), rfl, rfl, rfl,
    Nat.le_refl _, List.nodup_nil, fun _ h => (nomatch h)⟩
  show HoonMap.get (HoonMap.put s.soft p.o _) k = _
  rw [HoonMap.get_put]
  by_cases hk : k = p.o
  · have e2 : (some p).map (·.o) = some k := by rw [hk]; rfl
    rw [ite_eq_left hk, ite_eq_left e2, hk, hc]
    rfl
  · have e2 : ¬ (some p).map (·.o) = some k := fun e => hk (Option.some.inj e).symm
    rw [ite_eq_right hk, ite_eq_right e2]

/-! ## `sure-loop` -/

/-- The registers that `sure-loop` reads from: those of the need it meets the target from, and the register of
`.up`. -/
def SureG (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) : Prop :=
  x ∈ flattenNeed nd ∨ ∃ u, up = some u ∧ x = u.1

/-- **What `sure-loop` leaves**, as a statement of a step `m` against the target `tgt`. -/
def LoopSh (blk : Nat) (sof : Option SoftPart) (nd : Need) (up : Option (Nat × Nat × Nat)) (tgt : Need)
    (s s' : GenSf TM) : Prop :=
  ∃ K Q F, SureSh blk sof s s' K Q F ∧
    (∀ a, List.count a (dsts K) + List.count a (reqRegs Q) = List.count a (flattenNeed tgt) + List.count a F) ∧
    RdP (SureG nd up) K ∧ ∀ q ∈ Q, SureG nd up q.1

theorem LoopSh.nil {blk : Nat} {sof : Option SoftPart} {nd : Need} {up : Option (Nat × Nat × Nat)} {tgt : Need}
    (s : GenSf TM) (ht : flattenNeed tgt = []) : LoopSh blk sof nd up tgt s s :=
  ⟨[], [], [], SureSh.refl blk sof s, fun a => by rw [ht]; rfl, trivial, fun _ h => (nomatch h)⟩

/-- A request for the whole target. -/
theorem LoopSh.ask {o blk src x : Nat} {nd tgt tq : Need} {up : Option (Nat × Nat × Nat)} {p : SoftPart}
    {s s' : GenSf TM} {u : Unit} (h : softAsk o src tq x s = some (u, s')) (hd : s.g.drop = false)
    (hp : HoonMap.get s.sofp o = some p) (hq : flattenNeed tq = flattenNeed tgt) (hs : SureG nd up src) :
    LoopSh blk (some p) nd up tgt s s' := by
  obtain ⟨node, pre, hS⟩ := sureSh_ask (blk := blk) h hd hp
  refine ⟨[], [(src, tq, node, pre)], [], hS, fun a => ?_, trivial, fun q hq' => ?_⟩
  · simp [reqRegs, dsts, hq]
  · rcases List.mem_singleton.1 hq' with rfl
    exact hs

/-- `+kern-need` of a register against the whole target, at a block. -/
theorem LoopSh.kern {blk r : Nat} {nd tgt tq : Need} {up : Option (Nat × Nat × Nat)} {s s' : GenSf TM} {u : Unit}
    (h : liftS (do let ops ← kernNeed r tq; addOps blk ops : CM TM Unit) s = some (u, s'))
    (hd : s.g.drop = false) (hq : flattenNeed tq = flattenNeed tgt) (hs : SureG nd up r) :
    LoopSh blk Option.none nd up tgt s s' := by
  obtain ⟨K, F, hS, pm, rd⟩ := sureSh_kern h hd
  refine ⟨K, [], F, hS, fun a => ?_, rd.mono fun x hx => by rw [hx]; exact hs, fun _ h => (nomatch h)⟩
  have := pm.count_eq a
  rw [List.count_append, hq] at this
  simp [reqRegs, this]

/-- Ops at the block that define the whole target and read from the given registers. -/
theorem LoopSh.ops {blk : Nat} {sof : Option SoftPart} {nd tgt : Need} {up : Option (Nat × Nat × Nat)}
    {ops : List Pole} {s s' : GenSf TM} {u : Unit} (h : liftS (addOps blk ops) s = some (u, s'))
    (hd : s.g.drop = false) (hc : ∀ a, List.count a (dsts ops) = List.count a (flattenNeed tgt))
    (hr : RdP (SureG nd up) ops) : LoopSh blk sof nd up tgt s s' :=
  ⟨ops, [], [], sureSh_addOps sof h hd, fun a => by rw [hc a]; rfl, hr, fun _ h => (nomatch h)⟩

/-- Two steps one behind the other, each against a part of the target. -/
theorem LoopSh.seq {blk : Nat} {sof : Option SoftPart} {nd nd1 nd2 tgt t1 t2 : Need}
    {up up1 up2 : Option (Nat × Nat × Nat)} {s s1 s2 : GenSf TM} (h1 : LoopSh blk sof nd1 up1 t1 s s1)
    (h2 : LoopSh blk sof nd2 up2 t2 s1 s2)
    (hc : ∀ a, List.count a (flattenNeed tgt) = List.count a (flattenNeed t1) + List.count a (flattenNeed t2))
    (g1 : ∀ x, SureG nd1 up1 x → SureG nd up x) (g2 : ∀ x, SureG nd2 up2 x → SureG nd up x) :
    LoopSh blk sof nd up tgt s s2 := by
  obtain ⟨K1, Q1, F1, S1, c1, r1, q1⟩ := h1
  obtain ⟨K2, Q2, F2, S2, c2, r2, q2⟩ := h2
  refine ⟨K2 ++ K1, Q2 ++ Q1, F1 ++ F2, S1.trans S2, fun a => ?_, ?_, fun q hq => ?_⟩
  · have a1 := c1 a
    have a2 := c2 a
    have a3 := hc a
    rw [dsts_append, reqRegs_append]
    simp only [List.count_append]
    omega
  · exact RdP.append (r2.mono g2) (r1.mono fun x hx => Or.inr (g1 x hx))
  · rcases List.mem_append.1 hq with c | c
    · exact g2 _ (q2 q c)
    · exact g1 _ (q1 q c)

/-- `.up` one step down names the same register. -/
theorem sureG_down {p nd : Need} {up : Option (Nat × Nat × Nat)} {k : Nat}
    (hsub : ∀ x, x ∈ flattenNeed p → x ∈ flattenNeed nd) :
    ∀ x, SureG p (upDownS up k) x → SureG nd up x := by
  rintro x (h | ⟨u, hu, rfl⟩)
  · exact Or.inl (hsub x h)
  · obtain ⟨u0, e0, e1, -⟩ := upDown_some hu
    exact Or.inr ⟨u0, e0, e1.symm⟩

/-- `.up` at the register of a `%both`. -/
theorem sureG_both {p : Need} {r a x0 : Nat} {h t : Need} {up : Option (Nat × Nat × Nat)}
    (hsub : ∀ x, x ∈ flattenNeed p → x ∈ flattenNeed h ++ flattenNeed t) :
    ∀ x, SureG p (some (r, a, x0)) x → SureG (Need.both r h t) up x := by
  rintro x (h1 | ⟨u, hu, rfl⟩)
  · exact Or.inl (List.mem_cons_of_mem _ (hsub x h1))
  · cases hu
    exact Or.inl List.mem_cons_self

/-- **`sure-loop` at a `%none` part of the input need** (or at a cell of it under a target wanted whole). -/
theorem sureNoneS_sh {o blk : Nat} {sof : Option SoftPart} {nd : Need} {up : Option (Nat × Nat × Nat)}
    {tgt : Need} {s s' : GenSf TM} {u : Unit} (h : sureNoneS o sof up tgt s = some (u, s'))
    (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = sof) (hb : sof = Option.none → blk = o) :
    LoopSh blk sof nd up tgt s s' := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h
    cases h
    exact LoopSh.nil s (by rw [ht]; rfl)
  · rw [ite_eq_right ht] at h
    cases up with
    | none => cases h
    | some u0 =>
      obtain ⟨r, a, pos⟩ := u0
      dsimp only at h
      cases sof with
      | some p => exact LoopSh.ask h hd hp (flatten_fromPathT tgt a) (Or.inr ⟨_, rfl, rfl⟩)
      | none =>
        rw [hb rfl]
        exact LoopSh.kern h hd (flatten_fromPathT tgt a) (Or.inr ⟨_, rfl, rfl⟩)

/-- **The loop `sure-loop` of `+coerce-sure`**: the ops in front of the block and the requests define, counted,
the registers of the target and new ones; they read the registers of the need the target is met from and the
register of `.up`. -/
theorem sureLoopS_sh {o blk : Nat} {sof : Option SoftPart} (hb : sof = Option.none → blk = o) :
    ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (s s' : GenSf TM) (u : Unit),
      sureLoopS o blk sof up x nd tgt s = some (u, s') → s.g.drop = false → HoonMap.get s.sofp o = sof →
      LoopSh blk sof nd up tgt s s' := by
  intro nd
  induction nd with
  | none =>
    intro up x tgt s s' u h hd hp
    simp only [sureLoopS] at h
    exact sureNoneS_sh h hd hp hb
  | lax g r hh t _ _ =>
    intro up x tgt s s' u h hd hp
    simp only [sureLoopS] at h
    cases h
  | this r =>
    intro up x tgt s s' u h hd hp
    simp only [sureLoopS] at h
    cases sof with
    | some p => exact LoopSh.ask h hd hp rfl (Or.inl List.mem_cons_self)
    | none =>
      rw [hb rfl]
      exact LoopSh.kern h hd rfl (Or.inl List.mem_cons_self)
  | pair p q ihp ihq =>
    intro up x tgt s s' u h hd hp
    have gp : ∀ k y, SureG p (upDownS up k) y → SureG (Need.pair p q) up y :=
      fun k => sureG_down fun y hy => List.mem_append_left _ hy
    have gq : ∀ k y, SureG q (upDownS up k) y → SureG (Need.pair p q) up y :=
      fun k => sureG_down fun y hy => List.mem_append_right _ hy
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      cases h
      exact LoopSh.nil s rfl
    | this d =>
      simp only [sureLoopS] at h
      exact sureNoneS_sh h hd hp hb
    | both d th tt =>
      simp only [sureLoopS] at h
      exact sureNoneS_sh h hd hp hb
    | pair tp tq =>
      simp only [sureLoopS] at h
      obtain ⟨u1, s1, e1, h⟩ := coBind h
      have L1 := ihp _ _ _ _ _ _ e1 hd hp
      obtain ⟨K1, Q1, F1, S1, -⟩ := id L1
      have L2 := ihq _ _ _ _ _ _ h (S1.drop.trans hd) (by rw [S1.sofp]; exact hp)
      exact LoopSh.seq L1 L2 (fun a => List.count_append) (gp 2) (gq 3)
    | lax g r th tt =>
      simp only [sureLoopS] at h
      obtain ⟨u0, s0, e0, h⟩ := coBind h
      have L0 : LoopSh blk sof (Need.pair p q) up (Need.pair (Need.this g) (Need.this r)) s s0 :=
        LoopSh.ops e0 hd (fun a => rfl) (RdP.of_noreads (noreads_laxParts g r))
      obtain ⟨K0, Q0, F0, S0, -⟩ := id L0
      have hd0 := S0.drop.trans hd
      have hp0 : HoonMap.get s0.sofp o = sof := by rw [S0.sofp]; exact hp
      obtain ⟨u1, s1, e1, h⟩ := coBind h
      have L1 := ihp _ _ _ _ _ _ e1 hd0 hp0
      obtain ⟨K1, Q1, F1, S1, -⟩ := id L1
      have L2 := ihq _ _ _ _ _ _ h (S1.drop.trans hd0) (by rw [S1.sofp]; exact hp0)
      have L12 : LoopSh blk sof (Need.pair p q) up (Need.pair th tt) s0 s' :=
        LoopSh.seq L1 L2 (fun a => List.count_append) (gp 2) (gq 3)
      refine LoopSh.seq L0 L12 (fun a => ?_) (fun _ h => h) (fun _ h => h)
      show List.count a (g :: r :: (flattenNeed th ++ flattenNeed tt)) =
        List.count a ([g] ++ [r]) + List.count a (flattenNeed th ++ flattenNeed tt)
      simp only [List.count_append, count_cons', List.count_nil]
      omega
  | both r hh t ihh iht =>
    intro up x tgt s s' u h hd hp
    have gh : ∀ a x0 y, SureG hh (some (r, a, x0)) y → SureG (Need.both r hh t) up y :=
      fun a x0 => sureG_both fun y hy => List.mem_append_left _ hy
    have gt : ∀ a x0 y, SureG t (some (r, a, x0)) y → SureG (Need.both r hh t) up y :=
      fun a x0 => sureG_both fun y hy => List.mem_append_right _ hy
    have hr0 : SureG (Need.both r hh t) up r := Or.inl List.mem_cons_self
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      cases h
      exact LoopSh.nil s rfl
    | this d =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h
        cases h
      · rw [ite_eq_right hrd] at h
        exact LoopSh.ops h hd (fun a => rfl) ⟨fun y hy => by rw [reads_mov hy]; exact hr0, trivial⟩
    | lax g d th tt =>
      simp only [sureLoopS] at h
      refine LoopSh.ops h hd (fun a => ?_) (rdP_laxWhole r g d th tt hr0)
      rw [dsts_laxWhole]
      show List.count a (d :: g :: (flattenNeed th ++ flattenNeed tt)) =
        List.count a (g :: d :: (flattenNeed th ++ flattenNeed tt))
      simp only [count_cons']
      omega
    | pair tp tq =>
      simp only [sureLoopS] at h
      by_cases hw : askWhole sof hh t tp tq = true
      · rw [ite_eq_left hw] at h
        cases sof with
        | none => simp [askWhole] at hw
        | some p => exact LoopSh.ask h hd hp rfl hr0
      · rw [ite_eq_right hw] at h
        obtain ⟨u1, s1, e1, h⟩ := coBind h
        have L1 := ihh _ _ _ _ _ _ e1 hd hp
        obtain ⟨K1, Q1, F1, S1, -⟩ := id L1
        have L2 := iht _ _ _ _ _ _ h (S1.drop.trans hd) (by rw [S1.sofp]; exact hp)
        exact LoopSh.seq L1 L2 (fun a => List.count_append) (gh 2 x) (gt 3 x)
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h
        cases h
      · rw [ite_eq_right hrd] at h
        by_cases hw : askWhole sof hh t th tt = true
        · rw [ite_eq_left hw] at h
          cases sof with
          | none => simp [askWhole] at hw
          | some p => exact LoopSh.ask h hd hp rfl hr0
        · rw [ite_eq_right hw] at h
          obtain ⟨u0, s0, e0, h⟩ := coBind h
          have L0 : LoopSh blk sof (Need.both r hh t) up (Need.this d) s s0 :=
            LoopSh.ops e0 hd (fun a => rfl) ⟨fun y hy => by rw [reads_mov hy]; exact hr0, trivial⟩
          obtain ⟨K0, Q0, F0, S0, -⟩ := id L0
          have hd0 := S0.drop.trans hd
          have hp0 : HoonMap.get s0.sofp o = sof := by rw [S0.sofp]; exact hp
          obtain ⟨u1, s1, e1, h⟩ := coBind h
          have L1 := ihh _ _ _ _ _ _ e1 hd0 hp0
          obtain ⟨K1, Q1, F1, S1, -⟩ := id L1
          have L2 := iht _ _ _ _ _ _ h (S1.drop.trans hd0) (by rw [S1.sofp]; exact hp0)
          have L12 : LoopSh blk sof (Need.both r hh t) up (Need.pair th tt) s0 s' :=
            LoopSh.seq L1 L2 (fun a => List.count_append) (gh 2 x) (gt 3 x)
          refine LoopSh.seq L0 L12 (fun a => ?_) (fun _ h => h) (fun _ h => h)
          show List.count a (d :: (flattenNeed th ++ flattenNeed tt)) =
            List.count a [d] + List.count a (flattenNeed th ++ flattenNeed tt)
          rw [count_cons']
          rfl

/-! ## `+coerce-sure` -/

/-- Only `re-gen` moves, with new registers. -/
theorem sureSh_re (blk : Nat) (sof : Option SoftPart) {s : GenSf TM} {g2 : Comp.Gen TM} {F : List Nat}
    (eg : g2 = { s.g with re := g2.re }) (hre : s.g.re ≤ g2.re) (nd : F.Nodup)
    (fr : ∀ x ∈ F, s.g.re ≤ x ∧ x < g2.re) : SureSh blk sof s { s with g := g2 } [] [] F := by
  refine ⟨fun k => ?_, fun k => by rw [map_addQ_nil, ite_self], fun _ => rfl, rfl, ?_, ?_, hre, nd, fr⟩
  · rw [map_addB_nil, ite_self]
    show HoonMap.get g2.blocks k = _
    rw [eg]
  · show g2.cond = _
    rw [eg]
  · show g2.drop = _
    rw [eg]

/-- The block that `+coerce-sure` puts its ops in front of: the block of the need, or the bond of the call at a
soft label. -/
def coBlk (sof : Option SoftPart) (o : Nat) : Nat :=
  match sof with
  | Option.none => o
  | some p => p.o

/-- **`+coerce-sure`** (`coerceLazyS`), the need `sur` at the label `o` met from the registers of `ned`: the ops
`K` in front of the block (of the need, or of the bond at a soft label) and the requests `Q` define, counted,
the registers of the need of the entry and new ones; an op reads a register of `ned` or a destination of an
earlier op of `K`; the source of a request is a register of `ned`. -/
theorem coerceLazyS_sh {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM} {u : Unit}
    (h : coerceLazyS ned o sur less s = some (u, s')) (hd : s.g.drop = false) :
    ∃ K Q F, SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s s' K Q F ∧
      (∀ a, List.count a (dsts K) + List.count a (reqRegs Q) =
        List.count a (flattenNeed sur.ned) + List.count a F) ∧
      RdP (· ∈ flattenNeed ned) K ∧ ∀ q ∈ Q, q.1 ∈ flattenNeed ned := by
  unfold coerceLazyS at h
  obtain ⟨sof, s0, e0, h⟩ := coBind h
  have e0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := e0
  cases e0'
  obtain ⟨sane, s0, e0, h⟩ := coBind h
  have es0 : s0 = s := by
    cases hs : HoonMap.get s.sofp o with
    | none =>
      rw [hs] at e0
      cases e0
      rfl
    | some p =>
      rw [hs] at e0
      have e0' : softSane o sur s = some (sane, s0) := e0
      unfold softSane at e0'
      rw [hs] at e0'
      obtain ⟨b, -, eb⟩ := Option.map_eq_some_iff.mp e0'
      cases eb
      rfl
  rw [es0] at h
  by_cases hsn : (!sane) = true
  · rw [ite_eq_left hsn] at h
    cases h
  · rw [ite_eq_right hsn] at h
    obtain ⟨lok, s1, e1, h⟩ := coBind h
    obtain ⟨g1, hg1, rfl⟩ := coLift e1
    obtain ⟨l0, -, el⟩ := Option.map_eq_some_iff.mp hg1
    cases el
    obtain ⟨hpre, hcp⟩ := laxOpen_sh ned sur.ned (looks lok)
    cases hop : laxOpen ned sur.ned (looks lok) with
    | mk opn pre =>
    rw [hop] at hpre hcp
    simp only [hop] at h
    obtain ⟨tl, s2, e2, h⟩ := coBind h
    obtain ⟨tgt, lop⟩ := tl
    obtain ⟨g2, hg2, rfl⟩ := coLift e2
    obtain ⟨eg2, hre2, FL, pmL, ndL, frL, rdL, -⟩ := sureRequireLook_sh _ _ _ _ _ hg2
    have S1 : SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s { s with g := g2 } [] [] FL :=
      sureSh_re _ _ eg2 hre2 ndL frL
    have hd2 : g2.drop = false := by rw [eg2]; exact hd
    by_cases hcr : ((HoonMap.get s.sofp o).isSome && !(pre ++ lop).isEmpty) = true
    · rw [ite_eq_left hcr] at h
      cases h
    · rw [ite_eq_right hcr] at h
      obtain ⟨u3, s3, e3, h⟩ := coBind h
      have S2 := sureSh_addOps (HoonMap.get s.sofp o) e3 hd2
      have hb : HoonMap.get s.sofp o = Option.none → coBlk (HoonMap.get s.sofp o) o = o := fun e => by
        rw [e]
        rfl
      obtain ⟨KS, Q, FS, S3, cS, rS, qS⟩ := sureLoopS_sh hb ned Option.none 1 tgt s3 s' u h
        (S2.drop.trans hd2) (by rw [S2.sofp])
      have S := (S1.trans S2).trans S3
      simp only [List.append_nil] at S
      have gS : ∀ x, SureG ned Option.none x → x ∈ flattenNeed ned := by
        rintro x (hx | ⟨u0, hu, -⟩)
        · exact hx
        · cases hu
      refine ⟨KS ++ (pre ++ lop), Q, FL ++ FS, S, fun a => ?_, ?_, fun q hq => gS _ (qS q hq)⟩
      · have a1 := cS a
        have a2 := pmL.count_eq a
        have a3 := hcp a
        have a3' : List.count a (flattenNeed opn) + List.count a (dsts pre) = List.count a (flattenNeed sur.ned) := a3
        rw [List.count_append, List.count_append] at a2
        have a2' : List.count a (flattenNeed tgt) + List.count a (dsts lop) =
            List.count a (flattenNeed opn) + List.count a FL := a2
        rw [dsts_append, dsts_append]
        simp only [List.count_append]
        omega
      · -- a register of the target that an op of the looks reads is defined by `sure-loop` (at a block); at a
        -- soft label there is no op of the looks
        cases hsf : HoonMap.get s.sofp o with
        | none =>
          refine RdP.append (rS.mono gS) (RdP.append (RdP.of_noreads hpre) (rdL.mono fun x hx => ?_))
          have hQ : Q = [] := S3.noq hsf
          have a1 := cS x
          rw [hQ] at a1
          have hpos : 0 < List.count x (flattenNeed tgt) := List.count_pos_iff.mpr hx
          have e : List.count x (reqRegs []) = 0 := rfl
          have : 0 < List.count x (dsts KS) := by omega
          exact Or.inr (Or.inl (List.count_pos_iff.mp this))
        | some p =>
          rw [hsf] at hcr
          have hemp : pre ++ lop = [] := by
            cases hpl : pre ++ lop with
            | nil => rfl
            | cons a l => rw [hpl] at hcr; simp at hcr
          rw [hemp]
          exact RdP.append (rS.mono gS) trivial

/-! ## The walk over the entries -/

/-- One call of `+coerce-sure` as a record: the label `o` of the entry, what `sofp.gen` has at it, the registers
`need` of the need of the entry, the ops `K`, the requests `Q`, the new registers `F`. -/
structure CoStep where
  o : Nat
  sof : Option SoftPart
  need : List Nat
  K : List Pole
  Q : List (Nat × Need × Nat × Nat)
  F : List Nat

/-- The ops that the steps (the latest first) leave in front of block `k`. -/
def coP (St : List CoStep) (k : Nat) : List Pole := St.flatMap fun e => if coBlk e.sof e.o = k then e.K else []

/-- The requests that the steps (the latest first) leave in front of the requests of the call `k`. -/
def coQ (St : List CoStep) (k : Nat) : List (Nat × Need × Nat × Nat) :=
  St.flatMap fun e => if e.sof.map (·.o) = some k then e.Q else []

/-- The new registers of the steps, in the order of the steps (the first first). -/
def coF : List CoStep → List Nat
  | [] => []
  | e :: St => coF St ++ e.F

theorem coP_cons (e : CoStep) (St : List CoStep) (k : Nat) :
    coP (e :: St) k = (if coBlk e.sof e.o = k then e.K else []) ++ coP St k := rfl

theorem coQ_cons (e : CoStep) (St : List CoStep) (k : Nat) :
    coQ (e :: St) k = (if e.sof.map (·.o) = some k then e.Q else []) ++ coQ St k := rfl

/-- **The state of the walk of `+coerce-lazy`** from `s0` to `s` with the registers of `ned`: the steps `St`
(the latest first).  A block has the ops of the steps at it in front, a call the requests of the steps at its
soft labels; each step defines, counted, the registers of the need of its entry and new ones, by ops that read a
register of `ned` or an earlier destination of the step and by requests whose source is a register of `ned`. -/
structure FoldSh (ned : Need) (s0 s : GenSf TM) (St : List CoStep) : Prop where
  blocks : ∀ k, HoonMap.get s.g.blocks k = (HoonMap.get s0.g.blocks k).map (addB (coP St k))
  soft : ∀ k, HoonMap.get s.soft k = (HoonMap.get s0.soft k).map (addQ (coQ St k))
  sofp : s.sofp = s0.sofp
  cond : s.g.cond = s0.g.cond
  drop : s.g.drop = s0.g.drop
  re : s0.g.re ≤ s.g.re
  sof : ∀ e ∈ St, e.sof = HoonMap.get s0.sofp e.o
  noq : ∀ e ∈ St, e.sof = Option.none → e.Q = []
  cnt : ∀ e ∈ St, ∀ a, List.count a (dsts e.K) + List.count a (reqRegs e.Q) = List.count a e.need + List.count a e.F
  rd : ∀ e ∈ St, RdP (· ∈ flattenNeed ned) e.K
  src : ∀ e ∈ St, ∀ q ∈ e.Q, q.1 ∈ flattenNeed ned
  nd : (coF St).Nodup
  fresh : ∀ x ∈ coF St, s0.g.re ≤ x ∧ x < s.g.re

theorem FoldSh.init (ned : Need) (s : GenSf TM) : FoldSh ned s s [] :=
  ⟨fun k => (map_addB_nil _).symm, fun k => (map_addQ_nil _).symm, rfl, rfl, rfl, Nat.le_refl _,
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h), List.nodup_nil, fun _ h => (nomatch h)⟩

/-- One call of `+coerce-sure` more. -/
theorem FoldSh.step {ned : Need} {s0 s s' : GenSf TM} {St : List CoStep} {o : Nat} {need : List Nat}
    {K : List Pole} {Q : List (Nat × Need × Nat × Nat)} {F : List Nat} (h : FoldSh ned s0 s St)
    (S : SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s s' K Q F)
    (hc : ∀ a, List.count a (dsts K) + List.count a (reqRegs Q) = List.count a need + List.count a F)
    (hr : RdP (· ∈ flattenNeed ned) K) (hq : ∀ q ∈ Q, q.1 ∈ flattenNeed ned) :
    FoldSh ned s0 s' (⟨o, HoonMap.get s.sofp o, need, K, Q, F⟩ :: St) := by
  refine ⟨fun k => ?_, fun k => ?_, S.sofp.trans h.sofp, S.cond.trans h.cond, S.drop.trans h.drop,
    Nat.le_trans h.re S.re, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.blocks k, coP_cons, h.blocks k]
    by_cases hk : k = coBlk (HoonMap.get s.sofp o) o
    · rw [ite_eq_left hk, ite_eq_left hk.symm, map_addB_addB]
    · rw [ite_eq_right hk, ite_eq_right (fun e => hk e.symm), List.nil_append]
  · rw [S.soft k, coQ_cons, h.soft k]
    by_cases hk : (HoonMap.get s.sofp o).map (·.o) = some k
    · rw [ite_eq_left hk, ite_eq_left hk, map_addQ_addQ]
    · rw [ite_eq_right hk, ite_eq_right hk, List.nil_append]
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · show HoonMap.get s.sofp o = HoonMap.get s0.sofp o
      rw [h.sofp]
    · exact h.sof e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact S.noq
    · exact h.noq e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc
    · exact h.cnt e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hr
    · exact h.rd e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hq
    · exact h.src e he
  · show (coF St ++ F).Nodup
    refine List.nodup_append.mpr ⟨h.nd, S.nd, fun a ha b hb e => ?_⟩
    have h1 := (h.fresh a ha).2
    have h2 := (S.fresh b hb).1
    omega
  · intro x hx
    have hx' : x ∈ coF St ++ F := hx
    rcases List.mem_append.mp hx' with hx | hx
    · exact ⟨(h.fresh x hx).1, Nat.lt_of_lt_of_le (h.fresh x hx).2 S.re⟩
    · exact ⟨Nat.le_trans h.re (S.fresh x hx).1, (S.fresh x hx).2⟩

/-- The entries of a walk as pairs of the label and the registers of the need, the latest first. -/
def entPairs (es : List (LazyEnt LS)) : List (Nat × List Nat) :=
  (es.map fun e => (e.o, flattenNeed e.sure.ned)).reverse

/-- The walk over the entries. -/
theorem walkEntsS_sh {ned : Need} {less : Cape} {s0 : GenSf TM} : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM}
    {St : List CoStep} {u : Unit}, walkEntsS (fun o sur => coerceLazyS ned o sur less) es s = some (u, s') →
    s0.g.drop = false → FoldSh ned s0 s St →
    ∃ St', FoldSh ned s0 s' (St' ++ St) ∧ St'.map (fun e => (e.o, e.need)) = entPairs es
  | [], s, s', St, u, h, _, hF => by
    cases h
    exact ⟨[], hF, rfl⟩
  | e :: es, s, s', St, u, h, hd, hF => by
    unfold walkEntsS at h
    obtain ⟨u1, s1, e1, h⟩ := coBind h
    obtain ⟨K, Q, F, S, hc, hr, hq⟩ := coerceLazyS_sh e1 (hF.drop.trans hd)
    obtain ⟨St', hF', hm⟩ := walkEntsS_sh es h hd (hF.step S hc hr hq)
    refine ⟨St' ++ [⟨e.o, HoonMap.get s.sofp e.o, flattenNeed e.sure.ned, K, Q, F⟩], ?_, ?_⟩
    · rw [List.append_assoc]
      exact hF'
    · rw [List.map_append, hm]
      simp [entPairs]

/-- **`+coerce-lazy`** (`coerceLazyLS`) from `s` to `s'` with the registers of `ned`: the steps, the latest
first, are those of the entries in the reverse of their order and then that of the sure need at `o`. -/
theorem coerceLazyLS_sh {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM} {u : Unit}
    (h : coerceLazyLS ned less o laz s = some (u, s')) (hd : s.g.drop = false) :
    ∃ St, FoldSh ned s s' St ∧
      St.map (fun e => (e.o, e.need)) = entPairs laz.ents ++ [(o, flattenNeed laz.sure.ned)] := by
  unfold coerceLazyLS at h
  obtain ⟨u1, s1, e1, h⟩ := coBind h
  obtain ⟨K, Q, F, S, hc, hr, hq⟩ := coerceLazyS_sh e1 hd
  obtain ⟨St', hF', hm⟩ := walkEntsS_sh laz.ents h hd ((FoldSh.init ned s).step S hc hr hq)
  exact ⟨_, hF', by rw [List.map_append, hm]; rfl⟩

/-! ## What the steps give per block -/

/-- A sum of counts over a list, term by term. -/
theorem count_flatMap_le {α : Type} (f g h : α → List Nat) (a : Nat) : ∀ (l : List α),
    (∀ e ∈ l, List.count a (f e) + List.count a (g e) ≤ List.count a (h e)) →
    List.count a (l.flatMap f) + List.count a (l.flatMap g) ≤ List.count a (l.flatMap h)
  | [], _ => Nat.le_refl _
  | e :: l, hl => by
    have h1 := hl e List.mem_cons_self
    have h2 := count_flatMap_le f g h a l fun e he => hl e (List.mem_cons_of_mem _ he)
    simp only [List.flatMap_cons, List.count_append]
    omega

/-- All the definitions of the steps: the destinations of the ops and the registers of the requests. -/
def coD (St : List CoStep) : List Nat := St.flatMap fun e => dsts e.K ++ reqRegs e.Q

theorem dsts_coP (St : List CoStep) (k : Nat) :
    dsts (coP St k) = St.flatMap fun e => if coBlk e.sof e.o = k then dsts e.K else [] := by
  induction St with
  | nil => rfl
  | cons e St ih =>
    rw [coP_cons, dsts_append, ih, List.flatMap_cons]
    by_cases hk : coBlk e.sof e.o = k
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      rfl

theorem reqRegs_coQ (St : List CoStep) (k : Nat) :
    reqRegs (coQ St k) = St.flatMap fun e => if e.sof.map (·.o) = some k then reqRegs e.Q else [] := by
  induction St with
  | nil => rfl
  | cons e St ih =>
    rw [coQ_cons, reqRegs_append, ih, List.flatMap_cons]
    by_cases hk : e.sof.map (·.o) = some k
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      rfl

/-- The ops in front of a block and the requests of a call are among the definitions of the steps, counted. -/
theorem coD_ops_req (St : List CoStep) (k c a : Nat) :
    List.count a (dsts (coP St k)) + List.count a (reqRegs (coQ St c)) ≤ List.count a (coD St) := by
  rw [dsts_coP, reqRegs_coQ]
  refine count_flatMap_le _ _ _ a St fun e _ => ?_
  rw [List.count_append]
  by_cases h1 : coBlk e.sof e.o = k <;> by_cases h2 : e.sof.map (·.o) = some c <;>
    simp only [ite_eq_left, ite_eq_right, h1, h2, List.count_nil, not_false_eq_true] <;> omega

/-- The ops in front of two blocks are among the definitions of the steps, counted. -/
theorem coD_ops_ops (St : List CoStep) {k k' : Nat} (hk : k ≠ k') (a : Nat) :
    List.count a (dsts (coP St k)) + List.count a (dsts (coP St k')) ≤ List.count a (coD St) := by
  rw [dsts_coP, dsts_coP]
  refine count_flatMap_le _ _ _ a St fun e _ => ?_
  rw [List.count_append]
  by_cases h1 : coBlk e.sof e.o = k
  · have h2 : ¬ coBlk e.sof e.o = k' := fun h2 => hk (h1.symm.trans h2)
    rw [ite_eq_left h1, ite_eq_right h2, List.count_nil]
    omega
  · by_cases h2 : coBlk e.sof e.o = k'
    · rw [ite_eq_right h1, ite_eq_left h2, List.count_nil]
      omega
    · rw [ite_eq_right h1, ite_eq_right h2, List.count_nil]
      omega

/-- The requests of two calls are among the definitions of the steps, counted. -/
theorem coD_req_req (St : List CoStep) {c c' : Nat} (hc : c ≠ c') (a : Nat) :
    List.count a (reqRegs (coQ St c)) + List.count a (reqRegs (coQ St c')) ≤ List.count a (coD St) := by
  rw [reqRegs_coQ, reqRegs_coQ]
  refine count_flatMap_le _ _ _ a St fun e _ => ?_
  rw [List.count_append]
  by_cases h1 : e.sof.map (·.o) = some c
  · have h2 : ¬ e.sof.map (·.o) = some c' := fun h2 => hc (Option.some.inj (h1.symm.trans h2))
    rw [ite_eq_left h1, ite_eq_right h2, List.count_nil]
    omega
  · by_cases h2 : e.sof.map (·.o) = some c'
    · rw [ite_eq_right h1, ite_eq_left h2, List.count_nil]
      omega
    · rw [ite_eq_right h1, ite_eq_right h2, List.count_nil]
      omega

/-- The definitions of the steps are, counted, the registers of the needs of the entries and the new ones. -/
theorem FoldSh.count {ned : Need} {s0 s : GenSf TM} : ∀ {St : List CoStep}, FoldSh ned s0 s St → ∀ a,
    List.count a (coD St) = List.count a (St.flatMap fun e => e.need) + List.count a (coF St) := by
  intro St h a
  have key : ∀ (L : List CoStep), (∀ e ∈ L, ∀ a, List.count a (dsts e.K) + List.count a (reqRegs e.Q) =
      List.count a e.need + List.count a e.F) →
      List.count a (coD L) = List.count a (L.flatMap fun e => e.need) + List.count a (coF L) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons e L ih =>
      intro hl
      have h1 := hl e List.mem_cons_self a
      have h2 := ih fun e he => hl e (List.mem_cons_of_mem _ he)
      show List.count a ((dsts e.K ++ reqRegs e.Q) ++ coD L) =
        List.count a (e.need ++ L.flatMap fun e => e.need) + List.count a (coF L ++ e.F)
      simp only [List.count_append]
      omega
  exact key St h.cnt

/-- The ops in front of a block read a register of `ned` or an earlier destination of the front. -/
theorem FoldSh.rdP {ned : Need} {s0 s : GenSf TM} {St : List CoStep} (h : FoldSh ned s0 s St) (k : Nat) :
    RdP (· ∈ flattenNeed ned) (coP St k) := by
  have key : ∀ (L : List CoStep), (∀ e ∈ L, RdP (· ∈ flattenNeed ned) e.K) →
      RdP (· ∈ flattenNeed ned) (coP L k) := by
    intro L
    induction L with
    | nil => intro _; trivial
    | cons e L ih =>
      intro hl
      rw [coP_cons]
      refine RdP.append ?_ (RdP.mono (fun x hx => Or.inr hx) (ih fun e he => hl e (List.mem_cons_of_mem _ he)))
      by_cases hk : coBlk e.sof e.o = k
      · rw [ite_eq_left hk]
        exact hl e List.mem_cons_self
      · rw [ite_eq_right hk]
        trivial
  exact key St h.rd

/-- The source of a request of the steps is a register of `ned`. -/
theorem FoldSh.srcQ {ned : Need} {s0 s : GenSf TM} {St : List CoStep} (h : FoldSh ned s0 s St) (k : Nat) :
    ∀ q ∈ coQ St k, q.1 ∈ flattenNeed ned := by
  intro q hq
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  by_cases hk : e.sof.map (·.o) = some k
  · rw [ite_eq_left hk] at hq
    exact h.src e he q hq
  · rw [ite_eq_right hk] at hq
    cases hq

end Formalization.SkaModel.Total
