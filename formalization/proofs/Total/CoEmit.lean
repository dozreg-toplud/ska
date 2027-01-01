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
* **reads** (`RdP`): an op of `K` reads a register of the need it is met from, the register of `.up`, or a
  destination of an earlier op of `K`; the source of a request of `Q` is such a register.

`+coerce-sure` first conses, by `+whole-pre`, the nouns that the target wants whole and the need it is met from
has in parts alone; the loop is met from the need with the consed registers.  The conses go, by `+add-ops`, in
front of the block of the entry right behind its loop; for the sure need in front of its block LAST, after all
entries, and every entry is met from the need with those registers; for an entry at a soft label in front of the
HEAD block of its call, while its moves stay in front of the bond.  So an op of a front may read a register that
is consed in front of ANOTHER block.

Proved here:

* `laxOpenPath_sh`, `laxOpen_sh`: `+lax-open` puts fills in front (no reads); the registers of the need it
  returns and of its fills are, counted, the registers of the need it is given.
* `SureSh` with `SureSh.refl`, `SureSh.trans`, the steps `sureSh_addOps`, `sureSh_ask`, `sureSh_kern`.
* **`sureNoneS_sh`**, **`sureLoopS_sh`**: the loop `sure-loop` of `+coerce-sure`, every case.
* `wholeNeed_sh`, `wholePre_sh` (`KonSh`): the conses define new registers, each once, and read registers of the
  need or earlier consed ones.
* **`coerceLazyS_sh`**: `+coerce-sure`, with the three ends of its conses (`KonEnd`).
* **`FoldSh ned W m s0 s St`**: the walk as a list of steps (`CoStep`; the conses of a call are a step of their
  own, `kon = true`), with `FoldSh.pushL` (steps more), `one`, `pair`, `close`, `ent`.
* **`coerceLazyLS_sh`**: `+coerce-lazy`; **`FoldSh.rdP`**, **`FoldSh.srcQ`**: an op in front of block `k` reads a
  register of `ned-final`, an earlier destination of the front, a destination of the front of the block of the
  sure need (when `k` is another block), or, when `k` is the bond of a call, a destination of the front of the
  head of that call (`BondRd`); the source of a request likewise.  That the front of the other block is run
  before the read is a fact of the graph (`CoView.lean`, `CoDec.lean`).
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

/-! ## `+whole-need`, `+whole-pre` -/

theorem reads_con {a b w x : Nat} (h : x ∈ aliasReads (Pole.con a b w)) : x = a ∨ x = b := by
  have h' : x ∈ ([a, b, w] : List Nat).erase w := h
  by_cases e1 : a = w
  · subst e1
    have e : ([a, b, a] : List Nat).erase a = [b, a] := by simp
    rw [e] at h'
    rcases List.mem_cons.1 h' with c | c
    · exact Or.inr c
    · exact Or.inl (List.mem_singleton.1 c)
  · by_cases e2 : b = w
    · subst e2
      have e : ([a, b, b] : List Nat).erase b = [a, b] := by simp [e1]
      rw [e] at h'
      rcases List.mem_cons.1 h' with c | c
      · exact Or.inl c
      · exact Or.inr (List.mem_singleton.1 c)
    · have e : ([a, b, w] : List Nat).erase w = [a, b] := by simp [e1, e2]
      rw [e] at h'
      rcases List.mem_cons.1 h' with c | c
      · exact Or.inl c
      · exact Or.inr (List.mem_singleton.1 c)

theorem needTop_mem {n : Need} {r : Nat} (h : needTop n = some r) : r ∈ flattenNeed n := by
  cases n with
  | none => cases h
  | this r0 =>
    have e : some r0 = some r := h
    cases e
    exact List.mem_cons_self
  | pair p q => cases h
  | both r0 hh t =>
    have e : some r0 = some r := h
    cases e
    exact List.mem_cons_self
  | lax g r0 hh t => cases h

/-- **What `+whole-need` and `+whole-pre` leave** of the need `nd`: only `re-gen` moves; the conses `ops` define
new registers, each once; a register of the need produced (`bot`) is one of `nd` or a consed one; a cons reads a
register of `nd` or an earlier consed one; with no cons the need is `nd`. -/
def KonSh (nd bot : Need) (ops : List Pole) (g g' : Comp.Gen TM) : Prop :=
  g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (dsts ops).Nodup ∧ (∀ x ∈ dsts ops, g.re ≤ x ∧ x < g'.re) ∧
    (∀ x ∈ flattenNeed bot, x ∈ flattenNeed nd ∨ x ∈ dsts ops) ∧ RdP (· ∈ flattenNeed nd) ops ∧
    (∀ op ∈ ops, ∃ a b w, op = Pole.con a b w) ∧ (ops = [] → bot = nd)

theorem KonSh.refl (nd : Need) (g : Comp.Gen TM) : KonSh nd nd [] g g :=
  ⟨rfl, Nat.le_refl _, List.nodup_nil, fun _ h => (nomatch h), fun x hx => Or.inl hx, trivial,
    fun _ h => (nomatch h), fun _ => rfl⟩

/-- The conses of the two parts of a cell, one behind the other. -/
theorem KonSh.pair {p q hh t : Need} {C1 C2 : List Pole} {g g1 g2 : Comp.Gen TM} (h1 : KonSh p hh C1 g g1)
    (h2 : KonSh q t C2 g1 g2) : KonSh (Need.pair p q) (Need.pair hh t) (C1 ++ C2) g g2 := by
  obtain ⟨eg1, r1, n1, f1, m1, d1, c1, z1⟩ := h1
  obtain ⟨eg2, r2, n2, f2, m2, d2, c2, z2⟩ := h2
  refine ⟨by rw [eg2, eg1], Nat.le_trans r1 r2, ?_, fun x hx => ?_, fun x hx => ?_, ?_, fun op hop => ?_,
    fun e => ?_⟩
  · rw [dsts_append]
    exact nodup_ranges (b := g1.re) n1 n2 (fun x hx => (f1 x hx).2) (fun y hy => (f2 y hy).1)
  · rw [dsts_append] at hx
    rcases List.mem_append.1 hx with c | c
    · exact ⟨(f1 x c).1, Nat.lt_of_lt_of_le (f1 x c).2 r2⟩
    · exact ⟨Nat.le_trans r1 (f2 x c).1, (f2 x c).2⟩
  · have hx' : x ∈ flattenNeed hh ++ flattenNeed t := hx
    rw [dsts_append]
    rcases List.mem_append.1 hx' with c | c
    · rcases m1 x c with d | d
      · exact Or.inl (List.mem_append_left _ d)
      · exact Or.inr (List.mem_append_left _ d)
    · rcases m2 x c with d | d
      · exact Or.inl (List.mem_append_right _ d)
      · exact Or.inr (List.mem_append_right _ d)
  · exact RdP.append (d1.mono fun x hx => List.mem_append_left _ hx)
      (d2.mono fun x hx => Or.inr (List.mem_append_right _ hx))
  · rcases List.mem_append.1 hop with c | c
    · exact c1 op c
    · exact c2 op c
  · obtain ⟨e1, e2⟩ := List.append_eq_nil_iff.1 e
    rw [z1 e1, z2 e2]

/-- **`+whole-need`.** -/
theorem wholeNeed_sh : ∀ (nd : Need) (g g' : Comp.Gen TM) (bot : Need) (ops : List Pole),
    wholeNeed nd g = some ((bot, ops), g') → KonSh nd bot ops g g' := by
  intro nd
  induction nd with
  | none => intro g g' bot ops h; cases h
  | lax gg r hh t _ _ => intro g g' bot ops h; cases h
  | this r =>
    intro g g' bot ops h
    have h' : some ((Need.this r, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases h'
    exact KonSh.refl _ _
  | both r hh t _ _ =>
    intro g g' bot ops h
    have h' : some ((Need.both r hh t, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases h'
    exact KonSh.refl _ _
  | pair p q ihp ihq =>
    intro g g' bot ops h
    unfold wholeNeed at h
    obtain ⟨x1, g1, e1, h⟩ := bindC_some h
    obtain ⟨h1, a⟩ := x1
    obtain ⟨x2, g2, e2, h⟩ := bindC_some h
    obtain ⟨t1, b⟩ := x2
    obtain ⟨w, g3, e3, h⟩ := bindC_some h
    have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (w, g3) := e3
    cases e3'
    obtain ⟨eg1, r1, n1, f1, m1, d1, c1, -⟩ := ihp _ _ _ _ e1
    obtain ⟨eg2, r2, n2, f2, m2, d2, c2, -⟩ := ihq _ _ _ _ e2
    cases hh : needTop h1 with
    | none => simp [hh, crashM] at h
    | some rh =>
      cases ht : needTop t1 with
      | none => simp [hh, ht, crashM] at h
      | some rt =>
        simp only [hh, ht] at h
        have h' : some ((Need.both g2.re h1 t1, a ++ b ++ [Pole.con rh rt g2.re]),
            ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) = some ((bot, ops), g') := h
        cases h'
        have hd : dsts (a ++ b ++ [Pole.con rh rt g2.re]) = (dsts a ++ dsts b) ++ [g2.re] := by
          rw [dsts_append, dsts_append, dsts_cons_some (d := g2.re) rfl, dsts_nil]
        have hrh : rh ∈ flattenNeed p ∨ rh ∈ dsts a := m1 rh (needTop_mem hh)
        have hrt : rt ∈ flattenNeed q ∨ rt ∈ dsts b := m2 rt (needTop_mem ht)
        refine ⟨by rw [eg2, eg1], ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_, fun op hop => ?_, fun e => ?_⟩
        · show g.re ≤ g2.re + 1
          omega
        · rw [hd]
          refine nodup_ranges (b := g2.re) ?_ (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) (fun x hx => ?_) (fun y hy => ?_)
          · exact nodup_ranges (b := g1.re) n1 n2 (fun x hx => (f1 x hx).2) (fun y hy => (f2 y hy).1)
          · rcases List.mem_append.1 hx with c | c
            · exact Nat.lt_of_lt_of_le (f1 x c).2 r2
            · exact (f2 x c).2
          · rw [List.mem_singleton.1 hy]
            exact Nat.le_refl _
        · rw [hd] at hx
          show g.re ≤ x ∧ x < g2.re + 1
          rcases List.mem_append.1 hx with c | c
          · rcases List.mem_append.1 c with c | c
            · have := f1 x c
              omega
            · have := f2 x c
              omega
          · rw [List.mem_singleton.1 c]
            omega
        · have hx' : x ∈ g2.re :: (flattenNeed h1 ++ flattenNeed t1) := hx
          rw [hd]
          rcases List.mem_cons.1 hx' with c | c
          · exact Or.inr (List.mem_append_right _ (by rw [c]; exact List.mem_singleton_self _))
          · rcases List.mem_append.1 c with c | c
            · rcases m1 x c with d | d
              · exact Or.inl (List.mem_append_left _ d)
              · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ d))
            · rcases m2 x c with d | d
              · exact Or.inl (List.mem_append_right _ d)
              · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ d))
        · refine RdP.append (RdP.append (d1.mono fun x hx => List.mem_append_left _ hx)
            (d2.mono fun x hx => Or.inr (List.mem_append_right _ hx))) ⟨fun x hx => ?_, trivial⟩
          rw [dsts_append]
          rcases reads_con hx with c | c
          · rw [c]
            rcases hrh with d | d
            · exact Or.inr (List.mem_append_left _ d)
            · exact Or.inl (List.mem_append_left _ d)
          · rw [c]
            rcases hrt with d | d
            · exact Or.inr (List.mem_append_right _ d)
            · exact Or.inl (List.mem_append_right _ d)
        · rcases List.mem_append.1 hop with c | c
          · rcases List.mem_append.1 c with c | c
            · exact c1 op c
            · exact c2 op c
          · exact ⟨rh, rt, g2.re, List.mem_singleton.1 c⟩
        · exact absurd e (by simp)

/-- **`+whole-pre`**: the conses it puts behind `kon`. -/
theorem wholePre_sh : ∀ (nd tar : Need) (kon : List Pole) (g g' : Comp.Gen TM) (bot : Need) (kon' : List Pole),
    wholePre nd tar kon g = some ((bot, kon'), g') → ∃ C, kon' = kon ++ C ∧ KonSh nd bot C g g' := by
  have stay : ∀ (nd : Need) (kon : List Pole) (g g' : Comp.Gen TM) (bot : Need) (kon' : List Pole),
      (pure (nd, kon) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
      ∃ C, kon' = kon ++ C ∧ KonSh nd bot C g g' := by
    intro nd kon g g' bot kon' h
    have h' : some ((nd, kon), g) = some ((bot, kon'), g') := h
    cases h'
    exact ⟨[], (List.append_nil _).symm, KonSh.refl _ _⟩
  intro nd
  induction nd with
  | none => intro tar kon g g' bot kon' h; exact stay _ _ _ _ _ _ (by simpa only [wholePre] using h)
  | this r => intro tar kon g g' bot kon' h; exact stay _ _ _ _ _ _ (by simpa only [wholePre] using h)
  | both r hh t _ _ => intro tar kon g g' bot kon' h; exact stay _ _ _ _ _ _ (by simpa only [wholePre] using h)
  | lax gg r hh t _ _ => intro tar kon g g' bot kon' h; exact stay _ _ _ _ _ _ (by simpa only [wholePre] using h)
  | pair p q ihp ihq =>
    intro tar kon g g' bot kon' h
    have two : ∀ (tp tq : Need), (do
          let (hh, kon1) ← wholePre p tp kon
          let (t, kon2) ← wholePre q tq kon1
          pure (Need.pair hh t, kon2) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
        ∃ C, kon' = kon ++ C ∧ KonSh (Need.pair p q) bot C g g' := by
      intro tp tq h
      obtain ⟨x1, g1, e1, h⟩ := bindC_some h
      obtain ⟨hh, k1⟩ := x1
      obtain ⟨x2, g2, e2, h⟩ := bindC_some h
      obtain ⟨t, k2⟩ := x2
      have h' : some ((Need.pair hh t, k2), g2) = some ((bot, kon'), g') := h
      cases h'
      obtain ⟨C1, rfl, K1⟩ := ihp _ _ _ _ _ _ e1
      obtain ⟨C2, rfl, K2⟩ := ihq _ _ _ _ _ _ e2
      exact ⟨C1 ++ C2, List.append_assoc _ _ _, K1.pair K2⟩
    have whole : (do
          let (b0, ops) ← wholeNeed (Need.pair p q)
          pure (b0, kon ++ ops) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
        ∃ C, kon' = kon ++ C ∧ KonSh (Need.pair p q) bot C g g' := by
      intro h
      obtain ⟨x1, g1, e1, h⟩ := bindC_some h
      obtain ⟨b0, ops⟩ := x1
      have h' : some ((b0, kon ++ ops), g1) = some ((bot, kon'), g') := h
      cases h'
      exact ⟨ops, rfl, wholeNeed_sh _ _ _ _ _ e1⟩
    cases tar with
    | none => exact stay _ _ _ _ _ _ (by simpa only [wholePre] using h)
    | this d => exact whole (by simpa only [wholePre] using h)
    | both d th tt => exact whole (by simpa only [wholePre] using h)
    | pair tp tq => exact two tp tq (by simpa only [wholePre] using h)
    | lax gg d th tt => exact two th tt (by simpa only [wholePre] using h)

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

/-- The new registers in another order. -/
theorem SureSh.perm {blk : Nat} {sof : Option SoftPart} {s s' : GenSf TM} {K : List Pole}
    {Q : List (Nat × Need × Nat × Nat)} {F F' : List Nat} (S : SureSh blk sof s s' K Q F) (hp : F.Perm F') :
    SureSh blk sof s s' K Q F' :=
  ⟨S.blocks, S.soft, S.noq, S.sofp, S.cond, S.drop, S.re, hp.nodup_iff.1 S.nd,
    fun x hx => S.fresh x (hp.mem_iff.2 hx)⟩

/-- The blocks behind an emission, with the test turned. -/
theorem SureSh.blocksL {blk : Nat} {sof : Option SoftPart} {s s' : GenSf TM} {K : List Pole}
    {Q : List (Nat × Need × Nat × Nat)} {F : List Nat} (S : SureSh blk sof s s' K Q F) (k : Nat) :
    HoonMap.get s'.g.blocks k = (HoonMap.get s.g.blocks k).map (addB (if blk = k then K else [])) := by
  rw [S.blocks k]
  by_cases hk : k = blk
  · rw [ite_eq_left hk, ite_eq_left hk.symm]
  · rw [ite_eq_right hk, ite_eq_right (fun e => hk e.symm), map_addB_nil]

/-- The calls behind an emission. -/
theorem SureSh.softL {blk : Nat} {sof : Option SoftPart} {s s' : GenSf TM} {K : List Pole}
    {Q : List (Nat × Need × Nat × Nat)} {F : List Nat} (S : SureSh blk sof s s' K Q F) (k : Nat) :
    HoonMap.get s'.soft k = (HoonMap.get s.soft k).map (addQ (if sof.map (·.o) = some k then Q else [])) := by
  rw [S.soft k]
  by_cases hk : sof.map (·.o) = some k
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk, map_addQ_nil]

/-- `+add-ops` at a block: the block is there. -/
theorem addOps_blk {blk : Nat} {ops : List Pole} {s s' : GenSf TM} {u : Unit}
    (h : liftS (addOps blk ops) s = some (u, s')) (hd : s.g.drop = false) :
    (HoonMap.get s.g.blocks blk).isSome = true := by
  obtain ⟨g', hg, rfl⟩ := coLift h
  obtain ⟨b, hb, -⟩ := addOps_sh hg hd
  rw [hb]
  rfl

/-- The head of a call does not move with its requests. -/
theorem addQ_head {x : Option SoftCall} {q : List (Nat × Need × Nat × Nat)} {c : SoftCall}
    (h : x.map (addQ q) = some c) : ∃ c0, x = some c0 ∧ c.head = c0.head := by
  cases x with
  | none => cases h
  | some c0 =>
    have e : some (addQ q c0) = some c := h
    cases e
    exact ⟨c0, rfl, rfl⟩

/-- The block that `+coerce-sure` puts its ops in front of: the block of the need, or the bond of the call at a
soft label. -/
def coBlk (sof : Option SoftPart) (o : Nat) : Nat :=
  match sof with
  | Option.none => o
  | some p => p.o

/-- **Where the conses `C` of `+whole-pre` go** (`coerceKon`), from the state `s1` behind `sure-loop`: with no cons
nothing moves and the need is the one given; at a block the conses and the need with the consed registers are
handed back, for `+coerce-lazy` to place; at a soft label the conses go in front of the head block of the call and
the need is the one given. -/
def KonEnd (sof : Option SoftPart) (ned ned' : Need) (kon' C : List Pole) (s1 s' : GenSf TM) : Prop :=
  (C = [] ∧ s' = s1 ∧ ned' = ned ∧ kon' = []) ∨
  (C ≠ [] ∧ sof = Option.none ∧ s' = s1 ∧ kon' = C ∧
    ∀ x ∈ flattenNeed ned', x ∈ flattenNeed ned ∨ x ∈ dsts C) ∨
  (C ≠ [] ∧ kon' = [] ∧ ned' = ned ∧ ∃ p c, sof = some p ∧ HoonMap.get s1.soft p.o = some c ∧
    (HoonMap.get s1.g.blocks c.head).isSome = true ∧ SureSh c.head Option.none s1 s' C [] [])

/-- **`+coerce-sure`** (`coerceLazyS`), the need `sur` at the label `o` met from the registers of `ned`.  The conses
`C` of `+whole-pre` define new registers and read registers of `ned` or earlier consed ones.  The ops `K` in front
of the block (of the need, or of the bond at a soft label) and the requests `Q` define, counted, the registers of
the need of the entry and the new registers `F`; an op reads a register of `ned`, a consed one, or a destination of
an earlier op of `K`; the source of a request is a register of `ned` or a consed one.  `s1` is the state behind
the loop; where the conses go from there is `KonEnd`. -/
theorem coerceLazyS_sh {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM} {ned' : Need}
    {kon' : List Pole} (h : coerceLazyS ned o sur less s = some ((ned', kon'), s')) (hd : s.g.drop = false) :
    ∃ K Q F C s1, SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s s1 K Q (F ++ dsts C) ∧
      (∀ a, List.count a (dsts K) + List.count a (reqRegs Q) =
        List.count a (flattenNeed sur.ned) + List.count a F) ∧
      RdP (· ∈ flattenNeed ned) C ∧ (∀ op ∈ C, ∃ a b w, op = Pole.con a b w) ∧
      RdP (fun x => x ∈ flattenNeed ned ∨ x ∈ dsts C) K ∧
      (∀ q ∈ Q, q.1 ∈ flattenNeed ned ∨ q.1 ∈ dsts C) ∧
      KonEnd (HoonMap.get s.sofp o) ned ned' kon' C s1 s' := by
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
      have hd3 : s3.g.drop = false := S2.drop.trans hd2
      obtain ⟨bk, s4, e4, h⟩ := coBind h
      obtain ⟨bot, kon⟩ := bk
      obtain ⟨g4, hg4, rfl⟩ := coLift e4
      obtain ⟨C, eC, eg4, hre4, ndC, frC, mC, rdC, cC, zC⟩ := wholePre_sh _ _ _ _ _ _ _ hg4
      rw [List.nil_append] at eC
      subst eC
      have Sw : SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s3 { s3 with g := g4 } [] []
          (dsts kon) := sureSh_re _ _ eg4 hre4 ndC frC
      have hd4 : g4.drop = false := by rw [eg4]; exact hd3
      have hb : HoonMap.get s.sofp o = Option.none → coBlk (HoonMap.get s.sofp o) o = o := fun e => by
        rw [e]
        rfl
      obtain ⟨u5, s5, e5, h⟩ := coBind h
      obtain ⟨KS, Q, FS, S3, cS, rS, qS⟩ := sureLoopS_sh hb bot Option.none 1 tgt _ s5 u5 e5 hd4
        (by show HoonMap.get s3.sofp o = _; rw [S2.sofp])
      have S := ((S1.trans S2).trans Sw).trans S3
      simp only [List.append_nil] at S
      have S' := S.perm (F' := (FL ++ FS) ++ dsts kon) (List.perm_iff_count.2 fun a => by
        simp only [List.count_append]; omega)
      have hd5 : s5.g.drop = false := S3.drop.trans hd4
      have gS : ∀ x, SureG bot Option.none x → x ∈ flattenNeed ned ∨ x ∈ dsts kon := by
        rintro x (hx | ⟨u0, hu, -⟩)
        · exact mC x hx
        · cases hu
      refine ⟨KS ++ (pre ++ lop), Q, FL ++ FS, kon, s5, S', fun a => ?_, rdC, cC, ?_,
        fun q hq => gS _ (qS q hq), ?_⟩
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
      · -- where the conses go
        unfold coerceKon at h
        obtain ⟨sg, s6, e6, h⟩ := coBind h
        have e6' : some (s5, s5) = some (sg, s6) := e6
        cases e6'
        by_cases hk : kon = []
        · subst hk
          have h' : some ((ned, ([] : List Pole)), s5) = some ((ned', kon'), s') := h
          cases h'
          exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · have hne : (kon.isEmpty || s5.g.drop) = false := by
            rw [hd5, Bool.or_false]
            cases kon with
            | nil => exact absurd rfl hk
            | cons a l => rfl
          rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true)] at h
          cases hsf : HoonMap.get s.sofp o with
          | none =>
            rw [hsf] at h
            have h' : some ((bot, kon), s5) = some ((ned', kon'), s') := h
            cases h'
            exact Or.inr (Or.inl ⟨hk, rfl, rfl, rfl, mC⟩)
          | some p =>
            rw [hsf] at h
            obtain ⟨hh, s7, e7, h⟩ := coBind h
            unfold softHead at e7
            obtain ⟨c, hc, ec⟩ := Option.map_eq_some_iff.mp e7
            cases ec
            obtain ⟨u8, s8, e8, h⟩ := coBind h
            have h' : some ((ned, ([] : List Pole)), s8) = some ((ned', kon'), s') := h
            cases h'
            exact Or.inr (Or.inr ⟨hk, rfl, rfl, p, c, rfl, hc, addOps_blk e8 hd5,
              sureSh_addOps Option.none e8 hd5⟩)

/-! ## The walk over the entries -/

/-- One step of the walk of `+coerce-lazy` as a record.  A call of `+coerce-sure` (`kon = false`): the label `o` of
the entry, what `sofp.gen` has at it, the registers `need` of the need of the entry, the ops `K` of the loop, the
requests `Q`, the new registers `F`.  The conses of a call (`kon = true`): the block `o` they are put in front of,
no need, the conses `K`, no request, the consed registers `F`. -/
structure CoStep where
  o : Nat
  sof : Option SoftPart
  need : List Nat
  K : List Pole
  Q : List (Nat × Need × Nat × Nat)
  F : List Nat
  kon : Bool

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

theorem coP_append (L St : List CoStep) (k : Nat) : coP (L ++ St) k = coP L k ++ coP St k :=
  List.flatMap_append ..

theorem coQ_append (L St : List CoStep) (k : Nat) : coQ (L ++ St) k = coQ L k ++ coQ St k :=
  List.flatMap_append ..

theorem coF_append : ∀ (L St : List CoStep), coF (L ++ St) = coF St ++ coF L
  | [], St => (List.append_nil _).symm
  | e :: L, St => by
    show coF (L ++ St) ++ e.F = coF St ++ (coF L ++ e.F)
    rw [coF_append L St, List.append_assoc]

theorem mem_coQ {L : List CoStep} {k : Nat} {q : Nat × Need × Nat × Nat} (h : q ∈ coQ L k) :
    ∃ e ∈ L, e.sof.map (·.o) = some k ∧ q ∈ e.Q := by
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp h
  by_cases hk : e.sof.map (·.o) = some k
  · rw [ite_eq_left hk] at hq
    exact ⟨e, he, hk, hq⟩
  · rw [ite_eq_right hk] at hq
    cases hq

/-- **A register consed in front of the head of a call**: `k` is the bond of the call of a step at a soft label,
and `x` is defined in front of the head block of that call. -/
def BondRd (s0 : GenSf TM) (St : List CoStep) (k x : Nat) : Prop :=
  ∃ e ∈ St, ∃ p c, e.sof = some p ∧ p.o = k ∧ HoonMap.get s0.soft k = some c ∧ x ∈ dsts (coP St c.head)

theorem BondRd.mono {s0 : GenSf TM} {St : List CoStep} {k x : Nat} (L : List CoStep) (h : BondRd s0 St k x) :
    BondRd s0 (L ++ St) k x := by
  obtain ⟨e, he, p, c, h1, h2, h3, h4⟩ := h
  exact ⟨e, List.mem_append_right _ he, p, c, h1, h2, h3, by
    rw [coP_append, dsts_append]
    exact List.mem_append_right _ h4⟩

/-- What an op in front of block `k` may read beside an earlier destination of the front: a register of `ned`,
a consed register that is not placed yet (`W`), a destination of the front of `m` when `k` is another block, a
register consed in front of the head of the call whose bond `k` is. -/
def CoBase (ned : Need) (W : List Nat) (m : Nat) (s0 : GenSf TM) (St : List CoStep) (k x : Nat) : Prop :=
  x ∈ flattenNeed ned ∨ x ∈ W ∨ (k ≠ m ∧ x ∈ dsts (coP St m)) ∨ BondRd s0 St k x

/-- What the source of a request of the call `k` may be. -/
def CoBaseQ (ned : Need) (W : List Nat) (m : Nat) (s0 : GenSf TM) (St : List CoStep) (k x : Nat) : Prop :=
  x ∈ flattenNeed ned ∨ x ∈ W ∨ x ∈ dsts (coP St m) ∨ BondRd s0 St k x

/-- **The state of the walk of `+coerce-lazy`** from `s0` to `s` with the registers of `ned`: the steps `St`
(the latest first); `m` is the block of the sure need, `W` the registers that the sure need consed and that are
not placed yet (`+coerce-lazy` places them last; `[]` at the end).  A block has the ops of the steps at it in
front, a call the requests of the steps at its soft labels; each step defines, counted, the registers of its need
and its new ones; what the ops of a front and the sources of the requests read is `CoBase`, `CoBaseQ`. -/
structure FoldSh (ned : Need) (W : List Nat) (m : Nat) (s0 s : GenSf TM) (St : List CoStep) : Prop where
  blocks : ∀ k, HoonMap.get s.g.blocks k = (HoonMap.get s0.g.blocks k).map (addB (coP St k))
  soft : ∀ k, HoonMap.get s.soft k = (HoonMap.get s0.soft k).map (addQ (coQ St k))
  sofp : s.sofp = s0.sofp
  cond : s.g.cond = s0.g.cond
  drop : s.g.drop = s0.g.drop
  re : s0.g.re ≤ s.g.re
  sof : ∀ e ∈ St, e.kon = false → e.sof = HoonMap.get s0.sofp e.o
  noq : ∀ e ∈ St, e.sof = Option.none → e.Q = []
  cnt : ∀ e ∈ St, ∀ a, List.count a (dsts e.K) + List.count a (reqRegs e.Q) = List.count a e.need + List.count a e.F
  kon : ∀ e ∈ St, e.kon = true → e.sof = Option.none ∧ e.need = [] ∧ e.F = dsts e.K ∧
    (HoonMap.get s0.g.blocks e.o).isSome = true ∧ ∀ op ∈ e.K, ∃ a b w, op = Pole.con a b w
  rd : ∀ k, RdP (CoBase ned W m s0 St k) (coP St k)
  src : ∀ k, ∀ q ∈ coQ St k, CoBaseQ ned W m s0 St k q.1
  ndW : (coF St ++ W).Nodup
  freshW : ∀ x ∈ coF St ++ W, s0.g.re ≤ x ∧ x < s.g.re

theorem FoldSh.init (ned : Need) (m : Nat) (s : GenSf TM) : FoldSh ned [] m s s [] :=
  ⟨fun k => (map_addB_nil _).symm, fun k => (map_addQ_nil _).symm, rfl, rfl, rfl, Nat.le_refl _,
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ => trivial, fun _ _ h => (nomatch h), List.nodup_nil, fun _ h => (nomatch h)⟩

/-- The new registers of the steps are distinct. -/
theorem FoldSh.nd {ned : Need} {W : List Nat} {m : Nat} {s0 s : GenSf TM} {St : List CoStep}
    (h : FoldSh ned W m s0 s St) : (coF St).Nodup := (List.nodup_append.1 h.ndW).1

/-- The new registers of the steps are those of the walk. -/
theorem FoldSh.fresh {ned : Need} {W : List Nat} {m : Nat} {s0 s : GenSf TM} {St : List CoStep}
    (h : FoldSh ned W m s0 s St) : ∀ x ∈ coF St, s0.g.re ≤ x ∧ x < s.g.re :=
  fun x hx => h.freshW x (List.mem_append_left _ hx)

/-- **Steps more, at once**: the steps `L` from `s` to `s'`, with the new registers `Fx`; `W'` are the consed
registers not placed behind them. -/
theorem FoldSh.pushL {ned : Need} {W W' : List Nat} {m : Nat} {s0 s s' : GenSf TM} {St : List CoStep}
    (L : List CoStep) (Fx : List Nat) (h : FoldSh ned W m s0 s St)
    (hB : ∀ k, HoonMap.get s'.g.blocks k = (HoonMap.get s.g.blocks k).map (addB (coP L k)))
    (hS : ∀ k, HoonMap.get s'.soft k = (HoonMap.get s.soft k).map (addQ (coQ L k)))
    (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond) (hdrop : s'.g.drop = s.g.drop)
    (hre : s.g.re ≤ s'.g.re)
    (hsof : ∀ e ∈ L, e.kon = false → e.sof = HoonMap.get s.sofp e.o)
    (hnoq : ∀ e ∈ L, e.sof = Option.none → e.Q = [])
    (hcnt : ∀ e ∈ L, ∀ a,
      List.count a (dsts e.K) + List.count a (reqRegs e.Q) = List.count a e.need + List.count a e.F)
    (hkon : ∀ e ∈ L, e.kon = true → e.sof = Option.none ∧ e.need = [] ∧ e.F = dsts e.K ∧
      (HoonMap.get s0.g.blocks e.o).isSome = true ∧ ∀ op ∈ e.K, ∃ a b w, op = Pole.con a b w)
    (hrd : ∀ k, RdP (CoBase ned W' m s0 (L ++ St) k) (coP L k))
    (hold : ∀ k x, x ∈ W → x ∈ W' ∨ (k ≠ m ∧ x ∈ dsts (coP (L ++ St) m)) ∨ x ∈ dsts (coP L k))
    (hsrc : ∀ k, ∀ q ∈ coQ L k, CoBaseQ ned W' m s0 (L ++ St) k q.1)
    (hF : (coF L ++ W').Perm (W ++ Fx)) (hnd : Fx.Nodup) (hfr : ∀ x ∈ Fx, s.g.re ≤ x ∧ x < s'.g.re) :
    FoldSh ned W' m s0 s' (L ++ St) := by
  have hperm : (coF (L ++ St) ++ W').Perm ((coF St ++ W) ++ Fx) := by
    rw [coF_append, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ hF
  have hup : ∀ k x, x ∈ dsts (coP St k) → x ∈ dsts (coP (L ++ St) k) := fun k x hx => by
    rw [coP_append, dsts_append]
    exact List.mem_append_right _ hx
  refine ⟨fun k => ?_, fun k => ?_, hsofp.trans h.sofp, hcond.trans h.cond, hdrop.trans h.drop,
    Nat.le_trans h.re hre, fun e he hk => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun k => ?_,
    fun k q hq => ?_, ?_, fun x hx => ?_⟩
  · rw [hB k, h.blocks k, map_addB_addB, coP_append]
  · rw [hS k, h.soft k, map_addQ_addQ, coQ_append]
  · rcases List.mem_append.1 he with he | he
    · rw [hsof e he hk, h.sofp]
    · exact h.sof e he hk
  · rcases List.mem_append.1 he with he | he
    · exact hnoq e he
    · exact h.noq e he
  · rcases List.mem_append.1 he with he | he
    · exact hcnt e he
    · exact h.cnt e he
  · rcases List.mem_append.1 he with he | he
    · exact hkon e he
    · exact h.kon e he
  · rw [coP_append]
    refine RdP.append (hrd k) (RdP.mono (fun x hx => ?_) (h.rd k))
    rcases hx with hx | hx | hx | hx
    · exact Or.inr (Or.inl hx)
    · rcases hold k x hx with c | c | c
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
      · exact Or.inl c
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx.1, hup m x hx.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (BondRd.mono L hx))))
  · rw [coQ_append] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hsrc k q hq
    · rcases h.src k q hq with c | c | c | c
      · exact Or.inl c
      · rcases hold m _ c with d | d | d
        · exact Or.inr (Or.inl d)
        · exact absurd rfl d.1
        · exact Or.inr (Or.inr (Or.inl (by
            rw [coP_append, dsts_append]
            exact List.mem_append_left _ d)))
      · exact Or.inr (Or.inr (Or.inl (hup m _ c)))
      · exact Or.inr (Or.inr (Or.inr (BondRd.mono L c)))
  · exact hperm.nodup_iff.2 (nodup_ranges (b := s.g.re) h.ndW hnd (fun x hx => (h.freshW x hx).2)
      (fun y hy => (hfr y hy).1))
  · rcases List.mem_append.1 (hperm.mem_iff.1 hx) with c | c
    · exact ⟨(h.freshW x c).1, Nat.lt_of_lt_of_le (h.freshW x c).2 hre⟩
    · exact ⟨Nat.le_trans h.re (hfr x c).1, (hfr x c).2⟩

/-- **One call of `+coerce-sure` more, its conses not placed**: the step of the loop; the consed registers `W1`
join the ones that are not placed. -/
theorem FoldSh.one {ned ned1 : Need} {W : List Nat} {m : Nat} {s0 s s' : GenSf TM} {St : List CoStep} {o : Nat}
    {need : List Nat} {K : List Pole} {Q : List (Nat × Need × Nat × Nat)} {F W1 : List Nat}
    (h : FoldSh ned W m s0 s St)
    (S : SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s s' K Q (F ++ W1))
    (hc : ∀ a, List.count a (dsts K) + List.count a (reqRegs Q) = List.count a need + List.count a F)
    (hn1 : ∀ x ∈ flattenNeed ned1, x ∈ flattenNeed ned ∨ x ∈ W)
    (hr : RdP (fun x => x ∈ flattenNeed ned1 ∨ x ∈ W1) K)
    (hq : ∀ q ∈ Q, q.1 ∈ flattenNeed ned1 ∨ q.1 ∈ W1) :
    FoldSh ned (W ++ W1) m s0 s' (⟨o, HoonMap.get s.sofp o, need, K, Q, F, false⟩ :: St) := by
  have hin : ∀ x, x ∈ flattenNeed ned1 ∨ x ∈ W1 → x ∈ flattenNeed ned ∨ x ∈ W ++ W1 := by
    rintro x (c | c)
    · exact (hn1 x c).imp id (List.mem_append_left _)
    · exact Or.inr (List.mem_append_right _ c)
  refine h.pushL [⟨o, HoonMap.get s.sofp o, need, K, Q, F, false⟩] (F ++ W1) (fun k => ?_) (fun k => ?_)
    S.sofp S.cond S.drop S.re (fun e he _ => ?_) (fun e he => ?_) (fun e he => ?_) (fun e he hk => ?_)
    (fun k => ?_) (fun k x hx => Or.inl (List.mem_append_left _ hx)) (fun k q hq' => ?_) ?_ S.nd S.fresh
  · rw [S.blocksL k]
    show _ = (HoonMap.get s.g.blocks k).map (addB ((if coBlk (HoonMap.get s.sofp o) o = k then K else []) ++ []))
    rw [List.append_nil]
  · rw [S.softL k]
    show _ = (HoonMap.get s.soft k).map (addQ ((if (HoonMap.get s.sofp o).map (·.o) = some k then Q else []) ++ []))
    rw [List.append_nil]
  · rw [List.mem_singleton.1 he]
  · rw [List.mem_singleton.1 he]
    exact S.noq
  · rw [List.mem_singleton.1 he]
    exact hc
  · rw [List.mem_singleton.1 he] at hk
    cases hk
  · show RdP _ ((if coBlk (HoonMap.get s.sofp o) o = k then K else []) ++ [])
    rw [List.append_nil]
    by_cases hk : coBlk (HoonMap.get s.sofp o) o = k
    · rw [ite_eq_left hk]
      exact hr.mono fun x hx => (hin x hx).elim Or.inl (fun d => Or.inr (Or.inl d))
    · rw [ite_eq_right hk]
      trivial
  · obtain ⟨e, he, -, hqe⟩ := mem_coQ hq'
    rw [List.mem_singleton.1 he] at hqe
    exact (hin _ (hq q hqe)).elim Or.inl (fun d => Or.inr (Or.inl d))
  · show (([] ++ F) ++ (W ++ W1)).Perm (W ++ (F ++ W1))
    exact List.perm_iff_count.2 fun a => by
      simp only [List.count_append, List.count_nil]
      omega

/-- **One call of `+coerce-sure` more, with its conses placed**: the conses `C` in front of the block `cb`, which
is the block of the entry, or the head of the call of an entry at a soft label. -/
theorem FoldSh.pair {ned ned1 : Need} {W : List Nat} {m : Nat} {s0 s s1 s' : GenSf TM} {St : List CoStep}
    {o cb : Nat} {need : List Nat} {K C : List Pole} {Q : List (Nat × Need × Nat × Nat)} {F : List Nat}
    (h : FoldSh ned W m s0 s St)
    (S : SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s s1 K Q (F ++ dsts C))
    (SC : SureSh cb Option.none s1 s' C [] [])
    (hcb : (HoonMap.get s1.g.blocks cb).isSome = true)
    (hc : ∀ a, List.count a (dsts K) + List.count a (reqRegs Q) = List.count a need + List.count a F)
    (hn1 : ∀ x ∈ flattenNeed ned1, x ∈ flattenNeed ned ∨ x ∈ W)
    (hrC : RdP (· ∈ flattenNeed ned1) C) (hcon : ∀ op ∈ C, ∃ a b w, op = Pole.con a b w)
    (hr : RdP (fun x => x ∈ flattenNeed ned1 ∨ x ∈ dsts C) K)
    (hq : ∀ q ∈ Q, q.1 ∈ flattenNeed ned1 ∨ q.1 ∈ dsts C)
    (hloc : (HoonMap.get s.sofp o = Option.none ∧ cb = o) ∨
      ∃ p c, HoonMap.get s.sofp o = some p ∧ HoonMap.get s0.soft p.o = some c ∧ cb = c.head) :
    FoldSh ned W m s0 s' (⟨cb, Option.none, [], C, [], dsts C, true⟩ ::
      ⟨o, HoonMap.get s.sofp o, need, K, Q, F, false⟩ :: St) := by
  have hcb0 : (HoonMap.get s0.g.blocks cb).isSome = true := by
    rw [S.blocksL cb, h.blocks cb] at hcb
    simpa using hcb
  have hin : ∀ x, x ∈ flattenNeed ned1 → x ∈ flattenNeed ned ∨ x ∈ W := hn1
  have hcoP : ∀ k, coP ([⟨cb, Option.none, [], C, [], dsts C, true⟩,
      ⟨o, HoonMap.get s.sofp o, need, K, Q, F, false⟩] ++ St) k =
      (if cb = k then C else []) ++ ((if coBlk (HoonMap.get s.sofp o) o = k then K else []) ++ coP St k) :=
    fun k => rfl
  refine h.pushL [⟨cb, Option.none, [], C, [], dsts C, true⟩, ⟨o, HoonMap.get s.sofp o, need, K, Q, F, false⟩]
    (F ++ dsts C) (fun k => ?_) (fun k => ?_) (SC.sofp.trans S.sofp) (SC.cond.trans S.cond)
    (SC.drop.trans S.drop) (Nat.le_trans S.re SC.re) (fun e he hk => ?_) (fun e he => ?_) (fun e he => ?_)
    (fun e he hk => ?_) (fun k => ?_) (fun k x hx => Or.inl hx) (fun k q hq' => ?_) ?_ S.nd
    (fun x hx => ⟨(S.fresh x hx).1, Nat.lt_of_lt_of_le (S.fresh x hx).2 SC.re⟩)
  · rw [SC.blocksL k, S.blocksL k, map_addB_addB]
    show _ = (HoonMap.get s.g.blocks k).map (addB ((if cb = k then C else []) ++
      ((if coBlk (HoonMap.get s.sofp o) o = k then K else []) ++ [])))
    rw [List.append_nil]
  · rw [SC.softL k, S.softL k, map_addQ_addQ]
    show _ = (HoonMap.get s.soft k).map (addQ ((if (Option.none : Option SoftPart).map (·.o) = some k then [] else []) ++
      ((if (HoonMap.get s.sofp o).map (·.o) = some k then Q else []) ++ [])))
    rw [List.append_nil]
  · rcases List.mem_cons.1 he with e1 | he
    · rw [e1] at hk
      cases hk
    · rw [List.mem_singleton.1 he]
  · rcases List.mem_cons.1 he with e1 | he
    · rw [e1]
      exact fun _ => rfl
    · rw [List.mem_singleton.1 he]
      exact S.noq
  · rcases List.mem_cons.1 he with e1 | he
    · rw [e1]
      intro a
      show List.count a (dsts C) + List.count a (reqRegs []) = List.count a ([] : List Nat) + List.count a (dsts C)
      simp [reqRegs]
    · rw [List.mem_singleton.1 he]
      exact hc
  · rcases List.mem_cons.1 he with e1 | he
    · rw [e1]
      exact ⟨rfl, rfl, rfl, hcb0, hcon⟩
    · rw [List.mem_singleton.1 he] at hk
      cases hk
  · show RdP _ ((if cb = k then C else []) ++ ((if coBlk (HoonMap.get s.sofp o) o = k then K else []) ++ []))
    rw [List.append_nil]
    refine RdP.append ?_ ?_
    · by_cases hk : cb = k
      · rw [ite_eq_left hk]
        exact hrC.mono fun x hx => (hin x hx).elim Or.inl (fun d => Or.inr (Or.inl d))
      · rw [ite_eq_right hk]
        trivial
    · by_cases hk : coBlk (HoonMap.get s.sofp o) o = k
      · rw [ite_eq_left hk]
        refine hr.mono fun x hx => ?_
        rcases hx with hx | hx
        · exact Or.inr ((hin x hx).elim Or.inl (fun d => Or.inr (Or.inl d)))
        · rcases hloc with ⟨hs, hcbo⟩ | ⟨p, c, hs, hc0, hcbh⟩
          · have e : cb = k := by
              rw [hcbo, ← hk, hs]
              rfl
            exact Or.inl (by rw [ite_eq_left e]; exact hx)
          · have e : p.o = k := by
              rw [hs] at hk
              exact hk
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, p, c, hs, e,
              by rw [← e]; exact hc0, ?_⟩)))
            rw [hcoP, ite_eq_left hcbh, dsts_append]
            exact List.mem_append_left _ hx
      · rw [ite_eq_right hk]
        trivial
  · obtain ⟨e, he, hk, hqe⟩ := mem_coQ hq'
    rcases List.mem_cons.1 he with e1 | he
    · rw [e1] at hqe
      cases hqe
    · rw [List.mem_singleton.1 he] at hqe hk
      rcases hq q hqe with c | c
      · exact (hin _ c).elim Or.inl (fun d => Or.inr (Or.inl d))
      · rcases hloc with ⟨hs, -⟩ | ⟨p, c0, hs, hc0, hcbh⟩
        · have hk' : (HoonMap.get s.sofp o).map (·.o) = some k := hk
          rw [hs] at hk'
          cases hk'
        · have hk' : (HoonMap.get s.sofp o).map (·.o) = some k := hk
          rw [hs] at hk'
          have e : p.o = k := Option.some.inj hk'
          refine Or.inr (Or.inr (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, p, c0, hs, e,
            by rw [← e]; exact hc0, ?_⟩))
          rw [hcoP, ite_eq_left hcbh, dsts_append]
          exact List.mem_append_left _ c
  · show ((([] ++ F) ++ dsts C) ++ W).Perm (W ++ (F ++ dsts C))
    exact List.perm_iff_count.2 fun a => by
      simp only [List.count_append, List.count_nil]
      omega

/-- **The conses of the sure need, placed last** in front of its block `m`. -/
theorem FoldSh.close {ned : Need} {m : Nat} {s0 s s' : GenSf TM} {St : List CoStep} {C : List Pole}
    (h : FoldSh ned (dsts C) m s0 s St) (SC : SureSh m Option.none s s' C [] [])
    (hcb : (HoonMap.get s.g.blocks m).isSome = true) (hrC : RdP (· ∈ flattenNeed ned) C)
    (hcon : ∀ op ∈ C, ∃ a b w, op = Pole.con a b w) :
    FoldSh ned [] m s0 s' (⟨m, Option.none, [], C, [], dsts C, true⟩ :: St) := by
  have hcb0 : (HoonMap.get s0.g.blocks m).isSome = true := by
    rw [h.blocks m] at hcb
    simpa using hcb
  refine h.pushL [⟨m, Option.none, [], C, [], dsts C, true⟩] [] (fun k => ?_) (fun k => ?_) SC.sofp SC.cond
    SC.drop SC.re (fun e he hk => ?_) (fun e he => ?_) (fun e he => ?_) (fun e he hk => ?_) (fun k => ?_)
    (fun k x hx => ?_) (fun k q hq' => ?_) ?_ List.nodup_nil (fun _ hx => (nomatch hx))
  · rw [SC.blocksL k]
    show _ = (HoonMap.get s.g.blocks k).map (addB ((if m = k then C else []) ++ []))
    rw [List.append_nil]
  · rw [SC.softL k]
    show _ = (HoonMap.get s.soft k).map
      (addQ ((if (Option.none : Option SoftPart).map (·.o) = some k then [] else []) ++ []))
    rw [List.append_nil]
  · rw [List.mem_singleton.1 he] at hk
    cases hk
  · rw [List.mem_singleton.1 he]
    exact fun _ => rfl
  · rw [List.mem_singleton.1 he]
    intro a
    show List.count a (dsts C) + List.count a (reqRegs []) = List.count a ([] : List Nat) + List.count a (dsts C)
    simp [reqRegs]
  · rw [List.mem_singleton.1 he]
    exact ⟨rfl, rfl, rfl, hcb0, hcon⟩
  · show RdP _ ((if m = k then C else []) ++ [])
    rw [List.append_nil]
    by_cases hk : m = k
    · rw [ite_eq_left hk]
      exact hrC.mono fun x hx => Or.inl hx
    · rw [ite_eq_right hk]
      trivial
  · by_cases hk : k = m
    · refine Or.inr (Or.inr ?_)
      show x ∈ dsts ((if m = k then C else []) ++ [])
      rw [ite_eq_left hk.symm, List.append_nil]
      exact hx
    · refine Or.inr (Or.inl ⟨hk, ?_⟩)
      show x ∈ dsts ((if m = m then C else []) ++ coP St m)
      rw [ite_eq_left rfl, dsts_append]
      exact List.mem_append_left _ hx
  · obtain ⟨e, he, -, hqe⟩ := mem_coQ hq'
    rw [List.mem_singleton.1 he] at hqe
    cases hqe
  · show (([] ++ dsts C) ++ []).Perm (dsts C ++ [])
    rw [List.nil_append]

/-- The entries of a walk as pairs of the label and the registers of the need, the latest first. -/
def entPairs (es : List (LazyEnt LS)) : List (Nat × List Nat) :=
  (es.map fun e => (e.o, flattenNeed e.sure.ned)).reverse

/-- The steps of the calls of `+coerce-sure` (not those of the conses), as pairs of the label and the registers
of the need. -/
def stepPairs (St : List CoStep) : List (Nat × List Nat) :=
  (St.filter fun e => !e.kon).map fun e => (e.o, e.need)

theorem stepPairs_append (a b : List CoStep) : stepPairs (a ++ b) = stepPairs a ++ stepPairs b := by
  unfold stepPairs
  rw [List.filter_append, List.map_append]

/-- `?~(kon gen (add-ops o kon))` with no cons. -/
theorem konAdd_nil {o : Nat} {s s' : GenSf TM} {u : Unit} (h : konAdd o [] s = some (u, s')) : s' = s := by
  have h' : some ((), s) = some (u, s') := h
  cases h'
  rfl

/-- `?~(kon gen (add-ops o kon))` with conses. -/
theorem konAdd_cons {o : Nat} {C : List Pole} {s s' : GenSf TM} {u : Unit} (hC : C ≠ [])
    (h : konAdd o C s = some (u, s')) : liftS (addOps o C) s = some (u, s') := by
  cases C with
  | nil => exact absurd rfl hC
  | cons a l => exact h

/-- **One entry of the walk** (`coerceEntS`): `+coerce-sure` from the need `ned1`, whose registers are those of
`ned` and the consed ones that are not placed, and the conses of the entry in front of its block. -/
theorem FoldSh.ent {ned ned1 : Need} {W : List Nat} {m : Nat} {less : Cape} {s0 s s' : GenSf TM}
    {St : List CoStep} {o : Nat} {sur : Sure LS} {u : Unit} (h : FoldSh ned W m s0 s St)
    (hd : s0.g.drop = false) (hn1 : ∀ x ∈ flattenNeed ned1, x ∈ flattenNeed ned ∨ x ∈ W)
    (he : coerceEntS ned1 less o sur s = some (u, s')) :
    ∃ L, FoldSh ned W m s0 s' (L ++ St) ∧ stepPairs L = [(o, flattenNeed sur.ned)] := by
  unfold coerceEntS at he
  obtain ⟨nk, sa, e1, he⟩ := coBind he
  obtain ⟨ned', kon'⟩ := nk
  have hds : s.g.drop = false := h.drop.trans hd
  obtain ⟨K, Q, F, C, s1, S, hc, hrC, hcon, hr, hq, hend⟩ := coerceLazyS_sh e1 hds
  have he' : konAdd o kon' sa = some (u, s') := he
  rcases hend with ⟨rfl, rfl, -, rfl⟩ | ⟨hC, hsf, rfl, rfl, -⟩ | ⟨hC, rfl, -, p, c, hsf, hc1, hb1, SC⟩
  · rw [konAdd_nil he']
    have F1 := h.one (W1 := []) S hc hn1 hr hq
    rw [List.append_nil] at F1
    exact ⟨[_], F1, rfl⟩
  · have hl := konAdd_cons hC he'
    have hd1 : sa.g.drop = false := S.drop.trans hds
    exact ⟨[_, _], h.pair S (sureSh_addOps Option.none hl hd1) (addOps_blk hl hd1) hc hn1 hrC hcon hr hq
      (Or.inl ⟨hsf, rfl⟩), rfl⟩
  · rw [konAdd_nil he']
    have hc1' := hc1
    rw [S.softL p.o, h.soft p.o, map_addQ_addQ] at hc1'
    obtain ⟨c0, hc0, eh⟩ := addQ_head hc1'
    rw [eh] at hb1 SC
    exact ⟨[_, _], h.pair S SC hb1 hc hn1 hrC hcon hr hq (Or.inr ⟨p, c0, hsf, hc0, rfl⟩), rfl⟩

/-- The walk over the entries. -/
theorem walkEntsS_sh {ned ned1 : Need} {W : List Nat} {m : Nat} {less : Cape} {s0 : GenSf TM}
    (hn1 : ∀ x ∈ flattenNeed ned1, x ∈ flattenNeed ned ∨ x ∈ W) :
    ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {St : List CoStep} {u : Unit},
    walkEntsS (coerceEntS ned1 less) es s = some (u, s') → s0.g.drop = false → FoldSh ned W m s0 s St →
    ∃ St', FoldSh ned W m s0 s' (St' ++ St) ∧ stepPairs St' = entPairs es
  | [], s, s', St, u, h, _, hF => by
    cases h
    exact ⟨[], hF, rfl⟩
  | e :: es, s, s', St, u, h, hd, hF => by
    unfold walkEntsS at h
    obtain ⟨u1, s1, e1, h⟩ := coBind h
    obtain ⟨L, hL, hmL⟩ := hF.ent hd hn1 e1
    obtain ⟨St', hF', hm⟩ := walkEntsS_sh hn1 es h hd hL
    refine ⟨St' ++ L, ?_, ?_⟩
    · rw [List.append_assoc]
      exact hF'
    · rw [stepPairs_append, hm, hmL]
      simp [entPairs]

/-- **`+coerce-lazy`** (`coerceLazyLS`) from `s` to `s'` with the registers of `ned`: the steps of the calls of
`+coerce-sure`, the latest first, are those of the entries in the reverse of their order and then that of the
sure need at `o`; no consed register is left unplaced. -/
theorem coerceLazyLS_sh {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM} {u : Unit}
    (h : coerceLazyLS ned less o laz s = some (u, s')) (hd : s.g.drop = false) :
    ∃ St, FoldSh ned [] o s s' St ∧ stepPairs St = entPairs laz.ents ++ [(o, flattenNeed laz.sure.ned)] := by
  unfold coerceLazyLS at h
  obtain ⟨nk, sa, e1, h⟩ := coBind h
  obtain ⟨ned1, kon⟩ := nk
  obtain ⟨K, Q, F, C, s1, S, hc, hrC, hcon, hr, hq, hend⟩ := coerceLazyS_sh e1 hd
  obtain ⟨u2, sb, e2, h⟩ := coBind h
  have hk : konAdd o kon sb = some (u, s') := h
  have hn0 : ∀ x ∈ flattenNeed ned, x ∈ flattenNeed ned ∨ x ∈ ([] : List Nat) := fun x hx => Or.inl hx
  rcases hend with ⟨rfl, rfl, en, rfl⟩ | ⟨hC, hsf, rfl, rfl, hn⟩ | ⟨hC, rfl, en, p, c, hsf, hc1, hb1, SC⟩
  · rw [en] at e2
    have F0 : FoldSh ned [] o s sa [⟨o, HoonMap.get s.sofp o, flattenNeed laz.sure.ned, K, Q, F, false⟩] :=
      (FoldSh.init ned o s).one (W1 := []) S hc hn0 hr hq
    obtain ⟨St', hF', hm⟩ := walkEntsS_sh hn0 laz.ents e2 hd F0
    rw [konAdd_nil hk]
    exact ⟨_, hF', by rw [stepPairs_append, hm]; rfl⟩
  · have F0 : FoldSh ned (dsts kon) o s sa [⟨o, HoonMap.get s.sofp o, flattenNeed laz.sure.ned, K, Q, F, false⟩] :=
      (FoldSh.init ned o s).one S hc hn0 hr hq
    obtain ⟨St', hF', hm⟩ := walkEntsS_sh hn laz.ents e2 hd F0
    have hl := konAdd_cons hC hk
    have hdb : sb.g.drop = false := hF'.drop.trans hd
    exact ⟨_, hF'.close (sureSh_addOps Option.none hl hdb) (addOps_blk hl hdb) hrC hcon, by
      show stepPairs (St' ++ _) = _
      rw [stepPairs_append, hm]
      rfl⟩
  · rw [en] at e2
    have hc1' := hc1
    rw [S.softL p.o] at hc1'
    obtain ⟨c0, hc0, eh⟩ := addQ_head hc1'
    rw [eh] at hb1 SC
    have F0 := (FoldSh.init ned o s).pair S SC hb1 hc hn0 hrC hcon hr hq (Or.inr ⟨p, c0, hsf, hc0, rfl⟩)
    obtain ⟨St', hF', hm⟩ := walkEntsS_sh hn0 laz.ents e2 hd F0
    rw [konAdd_nil hk]
    exact ⟨_, hF', by rw [stepPairs_append, hm]; rfl⟩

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
theorem FoldSh.count {ned : Need} {W : List Nat} {m : Nat} {s0 s : GenSf TM} : ∀ {St : List CoStep},
    FoldSh ned W m s0 s St → ∀ a,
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

/-- **The reads of a front**, behind `+coerce-lazy`: an op in front of block `k` reads a register of `ned`, an
earlier destination of the front, a destination of the front of the block `m` of the sure need when `k` is another
block (the conses of the sure need are the first ops of the front of `m`), or, when `k` is the bond of the call of a
step at a soft label, a destination of the front of the head block of that call. -/
theorem FoldSh.rdP {ned : Need} {m : Nat} {s0 s : GenSf TM} {St : List CoStep} (h : FoldSh ned [] m s0 s St)
    (k : Nat) :
    RdP (fun x => x ∈ flattenNeed ned ∨ (k ≠ m ∧ x ∈ dsts (coP St m)) ∨ BondRd s0 St k x) (coP St k) := by
  refine (h.rd k).mono fun x hx => ?_
  rcases hx with c | c | c | c
  · exact Or.inl c
  · cases c
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr c)

/-- **The source of a request** of the call `k`, behind `+coerce-lazy`: a register of `ned`, a destination of the
front of the block `m` of the sure need, or a destination of the front of the head block of the call. -/
theorem FoldSh.srcQ {ned : Need} {m : Nat} {s0 s : GenSf TM} {St : List CoStep} (h : FoldSh ned [] m s0 s St)
    (k : Nat) : ∀ q ∈ coQ St k, q.1 ∈ flattenNeed ned ∨ q.1 ∈ dsts (coP St m) ∨ BondRd s0 St k q.1 := by
  intro q hq
  rcases h.src k q hq with c | c | c | c
  · exact Or.inl c
  · cases c
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr c)

end Formalization.SkaModel.Total
