import proofs.Sound.Interpreter.PairOf
import proofs.Sound.Optimizer.OptBranch
import proofs.Sound.Optimizer.OptMiddleBlocks
import proofs.Sound.Optimizer.OptDeadSim
import proofs.Sound.Optimizer.OptHopsSim
import proofs.Sound.Optimizer.OptDriverFields

/-!
# The static bracket of the hints through the structural passes

`Safe bl o h` (`proofs/Sound/Interpreter/PairOf.lean`) says that the block `o` may be entered with the stack `h`
of open hints.  This file proves that four passes of `+optimize` keep it at every block they keep:

* `rub_safe`: `+remove-useless-branching` (a two-way end with one target becomes a hop behind `%equ` or `%lob`);
* `mid_safe`: `+remove-empty-middle` (a jump through blocks with an empty body goes to the end of the chain);
* `dead_safe`: `+remove-dead-code` (the ops it drops are no hint ops);
* `hops_safe`: `+remove-hops` (a block is merged with the chain of hops behind it, with moves between).

The tools: `stepHin_append`, `stepHin_quiet` (ops that are no hint ops leave the stack alone), and the decorated
bracket `SafeQ R`, a derivation of `Safe` that carries a statement `R o h` at each of its nodes.  A pass that
moves a jump to a block further down the derivation (the middle pass, the merge of the hops) reads the statement
of that block off the decorated derivation, where a plain induction on `Safe` has no hypothesis for it.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {Map : Type → Type} [HoonMap Map]

/-! ## The stack along a body -/

theorem stepHin_append : ∀ (l1 l2 : List Pole) (h : List Hin),
    stepHin (l1 ++ l2) h = (stepHin l1 h).bind (stepHin l2)
  | [], _, _ => rfl
  | p :: l1, l2, h => by
    simp only [List.cons_append, stepHin]
    cases evalPairN p h with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact stepHin_append l1 l2 h1

/-- An op that is no hint op: it leaves the stack of open hints alone. -/
def QuietOp (p : Pole) : Prop := ∀ h : List Hin, evalPairN p h = some h

theorem stepHin_quiet : ∀ (l : List Pole), (∀ p ∈ l, QuietOp p) → ∀ h : List Hin, stepHin l h = some h
  | [], _, _ => rfl
  | p :: l, hq, h => by
    simp only [stepHin, hq p List.mem_cons_self h, Option.bind_some]
    exact stepHin_quiet l (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) h

theorem stepHin_cons_quiet {p : Pole} (hp : QuietOp p) (l : List Pole) (h : List Hin) :
    stepHin (p :: l) h = stepHin l h := by
  simp only [stepHin, hp h, Option.bind_some]

/-! ## The decorated bracket -/

/-- A derivation of `Safe` with a statement `R o h` at each node. -/
inductive SafeQ (R : Nat → List Hin → Prop) (bl : Map Blob) : Nat → List Hin → Prop
  | mk {o : Nat} {b : Blob} {h h' : List Hin} : HoonMap.get bl o = some b → stepHin b.body h = some h' →
      (endsAct b.fin = true → h' = []) → (∀ j, j ∈ getJmps b.fin → SafeQ R bl j.there h') → R o h →
      SafeQ R bl o h

theorem SafeQ.inv {R : Nat → List Hin → Prop} {bl : Map Blob} {o : Nat} {h : List Hin} (hs : SafeQ R bl o h) :
    R o h ∧ ∃ b h', HoonMap.get bl o = some b ∧ stepHin b.body h = some h' ∧ (endsAct b.fin = true → h' = []) ∧
      ∀ j, j ∈ getJmps b.fin → SafeQ R bl j.there h' := by
  cases hs with
  | mk hb h1 h2 h3 hr => exact ⟨hr, _, _, hb, h1, h2, h3⟩

/-- **Decoration**: a statement that holds at a block once it holds, decorated, at the blocks behind it holds at
every node of a derivation. -/
theorem Safe.deco {R : Nat → List Hin → Prop} {bl : Map Blob}
    (step : ∀ o b h h', HoonMap.get bl o = some b → stepHin b.body h = some h' →
      (endsAct b.fin = true → h' = []) → (∀ j, j ∈ getJmps b.fin → SafeQ R bl j.there h') → R o h)
    {o : Nat} {h : List Hin} (hs : Safe bl o h) : SafeQ R bl o h := by
  induction hs with
  | mk hb h1 h2 _ ih => exact SafeQ.mk hb h1 h2 ih (step _ _ _ _ hb h1 h2 ih)

/-! ## `+remove-useless-branching` -/

theorem rub_safe [MapKeys Map] {bl bl' : Map Blob} {ch : Bool} (h : removeUselessBranching bl = some (ch, bl'))
    {o : Nat} {hh : List Hin} (hs : Safe bl o hh) : Safe bl' o hh := by
  have hB := rub_blocks h
  induction hs with
  | @mk o b h0 h' hb h1 h2 _ ih =>
    obtain ⟨e, he, hb'⟩ := (hB o).2 b hb
    rcases rubFin_cases he with rfl | ⟨z, o', nz, -, -, -, -, e2, hc⟩
    · refine Safe.mk hb' (h' := h') ?_ h2 ih
      show stepHin (b.body ++ []) h0 = some h'
      rw [List.append_nil]; exact h1
    · have hz : z ∈ getJmps b.fin := by
        rcases hc with ⟨s, hf, -⟩ | ⟨s, hf, -⟩ | ⟨l, r, hf, -⟩ | ⟨s, hf, -⟩ <;> rw [hf] <;> simp [getJmps]
      have hq : ∀ p ∈ e.1, QuietOp p := by
        intro p hp
        rcases hc with ⟨s, -, he1⟩ | ⟨s, -, he1⟩ | ⟨l, r, -, he1⟩ | ⟨s, -, he1⟩
        · rw [he1] at hp; cases hp
        · rw [he1] at hp; cases hp
        · rw [he1] at hp; rw [List.mem_singleton.mp hp]; exact fun _ => rfl
        · rw [he1] at hp; rw [List.mem_singleton.mp hp]; exact fun _ => rfl
      refine Safe.mk hb' (h' := h') ?_ ?_ ?_
      · show stepHin (b.body ++ e.1) h0 = some h'
        rw [stepHin_append, h1]; exact stepHin_quiet _ hq _
      · intro hx
        rw [show (rubBlob b e).fin = e.2 from rfl, e2] at hx; cases hx
      · intro j hj
        rw [show (rubBlob b e).fin = e.2 from rfl, e2] at hj
        simp only [getJmps, List.mem_singleton] at hj
        subst hj; exact ih z hz

/-! ## `+remove-empty-middle` -/

theorem rewriteJump_safeQ {R : Nat → List Hin → Prop} {bl : Map Blob} : ∀ (n : Nat) (j j' : Jmp),
    rewriteJump bl n j = some j' → ∀ h, SafeQ R bl j.there h → SafeQ R bl j'.there h
  | 0, _, _, hr, _, _ => by cases hr
  | n + 1, j, j', hr, h, hs => by
    unfold rewriteJump at hr
    split at hr
    · cases hr; exact hs
    · obtain ⟨nex, hn, hr⟩ := Option.bind_eq_some_iff.mp hr
      split at hr
      · cases hr
      · split at hr
        · cases hr; exact hs
        · rename_i hbody
          split at hr
          · rename_i t ht
            split at hr
            · cases hr; exact hs
            · obtain ⟨-, b, h', hb, h1, -, h3⟩ := hs.inv
              rw [hn] at hb; cases hb
              have hbody' : nex.body = [] := by simpa using hbody
              rw [hbody'] at h1
              simp only [stepHin, Option.some.injEq] at h1
              subst h1
              exact rewriteJump_safeQ n t j' hr h (h3 t (by rw [ht]; simp [getJmps]))
          · cases hr; exact hs

theorem rewriteHop_safeQ {R : Nat → List Hin → Prop} {bl : Map Blob} {rd : Nat → List Nat} : ∀ (n : Nat)
    (j j' : Jmp), rewriteHop bl rd n j = some j' → ∀ h, SafeQ R bl j.there h → SafeQ R bl j'.there h
  | 0, _, _, hr, _, _ => by cases hr
  | n + 1, j, j', hr, h, hs => by
    unfold rewriteHop at hr
    obtain ⟨nex, hn, hr⟩ := Option.bind_eq_some_iff.mp hr
    split at hr
    · cases hr; exact hs
    · rename_i hbody
      split at hr
      · rename_i t ht
        split at hr
        · cases hr; exact hs
        · obtain ⟨s, -, hr⟩ := Option.bind_eq_some_iff.mp hr
          obtain ⟨-, b, h', hb, h1, -, h3⟩ := hs.inv
          rw [hn] at hb; cases hb
          have hbody' : nex.body = [] := by simpa using hbody
          rw [hbody'] at h1
          simp only [stepHin, Option.some.injEq] at h1
          subst h1
          exact rewriteHop_safeQ n ⟨t.args.map (passArg s), t.there⟩ j' hr h (h3 t (by rw [ht]; simp [getJmps]))
      · cases hr; exact hs

/-- The jumps of the new terminator: jumps of the old one, or what `rewrite-jump` and `rewrite-hop` make of
them. -/
theorem middleFin_jmps {bl : Map Blob} {rd : Nat → List Nat} {fuel : Nat} {f f' : Termin}
    (h : middleFin bl rd fuel f = some f') :
    endsAct f' = endsAct f ∧ ∀ j' ∈ getJmps f', ∃ j ∈ getJmps f,
      j' = j ∨ rewriteJump bl fuel j = some j' ∨ rewriteHop bl rd fuel j = some j' := by
  cases f
  case hop t =>
    simp only [middleFin, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    refine ⟨rfl, fun j' hj' => ?_⟩
    simp only [getJmps, List.mem_singleton] at hj'
    subst hj'
    exact ⟨t, by simp [getJmps], Or.inr (Or.inr ht)⟩
  all_goals first
    | (simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
       obtain ⟨z', hz, o', ho, rfl⟩ := h
       refine ⟨rfl, fun j' hj' => ?_⟩
       simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
       rcases hj' with rfl | rfl
       · exact ⟨_, by simp [getJmps], Or.inr (Or.inl hz)⟩
       · exact ⟨_, by simp [getJmps], Or.inr (Or.inl ho)⟩)
    | (simp only [middleFin, Option.some.injEq] at h
       subst h
       exact ⟨rfl, fun j' hj' => ⟨j', hj', Or.inl rfl⟩⟩)

theorem mid_safe [MapKeys Map] {fuel : Nat} {bl bl' : Map Blob} {ch : Bool}
    (h : removeEmptyMiddle fuel bl = some (ch, bl')) {o : Nat} {hh : List Hin} (hs : Safe bl o hh) :
    Safe bl' o hh := by
  have hB := mid_blocks h
  have hq : SafeQ (fun o h => Safe bl' o h) bl o hh := by
    refine Safe.deco (fun o b h h' hb h1 h2 h3 => ?_) hs
    obtain ⟨f', hf', hb'⟩ := (hB o).2 b hb
    obtain ⟨he, hj⟩ := middleFin_jmps hf'
    refine Safe.mk hb' (h' := h') h1 (fun hx => h2 (by rw [← he]; exact hx)) (fun j' hj' => ?_)
    obtain ⟨j, hjm, hc⟩ := hj j' hj'
    rcases hc with rfl | hc | hc
    · exact (h3 _ hjm).inv.1
    · exact (rewriteJump_safeQ fuel j j' hc h' (h3 j hjm)).inv.1
    · exact (rewriteHop_safeQ fuel j j' hc h' (h3 j hjm)).inv.1
  exact hq.inv.1

/-! ## `+remove-dead-code` -/

theorem safeAssign_quiet {p : Pole} {d : Nat} (h : safeAssign p = some d) : QuietOp p := by
  cases p <;> first | (exact fun _ => rfl) | simp [safeAssign] at h

theorem deadF_stepHin : ∀ (l : List Pole) (S : List Nat) (h : List Hin), stepHin (deadF l S).1 h = stepHin l h
  | [], _, _ => rfl
  | p :: rest, S, h => by
    rcases deadF_cons p rest S with e | ⟨d, hd, -, e⟩
    · rw [e]
      simp only [stepHin]
      cases evalPairN p h with
      | none => rfl
      | some h1 => simp only [Option.bind_some]; exact deadF_stepHin rest S h1
    · rw [e, deadF_stepHin rest S h, stepHin_cons_quiet (safeAssign_quiet hd)]

theorem dead_safe {bl bl' : Map Blob} {topo : List Nat} (ht : TopoOK bl topo)
    (h : removeDeadCode bl topo.reverse = some bl') {o : Nat} {hh : List Hin} (hs : Safe bl o hh) :
    Reach bl o → Safe bl' o hh := by
  obtain ⟨Sf, hW⟩ := dead_walk ht h
  induction hs with
  | @mk o b h0 h' hb h1 h2 _ ih =>
    intro hR
    obtain ⟨b2, hb2, hb', -⟩ := hW.blk o (ht.2.2.2.1 o hR)
    rw [hb] at hb2; cases hb2
    refine Safe.mk hb' (h' := h') ?_ h2 (fun j hj => ih j hj (Reach.jump hR hb hj))
    show stepHin (deadF b.body (Sf o)).1 h0 = some h'
    rw [deadF_stepHin]; exact h1

/-! ## `+remove-hops` -/

/-- The ops of a merged hop are moves and constants. -/
theorem hopSeg_movOps {args : List (Option Nat)} {par : List Nat} {ops : List Pole}
    (hs : hopSeg args par [] = some ops) :
    ∀ q ∈ ops, (∃ n d, q = Pole.imm n d) ∨ (∃ s d, q = Pole.mov s d) := by
  rw [hopSeg_eq] at hs
  split at hs
  · simp only [List.append_nil, Option.some.injEq] at hs
    subst hs
    intro q hq
    obtain ⟨⟨a, p⟩, -, rfl⟩ := List.mem_map.mp hq
    cases a with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some r => exact Or.inr ⟨_, _, rfl⟩
  · cases hs

/-- The tail of a merged chain steps the stack as the blocks of the chain do, and its end is the end of a block
of the chain that is entered with the decorated bracket. -/
theorem mtail_safe {R : Nat → List Hin → Prop} {bl : Map Blob} {rev : Map (List Nat)} {o : Nat} {b : Blob}
    {T : List Pole} {F : Termin} (hm : MTail bl rev o b T F) :
    ∀ h', HoonMap.get bl o = some b → Reach bl o → (endsAct b.fin = true → h' = []) →
      (∀ j, j ∈ getJmps b.fin → SafeQ R bl j.there h') →
      ∃ e be h'', Reach bl e ∧ HoonMap.get bl e = some be ∧ F = be.fin ∧
        (∀ t, be.fin = Termin.hop t → getJa rev t.there ≠ [e]) ∧ stepHin T h' = some h'' ∧
        (endsAct be.fin = true → h'' = []) ∧ ∀ j, j ∈ getJmps be.fin → SafeQ R bl j.there h'' := by
  induction hm with
  | stop hst => intro h' hb hR h2 h3; exact ⟨_, _, h', hR, hb, rfl, hst, rfl, h2, h3⟩
  | @link o b t b1 ops T F hf hja hb1 hseg _ ih =>
    intro h' hb hR h2 h3
    have ht : t ∈ getJmps b.fin := by rw [hf]; simp [getJmps]
    obtain ⟨-, b1', h1, hb1', hs1, he1, hj1⟩ := (h3 t ht).inv
    rw [hb1] at hb1'; cases hb1'
    obtain ⟨e, be, h'', i1, i2, i3, i4, i5, i6, i7⟩ := ih h1 hb1 (Reach.jump hR hb ht) he1 hj1
    refine ⟨e, be, h'', i1, i2, i3, i4, ?_, i6, i7⟩
    have hq : stepHin ops h' = some h' := stepHin_quiet ops (fun q hq => by
      rcases hopSeg_movOps hseg q hq with ⟨n, d, rfl⟩ | ⟨s, d, rfl⟩ <;> exact fun _ => rfl) h'
    simp only [stepHin_append, hq, Option.bind_some, hs1, i5]

theorem hops_safe {fuel : Nat} {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat} {ch : Bool}
    {bl' : Map Blob} (hi : TopoInv bl topo rev) (h : removeHops fuel bl rev topo = some (ch, bl')) {o : Nat}
    {hh : List Hin} (hs : Safe bl o hh) : Reach bl o → ∀ m, HoonMap.get bl' o = some m → Safe bl' o hh := by
  have hB := hops_blocks hi.1.1 hi.1.2.1 h
  have hq : SafeQ (fun o h => Reach bl o → ∀ m, HoonMap.get bl' o = some m → Safe bl' o h) bl o hh := by
    refine Safe.deco (fun o b h h' hb h1 h2 h3 hR m hm => ?_) hs
    obtain ⟨b0, T, F, hb0, hmt, rfl⟩ := hB.back o m hm
    rw [hb] at hb0; cases hb0
    obtain ⟨e, be, h'', i1, i2, rfl, i4, i5, i6, i7⟩ := mtail_safe hmt h' hb hR h2 h3
    refine Safe.mk hm (h' := h'') ?_ i6 (fun j hj => ?_)
    · show stepHin (b.body ++ T) h = some h''
      rw [stepHin_append, h1]; exact i5
    · have hj' : j ∈ getJmps be.fin := hj
      have hRj : Reach bl j.there := Reach.jump i1 i2 hj'
      rcases hB.cover _ (hi.1.2.2.2.1 _ hRj) with ⟨m', hm', -⟩ | ⟨p, bp, t, hp, hbp, hfp, htp⟩
      · exact (i7 j hj').inv.1 hRj m' hm'
      · exfalso
        have he : e ∈ getJa rev j.there := hi.2 e be j (hi.1.2.2.2.1 _ i1) i2 hj'
        rw [hp] at he
        have hep : e = p := by simpa using he
        subst hep
        rw [i2] at hbp; cases hbp
        have hjt : j = t := by rw [hfp] at hj'; simpa [getJmps] using hj'
        subst hjt
        exact i4 j hfp hp
  exact hq.inv.1

end Opt
end SkaModel
end Formalization
