import lemmas.Ska.DownParV
import lemmas.Ska.TotInvGen
import lemmas.Ska.CompForkNeed

/-!
# `DPV` through the steps of the run that make parameters or pass registers (track C2)

Standalone lemmas over `CM` (`DownParV.lean`): each step keeps `DownParV blocks V` from the state
facts it needs (`LabLt`: every label below `bo`; `JmpLt`: every jump target below `bo`; `ParLt`:
every parameter below `re`; the virtual parameters below `re`).

* **`downParV_qm`**: a `QM` step (no new label: ops, `re`, tags, `cond`).
* **`downParV_forl`**: `+forl`: the join `[r]` above the goal's target, the two sides pass fresh
  registers into it.
* **`downParV_forkNeed`**: `+fork-need` at two unused labels `o0`, `o1`: the join takes the registers
  of the old need, the two sides pass fresh registers into it.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- Every jump target below `bo`. -/
def JmpLt (g : Comp.Gen Map) : Prop :=
  ∀ k b j, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → j.there < g.bo

theorem sameAt_of_get {bl bl' : Map Blob} {x : Nat} (h : HoonMap.get bl' x = HoonMap.get bl x) : SameAt x bl bl' :=
  ⟨fun b hb => ⟨b, by rw [h, hb], rfl, rfl⟩, fun hn => by rw [h, hn]⟩

/-- Below a label that kept its block, every parameter and virtual parameter is below `R` when it
was so in the old blocks. -/
theorem lt_of_sameAt {bl bl' : Map Blob} {V : Nat → List Nat} {R : Nat}
    (hn : ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → SameAt j.there bl bl')
    (hp : ∀ k b, HoonMap.get bl k = some b → ∀ p ∈ b.par, p < R) (hv : ∀ z, ∀ p ∈ V z, p < R)
    (x z : Nat) (h : RFrom bl' x z) (hs : SameAt x bl bl') :
    (∀ p ∈ V z, p < R) ∧ ∀ bz, HoonMap.get bl' z = some bz → ∀ p ∈ bz.par, p < R := by
  obtain ⟨-, hsz⟩ := rfrom_sameAt hn x z h hs
  refine ⟨hv z, fun bz hbz => ?_⟩
  cases hb0 : HoonMap.get bl z with
  | none => rw [hsz.2 hb0] at hbz; cases hbz
  | some b0 =>
    obtain ⟨b1, hb1, hp1, -⟩ := hsz.1 b0 hb0
    rw [hbz] at hb1; cases hb1
    rw [hp1]; exact hp z b0 hb0

/-- From a new block that only hops to `o`, a label that kept its block. -/
theorem lt_of_hop {bl bl' : Map Blob} {V : Nat → List Nat} {R y o : Nat} {par : List Nat} {body : List Pole}
    (hn : ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → SameAt j.there bl bl')
    (hp : ∀ k b, HoonMap.get bl k = some b → ∀ p ∈ b.par, p < R) (hv : ∀ z, ∀ p ∈ V z, p < R)
    (hy : HoonMap.get bl' y = some ⟨par, body, Termin.hop (jmp0 o)⟩) (hpar : ∀ p ∈ par, p < R)
    (ho : SameAt o bl bl') (z : Nat) (h : RFrom bl' y z) :
    (∀ p ∈ V z, p < R) ∧ ∀ bz, HoonMap.get bl' z = some bz → ∀ p ∈ bz.par, p < R := by
  cases h with
  | refl => exact ⟨hv y, fun bz hbz => by rw [hy] at hbz; cases hbz; exact hpar⟩
  | step hb hj hr =>
    rw [hy] at hb; cases hb
    simp only [getJmps, List.mem_singleton] at hj; subst hj
    exact lt_of_sameAt hn hp hv o z hr ho

/-- **A `QM` step keeps `DPV`** (no new label, every block keeps its parameters and end). -/
theorem downParV_qm {α : Type} {m : CM Map α} {g g' : Comp.Gen Map} {x : α} {V V' : Nat → List Nat}
    (hm : QM m) (h : m g = some (x, g')) (hd : DownParV g.blocks V) (hl : LabLt g)
    (hv : ∀ z, ∀ r ∈ V' z, r ∈ V z) : DownParV g'.blocks V' :=
  downParV_quiet hd (hm.q g x g' h) hl hv

/-- The blocks after `+forl`. -/
theorem forl_apply (r o : Nat) (g : Comp.Gen Map) : (forl r o : CM Map (Nat × Nat)) g =
    some ((g.bo + 1, g.bo + 2), { g with re := g.re + 2, bo := g.bo + 3, blocks := (if g.drop then g.blocks else
      HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo ⟨[r], [], Termin.hop (jmp0 o)⟩) (g.bo + 1)
        ⟨[], [Pole.imm (A 0) g.re], Termin.hop ⟨[some g.re], g.bo⟩⟩) (g.bo + 2)
        ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.hop ⟨[some (g.re + 1)], g.bo⟩⟩) }) := by
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  cases drop <;> rfl

/-- **A step that only puts blocks at fresh labels keeps `DPV`** when the jumps of the new blocks
are safe: every old label and jump target is below `B`, and below `B` the blocks are the old ones. -/
theorem downParV_fresh {bl bl' : Map Blob} {V : Nat → List Nat} {B : Nat} (hd : DownParV bl V)
    (hl : ∀ k b, HoonMap.get bl k = some b → k < B)
    (hj : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < B)
    (hget : ∀ x, x < B → HoonMap.get bl' x = HoonMap.get bl x)
    (hnew : ∀ y b' j, HoonMap.get bl' y = some b' → B ≤ y → j ∈ getJmps b'.fin → SafeV bl' V j) :
    DownParV bl' V :=
  downParV_grow hd (fun x b hb => sameAt_of_get (hget x (hl x b hb)))
    (fun y b j hb hj' => sameAt_of_get (hget _ (hj y b j hb hj'))) (fun _ _ _ h => h)
    fun y b' j hb' hn hj' => hnew y b' j hb' (Nat.le_of_not_lt fun hy => by rw [hget y hy, hn] at hb'; cases hb') hj'

/-- **`+forl` keeps `DPV`**: the join `[r]` hops to the goal's target `o`; its two sides pass fresh
registers. -/
theorem downParV_forl {g g' : Comp.Gen Map} {V : Nat → List Nat} {r o : Nat} {x : Nat × Nat}
    (hd : DownParV g.blocks V) (hl : LabLt g) (hj : JmpLt g) (hp : ParLt g) (hv : ∀ z, ∀ p ∈ V z, p < g.re)
    (hr : r < g.re) (ho : o < g.bo) (h : forl r o g = some (x, g')) : DownParV g'.blocks V := by
  rw [forl_apply] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  dsimp only
  cases hdr : g.drop
  case true => exact hd
  case false =>
  simp only [Bool.false_eq_true, if_false]
  have hget : ∀ x, x < g.bo → HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
      (⟨[r], [], Termin.hop (jmp0 o)⟩ : Blob)) (g.bo + 1)
      (⟨[], [Pole.imm (A 0) g.re], Termin.hop ⟨[some g.re], g.bo⟩⟩ : Blob)) (g.bo + 2)
      (⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.hop ⟨[some (g.re + 1)], g.bo⟩⟩ : Blob)) x = HoonMap.get g.blocks x := by
    intro x hx
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hn : ∀ y b j, HoonMap.get g.blocks y = some b → j ∈ getJmps b.fin → SameAt j.there g.blocks _ :=
    fun y b j hb hj' => sameAt_of_get (hget _ (hj y b j hb hj'))
  have hb0 : HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
      (⟨[r], [], Termin.hop (jmp0 o)⟩ : Blob)) (g.bo + 1)
      (⟨[], [Pole.imm (A 0) g.re], Termin.hop ⟨[some g.re], g.bo⟩⟩ : Blob)) (g.bo + 2)
      (⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.hop ⟨[some (g.re + 1)], g.bo⟩⟩ : Blob)) g.bo =
      some ⟨[r], [], Termin.hop (jmp0 o)⟩ := by
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hlt := lt_of_hop (R := g.re) hn hp hv hb0 (by simpa using hr) (sameAt_of_get (hget o ho))
  refine downParV_fresh hd hl hj hget fun y b' j hb' hy hj' => ?_
  rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put] at hb'
  split at hb'
  · cases hb'
    simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    exact safeV_fresh (R := g.re) (fun r' hr' => by simp at hr'; omega) hlt
  split at hb'
  · cases hb'
    simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    exact safeV_fresh (R := g.re) (fun r' hr' => by simp at hr'; omega) hlt
  split at hb'
  · cases hb'
    simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    exact safeV_nil fun r' hr' => by simp [jmp0] at hr'
  · exact absurd (hl y b' hb') (by omega)

#check @downParV_qm
#check @downParV_fresh
#check @downParV_forl

/-- **`+fork-need` keeps `DPV`**: at two labels `o0`, `o1` that hold no block and no jump targets,
blocks that pass fresh registers (of the two new needs) into a new join whose parameters are the
registers of the old need, below `re`, and which hops to the goal's target `o`. -/
theorem downParV_forkNeed [HoonMapKeys Map] {g g' : Comp.Gen Map} {V : Nat → List Nat} {ned : Need} {o o0 o1 : Nat}
    {x : Need × Need} (hd : DownParV g.blocks V) (hl : LabLt g) (hj : JmpLt g) (hp : ParLt g)
    (hv : ∀ z, ∀ p ∈ V z, p < g.re) (hned : ∀ p ∈ flattenNeed ned, p < g.re) (ho : o < g.bo)
    (h0 : o0 < g.bo) (h1 : o1 < g.bo) (ho0 : o ≠ o0) (ho1 : o ≠ o1)
    (hu0 : HoonMap.get g.blocks o0 = Option.none) (hu1 : HoonMap.get g.blocks o1 = Option.none)
    (ht0 : ∀ k b j, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → j.there ≠ o0)
    (ht1 : ∀ k b j, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → j.there ≠ o1)
    (h : forkNeed ned o o0 o1 g = some (x, g')) : DownParV g'.blocks V := by
  simp only [forkNeed, bind_apply] at h
  obtain ⟨⟨⟨n0, n1⟩, g1⟩, e1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨k, rfl⟩, -, -, -, -, -, hfr⟩ := forkNeedGo_spec ned g g1 n0 n1 e1
  simp only [emit_apply, emir, Option.bind_some, pure_apply, Gen.emitted] at h2
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
  cases hdr : g.drop
  case true => simp only [hdr, if_true]; exact hd
  case false =>
  simp only [hdr, Bool.false_eq_true, if_false]
  have hget : ∀ x, x ≠ g.bo → x ≠ o0 → x ≠ o1 → HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
      (⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ : Blob)) o0
      (⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩ : Blob)) o1
      (⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩ : Blob)) x = HoonMap.get g.blocks x := by
    intro x a b c
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, if_neg c, if_neg b, if_neg a]
  have hn : ∀ y b j, HoonMap.get g.blocks y = some b → j ∈ getJmps b.fin → SameAt j.there g.blocks _ :=
    fun y b j hb hj' => sameAt_of_get (hget _ (Nat.ne_of_lt (hj y b j hb hj')) (ht0 y b j hb hj') (ht1 y b j hb hj'))
  have hb0 : HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
      (⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ : Blob)) o0
      (⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩ : Blob)) o1
      (⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩ : Blob)) g.bo =
      some ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ := by
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hlt := lt_of_hop (R := g.re) hn hp hv hb0 hned (sameAt_of_get (hget o (by omega) ho0 ho1))
  refine downParV_grow hd (fun x b hb => sameAt_of_get (hget x (Nat.ne_of_lt (hl x b hb))
      (fun e => by rw [e, hu0] at hb; cases hb) (fun e => by rw [e, hu1] at hb; cases hb))) hn
    (fun _ _ _ h => h) fun y b' j hb' hy hj' => ?_
  rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put] at hb'
  split at hb'
  · cases hb'
    simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    refine safeV_fresh (R := g.re) (fun r' hr' => ?_) hlt
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hr'; have e' := Option.some.inj e; subst e'
    exact (hfr a (Or.inr ((mem_flatten n1 a).mp ha))).1
  split at hb'
  · cases hb'
    simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    refine safeV_fresh (R := g.re) (fun r' hr' => ?_) hlt
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hr'; have e' := Option.some.inj e; subst e'
    exact (hfr a (Or.inl ((mem_flatten n0 a).mp ha))).1
  split at hb'
  · cases hb'
    simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    exact safeV_nil fun r' hr' => by simp [jmp0] at hr'
  · rw [hy] at hb'; cases hb'

#check @downParV_forkNeed

end Raw
end SkaModel
end Formalization
