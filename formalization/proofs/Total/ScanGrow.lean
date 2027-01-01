import proofs.Total.NeedKeeps
import proofs.Total.ScanArmRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan of a `%full` poke keeps the entries of the old bells

**`scanArmX_grow`**: `GrowS` (`NeedKeeps.lean`) from the state before the scan arm of a `%full` poke to the state
behind it: a bell with code keeps its entry of the code table (`scanArmX_keeps`; the flags are in the entry) and
its ring: `+ska-cole-update` writes at the bells of `newSeeks` only (`coleUpdate_frame`), bells of `new-code`, which
holds no bell of the old table (`get_newCodeOf`).  And its entry of `held.long-ska`: the roll `=.  held.lon` of
`+ska-poke` (`Held.heldAdd`) puts at the bells of `new-code` only (`heldAdd_frame`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **`+ska-cole-update` writes at the bells of its list only.** -/
theorem coleUpdate_frame (core arms : Noun) (hot : Noun → Nat → Bool) (b : Bell) :
    ∀ (l : List (Bell × Cape)) (c c' : M Bell Ring), (∀ p ∈ l, p.1 ≠ b) →
      coleUpdate core arms hot l c = some c' → Treap.get c' b = Treap.get c b
  | [], c, c', _, h => by
    simp only [coleUpdate, Option.some.injEq] at h
    rw [h]
  | p :: l, c, c', hl, h => by
    simp only [coleUpdate, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [coleUpdate_frame core arms hot b l c1 c' (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h2]
    unfold coleStep at h1
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h1
    cases r with
    | none => rfl
    | some rg =>
      show Treap.get (Treap.put c p.1 rg) b = Treap.get c b
      rw [Treap.get_put, ite_eq_right (fun e => hl p List.mem_cons_self e.symm)]

/-- A fold of steps that keep the entry of `b` at an element with another key keeps the entry of `b`. -/
theorem foldl_get_frame {ν ω : Type} (f : M Bell ν → Bell × ω → M Bell ν) (b : Bell)
    (hf : ∀ acc e, e.1 ≠ b → Treap.get (f acc e) b = Treap.get acc b) :
    ∀ (l : List (Bell × ω)) (acc : M Bell ν), (∀ p ∈ l, p.1 ≠ b) → Treap.get (l.foldl f acc) b = Treap.get acc b
  | [], _, _ => rfl
  | p :: l, acc, hl => by
    rw [List.foldl_cons, foldl_get_frame f b hf l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)),
      hf acc p (hl p List.mem_cons_self)]

/-- **The write of `held.lon` keeps the entry of a bell that `new-code` does not have.** -/
theorem heldAdd_frame (helds : M Bell (Cape × Cape)) (nc : M Bell (VarEntry M)) (held : M Bell (Cape × Cape))
    (b : Bell) (hb : Treap.get nc b = none) :
    Treap.get (Held.heldAdd helds nc held) b = Treap.get held b := by
  unfold Held.heldAdd
  refine foldl_get_frame _ b (fun acc e he => ?_) _ _ (fun p hp e => ?_)
  · split
    · rw [Treap.get_put, ite_eq_right (fun e' => he e'.symm)]
    · rfl
  · have hg := (Treap.mem_rap nc p.1 p.2).mp hp
    rw [e, hb] at hg
    cases hg

/-- **The scan arm of a `%full` poke gives `GrowS`**: a bell with code keeps its entry, its ring and its entry of
`held.long-ska`. -/
theorem scanArmX_grow {lib : Lib} {env : Env Regs}
    {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M Regs → Nat} {bf : BEnv M → Nat} {X : RegsX Regs}
    {L : LongB M} {j : JX M Regs} (hB : InvB lib L) (hcov : CallsCover L.code) (hcin : CallsIn L.code) {s f : Noun} {hot : H} {r : Bell × LongB M × JX M Regs × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) : GrowS L j r.2.1 r.2.2.1 := by
  obtain ⟨-, -, -, -, hold, -, -⟩ := scanArmX_keeps hB hcov hcin h
  obtain ⟨L', reg', sccs, G, cole, hk, h1, h2, h4, e1, e2, -⟩ := scanX_some (scanArmX_some h)
  have hnew : ∀ b e, Treap.get L.code b = some e → Treap.get (newCodeOf L.code L'.code) b = none := by
    intro b e he
    rw [get_newCodeOf]
    simp [Treap.has, he]
  refine ⟨hold, fun b e he => ?_, fun b e he => ?_⟩
  · rw [e2]
    show Treap.get cole b = Treap.get j.cole b
    refine coleUpdate_frame _ _ _ b _ _ _ ?_ h4
    intro p hp e'
    unfold newSeeks at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hg := (Treap.mem_rap (newCodeOf L.code L'.code) q.1 q.2).mp hq
    have e'' : q.1 = b := e'
    rw [e'', hnew b e he] at hg
    cases hg
  · have hh := scanX_held (scanArmX_some h)
    unfold Held.pokeHeld at hh
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hh
    obtain ⟨r0, -, bg, -, helds, -, eh⟩ := hh
    have hn : Treap.get (newCodeOf L.code bg.1) b = none := by
      rw [get_newCodeOf]
      simp [Treap.has, he]
    unfold Treap.gut
    rw [← eh, heldAdd_frame helds (Bake.newCode L.code bg.1) j.held b hn]

end Formalization.SkaModel.Total
