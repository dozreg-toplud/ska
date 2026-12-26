import proofs.Total.NeedKeeps
import proofs.Total.ScanArmRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan of a `%full` poke keeps the entries of the old bells

**`scanArmX_grow`**: `GrowS` (`NeedKeeps.lean`) from the state before the scan arm of a `%full` poke to the state
behind it: a bell with code keeps its entry of the code table (`scanArmX_keeps`; the flags are in the entry) and
its ring: `+ska-cole-update` writes at the bells of `newSeeks` only (`coleUpdate_frame`), bells of `new-code`, which
holds no bell of the old table (`get_newCodeOf`).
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

/-- **The scan arm of a `%full` poke gives `GrowS`**: a bell with code keeps its entry and its ring. -/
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
  refine ⟨hold, fun b e he => ?_⟩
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

end Formalization.SkaModel.Total
