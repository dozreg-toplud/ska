import lemmas.Ska.OptBrUDriver

/-!
# `AliasBrU` is false (track OPT, run four, 2026-12-23)

`AliasBrU pick` (`lemmas/Ska/OptBrUDriver.lean`) said: on blocks with the driver's invariant at `BrU` (the trace
hints bracketed up to keys that are not count-safe), `+alias` returns blocks with `BrU`.  It was a named premise of
the top for some hours.  Here it is refuted for every `pick` and every map, so that it is not stated the same way
again.

THE WITNESS: one block, no parameter, no jump:

    [mov 0 1, mov 0 2, hdp mean 0, hdp spot 0, hde mean 1, hde spot 2]      end: don 0

* `brU0`: `BrU` holds.  With the four keys read as frames without key the body is push, push, pop, pop; and none
  of the four is count-safe: `(mean, 0)` and `(spot, 0)` come to the end `don` at count 1, `(mean, 1)` and
  `(spot, 2)` are popped at count 0.
* `alias0`: `+alias` drops the two `mov` and renames `1` and `2` to `0`:

    [hdp mean 0, hdp spot 0, hde mean 0, hde spot 0]                        end: don 0

* `not_brU1`: there `(mean, 0)` and `(spot, 0)` are count-safe, so the set of keys may hold neither, and the plain
  bracket fails: the pop of `(mean, 0)` finds `(spot, 0)` on top.

**`not_aliasBrU : ¬ AliasBrU pick`.**

What the witness uses is the MERGE of keys by the renaming of `+alias`.  Two more ways in which `+alias` can make a
key count-safe that was not: it drops ops that can crash (`cel`, `lob` of a register with a known fact), and it
cuts paths (a folded two-way end; seen on real code in the rows of run three).  A count-safe key need not be
bracketed, so "the bracket up to keys that are not count-safe" is not an invariant of `+alias`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace AliasBrUFalse

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- The body before `+alias`. -/
def body0 : List Pole :=
  [Pole.mov 0 1, Pole.mov 0 2, Pole.hdp Tag.mean 0 (A 0), Pole.hdp Tag.spot 0 (A 0),
    Pole.hde Tag.mean 1 (A 0), Pole.hde Tag.spot 2 (A 0)]

/-- The body behind `+alias`. -/
def body1 : List Pole :=
  [Pole.hdp Tag.mean 0 (A 0), Pole.hdp Tag.spot 0 (A 0), Pole.hde Tag.mean 0 (A 0), Pole.hde Tag.spot 0 (A 0)]

def blob0 : Blob := ⟨[], body0, Termin.don 0⟩
def blob1 : Blob := ⟨[], body1, Termin.don 0⟩

/-- The one block at label `0`. -/
def one (b : Blob) : Map Blob := HoonMap.put HoonMap.empty 0 b

theorem get_one (b : Blob) (o : Nat) : HoonMap.get (one b : Map Blob) o = if o = 0 then some b else none := by
  unfold one
  rw [HoonMap.get_put, HoonMap.get_empty]

theorem get_one_zero (b : Blob) : HoonMap.get (one b : Map Blob) 0 = some b := by
  rw [get_one, if_pos rfl]

theorem get_one_some {b b' : Blob} {o : Nat} (h : HoonMap.get (one b : Map Blob) o = some b') : o = 0 ∧ b' = b := by
  rw [get_one] at h
  split at h
  · rename_i ho; cases h; exact ⟨ho, rfl⟩
  · cases h

theorem reach_one {b : Blob} (hj : getJmps b.fin = []) {o : Nat} (h : Reach (one b : Map Blob) o) : o = 0 := by
  induction h with
  | zero => rfl
  | @jump o' b' j _ hb hjm _ =>
    obtain ⟨-, rfl⟩ := get_one_some hb
    rw [hj] at hjm; cases hjm

/-! ## The block before: the driver's invariant at `BrU` -/

theorem defs0 {i : Nat} {op : Pole} {r : Nat} (h : body0[i]? = some op) (hd : aliasDst op = some r) :
    (i = 0 ∧ r = 1) ∨ (i = 1 ∧ r = 2) := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [body0] at h <;> subst h <;> simp [aliasDst] at hd <;> omega

theorem allDefs0 {r : Nat} (h : r ∈ allDefs (one blob0 : Map Blob)) : r = 1 ∨ r = 2 := by
  unfold allDefs at h
  obtain ⟨o, -, ho⟩ := List.mem_flatMap.mp h
  rw [get_one] at ho
  split at ho
  · simpa [blockDefs, blob0, body0, aliasDst] using ho
  · simp at ho

theorem reads0 {i r : Nat}
    (h : r ∈ ((body0.drop i).head?.map aliasReads).getD [] ∨ (i = body0.length ∧ r ∈ finRegs (Termin.don 0)))
    (hr : r = 1 ∨ r = 2) : (r = 1 ∧ i = 4) ∨ (r = 2 ∧ i = 5) := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp [body0, aliasReads, aliasDst, poleRegs, finRegs] at h <;> omega

/-- The four keys of the block before. -/
def E0 (k : TKey) : Bool :=
  decide (k = TKey.clue Tag.mean 0) || decide (k = TKey.clue Tag.spot 0) ||
    decide (k = TKey.clue Tag.mean 1) || decide (k = TKey.clue Tag.spot 2)

theorem brU0 : BrU (one blob0 : Map Blob) := by
  refine ⟨E0, fun _ => [], ⟨rfl, fun o b _ hb => ?_⟩, fun k hk hc => ?_⟩
  · obtain ⟨-, rfl⟩ := get_one_some hb
    have hb0 : brBody [] (body0.map (eraseOp E0)) = some [] := by decide
    exact ⟨[], hb0, fun j hj => by simp [blob0, getJmps] at hj⟩
  · obtain ⟨N, hN0, hN⟩ := hc
    obtain ⟨n, hn, -, hq⟩ := hN 0 blob0 Reach.zero (get_one_zero blob0)
    have hn0 : n = 0 := hq rfl
    subst hn0
    rw [hN0] at hn
    have hn' : cntBody k 0 body0 = some 0 := hn
    simp only [E0, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with ((rfl | rfl) | rfl) | rfl <;> exact absurd hn' (by decide)

theorem dInvR0 : DInvR (one blob0 : Map Blob) BrU := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨fun _ => 0, ?_⟩, ?_⟩, brU0⟩, ?_, ?_, ?_⟩
  · intro o b hb
    obtain ⟨-, rfl⟩ := get_one_some hb
    exact List.nodup_nil
  · intro o b j b2 hb hj
    obtain ⟨-, rfl⟩ := get_one_some hb
    simp [blob0, getJmps] at hj
  · intro o b j hb hj
    obtain ⟨-, rfl⟩ := get_one_some hb
    simp [blob0, getJmps] at hj
  · intro o b j hb hj
    obtain ⟨-, rfl⟩ := get_one_some hb
    simp [blob0, getJmps] at hj
  · intro o p b _ hb i r hread hdef
    obtain ⟨-, rfl⟩ := get_one_some hb
    rcases reads0 hread (allDefs0 hdef) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (by simp [blob0, body0, aliasDst]))
    · exact Or.inr (Or.inl (by simp [blob0, body0, aliasDst]))
  · intro o b hb n s z o' h
    obtain ⟨-, rfl⟩ := get_one_some hb
    simp [blob0] at h
  · intro r s s' hR hD hR' hD'
    obtain ⟨o, x⟩ := s
    obtain ⟨o', x'⟩ := s'
    have ho : o = 0 := reach_one rfl hR
    have ho' : o' = 0 := reach_one rfl hR'
    subst ho; subst ho'
    cases x with
    | none =>
      obtain ⟨b, hb, hm⟩ := hD
      obtain ⟨-, rfl⟩ := get_one_some hb
      simp [blob0] at hm
    | some i =>
      cases x' with
      | none =>
        obtain ⟨b, hb, hm⟩ := hD'
        obtain ⟨-, rfl⟩ := get_one_some hb
        simp [blob0] at hm
      | some i' =>
        obtain ⟨b, op, hb, hi, hd⟩ := hD
        obtain ⟨-, rfl⟩ := get_one_some hb
        obtain ⟨b', op', hb', hi', hd'⟩ := hD'
        obtain ⟨-, rfl⟩ := get_one_some hb'
        have h1 := defs0 hi hd
        have h2 := defs0 hi' hd'
        have e : i = i' := by omega
        subst e; rfl

theorem topoInvR0 : TopoInvR (one blob0 : Map Blob) [0] (HoonMap.empty : Map (List Nat)) := by
  refine ⟨⟨⟨by simp, rfl, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    rw [get_one_zero]; rfl
  · intro o ho
    rw [reach_one rfl ho]; simp
  · intro i o b j _ hb hj
    obtain ⟨-, rfl⟩ := get_one_some hb
    simp [blob0, getJmps] at hj
  · intro o b j _ hb hj
    obtain ⟨-, rfl⟩ := get_one_some hb
    simp [blob0, getJmps] at hj
  · intro o p hp
    simp [getJa, HoonMap.get_empty] at hp

/-! ## What `+alias` returns -/

theorem alias0 (pick : List Nat → Nat) :
    aliasM pick 1 (one blob0 : Map Blob) (HoonMap.empty : Map (List Nat)) [0] = some (false, one blob1) := by
  simp [aliasM, aliasWalk, aliasBlock, HoonMap.get_empty, HoonMap.get_put, dedupN, aliasStartImms, aliasEdges,
    aliasPars, blob0, body0, aliasBody, aliasOp, aliasFin, updA, one, blob1, body1]

/-! ## The block behind: no `BrU` -/

theorem not_brU1 : ¬ BrU (one blob1 : Map Blob) := by
  rintro ⟨E, K, ⟨hK0, hK⟩, hE⟩
  have hc : ∀ k, cntBody k 0 body1 = some 0 → CntBr k (one blob1 : Map Blob) := by
    intro k hk
    refine ⟨fun _ => 0, rfl, fun o b _ hb => ?_⟩
    obtain ⟨-, rfl⟩ := get_one_some hb
    exact ⟨0, hk, fun j hj => by simp [blob1, getJmps] at hj, fun _ => rfl⟩
  have hX : E (TKey.clue Tag.mean 0) = false := by
    cases h : E (TKey.clue Tag.mean 0) with
    | false => rfl
    | true => exact absurd (hc _ (by decide)) (hE _ h)
  have hY : E (TKey.clue Tag.spot 0) = false := by
    cases h : E (TKey.clue Tag.spot 0) with
    | false => rfl
    | true => exact absurd (hc _ (by decide)) (hE _ h)
  obtain ⟨g, hg, -⟩ := hK 0 blob1 Reach.zero (get_one_zero blob1)
  rw [hK0] at hg
  have he : blob1.body.map (eraseOp E) = body1 := by
    simp [blob1, body1, eraseOp, traceKey, hX, hY]
  rw [he] at hg
  have hn : brBody [] body1 = none := by decide
  rw [hn] at hg; cases hg

/-- **`AliasBrU` is false**, for every `pick` and every map. -/
theorem not_aliasBrU (pick : List Nat → Nat) : ¬ AliasBrU (Map := Map) pick :=
  fun h => not_brU1 (h 1 (one blob0) [0] HoonMap.empty false (one blob1) dInvR0 topoInvR0 (alias0 pick))

end AliasBrUFalse
end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.AliasBrUFalse.not_aliasBrU
#print axioms Formalization.SkaModel.Opt.AliasBrUFalse.not_aliasBrU
