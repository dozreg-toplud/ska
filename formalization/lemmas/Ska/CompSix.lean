import lemmas.Ska.CompLazyFinal

/-!
# `[6 c a b]` under `%done`

The case `%6` of `runL` for the goal `%done`, with its test `c` on the
fragment `Frag` for `%pick` and its branches `a`, `b` on the fragment for
`%done`, and the final pass `finishL` over it.

`runL_six_done` takes the model apart: the no branch is compiled, then the
yes branch, the two lazy blocks `yes` and `nuh` hop to their code, the test
is compiled for `%pick` into them, and `+copy` puts the fork of the two
branches' needs into the lazy need of the whole, behind one more block.  The
fork's lazy need has size 3, so `+lazy-shut` never fires here.

`finishL_six_compDone`: then `+coerce-lazy` fills the entry block from the
input registers for the test's need, and each lazy block for its branch's
need, also from the input registers.  The code reads the input registers in
the lazy block after the test ran, which is right because the test's code
keeps every register allocated after it (`Keep` of `CompSem.lean`).  So the
compiled code of `[6 c a b]` returns what `+mink` returns, on every subject,
and in particular it does not take apart a part of the subject that only
the branch not taken reads.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The state after `(set-tag o region)`. -/
def Gen.tagged (g : Gen Map) (o : Nat) (region : List Nat) : Gen Map :=
  if g.drop then g else { g with tags := HoonMap.put g.tags o region }

theorem setTag_apply (o : Nat) (region : List Nat) (g : Gen Map) :
    (setTag o region : CM Map Unit) g = some ((), g.tagged o region) := rfl

@[simp] theorem tagged_re (g : Gen Map) o region : (g.tagged o region).re = g.re := by
  unfold Gen.tagged; split <;> rfl
@[simp] theorem tagged_bo (g : Gen Map) o region : (g.tagged o region).bo = g.bo := by
  unfold Gen.tagged; split <;> rfl
@[simp] theorem tagged_drop (g : Gen Map) o region : (g.tagged o region).drop = g.drop := by
  unfold Gen.tagged; split <;> rfl
@[simp] theorem tagged_blocks (g : Gen Map) o region : (g.tagged o region).blocks = g.blocks := by
  unfold Gen.tagged; split <;> rfl

/-- On the fragment, `runL` on a fork-free goal is `run`. -/
theorem runL_frag {nm : Nomm} {goal : CGoal S} (hf : Frag nm goal) (region : List Nat) (g : Gen Map) :
    (runL nm (CGoal.toL goal) region g : Option (NextL S × Gen Map)) =
      (run nm goal g).map fun p => (Next.toL p.1, p.2) := by
  rw [runL_toL nm (frag_pure_noSix nm goal hf).1 (frag_pure_noSix nm goal hf).2 goal region, map_apply]

theorem copyNeed_none (x : Need) (g : Gen Map) :
    (copyNeed x Need.none [] : CM Map (Need × List Pole)) g = some ((x, []), g) := by
  cases x <;> rfl

/-- The two lazy blocks and the state after them. -/
def sixGen (g2 : Gen Map) (n0 n1 : Next S) : Gen Map :=
  (((g2.emitted ⟨[], [], Termin.hop n0.th⟩).emitted ⟨[], [], Termin.hop n1.th⟩).tagged g2.bo []).tagged
    (g2.bo + 1) []

/-! ## The final pass -/

theorem grow_tagged (g : Gen Map) (o : Nat) (region : List Nat) : Grow g (g.tagged o region) := by
  unfold Gen.tagged; split
  · exact Grow.refl g
  · exact ⟨Nat.le_refl _, rfl, fun _ b _ hb => ⟨b, hb, rfl, rfl⟩, fun _ b hb => Or.inl ⟨b, hb, rfl, rfl⟩⟩

/-- `(add-ops o ~)` changes no block. -/
theorem addOps_nil {o : Nat} {g g' : Gen Map} {u : Unit} (h : addOps o [] g = some (u, g')) :
    (∀ k, HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧ g'.re = g.re ∧ g'.bo = g.bo ∧ g'.drop = g.drop := by
  cases hd : g.drop
  · obtain ⟨b, hb, rfl⟩ := addOps_spec h hd
    refine ⟨fun k => ?_, rfl, rfl, hd⟩
    by_cases e : k = o
    · subst e; simp [HoonMap.get_put, hb]
    · simp [HoonMap.get_put, e]
  · unfold addOps at h
    simp only [hd, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨fun _ => rfl, rfl, rfl, hd⟩

theorem looks_uni_empty (l : S) (s : Noun) : Looks (HoonSet.uni l HoonSet.empty) s ↔ Looks l s := by
  simp only [Looks, HoonSet.mem_uni]
  exact ⟨fun h a ha => h a (Or.inl ha), fun h a ha => ha.elim (h a) (fun e => absurd e (HoonSet.mem_empty a))⟩

theorem get_emitted_ne {g : Gen Map} {b : Blob} {k : Nat} (h : k ≠ g.bo) :
    HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := by
  simp only [Gen.emitted]; split <;> simp [HoonMap.get_put, h]

@[simp] theorem sixGen_bo (g2 : Gen Map) (n0 n1 : Next S) : (sixGen g2 n0 n1).bo = g2.bo + 2 := by
  simp [sixGen, emitted_bo]
@[simp] theorem sixGen_re (g2 : Gen Map) (n0 n1 : Next S) : (sixGen g2 n0 n1).re = g2.re := by
  simp [sixGen, emitted_re]
@[simp] theorem sixGen_drop (g2 : Gen Map) (n0 n1 : Next S) : (sixGen g2 n0 n1).drop = g2.drop := by
  simp [sixGen, emitted_drop]

theorem jumpsBelow_hop {j : Jmp} {k : Nat} (h1 : 1 ≤ j.there) (h2 : j.there < k) :
    JumpsBelow (Termin.hop j) k := by
  intro j' hj; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact ⟨h1, h2⟩

end Comp
end SkaModel
end Formalization
