import proofs.generated.Link.Have.SecondFact.Common

/-
Table `Have`, arm `s8/eval-finalized/$/^0/have/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Have
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/eval-finalized/$/^0/have/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev have_trap_context : Knowledge := Knowledge.slotP store [true, true, true] «s8/eval-finalized/$/^0/have/$/^0/$».row.k

theorem have_trap_formula : store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f = formula0 := bell0_formula

theorem have_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm := have_trap_formula ▸ «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+have`** (generated), in the call form: on its subject with the variables
`sock axe` any nouns that are their encodings, where the model `PokeF.haveAx` returns, the Nock of the pill returns its value. -/
theorem «s8/eval-finalized/$/^0/have/$/^0».link (lib : Lib) {ctx : Noun} (sock : Sock) (axe : Nat) (hlib : slot? 255 ctx = some Pill.lib) (hl1 : slot? 524287 ctx = some Pill.layer1) (h0 : axe ≠ 0) :
    ∀ (x_sock x_axe : Noun),
      fits store have_trap_context ctx →
      x_sock = sock.toNoun → x_axe = (A axe) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C formula1 (C (C x_sock x_axe) ctx))) formula0
        = some (Tone.zero (flag (PokeF.haveAx sock axe))) := by
  link_no_info (
  fun_induction PokeF.haveAx sock axe <;> intro x_sock x_axe hctx hx_sock hx_axe gul tr <;> subst hx_sock hx_axe
  all_goals (
    have hmp : ∀ a, 2 ≤ a → ¬ mas a = 0 := fun a h => Nat.pos_iff_ne_zero.mp (mas_pos a h)
    have hc3 : ∀ a, 2 ≤ a → ¬ cap a = 2 → cap a = 3 := fun a h h2 => (Compiler.cap_cases a h).resolve_left h2
    have hcap5 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula5 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula5 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
    have hmas6 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula6 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula6 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h))
  all_goals (try rw [have_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/eval-finalized/$/^0/have/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, So.hed, So.tel, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/eval-finalized/$/^0/have/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, So.hed, So.tel, slotLit] | (simp (disch := first | omega | assumption | (apply hmp; omega)) [hcap5, hmas6, *]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done) | (first | omega | assumption | (apply hmp; omega)))) | (link_peek <;> (try link_norm [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, So.hed, So.tel, slotLit]) <;> try link_simp [«s8/eval-finalized/$/^0/have/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, So.hed, So.tel, slotLit]) | link_context | link_split_if | (link_stuck [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, So.hed, So.tel, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, So.hed, So.tel, slotLit]))
  all_goals (try grind)
  )

end Gen.Have
end Link
end Formalization
