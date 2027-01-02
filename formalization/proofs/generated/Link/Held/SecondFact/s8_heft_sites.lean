import proofs.generated.Link.Held.SecondFact.Common
import proofs.generated.Link.Held.SecondFact.s8_heft_sites_0

/-
Table `Held`, arm `s8/heft-sites/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Held
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/heft-sites/$` knows of the context of its gate. -/
noncomputable abbrev heft_sites_context : Knowledge := Knowledge.slotP store [true, true] «s8/heft-sites/$».row.k

theorem heft_sites_formula : store.env «s8/heft-sites/$».row.f = formula9 := bell9_formula

theorem heft_sites_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-sites/$».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «s8/heft-sites/$».nomm := heft_sites_formula ▸ «s8/heft-sites/$».runs_nomm lib gul t hx

/-- **The second fact of `+heft-sites`** (generated): on the gate with the sample `[nomm own]`, the Nock of the pill is `Held.heftSites`. -/
theorem «s8/heft-sites».link (lib : Lib) {ctx : Noun} (hctx : fits store heft_sites_context ctx) (nomm : Nomm) (own : Cape) (hl1 : slot? 16383 ctx = some Pill.layer1) :
    ∀ r, Held.heftSites nomm own Cape.no [] = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (C nomm.toNoun own.toNoun) ctx)) formula9 = some (Tone.zero (listNoun (fun x => (C x.1.toNoun (C x.2.1.toNoun x.2.2.toNoun))) r)) := by
  link_no_info (
  intro r he gul tr; rw [heftSites_eqH] at he; have h := fun gul tr => «s8/heft-sites/$/^0».link lib (ctx := ctx) nomm own [] own Cape.no hl1 r _ _ _ _ _ (by prove_fits) he rfl rfl rfl rfl rfl gul tr; intros
  all_goals (try rw [heft_sites_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/heft-sites/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/heft-sites/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit] | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row16_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/heft-sites/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit]) <;> try link_simp [«s8/heft-sites/$».nomm, «row13/».nomm, «row16/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula13_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula14_fold, formula16_fold, formula12_fold, formula6_fold_nested, formula9_fold_nested, formula12_fold_nested, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Cape.toNoun, listNoun, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, slotLit]))
  all_goals (try grind)
  )

end Gen.Held
end Link
end Formalization
