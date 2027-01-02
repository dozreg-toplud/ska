import proofs.generated.Link.RegisterFast.SecondFact.Common
import proofs.generated.Link.RegisterFast.SecondFact.s8_index_arms
import proofs.generated.Link.RegisterFast.SecondFact.s8_register_template_0

/-
Table `RegisterFast`, arm `s8/register-template/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RegisterFast
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/register-template/$` knows of the context of its gate. -/
noncomputable abbrev register_template_context : Knowledge := Knowledge.slotP store [true, true] «s8/register-template/$».row.k

theorem register_template_formula : store.env «s8/register-template/$».row.f = formula3 := bell3_formula

theorem register_template_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-template/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s8/register-template/$».nomm := register_template_formula ▸ «s8/register-template/$».runs_nomm lib gul t hx

/-- **The second fact of `+register-template`** (generated): on the gate with the sample `[pax tem clue reg]`, the Nock of the pill is `Total.Regs.registerTemplate`. -/
theorem «s8/register-template».link (lib : Lib) {ctx : Noun} (hctx : fits store register_template_context ctx) (pax : Total.Pax) (tem : Sock) (clue : Noun) (reg : Total.Regs) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib) :
    ∀ r, Total.Regs.registerTemplate pax tem clue reg = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C pax.toNoun (C tem.toNoun (C clue reg.toNoun))) ctx)) formula3 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have hidx := fun (batt : Noun) (pax : Total.Pax) (arms r : FinMap Noun (FinMap Total.Pax Unit)) (e : indexArmsT batt pax arms = some r) (gul : Noun) (tr : Trace) => «s8/index-arms».link lib (ctx := ctx) (by prove_fits) batt pax arms hl2 r e gul tr
  obtain ⟨y15, hy15, hd15⟩ := slot_some_of_fits (mkStore_ok _) (ax := 15) (by rfl) (by rfl) hctx
  have hd15t : fits store register_template_trap_context y15 := le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) hd15
  have hnorm := fun (s r : Sock) (e : normTrap s = some r) (gul : Noun) (tr : Trace) => «s8/register-template/$/^0».link lib (ctx := y15) s r _ hd15t e rfl gul tr
  have hf := formula1_fold
  simp only [formula0_fold] at hf
  intro r he gul tr; obtain ⟨ro, co, ba, ar, nw⟩ := reg; rcases registerTemplateT_inv he with ⟨rfl, rfl⟩ | ⟨c, d, nc, nd, rfl, hn, he⟩; rotate_left; have hn1 := hnorm _ _ hn; simp only [Sock.toNoun_mk] at hn1; rcases he with ⟨hh, rfl⟩ | ⟨hh, rfl, rfl | ⟨a, rfl, rfl⟩ | ⟨b, t, rfl, rfl⟩ | ⟨ch, ct, a, rfl, rfl⟩ | ⟨ch, ct, h, t, rfl, rfl, hch⟩ | ⟨ch, ct, b, t, rfl, rfl, hch⟩⟩ | ⟨hh, ph, bc, t, bh, bt, e, rfl, rfl, rfl, hbc, hal, rfl⟩ | ⟨hh, bh, bt, e, core, arms, rfl, hc, h1, h2, ⟨ph, root, rfl, hal, h3, hr⟩ | ⟨ph, p1, pt, b, rfl, h3, hr⟩⟩ <;> (try have hi := hidx _ _ _ _ h2) <;> (try rcases hc with rfl | ⟨bc, t, rfl, hbc⟩) <;> (try simp only [Cape.toNoun, Total.Pax.toNoun_mk, listNoun] at *); intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [register_template_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/register-template/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/register-template/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit] | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (rw [row13_runs_nomm lib _ _ (by prove_fits)]) | (rw [row14_runs_nomm lib _ _ (by prove_fits)]) | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s8/index-arms».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s8/register-template/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit]) <;> try link_simp [«s8/register-template/$».nomm, «row12/».nomm, «row13/».nomm, «row14/».nomm, «row17/».nomm, formula0_fold, formula1_fold, formula2_fold, formula17_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula12_fold, formula8_fold, formula13_fold, formula22_fold, formula14_fold, formula1_fold_nested, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4, formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula15, putJuT_link, formula16, hasJuT_link, formula18, caAll_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RegisterFast
end Link
end Formalization
