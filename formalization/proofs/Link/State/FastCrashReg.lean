import proofs.generated.Link.RegisterTemplate.SecondFact

/-!
# The failure of `+register-template`: where the model is `none`, the Nock crashes

The links of table `RegisterTemplate` (`proofs/generated/Link/RegisterTemplate/SecondFact.lean`) are one-way: where `Total.Regs.registerTemplate` returns,
`+mink` on the Nock of the pill returns its value.  `PokeCrashes.fastCrash` needs the other half at the roll of a
`%fast` poke: where the model is `none`, the Nock does not return.  The first fact of the table is an EQUATION
(`minkR .. = nommG .. nomm`), so the crash is read off the nomm: the calls that must first return are rewritten by
their one-way links (`+has:ju`, `+put:ju`, `+all:ca`, `+index-arms`, the normalizing trap on the parts that
normalize), and the test that fires is `[0 0]`, a `[%2 trace]` of `+mink`.

The arm asserts nothing (`desk/lib/nock-compilation.hoon` 1450..1479): a template that is not a cell, a battery
that is not a cell known whole and a root that is not known whole leave the registrations as they are, and the
model returns them.  The one `none` of the model is the normalizing trap, `[-.cape.s -.data.s]` at a cell cape over
an atom datum, under `~+` (row 6 of the table is the body under the hint): `Bake.normCD c d = none`.
**`normTrap_crash`**, by induction on the cape.

**`registerTemplate_crash`**: `Total.Regs.registerTemplate pax tem (A 0) reg = none →
minkR .. = some (Tone.two tr)`, on the gate's subject as the generated link has it.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace Compiler
namespace FastC

open Nock SkaModel SkaModel.Comp Compiler Link Link.Gen.RegisterTemplate Hoon SkaModel.Ana SkaModel.Jug

/-- **(R2)**: the normalizing trap of `+register-template` on a cape and a datum where `Bake.normCD` is `none`
(a cell cape over an atom datum, somewhere under the cape) crashes. -/
theorem normTrap_crash (lib : Lib) {ctx : Noun} (hctx : fits store register_template_trap_context ctx) :
    ∀ (c : Cape) (d : Noun), Bake.normCD c d = none →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C (C c.toNoun d) ctx)) formula2 = some (Tone.two tr) := by
  intro c
  induction c with
  | no => intro d h; simp [Bake.normCD] at h
  | yes => intro d h; simp [Bake.normCD] at h
  | cell hc tc ih1 ih2 =>
    intro d h gul tr
    rw [register_template_trap_runs_nomm lib _ _ (by prove_fits)]
    cases d with
    | atom a =>
      link_simp [«s8/register-template/$/^0/$».nomm, Cape.toNoun]
      rw [row6_runs_nomm lib _ _ (by prove_fits)]
      link_simp [«row6/».nomm, Cape.toNoun]
    | cell dh dt =>
      link_simp [«s8/register-template/$/^0/$».nomm, Cape.toNoun]
      rw [row6_runs_nomm lib _ _ (by prove_fits)]
      cases hl : Bake.normCD hc dh with
      | none =>
        link_simp [«row6/».nomm, Cape.toNoun, ih1 dh hl]
      | some l =>
        have hl' := fun gul tr => «s8/register-template/$/^0».link lib (ctx := ctx) (Sock.mk hc dh) (Sock.mk l.1 l.2) _
          hctx (by rw [normTrap_mk, hl]; rfl) rfl gul tr
        have hr : Bake.normCD tc dt = none := by
          cases e : Bake.normCD tc dt with
          | none => rfl
          | some r => simp [Bake.normCD, hl, e] at h
        simp only [Sock.toNoun_mk] at hl'
        link_simp [«row6/».nomm, Cape.toNoun, hl', ih2 dt hr]

/-- The simp set that runs the nomm of `+register-template`: that of the generated second facts, with `caAll_link_no`. -/
local macro "rt_run" : tactic => `(tactic| link_simp [«s8/register-template/$».nomm, formula0_fold, formula1_fold, formula2_fold,
  formula6_fold, formula3_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, Total.Pax.toNoun_mk, listNoun, formula4,
  formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, formula7, caAll_link, slotLit])

/-- **THE FAILURE OF `+register-template`**: on the gate with the sample `[pax tem ~ reg]`, where the model
`Total.Regs.registerTemplate` is `none`, `+mink` on the Nock of the pill answers the crash `[%2 trace]`: the
normalizing trap crashes, and the model has no other `none`. -/
theorem registerTemplate_crash (lib : Lib) {ctx : Noun} (hctx : fits store register_template_context ctx)
    (pax : Total.Pax) (tem : Sock) (reg : Total.Regs) (hl2 : slot? 8191 ctx = some Pill.layer2)
    (hlib : slot? 7 ctx = some Pill.lib) (hn : Total.Regs.registerTemplate pax tem (A 0) reg = none) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C formula3 (C (C pax.toNoun (C tem.toNoun (C (A 0) reg.toNoun))) ctx)) formula3
      = some (Tone.two tr) := by
  obtain ⟨y15, hy15, hd15⟩ := slot_some_of_fits (mkStore_ok _) (ax := 15) (by rfl) (by rfl) hctx
  have hd15t : fits store register_template_trap_context y15 := le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) hd15
  have hf := formula1_fold
  simp only [formula0_fold] at hf
  obtain ⟨ro, co, ba, ar, nw⟩ := reg
  obtain ⟨ph, pt⟩ := pax
  cases tem with
  | void => simp [Total.Regs.registerTemplate] at hn
  | mk c d =>
    cases hnc : Bake.normCD c d with
    | none =>
      have hcr := normTrap_crash lib hd15t c d hnc
      rw [register_template_runs_nomm lib _ _ (by prove_fits)]
      rt_run
    | some n =>
      obtain ⟨ht, ho⟩ := Total.ofSock?_normCD hnc
      simp [Total.Regs.registerTemplate, hnc, ho] at hn

end FastC
end Compiler
end Formalization
