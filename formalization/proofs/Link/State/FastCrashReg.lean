import proofs.generated.Link.RegisterTemplate.SecondFact
import proofs.Total.RegFastRet

/-!
# The failure of `+register-template`: where the model is `none`, the Nock crashes

The links of table `RegisterTemplate` (`proofs/generated/Link/RegisterTemplate/SecondFact.lean`) are one-way: where `Total.registerTemplateN` returns,
`+mink` on the Nock of the pill returns its value.  `PokeCrashes.fastCrash` needs the other half at the roll of a
`%fast` poke: where the model is `none`, the Nock does not return.  The first fact of the table is an EQUATION
(`minkR .. = nommG .. nomm`), so the crash is read off the nomm: the calls that must first return are rewritten by
their one-way links (`+has:ju`, `+put:ju`, `+all:ca`, `+index-arms`, the normalizing trap on the parts that
normalize), and the test that fires is `[0 0]`, a `[%2 trace]` of `+mink`.

The checks of the Hoon (`desk/lib/nock-compilation.hoon` 1202..1231), each beside the model's `none`:

* (R1) `?>  ?=(^ tem)`: `tem = Sock.void`.
* (R2) the normalizing trap, `[-.cape.s -.data.s]` at a cell cape over an atom datum, under `~+` (row 6 of the
  table is the body under the hint): `Bake.normCD c d = none`.  **`normTrap_crash`**, by induction on the cape.
* (R3) `?>  &(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))` after `has:ju` answered `|` and `hed:so` (inlined
  in the nomm): `So.hed` of the normalized template is not `Sock.mk bc (cell)` with `Ca.all bc`.
* (R4) `?>  (all:ca cape.tem)` at a root path `[* ~]`, after `put:ju` on `core` and `+index-arms`: `isRootPax pax`
  and `!Ca.all nc` in `Total.regPut`.

The model's other `none`s (`juHasF`, `juPutF`, `indexArms` on a noun that is not a jug) do not occur at
registrations with `Total.RGN` (`juHas_ret`, `juPut_spec`, `indexArms_spec`, `regPut_ret` of
`proofs/Total/RegFastRet.lean`): `RGN reg` is the one hypothesis on the registrations, and without it the
statement is false, by reading (the Hoon's `get:by` returns on `[[p q] 5]` at the key `p`, where `getF` is `none`).

**`registerTemplate_crash`**: all four in one statement, `Total.registerTemplateN pax tem (A 0) reg = none →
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

open Nock SkaModel SkaModel.Comp Compiler Link Link.Gen.RegisterTemplate Hoon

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
  formula6_fold, formula3_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Regs.toNoun_mk, formula4,
  formula5, juHas_link_s, juPut_link_s, caAll_link_yes, caAll_link_no, caAll_link_cell, Total.isRootPax, formula7, caAll_link, slotLit])

/-- **THE FAILURE OF `+register-template`**: on the gate with the sample `[pax tem ~ reg]`, at registrations with
`RGN`, where the model `Total.registerTemplateN` is `none`, `+mink` on the Nock of the pill answers the crash
`[%2 trace]`: one of the three `?>` fires ((R1), (R3), (R4)) or the normalizing trap crashes ((R2)). -/
theorem registerTemplate_crash (lib : Lib) {ctx : Noun} (hctx : fits store register_template_context ctx) (pax : Noun)
    (tem : Sock) (reg : Total.Regs) (hl2 : slot? 8191 ctx = some Pill.layer2) (hlib : slot? 7 ctx = some Pill.lib)
    (hR : Total.RGN reg) (hn : Total.registerTemplateN pax tem (A 0) reg = none) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula3 (C (C pax (C tem.toNoun (C (A 0) reg.toNoun))) ctx)) formula3 = some (Tone.two tr) := by
  have hidx := fun (batt pax arms r : Noun) (e : Total.indexArms batt pax arms = some r) (gul : Noun) (tr : Trace) =>
    «s8/index-arms».link lib (ctx := ctx) (by prove_fits) batt pax arms hl2 r e gul tr
  obtain ⟨y15, hy15, hd15⟩ := slot_some_of_fits (mkStore_ok _) (ax := 15) (by rfl) (by rfl) hctx
  have hd15t : fits store register_template_trap_context y15 := le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) hd15
  have hf := formula1_fold
  simp only [formula0_fold] at hf
  obtain ⟨ro, co, ba, ar, nw⟩ := reg
  rw [register_template_runs_nomm lib _ _ (by prove_fits)]
  cases tem with
  | void => rt_run
  | mk c d =>
    cases hnc : Bake.normCD c d with
    | none =>
      have hcr := normTrap_crash lib hd15t c d hnc
      rt_run
    | some n =>
      obtain ⟨nc, nd⟩ := n
      have hnt := fun gul tr => «s8/register-template/$/^0».link lib (ctx := y15) (Sock.mk c d) (Sock.mk nc nd) _
        hd15t (by rw [normTrap_mk, hnc]; rfl) rfl gul tr
      simp only [Sock.toNoun_mk] at hnt
      obtain ⟨has, hhas⟩ := Total.juHas_ret hR.core pax (C nc.toNoun nd)
      have hreg : Total.regTem pax nc nd (A 0) ⟨ro, co, ba, ar, nw⟩ = none := by
        simpa [Total.registerTemplateN, hnc] using hn
      cases has with
      | true => simp [Total.regTem, hhas] at hreg
      | false =>
        simp only [Total.regTem, hhas, Option.bind_some, Bool.false_eq_true, if_false] at hreg
        obtain ⟨core, hcore, -, -⟩ := Total.juPut_spec hR.core pax (C nc.toNoun nd)
        dsimp only at hhas hcore
        cases nc with
        | no => simp only [Cape.toNoun] at hhas hcore hnt; rt_run
        | yes =>
          cases nd with
          | atom a => simp only [Cape.toNoun] at hhas hcore hnt; rt_run
          | cell h t =>
            cases h with
            | atom b => simp only [Cape.toNoun] at hhas hcore hnt; rt_run
            | cell bh bt =>
              exfalso
              obtain ⟨r, hr⟩ := Total.regPut_ret hR pax bh bt (A 0) (C (C bh bt) t) Cape.yes (fun _ => rfl)
              simp [So.hed, Ca.all, hr] at hreg
        | cell ch ct =>
          cases nd with
          | atom a => simp only [Cape.toNoun] at hhas hcore hnt; rt_run
          | cell h t =>
            cases hall : Ca.all ch with
            | false => simp only [Cape.toNoun] at hhas hcore hnt; rt_run
            | true =>
              cases h with
              | atom b => simp only [Cape.toNoun] at hhas hcore hnt; rt_run
              | cell bh bt =>
                simp only [So.hed, hall, Bool.not_true, Bool.false_eq_true, if_false] at hreg
                cases hallc : Ca.all (Cape.cell ch ct) with
                | true =>
                  exfalso
                  obtain ⟨r, hr⟩ := Total.regPut_ret hR pax bh bt (A 0) (C (C bh bt) t) (Cape.cell ch ct)
                    (fun _ => hallc)
                  rw [hr] at hreg
                  cases hreg
                | false =>
                  cases hroot : Total.isRootPax pax with
                  | false =>
                    exfalso
                    obtain ⟨r, hr⟩ := Total.regPut_ret hR pax bh bt (A 0) (C (C bh bt) t) (Cape.cell ch ct)
                      (fun h => by rw [hroot] at h; cases h)
                    rw [hr] at hreg
                    cases hreg
                  | true =>
                    obtain ⟨arms, ha, -⟩ := Total.indexArms_spec pax bh bt hR.arms
                    have hi := hidx _ _ _ _ ha
                    cases pax with
                    | atom v => simp [Total.isRootPax] at hroot
                    | cell p q =>
                      cases q with
                      | cell q1 q2 => simp [Total.isRootPax] at hroot
                      | atom v =>
                        cases v with
                        | succ v => simp [Total.isRootPax] at hroot
                        | zero => simp only [Cape.toNoun] at hhas hcore hnt; rt_run

end FastC
end Compiler
end Formalization
