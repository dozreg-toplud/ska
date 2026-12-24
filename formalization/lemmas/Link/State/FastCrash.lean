import lemmas.Link.State.FastMold
import lemmas.Link.State.FastCrashReg
import lemmas.Compiler.FastCrashRun
import lemmas.Ska.MinkCrash
import lemmas.Total.StrClosedTop

/-!
# `FastRest` is a theorem: `PokeOwed` is proved (track RT, run one, 2026-12-23)

`Top.FastRest` (`lemmas/Link/State/FastMold.lean`, track CC): on a WELL SHAPED list on which the model's roll is
`none`, the Nock of the pill's `+poke` does not return.  With CC's `fastCrash_of_rest` this is the one field of
`Top.PokeOwed`.

The pieces:

* `Compiler.FastC.registerTemplate_crash` (`FastCrashReg.lean`): where `Total.registerTemplateN` is `none` at
  registrations with `RGN`, `+mink` on the Nock of `+register-template` answers a crash: (R1) `?>  ?=(^ tem)`,
  (R2) the normalizing trap, (R3) the `?>` on the battery, (R4) `?>  (all:ca cape.tem)` at a root path.
* `Compiler.FastC.pokeN_fast_none` (`lemmas/Compiler/FastCrashRun.lean`): the `%fast` branch does not return
  where the fold of the step gate's Nock over the list is `none`.
* here: the context of the gate of `+register-template` is the pill's core `ana`, which fits the bell of table
  `RegT` (`den_ana`); the step gate's Nock on an element is the model where the model returns (`stepN_some`: the
  one-way link `Link.Gen.RegT.«s8/register-template».l2`) and `none` where the model is `none` (`stepN_none`:
  `registerTemplate_crash` and the crash form `nock_none_of_minkR_two` of track CC); the induction on
  `Compiler.FastM.FailsAt` (`fold_fails`), which carries `Total.RGN` along the roll (`registerTemplateN_keep`: the
  paths are cells) from its start (`rgn_fastReg0`: the invariant, or `rgN_empty` on a reset).

**`fastRest : Top.FastRest`**, **`pokeOwed : Top.PokeOwed`**, and the top without `PokeOwed`:
**`fullTopF : WalkPreRest → WalkPreNRest → PokeLink → Ska.Full`**.

**THE TOP SINCE 2026-12-24: `fullTopV : PokeLink → Ska.Full`**: `fullTopF` at the two premises of the walk, which
are theorems (`Total.walkPreRest`, `Total.walkPreNRest`, `lemmas/Total/WalkPreNRest.lean`: the view pass of the
walk's law, track V).  One hypothesis is left, the link of `+poke`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Compiler
namespace FastC

open Nock Pill Hoon SkaModel Formalization.SkaModel.Total Formalization.Link
open Formalization.Compiler.FastM (fastShape FailsAt fastRoll_failsAt fastShape_atom fastShape_cell)

/-! ## The gate of `+register-template` in the pill -/

/-- The battery of the gate of `+register-template` is the formula of row 3 of table `RegT`. -/
theorem rtBat_fol3 : rtBat = Gen.RegT.fol3 := by kernel_rfl

/-- What the bell of `s8/register-template/$` knows of the context of its gate is `k181` of table `RegT`. -/
theorem rt_ctxK_eq : Gen.RegT.register_template_ctxK = Gen.RegT.k181 := by kernel_rfl

/-- **The pill's core `ana` fits the bell of `+register-template`.** -/
theorem den_ana : den Gen.RegT.st Gen.RegT.register_template_ctxK ana := by
  rw [rt_ctxK_eq]
  den_fitH

theorem ana_layer2 : slot? 8191 ana = some Pill.layer2 := by kernel_rfl
theorem ana_lib : slot? 7 ana = some Pill.lib := by kernel_rfl

/-! ## The step gate on an element -/

/-- **Where the model registers, the step gate's Nock returns the model's registrations** (the one-way link of
`+register-template`). -/
theorem stepN_some {pax tem : Noun} {k : Sock} {reg reg' : Regs} (hk : sockOfNoun? tem = some k)
    (h : registerTemplateN pax k (A 0) reg = some reg') : stepN (C pax tem) reg.toNoun = some reg'.toNoun := by
  have e : k.toNoun = tem := FastM.sockOfNoun?_some hk
  have hm := Gen.RegT.«s8/register-template».l2 (SkaModel.Glue.libP) den_ana pax k (A 0) reg ana_layer2 ana_lib
    reg' h (A 0) []
  rw [e] at hm
  show nock (C rtBat (C (C pax (C tem (C (A 0) reg.toNoun))) ana)) rtBat = some reg'.toNoun
  rw [rtBat_fol3]
  exact nock_of_minkR hm

/-- **Where the model's registration is `none`, at registrations with `RGN`, the step gate's Nock does not
return** (`registerTemplate_crash` and the crash form). -/
theorem stepN_none {pax tem : Noun} {k : Sock} {reg : Regs} (hR : RGN reg) (hk : sockOfNoun? tem = some k)
    (h : registerTemplateN pax k (A 0) reg = none) : stepN (C pax tem) reg.toNoun = none := by
  have e : k.toNoun = tem := FastM.sockOfNoun?_some hk
  have hm := registerTemplate_crash (SkaModel.Glue.libP) den_ana pax k reg ana_layer2 ana_lib hR h (A 0) []
  rw [e] at hm
  show nock (C rtBat (C (C pax (C tem (C (A 0) reg.toNoun))) ana)) rtBat = none
  rw [rtBat_fol3]
  exact nock_none_of_minkR_two hm

/-! ## The roll -/

/-- A well shaped list is the noun of a list. -/
theorem fastShape_list : ∀ p : Noun, fastShape p = true → ∃ l, p = listN l
  | Noun.atom v, h => by
    simp only [fastShape_atom, beq_iff_eq] at h
    subst h
    exact ⟨[], rfl⟩
  | Noun.cell x t, h => by
    simp only [fastShape_cell, Bool.and_eq_true] at h
    obtain ⟨l, rfl⟩ := fastShape_list t h.2
    exact ⟨x :: l, rfl⟩

/-- **Where the model's roll fails at an element, the fold of the step gate's Nock is `none`**, from registrations
with `RGN`: the elements before the failing one register (the link), `RGN` is kept (the paths are cells), and at
the failing one the gate's Nock does not return. -/
theorem fold_fails {p : Noun} {reg : Regs} (h : FailsAt p reg) : RGN reg →
    ∃ l, p = listN l ∧ l.foldlM (fun acc x => stepN x acc) reg.toNoun = none := by
  induction h with
  | @here pax tem rest reg k hl hk hn hrest =>
    intro hR
    obtain ⟨l, rfl⟩ := fastShape_list rest hrest
    refine ⟨C pax tem :: l, rfl, ?_⟩
    rw [List.foldlM_cons, stepN_none hR hk hn]
    rfl
  | @there pax tem rest reg reg' k hl hk hs _ ih =>
    intro hR
    obtain ⟨l, rfl, hf⟩ := ih (registerTemplateN_keep hR (isLest_cell hl) hs)
    refine ⟨C pax tem :: l, rfl, ?_⟩
    rw [List.foldlM_cons, stepN_some hk hs]
    exact hf

end FastC
end Compiler

namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Total Formalization.Compiler Formalization.Pill
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Hoon Formalization.SkaModel.Comp
open Formalization.Compiler.FastM (fastRoll_failsAt)
open Formalization.Compiler.FastC
open Formalization.SkaModel.Glue (libP)

/-- The library of the section is the pill's, in this file only (as in `FastMold.lean`). -/
local instance libAtRT : LibAt libP := ⟨⟩

/-- The library under the pill's core is the core of the validating arms. -/
theorem corLib_vcore : corLib = vcore := by kernel_rfl

/-- **The registrations that the roll starts from have `RGN`**: `*regs` on a reset, else the registrations of a
state with the invariant, `new` emptied. -/
theorem rgn_fastReg0 {st : SX} (hI : InvP st) (r : Bool) : RGN (fastReg0 st r) := by
  have hX := (hI.1.1.at (A 0)).n.inv.inv.inv
  unfold fastReg0
  cases r with
  | true => exact rgN_empty (A 0)
  | false => exact regsOK_N.fresh _ hX.scan.rg

/-- **`FastRest`: THE REST OF `fastCrash` IS A THEOREM.**  On a well shaped list on which the model's roll is
`none`, the Nock of the pill's `+poke` does not return. -/
theorem fastRest : FastRest := by
  intro cr st r p hc hd hI hs hroll
  obtain ⟨l, rfl, hf⟩ := fold_fails (fastRoll_failsAt p (fastReg0 st r) hs hroll) (rgn_fastReg0 hI r)
  obtain ⟨-, b2, b6, lib, pend, hj, rfl⟩ := shape_of_decX hd
  obtain ⟨rfl, rfl, rfl⟩ := core_of_reach hc.2.2 rfl
  have hreg : (fastReg0 st r).toNoun = reg0N r st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms := by
    unfold fastReg0 reg0N
    cases r <;> rfl
  rw [hreg] at hf
  show pokeN (C corB2 (C corB6 (C (C (A 0) (C (C (C _ (C _ (C _ (C _ (C _ _))))) _) (C (A 0) _))) corLib))) _ = none
  rw [corLib_vcore]
  exact pokeN_fast_none r l _ _ _ _ _ _ _ _ _ _ _ (by rw [← corLib_vcore, cor_parts]; rfl) hs hf

/-- **`PokeOwed` IS PROVED**: its one field, `fastCrash`, from the mold's refusal (track CC) and `fastRest`. -/
theorem pokeOwed : PokeOwed := ⟨fastCrash_of_rest fastRest⟩

/-- **`Ska.Full` from the link of `+poke` and the walk's two premises**: `fullTopS` with `PokeOwed` proved. -/
theorem fullTopF (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) : Ska.Full :=
  fullTopS hW hWN hL pokeOwed

/-- **THE TOP: `Ska.Full` from the link of `+poke` alone.**  `fullTopF` with the walk's two premises proved
(`Total.walkPreRest`, `Total.walkPreNRest`). -/
theorem fullTopV (hL : PokeLink) : Ska.Full :=
  fullTopF (Total.walkPreRest) (Total.walkPreNRest) hL

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.fastRest
#check @Formalization.SkaModel.Top.pokeOwed
#check @Formalization.SkaModel.Top.fullTopF
#check @Formalization.SkaModel.Top.fullTopV
#print axioms Formalization.Compiler.FastC.den_ana
#print axioms Formalization.Compiler.FastC.stepN_some
#print axioms Formalization.Compiler.FastC.stepN_none
#print axioms Formalization.Compiler.FastC.fold_fails
#print axioms Formalization.SkaModel.Top.fastRest
#print axioms Formalization.SkaModel.Top.pokeOwed
#print axioms Formalization.SkaModel.Top.fullTopF
#print axioms Formalization.SkaModel.Top.fullTopV
