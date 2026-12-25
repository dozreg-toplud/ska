import proofs.Link.Optimizer.OptPassesEq
import proofs.Link.Poke.GateLink
import proofs.Link.Poke.OptimizeLink
import proofs.generated.Link.OptimizeOnce.SecondFact
import proofs.generated.Link.Optimize.SecondFact
import proofs.generated.Link.Alias.SecondFact
import proofs.generated.Link.RemoveDeadCode.SecondFact
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact
import proofs.generated.Link.TrimTraceHints.SecondFact
import proofs.generated.Link.SwitchChains.SecondFact

/-!
# The link of `+optimize`: the Nock of the pill's arm computes `Total.optimizeH`

`OptimizeLink` (`proofs/Link/Poke/GateLink.lean`) asks that the arm `+optimize` of the pill's core `optimizeContext`,
run on the noun of a straight, returns the noun of what the model `optArm passesH` returns.
`proofs/Link/Poke/OptimizeLink.lean` reduces it to `OptimizeLinkOnValidInput`: the same against the model
function `Total.optimizeH fuel sfuel`, asked of a straight with the input invariant of `+optimize`.  This file
proves that statement from the links of the five optimizer arms that `+optimize-once` and `+optimize` call:

* **`optimize_core_of`**: `+optimize` of the pill is `optimizeH` on a straight whose blocks have no `%lti`, with
  any library `lib`, from the links `h_mid`, `h_ali`, `h_tri`, `h_dea`, `h_swi` of the five arms;
* `middle_core`, `alias_core`, `trim_core`, `dead_core`, `switch_core`: the five links at the pill's core
  (`+remove-empty-middle`, `+alias`, `+trim-trace-hints`, `+remove-dead-code`, `+switch-chains`), each a
  generated theorem of its table (`RemoveEmptyMiddle`, `Alias`, `TrimTraceHints`, `RemoveDeadCode`, `SwitchChains` under
  `proofs/generated/Link/`);
* **`optimizeLinkOnValidInput`**: `OptimizeLinkOnValidInput`, with no premise;
* **`optimizeLink`**: `OptimizeLink`, with no premise.  The final theorem uses it.

What `optimize_core_of` proves by itself: the model side (`optimizeG_passes`: the composition of the five model
functions of the links is `optimizeH` on blocks with no `%lti`), the rows of `+optimize-once` and `+optimize`
(tables `OptimizeOnce`, `Optimize`, with `+bb-topo`, `+rev-cfg`, `+remove-hops`, `+remove-useless-branching` inside),
their context facts at `optimizeContext`, and the equation of the arm's body `optFol` with the formula of the bell.

**No row number is written in this file.**  A generated table names a formula by the number of its row
(`Gen.Alias.formula21`, say), and one formula has a different number in each table that holds it: the formula of `+alias`
is one row of table `Alias` and another row of table `OptimizeOnce`, where it is a callee.  The numbers move whenever
the pill is rebuilt.  So each formula is named here by the row of its arm in the arm's own table
(`Gen.Alias.«s5/alias/$».row`, a generated name that does not move), the generated theorem `alias_formula` turns that
name into the number of the table, and `at_same` carries a link from one name of a formula to another, with the
second name found by Lean from the statement that is asked for and the equality of the two nouns checked by the
kernel (`kernel_rfl`).
-/

namespace Formalization
namespace Link
namespace Gate

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-! ## The formulas of the five arms, each named by the row of its arm in the arm's own table -/

/-- The formula of the bell `s5/remove-empty-middle/$`. -/
noncomputable abbrev midFol : Noun := Gen.RemoveEmptyMiddle.store.env Gen.RemoveEmptyMiddle.«s5/remove-empty-middle/$».row.f
/-- The formula of the bell `s5/alias/$`. -/
noncomputable abbrev aliFol : Noun := Gen.Alias.store.env Gen.Alias.«s5/alias/$».row.f
/-- The formula of the bell `s5/trim-trace-hints/$`. -/
noncomputable abbrev triFol : Noun := Gen.TrimTraceHints.store.env Gen.TrimTraceHints.«s5/trim-trace-hints/$».row.f
/-- The formula of the bell `s5/remove-dead-code/$`. -/
noncomputable abbrev deaFol : Noun := Gen.RemoveDeadCode.store.env Gen.RemoveDeadCode.«s5/remove-dead-code/$».row.f
/-- The formula of the bell `s5/switch-chains/$`. -/
noncomputable abbrev swiFol : Noun := Gen.SwitchChains.store.env Gen.SwitchChains.«s5/switch-chains/$».row.f
/-- The formula of the bell `s5/optimize-once/$`. -/
noncomputable abbrev oncFol : Noun := Gen.OptimizeOnce.store.env Gen.OptimizeOnce.«s5/optimize-once/$».row.f

/-- **A fact about a formula holds of every other name of the same noun.**  Used with `e := by kernel_rfl` and `G`
left to Lean: where the link of a caller's table asks for the link of a callee at the row number that the callee
has in the caller's table, `G` is that row, read from the statement asked for, and it is never written here. -/
theorem at_same (P : Noun → Prop) {F G : Noun} (e : F = G) (h : P F) : P G := e ▸ h

/-! ## The context of the optimizer's gates is the pill's core `optimizeContext` -/

set_option maxRecDepth 100000 in
/-- What the bell of `+optimize` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_optimize_fits : fits Gen.Optimize.store Gen.Optimize.optimize_context optimizeContext := by unfold optimizeContext; prove_fits

set_option maxRecDepth 100000 in
/-- What the bell of `+optimize-once` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_once_fits : fits Gen.OptimizeOnce.store Gen.OptimizeOnce.optimize_once_context optimizeContext := by unfold optimizeContext; prove_fits

/-- Layer two of the standard library under `optimizeContext`. -/
theorem optimizeContext_layer2 : slot? 131071 optimizeContext = some Pill.layer2 := by unfold optimizeContext; kernel_rfl

/-- The body of the arm `+optimize` under its `%fast` hint is the formula of the bell `s5/optimize/$`. -/
theorem optFol_fol : optFol = Gen.Optimize.store.env Gen.Optimize.«s5/optimize/$».row.f := by
  unfold optFol fastBody optA optimizeContext; kernel_rfl

/-! ## The link -/

/-- **`+optimize` of the pill is `Total.optimizeH`**, from the links of the five arms at the pill's core, each on
the function its owner linked it to.  The model side is proved (`optimizeG_passes`). -/
theorem optimize_core_of (lib : Lib) (fuel sfuel : Nat) (s out : Straight (TreapMap Hoon.mugF))
    (h_mid : ∀ (b : BlM) (r : Bool × BlM), removeEmptyMiddleL fuel b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C midFol (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) midFol =
        some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))))
    (h_ali : ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat) (r : Bool × BlM), aliasL k b rev topo = some r →
      ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C aliFol (C (C (A k) (C (HoonMap.toNoun Blob.toNoun b)
        (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) optimizeContext)) aliFol =
        some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))))
    (h_tri : ∀ (b : BlM) (topo : List Nat) (rev : RevM) (r : BlM), trimGuardT b topo rev = some r →
      ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C triFol (C (C (HoonMap.toNoun Blob.toNoun b)
        (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) optimizeContext)) triFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (h_dea : ∀ (b : BlM) (l : List Nat) (r : BlM), removeDeadCodeC b l = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C deaFol (C (C (HoonMap.toNoun Blob.toNoun b) (listNoun A l)) optimizeContext)) deaFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (h_swi : ∀ (b : BlM) (r : BlM), switchChainsC sfuel b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C swiFol (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) swiFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (hb : Opt.NoLti s.blocks) (h : Total.optimizeH fuel sfuel s = some out) :
    nock (C optFol (C (Straight.toNoun s) optimizeContext)) optFol = some (Straight.toNoun out) := by
  rw [← optimizeG_passes fuel sfuel s hb] at h
  -- the link of `+optimize-once` at the row of its own table; its four callees are asked for at the rows that
  -- table `OptimizeOnce` gives them, and `at_same` reads each row from the goal
  have h_onc : ∀ (s : Straight (TreapMap Hoon.mugF)) (r : Bool × Straight (TreapMap Hoon.mugF)),
      optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel s = some r →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C oncFol (C s.toNoun optimizeContext)) oncFol =
        some (Tone.zero (C (flag r.1) r.2.toNoun)) := by
    intro s r hr gul tr
    rw [show oncFol = _ from Gen.OptimizeOnce.optimize_once_formula]
    refine Gen.OptimizeOnce.«s5/optimize-once».link lib optimizeContext_once_fits _ _ _ _ fuel s optimizeContext_layer2
      ?_ ?_ ?_ ?_ r hr gul tr
    · exact at_same (fun F => ∀ (b : BlM) (r : Bool × BlM), removeEmptyMiddleL fuel b = some r →
        ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C F (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) F =
          some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2)))) (by kernel_rfl) h_mid
    · exact at_same (fun F => ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat) (r : Bool × BlM),
        aliasL k b rev topo = some r → ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C F (C (C (A k) (C (HoonMap.toNoun Blob.toNoun b)
          (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) optimizeContext)) F =
          some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2)))) (by kernel_rfl) h_ali
    · exact at_same (fun F => ∀ (b : BlM) (topo : List Nat) (rev : RevM) (r : BlM), trimGuardT b topo rev = some r →
        ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C F (C (C (HoonMap.toNoun Blob.toNoun b)
          (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) optimizeContext)) F =
          some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) (by kernel_rfl) h_tri
    · exact at_same (fun F => ∀ (b : BlM) (l : List Nat) (r : BlM), removeDeadCodeC b l = some r →
        ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C F (C (C (HoonMap.toNoun Blob.toNoun b) (listNoun A l)) optimizeContext)) F =
          some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) (by kernel_rfl) h_dea
  -- the link of `+optimize`; `+optimize-once` and `+switch-chains` are asked for at the rows of table `Optimize`
  rw [optFol_fol, Gen.Optimize.optimize_formula]
  refine nock_of_minkR
    (Gen.Optimize.«s5/optimize».link lib optimizeContext_optimize_fits _ _ fuel s ?_ ?_ out h (A 0) [])
  · exact at_same (fun F => ∀ (s : Straight (TreapMap Hoon.mugF)) (r : Bool × Straight (TreapMap Hoon.mugF)),
      optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel s = some r →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C F (C s.toNoun optimizeContext)) F =
        some (Tone.zero (C (flag r.1) r.2.toNoun))) (by kernel_rfl) h_onc
  · exact at_same (fun F => ∀ (b : BlM) (r : BlM), switchChainsC sfuel b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C F (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) F =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) (by kernel_rfl) h_swi

/-! ## The links of the arms that are theorems at the pill's core

One block per arm whose table is in the tree: the context fact at `optimizeContext`, and the link in the text of the
premise of `optimize_core_of`.  The generated link is stated at the row number of the arm in its own table, and the
generated theorem `NAME_formula` says that this row is the formula named here. -/

set_option maxRecDepth 100000 in
/-- What the bell of `+alias` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_alias_fits : fits Gen.Alias.store Gen.Alias.alias_context optimizeContext := by unfold optimizeContext; prove_fits

/-- **The link of `+alias` at the pill's core** (row `Alias`): the premise `h_ali`. -/
theorem alias_core (lib : Lib) (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat) (r : Bool × BlM)
    (hr : aliasL k b rev topo = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C aliFol (C (C (A k) (C (HoonMap.toNoun Blob.toNoun b)
      (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) optimizeContext)) aliFol =
      some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  rw [show aliFol = _ from Gen.Alias.alias_formula]
  exact Gen.Alias.«s5/alias».link lib optimizeContext_alias_fits k b rev topo optimizeContext_layer2 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+remove-dead-code` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_dead_fits : fits Gen.RemoveDeadCode.store Gen.RemoveDeadCode.remove_dead_code_context optimizeContext := by unfold optimizeContext; prove_fits

/-- **The link of `+remove-dead-code` at the pill's core** (row `RemoveDeadCode`): the premise `h_dea`. -/
theorem dead_core (lib : Lib) (b : BlM) (l : List Nat) (r : BlM) (hr : removeDeadCodeC b l = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C deaFol (C (C (HoonMap.toNoun Blob.toNoun b) (listNoun A l)) optimizeContext)) deaFol =
      some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  rw [show deaFol = _ from Gen.RemoveDeadCode.remove_dead_code_formula]
  exact Gen.RemoveDeadCode.«s5/remove-dead-code».link lib optimizeContext_dead_fits b l optimizeContext_layer2 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+remove-empty-middle` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_middle_fits : fits Gen.RemoveEmptyMiddle.store Gen.RemoveEmptyMiddle.remove_empty_middle_context optimizeContext := by unfold optimizeContext; prove_fits

/-- **The link of `+remove-empty-middle` at the pill's core** (row `RemoveEmptyMiddle`): the premise `h_mid`. -/
theorem middle_core (lib : Lib) (fuel : Nat) (b : BlM) (r : Bool × BlM) (hr : removeEmptyMiddleL fuel b = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C midFol (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) midFol =
      some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  rw [show midFol = _ from Gen.RemoveEmptyMiddle.remove_empty_middle_formula]
  exact Gen.RemoveEmptyMiddle.«s5/remove-empty-middle».link lib optimizeContext_middle_fits fuel b optimizeContext_layer2 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+trim-trace-hints` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_trim_fits : fits Gen.TrimTraceHints.store Gen.TrimTraceHints.trim_trace_hints_context optimizeContext := by unfold optimizeContext; prove_fits

/-- Layer one of the standard library under `optimizeContext`. -/
theorem optimizeContext_layer1 : slot? 262143 optimizeContext = some Pill.layer1 := by unfold optimizeContext; kernel_rfl

/-- **The link of `+trim-trace-hints` at the pill's core** (term, row `TrimTraceHints`): the premise `h_tri`. -/
theorem trim_core (lib : Lib) (b : BlM) (topo : List Nat) (rev : RevM) (r : BlM)
    (hr : trimGuardT b topo rev = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C triFol (C (C (HoonMap.toNoun Blob.toNoun b)
      (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) optimizeContext)) triFol =
      some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  rw [show triFol = _ from Gen.TrimTraceHints.trim_trace_hints_formula]
  exact Gen.TrimTraceHints.«s5/trim-trace-hints».link lib optimizeContext_trim_fits b topo rev optimizeContext_layer2 optimizeContext_layer1 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+switch-chains` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_switch_fits : fits Gen.SwitchChains.store Gen.SwitchChains.switch_chains_context optimizeContext := by unfold optimizeContext; prove_fits

/-- **The link of `+switch-chains` at the pill's core** (row `SwitchChains`): the premise
`h_swi`. -/
theorem switch_core (lib : Lib) (sfuel : Nat) (b : BlM) (r : BlM) (hr : switchChainsC sfuel b = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C swiFol (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) swiFol =
      some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  rw [show swiFol = _ from Gen.SwitchChains.switch_chains_formula]
  exact Gen.SwitchChains.«s5/switch-chains».link lib optimizeContext_switch_fits sfuel b optimizeContext_layer2 optimizeContext_layer1 r hr gul tr

/-- **`OptimizeLinkOnValidInput`** (the link of `+optimize` asked only of a straight with `Total.OptOK`),
with no premise: `optimize_core_of` at the pill's library `libP` and the links of the five arms at the pill's
core.  A straight with `OptOK` has no `%lti` in its blocks (`Fast.noLti_of_ok`). -/
theorem _root_.Formalization.Link.optimizeLinkOnValidInput : OptimizeLinkOnValidInput :=
  fun fuel sfuel s out hok h =>
    let lib := Formalization.SkaModel.Glue.libP
    optimize_core_of lib fuel sfuel s out (middle_core lib fuel) (alias_core lib) (trim_core lib)
      (dead_core lib) (switch_core lib sfuel) (Fast.noLti_of_ok hok) h

/-- **The link of `+optimize`** as the gate of `+poke` needs it, with no premise. -/
theorem _root_.Formalization.Link.optimizeLink : OptimizeLink := optimizeLink_of_valid_input optimizeLinkOnValidInput

end Gate
end Link
end Formalization
