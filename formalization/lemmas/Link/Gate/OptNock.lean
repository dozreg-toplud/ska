import lemmas.Link.Mold.OptPassesEq
import lemmas.Link.Gate.GateLink
import lemmas.Link.Fast.OptL
import lemmas.Link.Gen.OptOnce.L2
import lemmas.Link.Gen.Optimize.L2
import lemmas.Link.Gen.Alias.L2
import lemmas.Link.Gen.OptDead.L2
import lemmas.Link.Gen.Middle.L2
import lemmas.Link.Gen.Trim.L2
import lemmas.Link.Gen.Switch.L2

/-!
# The Nock half of `Gate.OptL`: `+optimize` of the pill is `Total.optimizeH` (track OPB)

`Gate.OptL` asks that the arm `+optimize` of the pill's core `optK`, run on the noun of a straight, returns the
noun of what the driver's model `optArm passesH` returns.  Track FAST reduced it to the text `Fast.OptCoreL`
(`Fast.optL : OptCoreL → Gate.OptL`): the same on `Total.optimizeH fuel sfuel`, for a straight whose blocks have no
`%lti`.  This file gives that text from the links of the five optimizer arms that `+optimize-once` and `+optimize`
call, each in the text of helper k23's entry (`tools/linkgen/spec-k23.txt`) at the context `optK`:

* **`optimize_core_of`**: with any `lib`, from `h_mid`, `h_ali`, `h_tri`, `h_dea`, `h_swi`;
* **`optCoreL_of`**: `Fast.OptCoreL`, with no premise: the five are theorems at the pill's core (`+alias`,
  `alias_core`; `+remove-dead-code`, `dead_core`; `+remove-empty-middle`, `middle_core`; `+trim-trace-hints`,
  `trim_core`; `+switch-chains`, `switch_core`), used at the pill's `lib` (`SkaModel.Glue.libP`);
* **`optCoreOK_of`**: `Fast.OptCoreOK`, the text the top asks for, with no premise.

What `optimize_core_of` pays by itself: the model side (`optimizeG_passes`: the glue at the five functions of the
links IS `optimizeH` on blocks with no `%lti`), the rows of `+optimize-once` and `+optimize` (tables `OptOnce`,
`Optimize`, with `+bb-topo`, `+rev-cfg`, `+remove-hops`, `+remove-useless-branching` inside), their context
facts at `optK`, and the equation of the arm's body `optFol` with the formula of the bell.

The five premises of `optimize_core_of` are the links of the arms, not assumptions about the compiler: each is a
theorem below, from its committed table (`+remove-dead-code`: track OPB's row `OptDead`; `+remove-empty-middle`:
helper k27's row `Middle`; `+alias`: track L2M's row `Alias`; `+switch-chains`: the row `Switch` of track L2M and
helper k31; `+trim-trace-hints`: track TRM's row `Trim`).
-/

namespace Formalization
namespace Link
namespace Gate

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-! ## The formulas of the five arms, as the tables of the callers name them -/

/-- The formula of the bell `s5/remove-empty-middle/$`. -/
abbrev midFol : Noun := Gen.OptOnce.fol15
/-- The formula of the bell `s5/alias/$`. -/
abbrev aliFol : Noun := Gen.OptOnce.fol19
/-- The formula of the bell `s5/trim-trace-hints/$`. -/
abbrev triFol : Noun := Gen.OptOnce.fol21
/-- The formula of the bell `s5/remove-dead-code/$`. -/
abbrev deaFol : Noun := Gen.OptOnce.fol18
/-- The formula of the bell `s5/switch-chains/$`. -/
abbrev swiFol : Noun := Gen.Optimize.fol3

/-! ## The context of the optimizer's gates is the pill's core `optK` -/

set_option maxRecDepth 100000 in
/-- What the bell of `+optimize` knows of its context holds at `optK`. -/
theorem optK_optimize_den : den Gen.Optimize.st Gen.Optimize.optimize_ctxK optK := by unfold optK; den_fit

set_option maxRecDepth 100000 in
/-- What the bell of `+optimize-once` knows of its context holds at `optK`. -/
theorem optK_once_den : den Gen.OptOnce.st Gen.OptOnce.optimize_once_ctxK optK := by unfold optK; den_fit

/-- Layer two of the standard library under `optK`. -/
theorem optK_l2 : slot? 131071 optK = some Pill.layer2 := by unfold optK; kernel_rfl

/-- The body of the arm `+optimize` under its `%fast` hint is the formula of the bell `s5/optimize/$`. -/
theorem optFol_fol : optFol = Gen.Optimize.fol1 := by unfold optFol fastBody optA optK; kernel_rfl

/-- The formula of `+optimize-once`, as the two tables name it. -/
theorem once_fol : Gen.Optimize.fol2 = Gen.OptOnce.fol13 := by kernel_rfl

/-! ## The link -/

/-- **`+optimize` of the pill is `Total.optimizeH`**, from the links of the five arms at the pill's core, each on
the function its owner linked it to.  The model side is paid (`optimizeG_passes`). -/
theorem optimize_core_of (lib : Lib) (fuel sfuel : Nat) (s out : Straight (TreapMap Hoon.mugF))
    (h_mid : ∀ (b : BlM) (r : Bool × BlM), removeEmptyMiddleL fuel b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C midFol (C (HoonMap.toNoun Blob.toNoun b) optK)) midFol =
        some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))))
    (h_ali : ∀ (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat) (r : Bool × BlM), aliasL k b rev topo = some r →
      ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C aliFol (C (C (A k) (C (HoonMap.toNoun Blob.toNoun b)
        (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) optK)) aliFol =
        some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))))
    (h_tri : ∀ (b : BlM) (topo : List Nat) (rev : RevM) (r : BlM), trimGuardT b topo rev = some r →
      ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C triFol (C (C (HoonMap.toNoun Blob.toNoun b)
        (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) optK)) triFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (h_dea : ∀ (b : BlM) (l : List Nat) (r : BlM), removeDeadCodeC b l = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C deaFol (C (C (HoonMap.toNoun Blob.toNoun b) (listNoun A l)) optK)) deaFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (h_swi : ∀ (b : BlM) (r : BlM), switchChainsC sfuel b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C swiFol (C (HoonMap.toNoun Blob.toNoun b) optK)) swiFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (hb : Opt.NoLti s.blocks) (h : Total.optimizeH fuel sfuel s = some out) :
    nock (C optFol (C (Straight.toNoun s) optK)) optFol = some (Straight.toNoun out) := by
  rw [← optimizeG_passes fuel sfuel s hb] at h
  have h_onc : ∀ (s : Straight (TreapMap Hoon.mugF)) (r : Bool × Straight (TreapMap Hoon.mugF)),
      optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel s = some r →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C Gen.Optimize.fol2 (C s.toNoun optK)) Gen.Optimize.fol2 =
        some (Tone.zero (C (flag r.1) r.2.toNoun)) := by
    intro s r hr gul tr
    rw [once_fol]
    exact Gen.OptOnce.«s5/optimize-once».l2 lib optK_once_den _ _ _ _ fuel s optK_l2 h_mid h_ali h_tri h_dea r hr
      gul tr
  have hm := Gen.Optimize.«s5/optimize».l2 lib optK_optimize_den _ _ fuel s h_onc h_swi out h (A 0) []
  rw [optFol_fol]
  exact nock_of_minkR hm

/-! ## The links of the arms that are theorems at the pill's core

One block per arm whose table is in the tree: the context fact at `optK`, the equation of the formula as the two
tables name it, and the link in the text of the premise of `optimize_core_of`. -/

set_option maxRecDepth 100000 in
/-- What the bell of `+alias` knows of its context holds at `optK`. -/
theorem optK_alias_den : den Gen.Alias.st Gen.Alias.alias_ctxK optK := by unfold optK; den_fit

/-- The formula of `+alias`, as the two tables name it. -/
theorem alias_fol : aliFol = Gen.Alias.fol21 := by kernel_rfl

/-- **The link of `+alias` at the pill's core** (track L2M's row `Alias`): the premise `h_ali`. -/
theorem alias_core (lib : Lib) (k : Nat) (b : BlM) (rev : RevM) (topo : List Nat) (r : Bool × BlM)
    (hr : aliasL k b rev topo = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C aliFol (C (C (A k) (C (HoonMap.toNoun Blob.toNoun b)
      (C (HoonMap.toNoun (listNoun A) rev) (listNoun A topo)))) optK)) aliFol =
      some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  rw [alias_fol]
  exact Gen.Alias.«s5/alias».l2 lib optK_alias_den k b rev topo optK_l2 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+remove-dead-code` knows of its context holds at `optK`. -/
theorem optK_dead_den : den Gen.OptDead.st Gen.OptDead.remove_dead_code_ctxK optK := by unfold optK; den_fit

/-- The formula of `+remove-dead-code`, as the two tables name it. -/
theorem dead_fol : deaFol = Gen.OptDead.fol4 := by kernel_rfl

/-- **The link of `+remove-dead-code` at the pill's core** (track OPB's row `OptDead`): the premise `h_dea`. -/
theorem dead_core (lib : Lib) (b : BlM) (l : List Nat) (r : BlM) (hr : removeDeadCodeC b l = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C deaFol (C (C (HoonMap.toNoun Blob.toNoun b) (listNoun A l)) optK)) deaFol =
      some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  rw [dead_fol]
  exact Gen.OptDead.«s5/remove-dead-code».l2 lib optK_dead_den b l optK_l2 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+remove-empty-middle` knows of its context holds at `optK`. -/
theorem optK_middle_den : den Gen.Middle.st Gen.Middle.remove_empty_middle_ctxK optK := by unfold optK; den_fit

/-- The formula of `+remove-empty-middle`, as the two tables name it. -/
theorem middle_fol : midFol = Gen.Middle.fol14 := by kernel_rfl

/-- **The link of `+remove-empty-middle` at the pill's core** (helper k27's row `Middle`): the premise `h_mid`. -/
theorem middle_core (lib : Lib) (fuel : Nat) (b : BlM) (r : Bool × BlM) (hr : removeEmptyMiddleL fuel b = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C midFol (C (HoonMap.toNoun Blob.toNoun b) optK)) midFol =
      some (Tone.zero (C (flag r.1) (HoonMap.toNoun Blob.toNoun r.2))) := by
  rw [middle_fol]
  exact Gen.Middle.«s5/remove-empty-middle».l2 lib optK_middle_den fuel b optK_l2 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+trim-trace-hints` knows of its context holds at `optK`. -/
theorem optK_trim_den : den Gen.Trim.st Gen.Trim.trim_trace_hints_ctxK optK := by unfold optK; den_fit

/-- Layer one of the standard library under `optK`. -/
theorem optK_l1 : slot? 262143 optK = some Pill.layer1 := by unfold optK; kernel_rfl

/-- The formula of `+trim-trace-hints`, as the two tables name it. -/
theorem trim_fol : triFol = Gen.Trim.fol16 := by kernel_rfl

/-- **The link of `+trim-trace-hints` at the pill's core** (track TRM's term, row `Trim`): the premise `h_tri`. -/
theorem trim_core (lib : Lib) (b : BlM) (topo : List Nat) (rev : RevM) (r : BlM)
    (hr : trimGuardT b topo rev = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C triFol (C (C (HoonMap.toNoun Blob.toNoun b)
      (C (listNoun A topo) (HoonMap.toNoun (listNoun A) rev))) optK)) triFol =
      some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  rw [trim_fol]
  exact Gen.Trim.«s5/trim-trace-hints».l2 lib optK_trim_den b topo rev optK_l2 optK_l1 r hr gul tr

set_option maxRecDepth 100000 in
/-- What the bell of `+switch-chains` knows of its context holds at `optK`. -/
theorem optK_switch_den : den Gen.Switch.st Gen.Switch.switch_chains_ctxK optK := by unfold optK; den_fit

/-- The formula of `+switch-chains`, as the two tables name it. -/
theorem switch_fol : swiFol = Gen.Switch.fol26 := by kernel_rfl

/-- **The link of `+switch-chains` at the pill's core** (track L2M and helper k31, row `Switch`): the premise
`h_swi`. -/
theorem switch_core (lib : Lib) (sfuel : Nat) (b : BlM) (r : BlM) (hr : switchChainsC sfuel b = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C swiFol (C (HoonMap.toNoun Blob.toNoun b) optK)) swiFol =
      some (Tone.zero (HoonMap.toNoun Blob.toNoun r)) := by
  rw [switch_fol]
  exact Gen.Switch.«s5/switch-chains».l2 lib optK_switch_den sfuel b optK_l2 optK_l1 r hr gul tr

/-- **`Fast.OptCoreL`** (`Fast.optL : OptCoreL → Gate.OptL`), with no premise: `optimize_core_of` at the pill's
`lib` and the links of the five arms at the pill's core (`middle_core`, `alias_core`, `trim_core`, `dead_core`,
`switch_core`). -/
theorem optCoreL_of : Fast.OptCoreL :=
  fun fuel sfuel s out hb h =>
    let lib := Formalization.SkaModel.Glue.libP
    optimize_core_of lib fuel sfuel s out (middle_core lib fuel) (alias_core lib) (trim_core lib)
      (dead_core lib) (switch_core lib sfuel) hb h

/-- **`Fast.OptCoreOK`** (the link of `+optimize` asked only under `Total.OptOK`, the text the top asks for), with
no premise. -/
theorem optCoreOK_of : Fast.OptCoreOK :=
  Fast.optCoreOK_of optCoreL_of

end Gate
end Link
end Formalization

#print axioms Formalization.Link.Gate.optimize_core_of
#print axioms Formalization.Link.Gate.alias_core
#print axioms Formalization.Link.Gate.dead_core
#print axioms Formalization.Link.Gate.middle_core
#print axioms Formalization.Link.Gate.trim_core
#print axioms Formalization.Link.Gate.switch_core
#print axioms Formalization.Link.Gate.optCoreL_of
#print axioms Formalization.Link.Gate.optCoreOK_of
