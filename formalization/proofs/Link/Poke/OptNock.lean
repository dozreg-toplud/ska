import proofs.generated.ArmParts.EntryAxes
import proofs.Link.Optimizer.OptPassesEq
import proofs.Link.Poke.GateLink
import proofs.Link.Poke.Opt
import proofs.generated.Link.OptimizeOnce.SecondFact
import proofs.generated.Link.Optimize.SecondFact
import proofs.generated.Link.Alias.SecondFact
import proofs.generated.Link.RemoveDeadCode.SecondFact
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact
import proofs.generated.Link.TrimTraceHints.SecondFact
import proofs.generated.Link.SwitchChains.SecondFact

/-!
# The two SSA optimizer gates

`+optimize-ssa` iterates `+optimize-once` on a raw straight. The input trimming pass can then
rewrite parameters and operands. Only `+finish-ssa` runs `+switch-chains`, on the
result of that rewrite. The two links therefore quantify over separate inputs.

One formula has a different number in each table that holds it: the formula of `+alias`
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
/-- What the bell of `+optimize-ssa` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_optimize_fits : fits Gen.Optimize.store Gen.Optimize.optimize_ssa_context optimizeContext := by unfold optimizeContext; prove_fits

set_option maxRecDepth 100000 in
/-- What the bell of `+optimize-once` knows of its context holds at `optimizeContext`. -/
theorem optimizeContext_once_fits : fits Gen.OptimizeOnce.store Gen.OptimizeOnce.optimize_once_context optimizeContext := by unfold optimizeContext; prove_fits

/-- Layer two of the standard library under `optimizeContext`. -/
theorem optimizeContext_layer2 : slot? EntryAxis.s5ToLayer2 optimizeContext = some Pill.layer2 := by unfold optimizeContext; kernel_rfl

noncomputable def loopArm := (slot? Pill.armtab.«s5/optimize-ssa».cax optimizeContext).getD (A 0)
noncomputable def loopFol := plainBody loopArm

theorem loop_plain : PlainArm loopArm := by
  unfold PlainArm plainBunt plainBody loopArm optimizeContext
  kernel_rfl

theorem loopFol_fol : loopFol = Gen.Optimize.store.env Gen.Optimize.«s5/optimize-ssa/$».row.f := by
  unfold loopFol plainBody loopArm optimizeContext; kernel_rfl

theorem optFol_fol : optFol = Gen.Optimize.store.env Gen.Optimize.«s5/finish-ssa/$».row.f := by
  unfold optFol plainBody optA optimizeContext; kernel_rfl

set_option maxRecDepth 100000 in
theorem optimizeContext_finish_fits : fits Gen.Optimize.store Gen.Optimize.finish_ssa_context optimizeContext := by
  unfold optimizeContext; prove_fits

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
    (hb : Opt.NoLti s.blocks) (h : optLoop fuel (Total.passesH sfuel) fuel s = some out) :
    nock (C loopFol (C (Straight.toNoun s) optimizeContext)) loopFol = some (Straight.toNoun out) := by
  have K := keepN_passesH sfuel
  have hh : optLoopG (optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel)
      fuel s = some out := by
    rw [optLoopG_eq K _ (fun x hx => (optOnceG_congr K
      (fun b h => removeEmptyMiddleL_eq fuel b h) (fun k b rev topo h => aliasL_eq sfuel k b rev topo h)
      (fun b topo rev h => trimGuardT_eq b topo rev h) hdea_C x hx).trans
      (optOnceG_eq K x hx (structLoop_keepI K))) fuel s hb]
    exact h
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
  rw [loopFol_fol, Gen.Optimize.optimize_ssa_formula]
  refine nock_of_minkR
    (Gen.Optimize.«s5/optimize-ssa».link lib optimizeContext_optimize_fits _ fuel s ?_ out hh (A 0) [])
  · exact at_same (fun F => ∀ (s : Straight (TreapMap Hoon.mugF)) (r : Bool × Straight (TreapMap Hoon.mugF)),
      optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel s = some r →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C F (C s.toNoun optimizeContext)) F =
        some (Tone.zero (C (flag r.1) r.2.toNoun))) (by kernel_rfl) h_onc

theorem finish_core_of (lib : Lib) (sfuel : Nat) (s out : Straight (TreapMap Hoon.mugF))
    (h_swi : ∀ (b : BlM) (r : BlM), switchChainsC sfuel b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C swiFol (C (HoonMap.toNoun Blob.toNoun b) optimizeContext)) swiFol =
        some (Tone.zero (HoonMap.toNoun Blob.toNoun r)))
    (hb : Opt.NoLti s.blocks) (h : finishG (Total.passesH sfuel).switch s = some out) :
    nock (C optFol (C s.toNoun optimizeContext)) optFol = some out.toNoun := by
  have hh : finishG (switchChainsC sfuel) s = some out := by
    unfold finishG
    rw [switchChainsC_eq sfuel s.blocks hb]
    exact h
  rw [optFol_fol, Gen.Optimize.finish_ssa_formula]
  refine nock_of_minkR
    (Gen.Optimize.«s5/finish-ssa».link lib optimizeContext_finish_fits _ s ?_ out hh (A 0) [])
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
theorem optimizeContext_layer1 : slot? EntryAxis.s5ToLayer1 optimizeContext = some Pill.layer1 := by unfold optimizeContext; kernel_rfl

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

theorem optimize_ssa_link (fuel sfuel : Nat) (s out : Straight (TreapMap Hoon.mugF))
    (hb : Opt.NoLti s.blocks) (h : optLoop fuel (Total.passesH sfuel) fuel s = some out) :
    nock (C loopFol (C s.toNoun optimizeContext)) loopFol = some out.toNoun :=
  let lib := Formalization.SkaModel.Glue.libP
  optimize_core_of lib fuel sfuel s out (middle_core lib fuel) (alias_core lib) (trim_core lib)
    (dead_core lib) hb h

theorem finish_ssa_link (sfuel : Nat) (s out : Straight (TreapMap Hoon.mugF))
    (hb : Opt.NoLti s.blocks) (h : finishG (Total.passesH sfuel).switch s = some out) :
    nock (C optFol (C s.toNoun optimizeContext)) optFol = some out.toNoun :=
  let lib := Formalization.SkaModel.Glue.libP
  finish_core_of lib sfuel s out (switch_core lib sfuel) hb h

end Gate
end Link
end Formalization
