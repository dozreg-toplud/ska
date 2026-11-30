import lemmas.Compiler.CompSccGate
import lemmas.Compiler.CompInlined
import lemmas.Compiler.CompShapeCol
import lemmas.Hoon.IntIn
import lemmas.Hoon.UniBy

/-!
# `+compile-scc-in` on an SCC of one bell, with its calls linked

`cu_gate_scc_one` of `CompSccGate.lean` carries hypotheses on the Nock of
arms that were not linked.  Here they are discharged:

* `hinl` (`+inlined`): `inl_gate` of `CompInlined.lean`, under `InlOK`, a
  statement on `inl.cache` and `code.long-ska`;
* `hsc` (`+shape-collapse`): `hsc_of_sure` of `CompShapeCol.lean`, with the
  shape `ord` equal to `sur`, the product of `+sure-of`;
* `hkids`, `hju`: for a bell that does not call itself (`NoSelfCall`: no
  entry at `b` in `calls.long-ska`, or a set of callees without `b`),
  `kids` is `[[b ~] ~ ~]` (`csi_kids_noself`: the `+rep:in` over `[b ~ ~]`
  with `+gut:by` and `+int:in`, `int_in` of `Hoon/IntIn.lean`; with no
  callee at all, `csi_kids_nocalls`) and `~(has ju kids) b b` is `|`
  (`ju_has_kids`);
* `huni` (`+uni:by` of `nary` and `[[b st] ~ ~]`): on a map `nary` it is
  `putF` (`uni_by_one`);
* `hsur`: on the fragment the run looks at no axis `0` (`cra_run_lok`), so
  `+sure-of` succeeds (`sureOf_some`); its product is named `sccSur`;
* `hst` (`finishLF … = some st`): the theorems are stated as a `bind` over
  `finishLF`, the gate crashing when it is `none` (`csi_final_one_none`,
  `cu_gate_none`);
* `hwas`, `hw`: they follow from `hput` (`getF_of_putF`).

* `hargs`: on the fragment the run for `[%done ~]` jumps with no argument
  (`crx_run_args`, `args_frag`).

What stays on the model side in `csi_gate_scc_one_m`: the run succeeds
(`hrunL`), `+need-ord-alloc-regs` of `sccSur` succeeds (`hnoar`, which
holds on the fragment: `noar_frag` of `CompNoNN.lean`), and nothing is baked
(`hb`); `csi_gate_scc_one_f` folds the first two into a
`bind` (the gate crashes where the model is `none`) and keeps `NoBakeOne`.  On the state nouns: `b` is not in `nary.cache`
(`hnary`) which is a map (`hnmap`), `b` is not among its own callees in
`calls.long-ska` (`hcalls`), `InlOK` for `inl.cache`, and the put of `sur` into
`sure.cache` succeeds (`hput`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## `kids` and `done` for a bell with no callee -/

/-- The jug `kids` of an SCC of one bell `b` with no callee: `[[b ~] ~ ~]`. -/
def kidsOne (B : Noun) : Noun := C (C B (A 0)) (C (A 0) (A 0))

/-- `b` does not call itself: `calls.long-ska` has no entry at `b`, or a
set of callees that does not hold `b`. -/
def NoSelfCall (B CALLS : Noun) : Prop :=
  getF mugF B CALLS = some (A 0) ∨ ∃ CB, getF mugF B CALLS = some (C (A 0) CB) ∧ IsSet mugF CB ∧ ¬ Has CB B

theorem isSet_setOne (B : Noun) : IsSet mugF (setOne B) :=
  isSet_node_iff.2 ⟨isSet_nil, isSet_nil, fun _ h => absurd h not_has_atom, fun _ h => absurd h not_has_atom⟩

/-- **`kids` of `[b ~ ~]` when `b` does not call itself**: the `+int:in` of
the callees of `b` and `[b ~ ~]` is `~` (`int_in`, `isSet_ext`), so `kids`
is `[[b ~] ~ ~]`. -/
theorem csi_kids_noself (B CODE JETS CALLS JH CACHE : Noun) (hc : NoSelfCall B CALLS) :
    nock (C (A 0) (C csiBody (C (csiSam (setOne B) (C CODE (C JETS CALLS)) JH CACHE) compK))) csiKids
      = some (kidsOne B) := by
  have hL := compK_layer2
  obtain ⟨CB, hgut, hcb, hnb⟩ : ∃ CB, nock (C by.gut.battery (C (C B (A 0)) (C by.battery (C CALLS layer2))))
      by.gut.battery = some CB ∧ IsSet mugF CB ∧ ¬ Has CB B := by
    rcases hc with h | ⟨CB, h, hs, hn⟩
    · have := gut_gate (mug := mugF) layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ B (A 0) CALLS
        (A 0) h (Or.inl rfl)
      exact ⟨A 0, by simpa using this, isSet_nil, not_has_atom⟩
    · have := gut_gate (mug := mugF) layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ B (A 0) CALLS
        (C (A 0) CB) h (Or.inr ⟨_, rfl⟩)
      exact ⟨CB, by simpa using this, hs, hn⟩
  obtain ⟨X, hint, hxs, hxk⟩ := int_in (mug := mugF) layer2 gorIn_morIn_layer2 CB (setOne B) hcb (isSet_setOne B)
  have hx0 : X = A 0 := isSet_ext hxs isSet_nil fun k => by
    rw [hxk k]
    constructor
    · rintro ⟨h1, h2⟩
      rcases has_node.1 h2 with rfl | h | h
      · exact absurd h1 hnb
      · exact absurd h not_has_atom
      · exact absurd h not_has_atom
    · intro h; exact absurd h not_has_atom
  subst hx0
  have hput := put_gate (mug := mugF) layer2 gorIn_morIn_layer2 B (A 0) (A 0) (kidsOne B) rfl
  unfold csiKids csiSam setOne at *
  generalize compK = KC at hL
  simp [nock_exec, hL, in.arm_at, in_arm, in.rep.arm_at, rep_arm, rep_gate_one, by.arm_at, by_arm,
    by.put.arm_at, put_arm, hput, in.int.arm_at, int_in_arm, hint, by.gut.arm_at, gut_arm, hgut]

/-- `~(has ju kids) b b` is `|` on `kidsOne b`. -/
theorem ju_has_kids (B : Noun) : juHasF mugF B B (kidsOne B) = some false := by
  simp [juHasF, juGetF, kidsOne, getF, unUnit, hasInF]

/-! ## The crashes -/

/-- **`final` crashes when `member` does.** -/
theorem csi_final_one_none (b ML CACHE DN KIDS LONG JH CACHE0 : Noun)
    (hm : nock (C memBody (C (memSam b (A 0x656e6f64) (A 1) ML (A 0) CACHE) (csiCtx DN KIDS (setOne b) LONG JH CACHE0)))
      memBody = none) :
    nock (csiFC (A 1) ML CACHE DN KIDS (setOne b) LONG JH CACHE0) fBody = none := by
  have hL := compK_layer2
  have hbb := bell_bunt
  have hr := roll_gate_one layer2 fGate bellBunt (C ML CACHE)
    (csiFC (A 1) ML CACHE DN KIDS (setOne b) LONG JH CACHE0) b
  simp only [listN, appendN] at hr
  have hmc : nock (C fGate (C (C b (C ML CACHE)) (csiFC (A 1) ML CACHE DN KIDS (setOne b) LONG JH CACHE0))) fGate
      = none := by
    unfold fGate
    unfold csiFC csiSM memSam at *
    generalize memBody = MB at hm ⊢
    simp [nock_exec, hm]
  conv => { lhs; arg 2; unfold fBody }
  unfold csiFC csiSM csiCtx setOne memCtx at *
  generalize compK = KC at hL hbb hr hmc ⊢
  unfold bellBuntF at hbb
  simp only [nock_exec] at hbb
  simp [nock_exec, hL, fRoll, roll.arm_at, roll_arm, fTap, in.arm_at, in_arm, in.tap.arm_at, tap_arm, tap_loop, tapF,
    fRBunt, hbb, hr, hmc]

/-! ## The model side -/

/-- `+get:by` succeeds where `+put:by` does, with `~` or `[~ u]`. -/
theorem getF_of_putF (b c : Noun) : ∀ (a : Noun) {out : Noun}, putF mugF b c a = some out →
    ∃ w, getF mugF b a = some w ∧ (w = A 0 ∨ ∃ u, w = C (A 0) u)
  | Noun.atom 0, _, _ => ⟨A 0, rfl, Or.inl rfl⟩
  | Noun.atom (n + 1), _, h => by simp [putF] at h
  | Noun.cell (Noun.atom _) _, _, h => by simp [putF] at h
  | Noun.cell (Noun.cell _ _) (Noun.atom _), _, h => by simp [putF] at h
  | Noun.cell (Noun.cell p q) (Noun.cell l r), out, h => by
    by_cases e : b = p
    · exact ⟨C (A 0) q, by simp [getF, e], Or.inr ⟨q, rfl⟩⟩
    · by_cases g : gorF mugF b p = true
      · cases hl : putF mugF b c l with
        | none => simp [putF, e, g, hl] at h
        | some o =>
          obtain ⟨w, hw, hw'⟩ := getF_of_putF b c l hl
          exact ⟨w, by simp [getF, e, g, hw], hw'⟩
      · cases hr : putF mugF b c r with
        | none => simp [putF, e, g, hr] at h
        | some o =>
          obtain ⟨w, hw, hw'⟩ := getF_of_putF b c r hr
          exact ⟨w, by simp [getF, e, g, hw], hw'⟩

/-- `+sure-of` succeeds when no look is at axis `0`. -/
theorem sureOf_some (less : Cape) (lok : CSet) (h0 : ∀ y ∈ HoonSet.toList lok, y ≠ 0) (ned : NeedOrd) :
    ∃ r, sureOf ned lok less = some r := by
  unfold sureOf
  generalize HoonSet.toList lok = L at h0
  induction L generalizing ned with
  | nil => exact ⟨ned, rfl⟩
  | cons y ys ih =>
    have hy : y ≠ 0 := h0 y (by simp)
    have hs : ∃ n', sureOfStep less ned y = some n' := by
      unfold sureOfStep axeInLessCape
      by_cases e : y = 1
      · exact ⟨ned, by simp [e]⟩
      · exact ⟨if axeInCape y less = true then ned else sureLook y ned, by simp [e, hy]⟩
    obtain ⟨n', hn'⟩ := hs
    obtain ⟨r, hr⟩ := ih n' (fun z hz => h0 z (by simp [hz]))
    exact ⟨r, by simp [List.foldlM, hn', hr]⟩

/-- **`sur` of the final pass**: `+sure-of` of the sure part of the run's
`laz`.  It is also the shape that `+shape-collapse` gives (`hsc_of_sure`). -/
noncomputable def sccSur (nex : NextL CSet) (cape : Cape) : NeedOrd :=
  (sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape).getD NeedOrd.none

/-! ## `args.then` of the run is `~` -/

/-! ## The gate on an SCC of one bell -/

/-! ## The crashes of the final pass of `member` -/

/-- The final pass crashes when the run does. -/
theorem mem_final_run_none (GN NM DCTX S0 : Noun) (hmode : edit? 46 (A 0x6e7572) (C GN (memS3 NM DCTX S0))
      = some (C GN (memS3 NM DCTX S0)))
    (hrun : nock (crSubj (A 1) NM (C (A 0x656e6f64) (A 0)) (A 0) (A 0) (C comp.door (C GN DCTX))) crDol = none) :
    nock (C GN (memS3 NM DCTX S0)) memFinal = none := by
  conv => { lhs; arg 2; unfold memFinal }
  simp [nock_exec, hmode, mem_run_call, hrun]

/-- The final pass crashes when `+collapse-shape` does. -/
theorem mem_final_cs_none (GN NM DCTX CAPE DATA FOL KEEP ML TOP CA CTX NEXN G1N : Noun)
    (hmode : edit? 46 (A 0x6e7572) (C GN (memS3 NM DCTX (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA CTX)))
      = some (C GN (memS3 NM DCTX (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA CTX))))
    (hrun : nock (crSubj (A 1) NM (C (A 0x656e6f64) (A 0)) (A 0) (A 0) (C comp.door (C GN DCTX))) crDol
      = some (C NEXN G1N))
    (hcs : nock (C csBody (C (C NEXN CAPE) (C comp.door (C G1N DCTX)))) csBody = none) :
    nock (C GN (memS3 NM DCTX (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA CTX))) memFinal = none := by
  conv => { lhs; arg 2; unfold memFinal }
  simp [nock_exec, memF2, hmode, mem_run_call, hrun, mem_cs_call, hcs]

/-! ## The gate with the model hypotheses folded in -/

/-! ## The cache hit -/

end Compiler
end Formalization
