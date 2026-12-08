import lemmas.Glue.ProxPlain

/-!
# The proxy facts with direct calls: the two leaves left (track G, twelfth pass)

LEDGER 2.c.  On `PlainN` both facts of `ProxOKN` are theorems
(`Glue/ProxPlain.lean`, `Glue/SplitDefRun.lean`).  With direct calls
(`NoSixM`) they are two end-state leaves:

* `KeyUndefC` (track D): no key of `cond` has a definition at the state
  after the top `+kerf`: the `¬ Defd` clause of track D's `IL.cond` there,
  which D's run invariant gives on `PlainN` (`topU_of`) and which D's
  current pass extends to the direct call;
* `NskEndC` (track G): no split op splits a key.  `SDBody` FAILS with a
  direct call (the split block `[hed r rh, tal r rt]` of `+mono-try-call`
  splits a register defined elsewhere, or nowhere: 64 of the 7,920 `enumDX`
  states split a register with no definition), but no key is split on any
  checked state (`Glue/ProxPlainCheck.lean`).  The run invariant to carry
  is: every split register is defined by an earlier op of its body, or is
  no key and lies below `re` (keys are allocated at `re` by `+proxy`; the
  registers `+mono-try-call` splits are allocated by `re`).

* **`proxEndC_of`**: `ProxOKN` at the end from the two leaves;
  **`straightA_keys`**: `StraightA` from them (track H2: all three over
  the run `R` and the class `C`);
* **`guardMonoC_noSixN`**, **`entryMono_noSixN`**: `GuardMonoC` / `EntryMono`
  on `NoSixM` from `KIMid` and the two leaves (no `src` clause: weaker than
  `ProxEnd`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy Raw

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map] {nn : Bool}

/-- **Leaf (track D)**: after the top run `R` and its `+kerf` on a nomm of
`C`, no key of `cond` has a definition (D's leaf: `R = runLCM env true ~`,
`C = NoSixC`).  THEOREMS since track H2 (`Glue/MonoLeavesGuard.lean`): at
`runLCM env true ~` on `PlainD` (`kdm_topU`) and at the hinted run
`runLCH env snd true ~` with no ring, on every nomm (`cnt_luFin`). -/
def KeyUndefC (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]
    (R : Nomm → CGoalL S → List Nat → CM Map (NextL S)) (C : Nomm → Prop) : Prop :=
  ∀ nm, C nm → ∀ (nex : NextL S) (g1 g2 : Comp.Gen Map) (o sub : Nat),
    R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) →
    kerf nex g1 = some ((o, sub), g2) → ∀ x, Defd g2.blocks x → HoonMap.get g2.cond x = Option.none

/-- **Leaf (track G)**: after the top run `R` and its `+kerf` on a nomm of
`C`, no split op splits a key (G's leaf: `R = runLCM env true ~`,
`C = NoSixC`). -/
def NskEndC (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]
    (R : Nomm → CGoalL S → List Nat → CM Map (NextL S)) (C : Nomm → Prop) : Prop :=
  ∀ nm, C nm → ∀ (nex : NextL S) (g1 g2 : Comp.Gen Map) (o sub : Nat),
    R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) →
    kerf nex g1 = some ((o, sub), g2) →
    ∀ k b, HoonMap.get g2.blocks k = some b → ∀ p ∈ b.body, ∀ s, splitReg p = some s →
      HoonMap.get g2.cond s = Option.none

theorem KeyUndefC.sub {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C C' : Nomm → Prop}
    (h : KeyUndefC S Map R C) (hs : ∀ nm, C' nm → C nm) : KeyUndefC S Map R C' :=
  fun nm hn => h nm (hs nm hn)

theorem NskEndC.sub {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C C' : Nomm → Prop}
    (h : NskEndC S Map R C) (hs : ∀ nm, C' nm → C nm) : NskEndC S Map R C' :=
  fun nm hn => h nm (hs nm hn)

/-- **`ProxOKN` at the end** from the two leaves, at any run and class. -/
theorem proxEndC_of {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C : Nomm → Prop}
    (hK : KeyUndefC S Map R C) (hN : NskEndC S Map R C) {nm : Nomm}
    (hn : C nm) {nex : NextL S} {g1 g2 : Comp.Gen Map} {o sub : Nat}
    (h1 : R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g2)) : ProxOKN g2.blocks g2.cond := by
  refine ⟨fun k b hb x hx => hK nm hn nex g1 g2 o sub h1 h2 x ?_, hN nm hn nex g1 g2 o sub h1 h2⟩
  rcases hx with hx | ⟨q, hq, hx⟩
  · exact ⟨(k, Option.none), b, hb, hx⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    exact ⟨(k, some i), b, q, hb, hi, hx⟩

/-- **`StraightA` from the two leaves** (track H2), at any run and class: the
final pass on `ProxOKN` (`blocksOKA_npN`, `renA_proxN`, `celAnn_renameN`). -/
theorem straightA_keys {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C : Nomm → Prop}
    (hK : KeyUndefC S Map R C) (hN : NskEndC S Map R C) : StraightA S Map nn R C := by
  intro nm hn nex g1 g2 o sub c K h1 h2 hI hfo hs
  have P := proxEndC_of hK hN hn h1 h2
  rw [toStraightF_run _ _ _ (by simp [isRun, flattenNeed])] at hs
  simp only [flattenNeed, List.headD, List.length] at hs
  obtain ⟨start, hst, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp hs
  have P0 := proxOKN_start P hst
  have B1 := blocksOKA_npN (blocksOKA_start hI.ok hfo.2 hst) P0
  have R := celAnn_renameN B1 (renA_proxN P0 _ _) hnew
  exact ⟨R.1, _, R.2⟩

/-- **`GuardMonoC` on `NoSixM`** from `KIMid` and the two leaves. -/
theorem guardMonoC_noSixN (hD : ∀ env, KIMid S Map env)
    (hK : ∀ env, KeyUndefC S Map (runLCM env true Option.none) NoSixC)
    (hN : ∀ env, NskEndC S Map (runLCM env true Option.none) NoSixC) : GuardMonoC S Map NoSixM :=
  fun env _ _ _ _ hf hs => (guard_finishLUR (nn := true) (fun _ hn _ _ _ _ _ h1 h2 => top_kerfA (hD env) hn h1 h2)
    (straightA_keys (hK env) (hN env)) hf hs).imp_left (· rfl)

/-- **`EntryMono` on `NoSixM`** from track D's `OptInMono`, `ReadsInMono`,
`KIMid`, `KeyUndefC` and track G's `NskEndC`. -/
theorem entryMono_noSixN (lib : Lib) (hO : OptInMono S Map NoSixM) (hR : ReadsInMono S Map NoSixM)
    (hD : ∀ env, KIMid S Map env) (hK : ∀ env, KeyUndefC S Map (runLCM env true Option.none) NoSixC)
    (hN : ∀ env, NskEndC S Map (runLCM env true Option.none) NoSixC) :
    EntryMono S Map lib NoSixM :=
  entryMono_of lib hO hR (guardMonoC_noSixN hD hK hN)

end Glue
end SkaModel
end Formalization
