import proofs.Sound.Workers.Renumber
import proofs.generated.Link.TrimWorker.SecondFact
import proofs.Link.Poke.OptNock

namespace Formalization.Link.Workers

open Nock SkaModel SkaModel.Comp SkaModel.Worker Compiler Gate Gen.TrimWorker
open SkaModel.Ana

noncomputable def cutArm := (slot? Pill.armtab.«s5/cut-input».cax optimizeContext).getD (A 0)
noncomputable def cutFol := plainBody cutArm

theorem cut_plain : PlainArm cutArm := by
  unfold PlainArm plainBunt plainBody cutArm optimizeContext
  kernel_rfl

theorem cut_formula : cutFol = store.env «s5/cut-input/$».row.f := by
  unfold cutFol plainBody cutArm optimizeContext
  kernel_rfl

set_option maxRecDepth 100000 in
theorem cut_context : fits store cut_input_context optimizeContext := by
  unfold optimizeContext; prove_fits

abbrev Ren := TreapMap Hoon.mugF Nat

noncomputable def cutSample (n : NeedOrd) (used : FinMap Nat Unit) :=
  C n.toNoun (Treap.setNoun used)

noncomputable def cutResult (n : NeedOrd) (r w : Nat) (m : Ren) :=
  C n.toNoun (C (A r) (C (A w) (HoonMap.toNoun A m)))

noncomputable def mask (used : FinMap Nat Unit) (i : Nat) := decide (i ∈ HoonSet.toList used)

/-- Link the actual pill gate to its original-index list model. -/
theorem cut_run (used : FinMap Nat Unit) {n : NeedOrd} {c : Cut}
    (hc : cutInput (mask used) n 0 = some c) :
    nock (C cutFol (C (cutSample n used) optimizeContext)) cutFol =
      some (cutResult c.need c.next c.keys.length (number c.keys 0 HoonMap.empty)) := by
  have h : cutLoop (Map := TreapMap Hoon.mugF) (mask used) n 0 0 HoonMap.empty =
      some (c.need, c.next, c.keys.length, number c.keys 0 HoonMap.empty) := by
    rw [cutLoop_eq, hc, Option.map_some, Nat.zero_add]
  rw [cut_formula, cut_input_formula]
  exact nock_of_minkR («s5/cut-input».link SkaModel.Glue.libP cut_context n used
    optimizeContext_layer2 _ h (A 0) [])

/-- On a valid split, the worker receives exactly the selected arguments.
Every retained old register has its original noun at its new number. -/
theorem cut_arguments (used : FinMap Nat Unit) {n : NeedOrd} {s : Noun} {args : List Noun} {c : Cut}
    (hc : cutInput (mask used) n 0 = some c) (hs : SkaModel.split n s = some args) :
    let argv := select (mask used) 0 args
    let ren : Ren := number c.keys 0 HoonMap.empty
    nock (C cutFol (C (cutSample n used) optimizeContext)) cutFol =
      some (cutResult c.need args.length argv.length ren) ∧
    SkaModel.split c.need s = some argv ∧
    countArgs c.need = some argv.length ∧
    ∀ k, k < args.length → mask used k = true →
      ∃ j, HoonMap.get ren k = some j ∧ argv[j]? = args[k]? := by
  obtain ⟨hn, hk, he⟩ := cut_split _ hc hs
  rw [Nat.zero_add] at hn
  have hr := cut_run used hc
  rw [hn, hk] at hr
  refine ⟨hr, he, Opt.split_count _ _ _ he, ?_⟩
  intro k hlt hm
  obtain ⟨_, hd, hm'⟩ := cut_keys _ hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((hm' k).mpr ⟨Nat.zero_le _, hn.symm ▸ hlt, hm⟩)
  refine ⟨j, ?_, ?_⟩
  · simpa using number_index hd hj 0 (HoonMap.empty : Ren)
  · rw [cut_positions _ hc hs] at hj
    exact select_index _ hj

end Formalization.Link.Workers
