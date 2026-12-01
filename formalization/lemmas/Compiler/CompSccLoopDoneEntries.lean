import lemmas.Compiler.CompSccLoopSoftMemDone2

/-! # The entries of the members done so far (track I7, LEDGER 10 `scc`)

The loop's relation `LoopRS` says of `map-local` that every value is a straight's noun (`MlStr`)
with the model's need (`MlExact`).  The leaf `SccFinal` (`Glue/SccLeaf.lean`) needs the CONTENT of
the entries the final pass writes.  The final pass is a fold of `member b %done ..` over
`~(tap in scc)`, on the `map-local` of the sweeps (placeholders `[need 0 ~]`): each step puts the
real straight at its own bell, so the content is a statement about the members done SO FAR.

* `MlDone W done ML`: every bell of `done` has a value in `ML` that `W` relates to it;
  `mlDone_nil`, `mlDone_put` (a `+put:by` at `b` of a value `W` relates to `b` adds `b`), `mlDone_all`
  (when every key is done, every value is `W`'s: the content relation of the final `map-local`).
* `mlDone_step`: a step that puts `W`'s value at its member keeps the invariant; with
  `memDoneEnt_realS2` (`CompSccLoopSoftMemDone2.lean`: the `%done` gate on the soft model with the
  entry it writes, `W := FinEnt r snd order kids`) this is the gate of the final fold with the list
  of the members done so far.

NOT done: the fold itself (`fin_fold` of `CompSccLoopFin.lean` is generic in the relation `R` on
`(ml, sure, ML, CA)`, with no list: it needs this list-indexed invariant as a parameter, threaded up
through `fin_scc_gate`, `csi_gate_loop` and the gates above them to `csi_gate_ranked_soft2F`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

/-- **The members done so far have their entries**: at every bell of `done`, `map-local` holds a
value that `W` relates to the bell. -/
def MlDone (W : Noun → Noun → Prop) (done : List Noun) (ML : Noun) : Prop :=
  ∀ k ∈ done, ∃ v, Get ML k v ∧ W k v

theorem mlDone_nil (W : Noun → Noun → Prop) (ML : Noun) : MlDone W [] ML := fun k hk => by cases hk

/-- A `+put:by` at `b` of a value `W` relates to `b`: `b` is done, and the others keep their
values (also when `b` was done before: its value is the new one). -/
theorem mlDone_put {W : Noun → Noun → Prop} {done : List Noun} {ML ML' b v : Noun} (h : MlDone W done ML)
    (hm : IsMap mugF ML) (hp : putF mugF b v ML = some ML') (hv : W b v) : MlDone W (b :: done) ML' := by
  obtain ⟨out, hput, -, hget⟩ := putF_spec mugF ML b v hm
  rw [hp] at hput
  obtain rfl := Option.some.inj hput
  intro k hk
  by_cases e : k = b
  · subst e
    exact ⟨v, (hget _ _).2 (Or.inl ⟨rfl, rfl⟩), hv⟩
  · have hk' : k ∈ done := by
      rcases List.mem_cons.1 hk with h1 | h1
      · exact absurd h1 e
      · exact h1
    obtain ⟨w, hw, hW⟩ := h k hk'
    exact ⟨w, (hget _ _).2 (Or.inr ⟨e, hw⟩), hW⟩

/-- **A step that puts `W`'s value at its member keeps `MlDone`** (the conclusion of
`memDoneEnt_realS2` is this hypothesis at `W := FinEnt r snd order kids`). -/
theorem mlDone_step {W : Noun → Noun → Prop} {done : List Noun} {ML ML' b : Noun} (hJ : MlDone W done ML)
    (hm : IsMap mugF ML) (h : ∃ v, putF mugF b v ML = some ML' ∧ W b v) : MlDone W (b :: done) ML' := by
  obtain ⟨v, hp, hv⟩ := h
  exact mlDone_put hJ hm hp hv

/-- **When every key is done, every value is `W`'s**: the content relation of `map-local` at the
end of the final pass (its keys are the members, `MlExact`, and every member is done). -/
theorem mlDone_all {W : Noun → Noun → Prop} {done : List Noun} {ML : Noun} (hm : IsMap mugF ML)
    (h : MlDone W done ML) (hk : ∀ k v, Get ML k v → k ∈ done) : ∀ k v, Get ML k v → W k v := by
  intro k v hv
  obtain ⟨w, hw, hW⟩ := h k (hk k v hv)
  rw [Get.unique hm hv hw]
  exact hW

end Compiler
end Formalization
