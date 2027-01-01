import proofs.Link.Compile.ClassNock
import proofs.Link.Library.RunBy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The fixed point of `+compile-scc-in` on the pill: the gate of a `%may` sweep

```hoon
|=  [b=bell top=_top c=_cache]
=/  r  (member b %may | ~ top c)
=/  new=need-ordered  need:(~(got by ray.r) b)
:_  cache.r
%+  ~(put by top)  b
?~  old=(~(get by top) b)  new
(uni-need-ord u.old new)
```

* **`mayG`**: the gate (`csiMayGate`, `ClassNock.lean`, section Parts) as a function of the gate `member`, the outer
  context, the accumulator `[top c]` and the bell; **`csiMayGate_run`**: on the gate `sweep` of the pill it reads
  nothing else.
* `mayG_shape`: what it returns is a cell.
* **`csiSweep_run`**: the gate `sweep` on `[top cache]` is the roll of `mayG` over `order`.

The other parts are opened elsewhere: the DFS of `order` (`csiOrderF`) in `OrderNock.lean`, the two calls of `sweep`
(`csiMayF`) in `MayNock.lean`, the loop (`csiLoopBody`) in `LoopNock.lean`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- The core of the gate `sweep` with only what the gate of its roll reads: the gate `member` (its bunt is not read)
and the outer context. -/
def mayLC (mb mc outC : Noun) : Noun :=
  C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (C mb (C (A 0) mc)) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) outC)))))))))

/-- **The gate of the roll of a `%may` sweep** as a function of the gate `member` (battery `mb`, context `mc`) and
the outer context: on the accumulator `acc = [top c]` and the bell `b`. -/
noncomputable def mayG (mb mc outC acc b : Noun) : Option Noun :=
  nock (C (A 0) (C (C b acc) (mayLC mb mc outC))) csiMayGate

/-- **The gate of the roll reads of the core of `sweep` only `member` and the outer context.** -/
theorem csiMayGate_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (gb sb ss ord fin mb mu mc dn kdN ml F sam b acc : Noun) :
    nock (C gb (C (C b acc) (C sb (C ss (C ord (C fin (C (C mb (C mu mc)) (C dn (C kdN (C ml (C F
      (C sam outC)))))))))))) csiMayGate = mayG mb mc outC acc b := by
  have hite : ∀ (P : Prop) [Decidable P] (s f g : Noun), nock s (if P then f else g) =
      if P then nock s f else nock s g := fun P _ s f g => by split <;> rfl
  unfold mayG mayLC csiMayGate
  simp [nock_exec, hite, hl2, by.arm_at, by_arm, by.get.arm_at, by.put.arm_at, by.got.arm_at]

/-- What returns is a cell. -/
theorem mayG_shape {mb mc outC acc b p : Noun} (h : mayG mb mc outC acc b = some p) : ∃ t c, p = C t c := by
  unfold mayG csiMayGate at h
  generalize C (A 0) (C (C b acc) (mayLC mb mc outC)) = s at h
  rw [nock_op8] at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [nock_op8] at h
  obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [nock_cell] at h
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨t, c, rfl⟩

theorem rollB_may_shape (mb mc outC : Noun) : ∀ (l : List Bell) (t c p : Noun),
    rollB (mayG mb mc outC) l (C t c) = some p → ∃ t' c', p = C t' c'
  | [], t, c, p, h => by
    have h' : some (C t c) = some p := h
    cases h'
    exact ⟨t, c, rfl⟩
  | b :: l, t, c, p, hp => by
    unfold rollB at hp
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hp
    obtain ⟨a, ha, hp'⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨t', c', rfl⟩ := mayG_shape ha
    exact rollB_may_shape mb mc outC l t' c' p hp'

/-- **The gate `sweep`** on the sample `[t c]`: the roll of the gate over `order` from `[t c]`. -/
theorem csiSweep_run {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (ord : List Bell) (sb t c fin mb mu mc dn kdN ml F sam : Noun) :
    nock (C sb (C (C t c) (C (listN (ord.map Bell.toNoun)) (C fin (C (C mb (C mu mc)) (C dn (C kdN (C ml (C F
      (C sam outC)))))))))) csiSweepBody = rollB (mayG mb mc outC) ord (C t c) := by
  have hroll := roll_gate_M layer2 csiMayGate bb (C t c)
    (C sb (C (C t c) (C (listN (ord.map Bell.toNoun)) (C fin (C (C mb (C mu mc)) (C dn (C kdN (C ml (C F
      (C sam outC))))))))))
    (fun x acc => mayG mb mc outC acc x) (ord.map Bell.toNoun)
    (fun x _ acc => csiMayGate_run hl2 csiMayGate sb (C t c) (listN (ord.map Bell.toNoun)) fin mb mu mc dn kdN ml F
      sam x acc)
  have hfold : ((ord.map Bell.toNoun).foldlM (fun acc x => mayG mb mc outC acc x) (C t c)) =
      rollB (mayG mb mc outC) ord (C t c) := by
    unfold rollB
    rw [List.foldlM_map]
  rw [hfold] at hroll
  unfold csiBellF at hbb
  simp only [nock_exec] at hbb
  unfold csiSweepBody
  simp [nock_exec, hl2, roll.arm_at, roll_arm, hbb, hroll]

end Formalization.Link
