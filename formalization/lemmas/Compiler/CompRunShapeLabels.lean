import lemmas.Compiler.CompRunShapeCopy

/-! # The fork labels of `+laze-copy` (track W6, 2026-12-06)

`+laze-copy` crashes at a fork of its first `laze` whose yes-label `oy` is the yes-label of a fork
of the second with another no-label (`copyF`: `on ≠ mon`).  `+run-shape` takes every label fresh
from `id-gen` (`idS`, in `+laze-sect` and `+laze-branch`), and every other arm keeps the pair of a
fork (`+laze-split`, `+laze-into`, `+laze-from`, `+laze-leap`, `+laze-past-fork`).  So the `laze`s
it copies should pair each yes-label with ONE no-label: `LabOk lab` for one map `lab`.

* **`lazeCopy_some`**: under `LabOk lab` of both `laze`s, `+laze-copy` answers (with `copyF_some`,
  `copyB_some`).

NOT proved here: that the `laze`s `+run-shape` copies are `LabOk` for one `lab` (an invariant over
the run: every label below `idg`, a fresh label extends `lab`, the arms that keep a fork keep its
pair). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

mutual
/-- Every fork of a `laze`, at every depth, pairs its yes-label `oy` with the no-label `lab oy`. -/
def LabOk (lab : Nat → Nat) : Laze CSet → Prop
  | Laze.mk _ f b => LabOkF lab f ∧ LabOkB lab b
def LabOkF (lab : Nat → Nat) : List ((Nat × Laze CSet) × (Nat × Laze CSet)) → Prop
  | [] => True
  | ((oy, y), (on, n)) :: r => on = lab oy ∧ LabOk lab y ∧ LabOk lab n ∧ LabOkF lab r
def LabOkB (lab : Nat → Nat) : List (Nat × Laze CSet) → Prop
  | [] => True
  | (_, l) :: r => LabOk lab l ∧ LabOkB lab r
end

theorem labOkF_mem {lab : Nat → Nat} : ∀ {l : List ((Nat × Laze CSet) × (Nat × Laze CSet))}, LabOkF lab l →
    ∀ e ∈ l, e.2.1 = lab e.1.1 ∧ LabOk lab e.1.2 ∧ LabOk lab e.2.2
  | [], _, e, he => by simp at he
  | ((oy, y), (on, n)) :: r, ⟨h1, h2, h3, h4⟩, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1, h2, h3⟩
    · exact labOkF_mem h4 e he

theorem labOkB_mem {lab : Nat → Nat} : ∀ {l : List (Nat × Laze CSet)}, LabOkB lab l → ∀ e ∈ l, LabOk lab e.2
  | [], _, e, he => by simp at he
  | (o, l) :: r, ⟨h1, h2⟩, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact labOkB_mem h2 e he

/-- The entry `lastF` finds has the yes-label it is asked for. -/
theorem lastF_key {sec : List ((Nat × Laze CSet) × (Nat × Laze CSet))} {o : Nat} {v}
    (h : lastF sec o = some v) : v.1.1 = o := by
  have := (List.mem_filter.1 (List.mem_of_getLast? h)).2
  simpa using this

mutual
/-- **`+laze-copy` answers on two `laze`s whose forks agree on their labels.** -/
theorem lazeCopy_some (lab : Nat → Nat) : ∀ (f s : Laze CSet), LabOk lab f → LabOk lab s → (lazeCopy f s).isSome
  | Laze.mk sf ff bf, Laze.mk ss fs bs, ⟨h2, h3⟩, ⟨k2, k3⟩ => by
    rw [lazeCopy_eq]
    have hF : (lcFP ff fs).isSome := by
      unfold lcFP
      split
      · rfl
      split
      · rfl
      simp only [Option.isSome_map]
      exact copyF_some lab ff h2 fs k2
    have hB : (lcBP bf bs).isSome := by
      unfold lcBP
      split
      · rfl
      split
      · rfl
      simp only [Option.isSome_map]
      exact copyB_some lab bf h3 bs k3
    obtain ⟨fk, efk⟩ := Option.isSome_iff_exists.1 hF
    obtain ⟨bd, ebd⟩ := Option.isSome_iff_exists.1 hB
    simp [efk, ebd]

theorem copyF_some (lab : Nat → Nat) : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LabOkF lab fk →
    ∀ (sec : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LabOkF lab sec → (copyF fk sec).isSome
  | [], _, sec, _ => rfl
  | ((oy, y), (on, n)) :: rest, ⟨hon, hy, hn, hr⟩, sec, hs => by
    simp only [copyF]
    cases el : lastF sec oy with
    | none =>
      simp only [Option.isSome_map]
      exact copyF_some lab rest hr sec hs
    | some v =>
      obtain ⟨⟨oy', my⟩, ⟨mon, mn⟩⟩ := v
      have hv := labOkF_mem hs _ (lastF_mem el)
      have hk := lastF_key el
      simp only at hv hk
      have hmon : on = mon := by rw [hon, hv.1, hk]
      obtain ⟨y', ey⟩ := Option.isSome_iff_exists.1 (lazeCopy_some lab y my hy hv.2.1)
      obtain ⟨n', en⟩ := Option.isSome_iff_exists.1 (lazeCopy_some lab n mn hn hv.2.2)
      obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 (copyF_some lab rest hr sec hs)
      simp [hmon, ey, en, er]

theorem copyB_some (lab : Nat → Nat) : ∀ (bd : List (Nat × Laze CSet)), LabOkB lab bd →
    ∀ (sec : List (Nat × Laze CSet)), LabOkB lab sec → (copyB bd sec).isSome
  | [], _, sec, _ => rfl
  | (o, l) :: rest, ⟨hl, hr⟩, sec, hs => by
    simp only [copyB]
    cases el : lastB sec o with
    | none =>
      simp only [Option.isSome_map]
      exact copyB_some lab rest hr sec hs
    | some v =>
      obtain ⟨o', mm⟩ := v
      have hv := labOkB_mem hs _ (lastB_mem el)
      simp only at hv
      obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (lazeCopy_some lab l mm hl hv)
      obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 (copyB_some lab rest hr sec hs)
      simp [ec, er]
end

#check @LabOk
#check @lazeCopy_some
#check @copyF_some
#check @copyB_some

end Compiler
end Formalization
