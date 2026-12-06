import lemmas.Compiler.CompRunShapeKeep

/-! # The fork labels of `+laze-copy` (track W6, 2026-12-06; track W7: on `LzAll P R`)

`+laze-copy` crashes at a fork of its first `laze` whose yes-label `oy` is the yes-label of a fork
of the second with another no-label (`copyF`: `on ≠ mon`).  `+run-shape` takes every label fresh
from `id-gen` (`idS`, in `+laze-sect` and `+laze-branch`), and every other arm keeps the pair of a
fork (`+laze-split`, `+laze-into`, `+laze-from`, `+laze-leap`, `+laze-past-fork`).  So the `laze`s
it copies pair each yes-label with ONE no-label: `LzAll P R` for a functional `R`.

* **`lazeCopy_some`**: under `LzAll P R` of both `laze`s, `R` functional, `+laze-copy` answers (with
  `copyF_some`, `copyB_some`).
* `LabRel lab n`: the yes-labels below `n` pair as `lab` says (functional); `LabExt lab lab' n`:
  `lab'` agrees with `lab` below `n`; `labRel_mono` carries a `laze` to a later state.

The invariant over the run (every label below `idg`, a fresh label extends `lab`, the arms that keep
a fork keep its pair) is `runShape_tot` (`CompRunShapeTot.lean`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-- **The yes-labels below `n` pair as `lab` says.** -/
def LabRel (lab : Nat → Nat) (n : Nat) (a b : Nat) : Prop := a < n ∧ b = lab a

/-- `lab'` agrees with `lab` below `n`. -/
def LabExt (lab lab' : Nat → Nat) (n : Nat) : Prop := ∀ a, a < n → lab' a = lab a

theorem labRel_fun {lab : Nat → Nat} {n : Nat} : ∀ a b c, LabRel lab n a b → LabRel lab n a c → b = c :=
  fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

theorem labRel_mono {lab lab' : Nat → Nat} {n m : Nat} (he : LabExt lab lab' n) (hn : n ≤ m) :
    ∀ a b, LabRel lab n a b → LabRel lab' m a b :=
  fun a _ h => ⟨Nat.lt_of_lt_of_le h.1 hn, h.2.trans (he a h.1).symm⟩

theorem labExt_refl (lab : Nat → Nat) (n : Nat) : LabExt lab lab n := fun _ _ => rfl

theorem labExt_trans {lab lab' lab'' : Nat → Nat} {n m : Nat} (h1 : LabExt lab lab' n) (h2 : LabExt lab' lab'' m)
    (hn : n ≤ m) : LabExt lab lab'' n :=
  fun a ha => (h2 a (Nat.lt_of_lt_of_le ha hn)).trans (h1 a ha)

/-- The entry `lastF` finds has the yes-label it is asked for. -/
theorem lastF_key {sec : List ((Nat × Laze CSet) × (Nat × Laze CSet))} {o : Nat} {v}
    (h : lastF sec o = some v) : v.1.1 = o := by
  have := (List.mem_filter.1 (List.mem_of_getLast? h)).2
  simpa using this

section
variable {P : SureO CSet → Prop} {R : Nat → Nat → Prop} (hR : ∀ a b c, R a b → R a c → b = c)
include hR

mutual
/-- **`+laze-copy` answers on two `laze`s whose forks pair their labels by one functional `R`.** -/
theorem lazeCopy_some : ∀ (f s : Laze CSet), LzAll P R f → LzAll P R s → (lazeCopy f s).isSome
  | Laze.mk sf ff bf, Laze.mk ss fs bs, ⟨_, h2, h3⟩, ⟨_, k2, k3⟩ => by
    rw [lazeCopy_eq]
    have hF : (lcFP ff fs).isSome := by
      unfold lcFP
      split
      · rfl
      split
      · rfl
      simp only [Option.isSome_map]
      exact copyF_some ff h2 fs k2
    have hB : (lcBP bf bs).isSome := by
      unfold lcBP
      split
      · rfl
      split
      · rfl
      simp only [Option.isSome_map]
      exact copyB_some bf h3 bs k3
    obtain ⟨fk, efk⟩ := Option.isSome_iff_exists.1 hF
    obtain ⟨bd, ebd⟩ := Option.isSome_iff_exists.1 hB
    simp [efk, ebd]

theorem copyF_some : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R fk →
    ∀ (sec : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R sec → (copyF fk sec).isSome
  | [], _, sec, _ => rfl
  | ((oy, y), (on, n)) :: rest, ⟨hon, hy, hn, hr⟩, sec, hs => by
    simp only [copyF]
    cases el : lastF sec oy with
    | none =>
      simp only [Option.isSome_map]
      exact copyF_some rest hr sec hs
    | some v =>
      obtain ⟨⟨oy', my⟩, ⟨mon, mn⟩⟩ := v
      have hv := (lzAllF_iff sec).1 hs _ (lastF_mem el)
      have hk := lastF_key el
      simp only at hv hk
      subst hk
      have hmon : on = mon := hR _ _ _ hon hv.1
      obtain ⟨y', ey⟩ := Option.isSome_iff_exists.1 (lazeCopy_some y my hy hv.2.1)
      obtain ⟨n', en⟩ := Option.isSome_iff_exists.1 (lazeCopy_some n mn hn hv.2.2)
      obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 (copyF_some rest hr sec hs)
      simp [hmon, ey, en, er]

theorem copyB_some : ∀ (bd : List (Nat × Laze CSet)), LzAllB P R bd →
    ∀ (sec : List (Nat × Laze CSet)), LzAllB P R sec → (copyB bd sec).isSome
  | [], _, sec, _ => rfl
  | (o, l) :: rest, ⟨hl, hr⟩, sec, hs => by
    simp only [copyB]
    cases el : lastB sec o with
    | none =>
      simp only [Option.isSome_map]
      exact copyB_some rest hr sec hs
    | some v =>
      obtain ⟨o', mm⟩ := v
      have hv := (lzAllB_iff sec).1 hs _ (lastB_mem el)
      simp only at hv
      obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (lazeCopy_some l mm hl hv)
      obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 (copyB_some rest hr sec hs)
      simp [ec, er]
end
end

#check @LabRel
#check @LabExt
#check @labRel_mono
#check @labExt_trans
#check @lazeCopy_some
#check @copyF_some
#check @copyB_some

end Compiler
end Formalization
