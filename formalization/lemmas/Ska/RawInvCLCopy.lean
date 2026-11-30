import lemmas.Ska.RawInvCLFrameRun

/-!
# The run-level liveness with calls: `+copy`

README Gaps 14 (b), track D.  The step that closes `%5`, cons, `%10` and the
call `%2`: `copyL first second` merges the result `first` of the second run
with the parked result `second` of the first run (its continuation at
`s2`).

* `LabUniq l`: at every node of the tree the bonds lie at distinct labels
  and the forks at distinct `yes` labels.  `+copy` merges by label: with two
  bonds of `second` at one label it keeps one and drops the other's need
  (`gD` of `RawInvCLCheckCopy.lean`), so the spec is false without it.
* `TreesApart`: the registers of the two trees are apart.
* **`CopySpecL`**: the spec of `+copy` (checked at every copy of every run
  of `PlainN`, `RawInvCLCheckCopy.lean`): `IL` of the merged goal, and a
  register live at the merged entry is live at `first.th.there` with the
  kills of both trees (`second`'s entered at `s2`).  Not proved yet.
* `copyNeed_dist`: the merged sure need is `Distinct` when the two needs
  are distinct, apart and below `re`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **At every node of the tree, bonds at distinct labels and forks at
distinct `yes` labels.** -/
def LabUniq (l : Lazy S) : Prop :=
  ∀ e ∈ ((0 : Nat), l) :: entries l, (e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup

/-- **The registers of two trees are apart.** -/
def TreesApart (o1 : Nat) (l1 : Lazy S) (o2 : Nat) (l2 : Lazy S) : Prop :=
  ∀ e ∈ (o1, l1) :: entries l1, ∀ e' ∈ (o2, l2) :: entries l2, ∀ y, NMem e.2.sure.ned y → ¬ NMem e'.2.sure.ned y

/-- **The spec of `+copy`** (checked by `copyC` of `RawInvCLCheckCopy.lean`
at every copy of the 2,856 `PlainN` runs under the seven goals; false
without `LabUniq`): the merged goal holds `IL`, and a register live at its
entry, the merged tree killing its needs, is live at `first.th.there` in the
unproxied blocks before the copy with the outer kills, those of `second`'s
tree entered at `s2` and those of `first`'s tree. -/
def CopySpecL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop :=
  ∀ (K : Nat → Nat → Prop) (first : NextL S) (second : Lazy S) (s2 : Nat) (g g' : Comp.Gen Map) (nex : NextL S),
    IL K first.goal g → IL K (CGoalL.next second (jmp0 s2)) g →
    TreesApart first.th.there first.laz s2 second → LabUniq first.laz → LabUniq second →
    copyL first second g = some (nex, g') →
    IL K nex.goal g' ∧ ∀ r, LiveK (unpM g') (fun x y => K x y ∨ lazK nex.th.there nex.laz x y) nex.th.there r →
      LiveK (unpM g) (fun x y => (K x y ∨ lazK s2 second x y) ∨ lazK first.th.there first.laz x y)
        first.th.there r

/-! ## The merged sure need -/

end Raw
end SkaModel
end Formalization
