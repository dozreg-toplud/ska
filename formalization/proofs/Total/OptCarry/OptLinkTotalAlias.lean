import proofs.Total.OptCarry.OptLinkTotalSwitch

/-!
# `+alias` returns: the places where the model crashes

* **`ReadsIn n bl`**: every register that a reachable block reads is defined in the map or is below `n`.  Without it
  `+alias` does not return at every number of arguments: on the one block `[%cel 1] [%bom ~]` with `n = 1` it looks up
  the facts of register `1`, which neither the entry (`0 .. n-1`) nor a definition gives, and crashes (`got:by`), as
  the Hoon does.
* The choice `pick` must pick a member of its list, or the model crashes on `[%imm 5 1] [%imm 5 2] [%inc 2 3]` (the
  `%inc` reads the register that `pick` gave for `2`).

The places where the model returns `none`, in `aliasBlock` (block `o` of `topo`, `pre = g.rev o`):
* `B1`, `B4`: `got` of `o` in the blocks (`TopoOK`: every member is a block);
* `S1`: the facts `g.info p` of every `p ∈ pre` (walked before `o`);
* `S2`: the block `g.new p` of the one predecessor;
* `S3`, `S5`: a one-predecessor `%brn` / `%clq` with no target `o`;
* `S3`, `S4`, `S5`: the `jab` of the test register in the facts of `p`;
* `B3`: the immediates `g.imms p` of every `p ∈ pre`;
* `E1`: `g.new p` of every `p ∈ pre` (`aliasEdges`);
* `I1`: an edge with fewer arguments than `o` has parameters (`aliasIn`);
* `I2`, `I3`: the facts of `p` and of the register an edge passes;
* `O1` .. `O6`: the facts of the register a `%inc`, `%con` (two), `%hed`, `%tal`, `%cel`, `%lob` reads, under `old`
  (`aliasOp`);
* `F1`: a two-way end with arguments (`aliasFin`);
* `F2` .. `F4`: the facts of the test register of a `%clq`, `%brn`, `%brz`.

`aliasFin_some` (here): the end returns once a two-way end passes no arguments and its test register has a fact.  The
other places are closed in `OptLinkTotalBody.lean`, `OptLinkTotalStart.lean`, `OptLinkTotalBlock.lean`,
`OptLinkTotalWalk.lean` and `OptLinkTotalWalkStep.lean`.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
open Formalization.Compiler

open Nock SkaModel

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-- **The field `DInvR` lacks**: every register a reachable block reads is
defined in the map or is an argument of the entry (below `n`). -/
def ReadsIn (n : Nat) (bl : Map Blob) : Prop :=
  ∀ o b i r, Opt.Reach bl o → HoonMap.get bl o = some b → Opt.ReadAt b i r → r ∈ Opt.allDefs bl ∨ r < n

/-- **`ReadsIn` on the blocks of `K`**: every register that a reachable block of `K`
reads is defined in the map or is below `n`.  `ReadsIn` gives it for every `K` (`ReadsIn.k`); the
proof that `+optimize` returns asks it at `K` = the blocks that are not fold-dead, the proofs of the walk ask it
at `K` = the blocks the walk of `+alias` keeps (`KeptBy`). -/
def ReadsInK (n : Nat) (bl : Map Blob) (K : Nat → Prop) : Prop :=
  ∀ o b i r, Opt.Reach bl o → K o → HoonMap.get bl o = some b → Opt.ReadAt b i r → r ∈ Opt.allDefs bl ∨ r < n

theorem ReadsIn.k {n : Nat} {bl : Map Blob} (h : ReadsIn n bl) (K : Nat → Prop) : ReadsInK n bl K :=
  fun o b i r ho _ hb hr => h o b i r ho hb hr

theorem readsIn_of_k {n : Nat} {bl : Map Blob} {K : Nat → Prop} (h : ReadsInK n bl K) (hK : ∀ o, K o) :
    ReadsIn n bl :=
  fun o b i r ho hb hr => h o b i r ho (hK o) hb hr

end

/-! ## The witness -/

namespace AliasWit
open Opt

end AliasWit

/-! ## The ops and the ends -/

theorem mem_erase2 (s d : Nat) : s ∈ [s, d].erase d := by
  by_cases h : s = d
  · subst h; simp
  · simp [List.erase_cons, Ne.symm h, h]

theorem mem_erase3 (h t d : Nat) : h ∈ [h, t, d].erase d ∧ t ∈ [h, t, d].erase d := by
  by_cases e1 : h = d
  · subst e1; simp
  · by_cases e2 : t = d
    · subst e2; simp [List.erase_cons, e1]
    · simp [List.erase_cons, e1, e2, Ne.symm e1, Ne.symm e2]

/-- **`F1` .. `F4`**: an end returns once a two-way end passes no arguments
and the test register of a `%clq`, `%brn`, `%brz` has a fact under `old`. -/
theorem aliasFin_some (old : Nat → Nat) (loc : Opt.AInfo) (rev : Nat → List Nat) (f : Bool) (o : Nat)
    (fin : Termin) (h2 : twoWay fin = true → ∀ j ∈ Opt.getJmps fin, j.args = [])
    (hs : ∀ s, s ∈ (Opt.finRegs fin).head? → twoWay fin = true → (∀ l r z o', fin ≠ Termin.eqq l r z o') →
      (loc (old s)).isSome) :
    (Opt.aliasFin old loc rev f o fin).isSome := by
  cases fin with
  | clq s z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, ite_false, Option.isSome_map]
    exact hs s (by simp [Opt.finRegs]) rfl (fun _ _ _ _ e => by cases e)
  | eqq l r z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, ite_false]
    split <;> rfl
  | brn s z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, ite_false, Option.isSome_map]
    exact hs s (by simp [Opt.finRegs]) rfl (fun _ _ _ _ e => by cases e)
  | brz s z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, ite_false, Option.isSome_map]
    exact hs s (by simp [Opt.finRegs]) rfl (fun _ _ _ _ e => by cases e)
  | _ => rfl

end TotOpt
end SkaModel
end Formalization
