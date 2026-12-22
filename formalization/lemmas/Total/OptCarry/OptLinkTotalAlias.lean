import lemmas.Total.OptCarry.OptLinkTotalSwitch

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Compiler/OptLinkTotalAlias.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# `+alias` returns: the places where the model crashes

## A finding: `AliasRet` is false as stated

`AliasRet pick ρ L` (`OptLinkTotalPass.lean`) asks the model of `+alias` to
return for every number of arguments `n`, on blocks with `StInv`, `DInvR`
and `TopoInvR`.  It does not (`not_aliasRet`): the one block
`[%cel 1] [%bom ~]` (`wBl`) has `DInvR` (it defines no register, so
`DefFirst` and `DefOnceR` hold vacuously), but `+alias` with `n = 1` looks
up the facts of register `1`, which neither the entry (`0 .. n-1`) nor any
definition gives, and crashes (`got:by`), as the Hoon does.  `DefFirst`
speaks only of registers in `allDefs`; the registers below `n` are the
arguments of the entry (`entryInfo`), and nothing in `DInvR` relates the
registers read to `n`.  So `opt_gate_total`, which assumes `AliasRet`, holds
vacuously.  The field missing is **`ReadsIn n bl`**: every register that a
reachable block reads is defined in the map or is below `n`.  The examples
of the audit have it (`xbBlocks` reads the argument `1` with `n = 2`).

Also: with a `pick` that does not pick a member, the model crashes on
`[%imm 5 1] [%imm 5 2] [%inc 2 3]` (the `%inc` reads the register `pick`
gave for `2`), so the corrected statement `AliasRetN` is for a `pick` that
picks a member.

## The places where the model returns `none`

In `aliasBlock` (block `o` of `topo`, `pre = g.rev o`):
* `B1`, `B4`: `got` of `o` in the blocks (`TopoOK`: every member is a block);
* `S1`: the facts `g.info p` of every `p ∈ pre` (walked before `o`);
* `S2`: the block `g.new p` of the one predecessor;
* `S3`, `S5`: a one-predecessor `%brn` / `%clq` with no target `o`;
* `S3`, `S4`, `S5`: the `jab` of the test register in the facts of `p`;
* `B3`: the immediates `g.imms p` of every `p ∈ pre`;
* `E1`: `g.new p` of every `p ∈ pre` (`aliasEdges`);
* `I1`: an edge with fewer arguments than `o` has parameters (`aliasIn`);
* `I2`, `I3`: the facts of `p` and of the register an edge passes;
* `O1` .. `O6`: the facts of the register a `%inc`, `%con` (two),
  `%hed`, `%tal`, `%cel`, `%lob` reads, under `old` (`aliasOp`);
* `F1`: a two-way end with arguments (`aliasFin`);
* `F2` .. `F4`: the facts of the test register of a `%clq`, `%brn`, `%brz`.

Proved here, per op and per end: `aliasOp_some` (`O1` .. `O6`: the op
returns once every register it reads has a fact under `old`) and
`aliasFin_some` (`F1` .. `F4`: the end returns once a two-way end passes no
arguments, `TwoNA` of the input, and its test register has a fact).

Closed at the level of one kept block (third session), each place reduced
to a hypothesis on the state of the walk at `o`:
* `O1` .. `O6` over a whole body: `aliasBody_inv` (`OptLinkTotalBody.lean`),
  from a set `S` of registers with facts under `old`, closed facts (`AClo`)
  and immediates with facts (`IClo`);
* `S1` .. `S5`: `aliasStart_inv`; `B3`: `aliasStartImms_inv`; `E1`:
  `aliasEdges_inv`; `I1` .. `I3`: `aliasPars_inv` (`OptLinkTotalStart.lean`);
* `B1`, `B4` and all of them together: `aliasBlock_some`
  (`OptLinkTotalBlock.lean`), with the hypotheses listed in its header.
The walk invariant that gives the hypotheses of `aliasBlock_some` at every
kept block is `WInv` (`OptLinkTotalWalk.lean`), and the induction on
`aliasWalk` over `topo` is `winv_walk` (`OptLinkTotalWalkStep.lean`; the
dropped blocks, `pre = []` and `o ≠ 0`, return by `TopoOK` alone), so
`AliasRetN` holds (`aliasRetN_of`, see Gaps 13).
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

/-- **`ReadsIn` on the blocks of `K`** (track O8): every register that a reachable block of `K`
reads is defined in the map or is below `n`.  `ReadsIn` gives it for every `K` (`ReadsIn.k`); the
premise of `optTotal_of_inv` is `K` = the blocks that are not fold-dead, the proofs of the walk ask it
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
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, if_false, Option.isSome_map]
    exact hs s (by simp [Opt.finRegs]) rfl (fun _ _ _ _ e => by cases e)
  | eqq l r z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, if_false]
    split <;> rfl
  | brn s z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, if_false, Option.isSome_map]
    exact hs s (by simp [Opt.finRegs]) rfl (fun _ _ _ _ e => by cases e)
  | brz s z o' =>
    have hz := h2 rfl z (by simp [Opt.getJmps]); have ho := h2 rfl o' (by simp [Opt.getJmps])
    simp only [Opt.aliasFin, hz, ho, ne_eq, not_true_eq_false, or_self, if_false, Option.isSome_map]
    exact hs s (by simp [Opt.finRegs]) rfl (fun _ _ _ _ e => by cases e)
  | _ => rfl

end TotOpt
end SkaModel
end Formalization
