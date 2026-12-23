import lemmas.Top.GapTop

/-!
# `pend.jets` is not in the state of the model: what the binder `hpm` of the top then says (track ST, run one)

The Hoon's `%fast` branch of `+poke` (`desk/lib/nock-compilation.hoon` 9988 to 10016) writes `pend.jets.long-ska`:
with `reset` it is emptied (`+ska-cole-restore`, Hoon 1395), without `reset` it gains the cores registered by the
poke (`(uni-ju pend) ((dif-ju core.reg) old)`).  The state of the model (`JX`, `lemmas/Total/ScanLoop.lean` 56) has
no `pend`, and `fastPokeN` (`lemmas/Total/FastPoke.lean` 86) at the empty state returns ONE state for both values
of `reset`.

* **`fastPokeN_emptyN_reset`**: `fastPokeN (emptyN hot) true p = fastPokeN (emptyN hot) false p`, at every `p`.
* **`hpm_fast_reset`**: so, over EVERY bridge `B` with `hd0`, the binder `hpm` of `Top.fullTop` gives
  `pokeN cor (%fast & p) = pokeN cor (%fast | p)` at every `p`.

EXECUTED on the real Hoon (`S/st/fastpend.hoon`, `tools/hoon/runhoon.sh`, 2026-12-23): at `p = ~[[/a &+[[1 0] 0]]]`
the two pokes of the bunt core return and their cores DIFFER, in `pend.jets.long-ska` only (`{[/a {&+[[1 0] 0]}]}`
without `reset`, `~` with it).  The Nock side is executed, not a Lean theorem.  Together: `hpm` as the top states
it holds at no bridge, until the state of the model carries `pend.jets`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)

local instance libAtP' : LibAt libP := ⟨⟩

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- A treap with no pair lists nothing in `rep` order. -/
theorem rap_empty' {κ ν : Type} [DecidableEq κ] [TKey κ] : Treap.rap (Treap.empty : M κ ν) = [] := by
  cases h : Treap.rap (Treap.empty : M κ ν) with
  | nil => rfl
  | cons x l =>
    have hm : (x.1, x.2) ∈ Treap.rap (Treap.empty : M κ ν) := by rw [h]; exact List.mem_cons_self
    rw [Treap.mem_rap, Treap.get_empty] at hm
    cases hm

/-- **The model's `%fast` at the empty state does not read `reset`.** -/
theorem fastPokeN_emptyN_reset (hot : H) (p : Noun) :
    fastPokeN (M := M) (emptyN hot) true p = fastPokeN (emptyN hot) false p := by
  have e0 : XN.fresh (emptyN (M := M) hot).jets.reg = ⟨A 0, A 0, A 0, A 0, A 0⟩ := rfl
  have e1 : allSeeks (emptyN (M := M) hot).long.code = [] := by
    show (Treap.rap (Treap.empty : M Bell (VarEntry M))).map _ = []
    rw [rap_empty']; rfl
  have e2 : (emptyN (M := M) hot).jets.cole = Treap.empty := rfl
  unfold fastPokeN
  rw [e0, e1, e2]
  simp only [if_true, coleUpdate, Option.map_some, Bool.false_eq_true, if_false]

/-- **What `hpm` says of the two `%fast` pokes of the pill's core**: over every bridge with `hd0`, the Nock's
`+poke` returns the same noun with and without `reset`. -/
theorem hpm_fast_reset (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) {fold frozen : Bool} {hot : H}
    (hd0 : B.dec cor = some (emptyN hot))
    (hpm : PokeModelAt (pkTop B A0 softSpot fold frozen) (invTop B A0 softSpot fold frozen)) (p : Noun) :
    pokeN cor (Ovum.fast true p).toNoun = pokeN cor (Ovum.fast false p).toNoun := by
  have h0 : invTop B A0 softSpot fold frozen cor :=
    invStart_of B hd0 ⟨invGL_emptyN A0 libP (envTop softSpot) fold frozen _ hot, invQM_emptyN _ _ libP hot⟩
  have hi : ∀ r : Bool, Ska.Issued (Ovum.fast r p).toNoun := fun r => Or.inl (Or.inr ⟨flag r, p, rfl⟩)
  rw [hpm cor Assembly.corIn_cor h0 _ (hi true), hpm cor Assembly.corIn_cor h0 _ (hi false)]
  have e : pkTop B A0 softSpot fold frozen cor (Ovum.fast true p)
      = pkTop B A0 softSpot fold frozen cor (Ovum.fast false p) := by
    unfold pkTop pkOf
    rw [hd0]
    show ((pokeSF _ _ (emptyN hot) (Ovum.fast true p)).map _) = ((pokeSF _ _ (emptyN hot) (Ovum.fast false p)).map _)
    have ef : ∀ r : Bool, pokeSF (armsI A0 (envTop softSpot) fold frozen) (optArm passesH) (emptyN hot)
        (Ovum.fast r p) = (fastPokeN (emptyN hot) r p).map fun q =>
          (Prod.nil, { emptyN hot with jets := q.1, cache := q.2 }) := fun _ => rfl
    rw [ef true, ef false, fastPokeN_emptyN_reset]
  rw [e]

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.fastPokeN_emptyN_reset
#print axioms Formalization.SkaModel.Top.hpm_fast_reset
