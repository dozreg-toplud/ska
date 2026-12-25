import proofs.Sound.Optimizer.OptStepInst
import proofs.Sound.Optimizer.EntryPathD

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The field `entry` of `CacheOpt` from two static clauses

`CacheOpt.entry` asks `EntryOK` of every entry of the two caches, against every oracle.  `Glue.entryOK_ofK` gives
`EntryOK` from four static facts of the blocks: `DefFirst` and `ReadsIn` (both in `Total.OptOK`, which
the invariant of the pokes gives of every entry), a poison certificate (`Glue.PoisAnn`) and a cell annotation (`Glue.CelAnn`).

* `StaticAnn c`: the two clauses of a straight, `∃ W, Glue.PoisAnn (HoonMap.get c.blocks) W` and
  `∃ K, Glue.CelAnn c.blocks K`.
* A SUFFICIENT flat form of the poison certificate (`PoisFlatV`, `StraightCarry.lean`; here its step along a body, `poisAt_flat`),
  with no path and no branch fact: a set `Z`
  of registers that holds every parameter a reachable jump passes `~` or a register of `Z`, and the destination of
  every `%mov` from a register of `Z`, and that no reachable op or end really reads.  It holds where the only `~` is
  the one of a deferred `%mean` (`+soft-emit`).  It is NOT the general clause: where `+sect` threads a register
  through a join (`$cond`), the join parameter gets `~` on one side and is read in a lazy block behind a re-test of
  the branch's flag, so the certificate needs the facts of the branches.
* **`entryAll_of_ok`**: `EntryAll lib c args` from `Total.OptOK c`, `StaticAnn c` and `c.nargs ≤ args.length`.
* **`cacheOpt_of`**: `CacheOpt` of a state with the invariant `InvXN`, from `Keeps` and `StaticAnn`
  of every entry.

`StaticAnn` is proved in `GapStatic.lean`.  It speaks of a straight BEFORE `+optimize` (an entry of a cache): a fact of the code
as `+run` emits it (`~` is passed at the join of a deferred `%mean` of `+soft-emit` and at a join of `+sect`; `%hed`
and `%tal` come behind a `%cel` or the yes edge of a `%clq`), carried through `+to-straight` and the member finish.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Total Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

section Flat
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-- The registers that may hold `~` along a body stay in `Z`. -/
theorem poisAt_flat {body : List Pole} {P Z : Nat → Prop} (hP : ∀ r, P r → Z r)
    (hm : ∀ q s d, q ∈ body → movSrc q = some s → aliasDst q = some d → Z s → Z d) :
    ∀ i r, poisAt body P i r → Z r
  | 0, r, h => hP r h
  | i + 1, r, h => by
    simp only [poisAt] at h
    split at h
    · rename_i q hq
      split at h
      · rename_i hd
        obtain ⟨s, hs, h⟩ := h
        exact hm q s r (List.mem_of_getElem? hq) hs hd (poisAt_flat hP hm i s h)
      · exact poisAt_flat hP hm i r h
    · exact poisAt_flat hP hm i r h

end Flat

/-- **The two static clauses of a straight**: a poison certificate and a cell annotation. -/
def StaticAnn (c : Straight TM) : Prop :=
  (∃ W, PoisAnn (HoonMap.get c.blocks) W) ∧ ∃ K, CelAnn c.blocks K

/-- **`EntryOK` against every oracle, of a straight with the input invariant of `+optimize` and the two static
clauses**, on at least `nargs` values. -/
theorem entryAll_of_ok {lib : Lib} {c : Straight TM} (h : Total.OptOK c) (hA : StaticAnn c) {args : List Noun}
    (hn : c.nargs ≤ args.length) : EntryAll lib c args := by
  obtain ⟨ρ, L, -, hJ, -, hR, -⟩ := h
  obtain ⟨⟨W, hW⟩, K, hK⟩ := hA
  intro σ O gul st t
  exact entryOK_ofK hJ.2.1 hR hW hK hn lib O gul st t

namespace QRetO

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`CacheOpt` of a state with the invariant**, from `Keeps` and the two static clauses of every entry of the two
caches.  The library of `EntryOK` is free: the static facts do not read it. -/
theorem cacheOpt_of {lib lib' : Lib} {RG : R → Prop} {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXN (M := M) (H := H) lib RG st)
    (hK : ∀ b c c', Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
      optArm passesH c = some c' → Keeps c c')
    (hS : ∀ b c, Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c → StaticAnn c) :
    CacheOpt lib' st where
  keeps := hK
  entry := fun b c args hm hn => by
    have hO : Total.OptOK c := by
      rcases hm with hm | hm
      · exact hI.inv.inv.mono b c hm
      · exact hI.nary b c hm
    exact entryAll_of_ok hO (hS b c hm) hn

end QRetO

end Opt
end SkaModel
end Formalization
