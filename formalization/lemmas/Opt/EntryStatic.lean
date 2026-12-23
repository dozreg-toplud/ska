import lemmas.Opt.OptStepInst
import lemmas.Glue.EntryPathD

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The field `entry` of `CacheOpt` from two static clauses (track OPT, run one)

`CacheOpt.entry` asks `EntryOK` of every entry of the two caches, against every oracle.  `Glue.entryOK_ofK` gives
`EntryOK` from four static facts of the blocks: `DefFirst` and `ReadsIn` (both in the totality track's `OptOK`, which
its invariant holds of every entry), a poison certificate (`Glue.PoisAnn`) and a cell annotation (`Glue.CelAnn`).

* `StaticAnn c`: the two clauses of a straight, `∃ W, Glue.PoisAnn (HoonMap.get c.blocks) W` and
  `∃ K, Glue.CelAnn c.blocks K`.
* **`PoisFlat bl Z`**: a SUFFICIENT flat form of the poison certificate, with no path and no branch fact: a set `Z`
  of registers that holds every parameter a reachable jump passes `~` or a register of `Z`, and the destination of
  every `%mov` from a register of `Z`, and that no reachable op or end really reads.  It holds where the only `~` is
  the one of a deferred `%mean` (`+soft-emit`).  It is NOT the general clause: where `+sect` threads a register
  through a join (`$cond`), the join parameter gets `~` on one side and is read in a lazy block behind a re-test of
  the branch's flag, so the certificate needs the facts of the branches (track H5, 2026-12-08:
  `checks/Glue/MonoLeavesPoisAnnCheck.lean`, the path-insensitive clause false at 786 nomms of nested `%6`).
* **`poisAnn_of_flat`**: `PoisFlat bl Z` gives `Glue.PoisAnn`; `staticAnn_of_flat`.
* **`entryAll_of_ok`**: `EntryAll lib c args` from `Total.OptOK c`, `StaticAnn c` and `c.nargs ≤ args.length`.
* **`cacheOpt_of`**: `CacheOpt` of a state with the totality track's invariant `InvXN`, from `Keeps` and `StaticAnn`
  of every entry.

`StaticAnn` is NOT proved here.  It speaks of a straight BEFORE `+optimize` (an entry of a cache): a fact of the code
as `+run` emits it (`~` is passed at the join of a deferred `%mean` of `+soft-emit` and at a join of `+sect`; `%hed`
and `%tal` come behind a `%cel` or the yes edge of a `%clq`), carried through `+to-straight` and the member finish.
Executed on 25 sets (rows `OPT poisAnn`, `OPT poisFlat`, `OPT celAnn`, 2026-12-23): 0 false on 2425 straights of
the member finish, 2355 entries by arguments, 1253 entries by subject; `Z` is not empty at 127 of them (the joins
of a deferred `%mean`; no set of the 25 has a `~` of `+sect`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Total Formalization.SkaModel.TotOpt Formalization.SkaModel.TotOpt.Opt
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

section Flat
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-- **The flat poison certificate**: `Z` holds the registers that may hold `~`. -/
structure PoisFlat (bl : Map Blob) (Z : Nat → Prop) : Prop where
  /-- a parameter that a reachable jump passes `~`, or a register of `Z`, is in `Z` -/
  pass : ∀ o b j bt a, Reach bl o → HoonMap.get bl o = some b → j ∈ getJmps b.fin →
    HoonMap.get bl j.there = some bt → a ∈ bt.par.zip j.args →
    (a.2 = Option.none ∨ ∃ r, a.2 = some r ∧ Z r) → Z a.1
  /-- the destination of a `%mov` from a register of `Z` is in `Z` -/
  mov : ∀ o b q s d, Reach bl o → HoonMap.get bl o = some b → q ∈ b.body → movSrc q = some s →
    aliasDst q = some d → Z s → Z d
  /-- no op of a reachable block really reads a register of `Z` -/
  body : ∀ o b p r, Reach bl o → HoonMap.get bl o = some b → p ∈ b.body → r ∈ poleReads (A 1) p → ¬ Z r
  /-- no end of a reachable block really reads a register of `Z` -/
  fin : ∀ o b r, Reach bl o → HoonMap.get bl o = some b → r ∈ finReads b.fin → ¬ Z r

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

/-- The states of the certificate that `PoisFlat` gives: a reachable block, no fact, poison inside `Z`. -/
def flatW (bl : Map Blob) (Z : Nat → Prop) : Nat → BrFacts → (Nat → Prop) → Prop :=
  fun o F P => Reach bl o ∧ F = (fun _ => Option.none) ∧ ∀ r, P r → Z r

/-- **The flat certificate is a poison certificate.** -/
theorem poisAnn_of_flat {bl : Map Blob} {Z : Nat → Prop} (h : PoisFlat bl Z) :
    PoisAnn (HoonMap.get bl) (flatW bl Z) where
  start := ⟨Reach.zero, rfl, fun _ hr => hr.elim⟩
  body := fun o F P b i p r hW hb hp hr hpo => by
    obtain ⟨ho, -, hP⟩ := hW
    exact h.body o b p r ho hb (List.mem_of_getElem? hp) hr
      (poisAt_flat hP (fun q s d hq hs hd hz => h.mov o b q s d ho hb hq hs hd hz) i r hpo)
  fin := fun o F P b r hW hb hr hpo => by
    obtain ⟨ho, -, hP⟩ := hW
    exact h.fin o b r ho hb hr
      (poisAt_flat hP (fun q s d hq hs hd hz => h.mov o b q s d ho hb hq hs hd hz) _ r hpo)
  edge := fun o F P b j bo bt hW hb hj _ hbt => by
    obtain ⟨ho, -, hP⟩ := hW
    have hj' := edgeOuts_mem hj
    have hZ : ∀ r, poisAt b.body P b.body.length r → Z r :=
      poisAt_flat hP (fun q s d hq hs hd hz => h.mov o b q s d ho hb hq hs hd hz) _
    refine ⟨fun _ => Option.none, Z, ⟨Reach.jump ho hb hj', rfl, fun _ hr => hr⟩,
      fun r v hv => (by cases hv), fun q hq => ?_⟩
    rcases hq with ⟨-, hq⟩ | ⟨a, ha, e, h0 | ⟨r, hr, hq⟩⟩
    · exact hZ q hq
    · exact e ▸ h.pass o b j bt a ho hb hj' hbt ha (Or.inl h0)
    · exact e ▸ h.pass o b j bt a ho hb hj' hbt ha (Or.inr ⟨r, hr, hZ r hq⟩)

end Flat

/-- **The two static clauses of a straight**: a poison certificate and a cell annotation. -/
def StaticAnn (c : Straight TM) : Prop :=
  (∃ W, PoisAnn (HoonMap.get c.blocks) W) ∧ ∃ K, CelAnn c.blocks K

/-- The two clauses from the flat form of the first. -/
theorem staticAnn_of_flat {c : Straight TM} {Z : Nat → Prop} {K : Nat → Nat → Prop} (hZ : PoisFlat c.blocks Z)
    (hK : CelAnn c.blocks K) : StaticAnn c :=
  ⟨⟨_, poisAnn_of_flat hZ⟩, K, hK⟩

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

/-- **`CacheOpt` of a state with the totality track's invariant**, from `Keeps` and the two static clauses of every
entry of the two caches.  The library of `EntryOK` is free: the static facts do not read it. -/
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

#check @PoisFlat
#check @poisAnn_of_flat
#check @staticAnn_of_flat
#check @entryAll_of_ok
#check @QRetO.cacheOpt_of
#print axioms poisAnn_of_flat
#print axioms entryAll_of_ok
#print axioms QRetO.cacheOpt_of

end Opt
end SkaModel
end Formalization
