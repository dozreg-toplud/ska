import lemmas.Ska.OptCntBack
import lemmas.Ska.OptTrimBrE
import lemmas.Ska.OptAliasPlainDriver

/-!
# (BR): `+optimize` keeps the code under `BrU` (track OPT, run three)

`optimize_keeps_plain` (`lemmas/Ska/OptAliasPlainDriver.lean`) asks `DInvR` with the plain bracket of the trace
hints, which real code breaks at the join of a deferred `%mean` (`+soft-emit`).  This file runs the same driver
at `DInvR bl BrU`: the bracket up to keys that are not count-safe (`lemmas/Ska/OptTrimCnt.lean`).

* `brU_hops`, `brU_rub`, `brU_mid`, `brU_dead`, `brU_trim`: the five passes other than `+alias` keep `BrU`.  The
  first clause goes forward (`lemmas/Ska/OptTrimBrE.lean`), the second backward (`lemmas/Ska/OptCntBack.lean`).
* **`AliasBrU pick`: REFUTED in run four (see its doc comment for the witness).**  It is a hypothesis of the
  conditional lemmas below only, and no binder of the top.  It said: `+alias` keeps `BrU`.  `+alias` renames
  registers, and a key holds a register (`%clue`) or a list of them (`%defer`), so two keys can become one, and a
  key can become count-safe: rows (EXECUTED 2026-12-23, real Hoon, six points per round, 2,258 n-ary and 377 mono
  straights of set m4, the six wide sets and set S): the bracket up to the keys that are not count-consistent is
  0 false behind `+alias`, and that set of keys shrinks there on 18 + 5 straights (and behind no other pass).
* **`driverHypU_of`**, **`optimize_keeps_brU`**: every field of `DriverHyp` at `DInvR bl BrU`, from `AliasBrU`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

theorem brU_hops {fuel : Nat} {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat} {ch : Bool}
    {bl' : Map Blob} (hT : TopoInv bl topo rev) (hA : Acyclic bl)
    (h : removeHops fuel bl rev topo = some (ch, bl')) (hb : BrU bl) : BrU bl' := by
  obtain ⟨E, K, hK, hE⟩ := hb
  exact ⟨E, K, hops_trimBrE hT.1.1 hT.1.2.1 h hK, fun k hk hc => hE k hk (hops_cntBack hT hA h hc)⟩

theorem brU_rub {bl bl' : Map Blob} {ch : Bool} (h : removeUselessBranching bl = some (ch, bl')) (hb : BrU bl) :
    BrU bl' := by
  obtain ⟨E, K, hK, hE⟩ := hb
  exact ⟨E, K, rub_trimBrE h hK, fun k hk hc => hE k hk (rub_cntBack h hc)⟩

theorem brU_mid {fuel : Nat} {bl bl' : Map Blob} {ch : Bool} (hA : Acyclic bl)
    (h : removeEmptyMiddle fuel bl = some (ch, bl')) (hb : BrU bl) : BrU bl' := by
  obtain ⟨E, K, hK, hE⟩ := hb
  exact ⟨E, K, mid_trimBrE h hK, fun k hk hc => hE k hk (mid_cntBack hA h hc)⟩

theorem brU_dead {bl bl' : Map Blob} {topo : List Nat} (ht : TopoOK bl topo)
    (h : removeDeadCode bl topo.reverse = some bl') (hb : BrU bl) : BrU bl' := by
  obtain ⟨E, K, hK, hE⟩ := hb
  exact ⟨E, K, dead_trimBrE ht h hK, fun k hk hc => hE k hk (dead_cntBack ht h hc)⟩

theorem brU_trim {bl bl' : Map Blob} {topo : List Nat} {rev : Map (List Nat)} (hT : TopoInv bl topo rev)
    (h : trimTraceHints bl topo rev = some bl') (hb : BrU bl) : BrU bl' := by
  obtain ⟨E, K, hK, hE⟩ := hb
  obtain ⟨K', hK'⟩ := trim_trimBrE h hK fun uf hu k hk => by
    cases hf : uf k with
    | true => exact Or.inl rfl
    | false => exact absurd (trimWalk_cnt hT.1 hT.2 hu hf) (hE k hk)
  exact ⟨E, K', hK', fun k hk hc => hE k hk (trim_cntBack hT.1 hT.2 h hc)⟩

/-- **REFUTED (run four, 2026-12-23): `+alias` does NOT keep `BrU`; this statement is FALSE for every `pick`**
(THEOREM `AliasBrUFalse.not_aliasBrU`, `lemmas/Ska/OptAliasBrUFalse.lean`).  Do
not discharge anything through it; it is kept only because the lemmas below are true implications and show the
shape of the driver proof for the invariant that replaces `BrU`.

THE WITNESS (one block, `n-args` 1, no jump; `topo = [0]`, `rev` empty): block `0` has no parameter, the body
`[mov 0 1, mov 0 2, hdp mean 0 f, hdp spot 0 f, hde mean 1 f, hde spot 2 f]` and the end `don 0`.  `DInvR bl BrU`
holds: the structural clauses are trivial, and `BrU bl` holds with `E` = the four keys (read as frames without key
the body is push, push, pop, pop; `(mean, 0)` and `(spot, 0)` reach the end `don` at count 1, `(mean, 1)` and
`(spot, 2)` are popped at count 0).  `+alias` drops the two `mov` and renames `1` and `2` to `0`: the body becomes
`[hdp mean 0 f, hdp spot 0 f, hde mean 0 f, hde spot 0 f]`.  There `(mean, 0)` and `(spot, 0)` are both count-safe
(no op can crash, each count goes up once and down once, `0` at the end), so `E` may hold neither, and the plain
bracket fails: the pop of `(mean, 0)` finds `(spot, 0)` on top.  So `BrU bl'` is false.

WHY, in general: `+alias` (1) merges keys (it renames the registers of the keys), (2) drops ops that can crash
(`cel`, `lob` of a known register), (3) cuts paths (a folded two-way end).  Each can make a key count-safe that was
not, and a count-safe key need not be bracketed (crossing frames).  The rows of run three saw (3) on real code (the
keys that are not count-consistent shrink behind `+alias` on 18 + 5 straights, the key keeping its name).  An
invariant that `+alias` keeps must say which frame a key off the bracket shares. -/
def AliasBrU (pick : List Nat → Nat) : Prop :=
  ∀ (n : Nat) (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) (f : Bool) (bl' : Map Blob),
    DInvR bl BrU → TopoInvR bl topo rev → aliasM pick n bl rev topo = some (f, bl') → BrU bl'

/-- **Every field of `DriverHyp` at `DInvR bl BrU`** (the contract: `KeepsB`), from `AliasBrU`: the invariants by
`driverTot_of`, and per pass `KeepsB` and `BrU` again. -/
theorem driverHypU_of {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimTraceHints)
    (hsw : P.switch = switchChains sfuel) (hAl : AliasBrU (Map := Map) pick) :
    DriverHyp fuel P (fun bl => DInvR bl BrU) TopoInvR where
  topo := fun bl topo hb h => (driverTot_of (fuel := fuel) hpick ha ht).topo bl topo hb.tot h
  hops := fun bl topo rev ch bl' hb hi h => by
    obtain ⟨-, d, t⟩ := (driverTot_of (fuel := fuel) hpick ha ht).hops bl topo rev ch bl' hb.tot hi h
    exact ⟨(hops_fieldD hb.1.1 hi.1 h).1, DInvR.br d (brU_hops hi.1 hb.1.1.2.1 h hb.1.2), t⟩
  rub := fun bl topo rev ch bl' hb h => by
    obtain ⟨-, d, t⟩ := (driverTot_of (fuel := fuel) hpick ha ht).rub bl topo rev ch bl' hb.tot h
    exact ⟨(rub_fieldD (topo := topo) (rev := rev) hb.1.1 h).1, DInvR.br d (brU_rub h hb.1.2), t⟩
  middle := fun bl topo rev ch bl' hb h => by
    obtain ⟨-, d, t⟩ := (driverTot_of (fuel := fuel) hpick ha ht).middle bl topo rev ch bl' hb.tot h
    exact ⟨(middle_fieldD (topo := topo) (rev := rev) hb.1.1 h).1, DInvR.br d (brU_mid hb.1.1.2.1 h hb.1.2), t⟩
  alias := fun n bl topo rev f bl' hb hi h => by
    rw [ha] at h
    obtain ⟨d, -, t⟩ := alias_fieldR hpick hb hi h
    exact ⟨alias_keepsB hpick (dInvR_dInvS hb) hi h, DInvR.br d (hAl n bl topo rev f bl' hb hi h), t⟩
  trim := fun bl topo rev bl' hb hi h => by
    obtain ⟨-, d, t⟩ := (driverTot_of (fuel := fuel) hpick ha ht).trim bl topo rev bl' hb.tot hi h
    rw [ht] at h
    exact ⟨fun c hc => by subst hc; exact trim_keeps_brU' hb.1.2 hi.1.1 hi.1.2 h,
      DInvR.br d (brU_trim hi.1 h hb.1.2), t⟩
  dead := fun bl topo rev bl' hb hi h => by
    obtain ⟨-, d, t⟩ := (driverTot_of (fuel := fuel) hpick ha ht).dead bl topo rev bl' hb.tot hi h
    exact ⟨fun c hc => by subst hc; exact dead_keeps c hi.1.1 h, DInvR.br d (brU_dead hi.1.1 h hb.1.2), t⟩
  switch := fun bl bl' hb h => by rw [hsw] at h; exact switch_field (switchKeepsM sfuel) bl bl' hb.1.1 h

/-- **`+optimize` keeps the code on blocks with `DInvR bl BrU`**, from `AliasBrU`. -/
theorem optimize_keeps_brU {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimTraceHints)
    (hsw : P.switch = switchChains sfuel) (hAl : AliasBrU (Map := Map) pick) {s s' : Straight Map}
    (hb : DInvR s.blocks BrU) (h : optimizeF fuel P s = some s') : Keeps s s' :=
  optimize_keeps (driverHypU_of hpick ha ht hsw hAl) hb h

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.optimize_keeps_brU
#print axioms Formalization.SkaModel.Opt.driverHypU_of
#print axioms Formalization.SkaModel.Opt.optimize_keeps_brU
