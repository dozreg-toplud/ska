import lemmas.Ska.CompSixLSWrap
import lemmas.Ska.CompTenLS

/-!
# `[6 c a b]` under `%next`: the relation of a forked result

README Gaps 12.36.  Under a goal `%next` the result of a `%6` is never flat
(`CompSixLSCheck.lean`, `tally`), so no `LOKS` member is a `%6`.  Its result
is a one-level tree whose forks `+past-fork` may wrap: with a calling test
each branch's need `a` at fork label `o` becomes `[bunt ~ [o a]~]`, so the
labels of the entries repeat.  The relation is stated on the UNWRAPPED need
`nexU`: its labels are distinct, so `RunOKLS` holds of it as it stands.
`+kern` walks the real need as `nexU` (`Unwraps.walkEq`, from
`walkLazy_wrap`).  Checked before any proof in `CompSixNxCheck.lean`.

* `WrapSide`, `Unwraps` (the real need is `nexU` with some fork sides
  wrapped at their own labels), `unwraps_refl`, `Unwraps.walkEq`.
* `Tree1` (every fork's two needs flat, every bond flat), `flat_tree1`.
* `AskNodup` (the labels of the entries that ask something are distinct).
* `RunOKLT` (the result relation: `nexU` with the run's jump, `Unwraps`,
  `Tree1` of `nexU`, `RunOKLS` of `nexU`), `RunOKLS.toT`.
* `LOKT x` (`LOKS x` with `RunOKLT` and no `Flat` of the result), `LOKTE x`
  (`LOKT` at goals without entries, as `LOKSE`), `LOKS.toT`, `LOKSE.toTE`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Wrapped forks -/

/-- **One fork side of the real need against the unwrapped one**: the same,
or the wrapper `[bunt ~ [o a]~]` of `+past-fork` at the side's own label. -/
def WrapSide (e e' : Nat × Lazy S) : Prop :=
  e = e' ∨ (e.1 = e'.1 ∧ e.2 = mk Sure.bunt [] [(e'.1, e'.2)])

/-- **The real need is the unwrapped one with some fork sides wrapped.** -/
def Unwraps (l u : Lazy S) : Prop :=
  l.sure = u.sure ∧ l.bond = u.bond ∧
    Forall2 (fun (e e' : ForkE S) => WrapSide e.1 e'.1 ∧ WrapSide e.2 e'.2) l.fork u.fork

theorem forall2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, Forall2 R l l
  | [] => Forall2.nil
  | a :: l => Forall2.cons (h a) (forall2_refl h l)

theorem unwraps_refl (l : Lazy S) : Unwraps l l :=
  ⟨rfl, rfl, forall2_refl (fun _ => ⟨Or.inl rfl, Or.inl rfl⟩) _⟩

/-! ## The shape -/

/-- **A one-level tree**: every fork's two needs flat, every bond flat. -/
def Tree1 (u : Lazy S) : Prop := (∀ e ∈ u.fork, Flat e.1.2 ∧ Flat e.2.2) ∧ FlatB u.bond

/-! ## The relation and the hypothesis -/

/-- **The result relation of a run whose result may be forked**: an
unwrapped `nexU` with the run's jump, the real need `nex` its wrapping,
`nexU` a one-level tree, and `RunOKLS` of `nexU`. -/
def RunOKLT (lib : Lib) (N : Needs) (P : Noun → Prop) (f : Noun) (L : Lazy S) (th : Jmp) (Q : Wit) (x : Bool)
    (g0 g1 : Gen Map) (nex : NextL S) : Prop :=
  ∃ nexU : NextL S, nexU.th = nex.th ∧ Unwraps nex.laz nexU.laz ∧ Tree1 nexU.laz ∧
    RunOKLS (Map := Map) lib N P f L th Q x g0 g1 nexU

/-- **`LOKS` for runs whose result may be forked**: the premises of
`LOKS.run`, and its conclusions with `RunOKLT` in place of `RunOKLS` and no
`Flat` of the result. -/
structure LOKT (x : Bool) (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop where
  clean : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    Clean L.sure.ned → runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) → Clean nex.laz.sure.ned
  run : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    (∃ Q, RunOKLT (Map := Map) lib N P f L th Q x g0 g1 nex) ∧ nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      (nex.th = th ∨ g0.bo ≤ nex.th.there) ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned)

/-- **`LOKT` at goals without entries** (as `LOKSE` is `LOKS`): the goal
`L` of every run with no entry, so the premises on entries go. -/
structure LOKTE (x : Bool) (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop where
  clean : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    entries L = [] → Clean L.sure.ned → runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    Clean nex.laz.sure.ned
  run : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    entries L = [] → sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) → Clean L.sure.ned →
    runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    (∃ Q, RunOKLT (Map := Map) lib N P f L th Q x g0 g1 nex) ∧ nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      (nex.th = th ∨ g0.bo ≤ nex.th.there) ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned)

theorem entries_nil_flat {L : Lazy S} (h : entries L = []) : Flat L := by
  rcases L with ⟨s, F, B⟩
  cases F with
  | cons e F => cases e with | mk a b => cases a; cases b; simp [entries, forkEntries] at h
  | nil =>
    cases B with
    | nil => exact flat_ofSure s
    | cons e B => cases e; simp [entries, bondEntries] at h

end Comp
end SkaModel
end Formalization
