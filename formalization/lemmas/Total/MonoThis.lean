import lemmas.Total.PreStraight
import lemmas.Total.UnaryDone
import lemmas.Total.InstanceX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The straight of `+compile-unary` takes the whole subject (track TOT, run twenty-five)

Track OPT's clause `one` of the contract (`lemmas/Opt/OptStepInst.lean`) asks that an entry of `mono.cache` has
at most one argument.  The fifth conjunct of `OptOK` gives `countArgs s.need = some s.nargs` for every straight;
for a straight of `mono.cache` the need itself is `this`, because `+compile-unary` ends in `+to-straight` of
`[%this sub]`.  This file proves it from the text of the model, with no premise:

* **`toStraightF_this`**: `+to-straight` of `[%this sub]` returns a straight with the need `this` and one
  argument;
* **`unaryText_this`**, **`compileUnary_this`**, **`demandRun_this`**: so does the model of `+compile-unary`, at
  every fuel;
* **`unaryArmX_this`**: so does the compile arm of the instance.

The clause of the invariant is the field `one` of `InvXW` (`StartWhole.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-- **`+to-straight` of `[%this sub]`**: the need of the straight is `this`, and it has one argument. -/
theorem toStraightF_this {cond : TM (Nat × List Nat)} {blocks : TM Blob} {sub o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks (Need.this sub) o = some str) : str.need = NeedOrd.this ∧ str.nargs = 1 := by
  refine ⟨?_, (toStraightF_spec h).choose_spec.2.1⟩
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    have hrun : isRun (flattenNeed (Need.this sub)) sub 0 = true := by
      simp [flattenNeed, isRun]
    have hlen : (flattenNeed (Need.this sub)).length = 1 := rfl
    have hhd : (flattenNeed (Need.this sub)).headD 0 = sub := rfl
    simp only [hs, Option.bind_some, hrun, hlen, hhd, Bool.true_and] at h
    have hin : rewriteInput (rer cond (hasProxies cond) true (renReg sub 1)) (Need.this sub) (0, HoonMap.empty) =
        some (NeedOrd.this, (0, HoonMap.empty)) := by
      unfold rewriteInput
      rw [if_pos rfl]
      have := (IsP.bind (isP_rer cond (hasProxies cond) (renReg sub 1) sub)
        (fun _ _ => IsP.pure (rfl : NeedOrd.this = NeedOrd.this))) (0, (HoonMap.empty : TM Nat))
      exact this
    rw [hin] at h
    simp only [Option.bind_some, countArgs] at h
    cases hp : hasProxies cond with
    | false =>
      rw [hp] at h
      simp only [Bool.not_false, if_true] at h
      obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    | true =>
      rw [hp] at h
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
      obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

/-- The text of `+compile-unary` returns a straight with the need `this` and one argument. -/
theorem unaryText_this {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {str : Straight TM}
    (h : unaryText env snd nm = some str) : str.need = NeedOrd.this ∧ str.nargs = 1 := by
  unfold unaryText at h
  obtain ⟨⟨nex, s1⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact toStraightF_this h

/-- `+compile-unary` of the driver returns a straight with the need `this` and one argument. -/
theorem compileUnary_this {T : Drv.Tab} {n : Nat} {scc order : List Bell} {func : Bell} {c : Drv.Cache}
    {log : List Drv.Ev} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (h : Drv.compileUnary T n scc order func c log = some u) : u.1.need = NeedOrd.this ∧ u.1.nargs = 1 := by
  unfold Drv.compileUnary at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nm, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [unaryDone_eq] at hs
  exact unaryText_this hs

/-- `+compile-unary` with the cache the Hoon leaves returns a straight with the need `this` and one argument. -/
theorem demandRun_this {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell}
    {func : Bell} {c : Drv.Cache} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (h : demandRun T n pl cands scc order func c = some u) : u.1.need = NeedOrd.this ∧ u.1.nargs = 1 := by
  unfold demandRun at h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact compileUnary_this (u := v) hv

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The compile arm `+compile-unary` of the instance** returns a straight with the need `this` and one
argument, at every fuel. -/
theorem unaryArmX_this {fS : SccFuel M} {fU : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {func : Bell} {c : PokeM.Cache M TM (CRX M)} {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX fS fU func scc L j h c = some u) : u.1.1.need = NeedOrd.this ∧ u.1.1.nargs = 1 := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw
  exact demandRun_this hw

#print axioms toStraightF_this
#print axioms unaryArmX_this

end Formalization.SkaModel.Total
