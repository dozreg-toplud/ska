import lemmas.Run.Model.Ska.NommA
import lemmas.Run.Model.Ska.CompDirect
import lemmas.Ska.NommAgree

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The reference over answers (`nommA`): its facts

`nommA` (`Run/Model/Ska/NommA.lean`) is the text of `nommF` with the direct calls answered by `ask`, the indirect
ones by `askN`, both by fuel, and the frame of `%mean` given by `frm`.  Here:

1. `CallAns.ref`, `nommA_ref`: at the answers of the reference itself (`askRef`, `minkF`, the frame
   `(Tag.mean, trap)`) it IS `nommF`, at every fuel.
2. `CallAns.Mono`, `nommA_succ_le`, `nommA_le`: where the answers grow with the fuel, `nommA` grows with the fuel.

(The facts that the walk of (RUN) takes of it at any answers come with the port of the walk: a nomm with no call,
a product over answers is a product of the reference.)

Track BWD (Fable 5.2), 2026-12-22.  No premise. -/

namespace Formalization.SkaModel

open Nock Formalization.SkaModel.Comp

/-! ## 1. The reference is the instance at its own answers -/

/-- A direct call answered by the reference of the callee with the fuel `n`. -/
def askRef (code : Bell → Option Nomm) (gul : Noun) (n : Nat) : Trace → Noun → Bell → Option Tone :=
  fun t s b => (code b).bind fun nb => nommF libT gul code n t s nb

/-- One level of the reference is one level over answers, with the calls answered by the recursion and the frame
of the reference at `%mean`. -/
theorem nommStepA_self (lib : Lib) (gul : Noun) (code : Bell → Option Nomm)
    (go : Trace → Noun → Nomm → Option Tone) (mk : Trace → Noun → Noun → Option Tone) :
    nommStepA lib gul (fun t s b => (code b).bind fun nb => go t s nb) go mk (fun _ _ trap => (Tag.mean, trap)) =
      nommStep lib gul code go mk := by
  funext t s nm
  cases nm with
  | n2 p q i =>
    cases i with
    | none => rfl
    | some bk => cases bk; rfl
  | _ => rfl

/-- The answers of the reference itself. -/
def CallAns.ref (code : Bell → Option Nomm) (gul : Noun) : CallAns where
  ask := askRef code gul
  askN := minkF libT gul

/-- **The reference is the reference over its own answers**, at every fuel. -/
theorem nommA_ref (code : Bell → Option Nomm) (gul : Noun) :
    ∀ n, nommA libT gul (CallAns.ref code gul) n = nommF libT gul code n
  | 0 => rfl
  | n + 1 => by
    show nommStepA libT gul (askRef code gul n) (nommA libT gul (CallAns.ref code gul) n)
      (minkF libT gul n) (fun _ _ trap => (Tag.mean, trap)) =
        nommStep libT gul code (nommF libT gul code n) (minkF libT gul n)
    rw [nommA_ref code gul n]
    exact nommStepA_self libT gul code _ _

/-! ## 2. The fuel -/

/-- One level over answers grows with the answers and with the recursion. -/
theorem nommStepA_mono (lib : Lib) (gul : Noun) {ask ask' : Trace → Noun → Bell → Option Tone}
    {go go' : Trace → Noun → Nomm → Option Tone} {mk mk' : Trace → Noun → Noun → Option Tone}
    (frm : Bell → Option Noun → Noun → Frame)
    (ha : ∀ t s b, OptLe (ask t s b) (ask' t s b)) (hg : ∀ t s nm, OptLe (go t s nm) (go' t s nm))
    (hm : ∀ t s f, OptLe (mk t s f) (mk' t s f)) (t : Trace) (s : Noun) (nm : Nomm) :
    OptLe (nommStepA lib gul ask go mk frm t s nm) (nommStepA lib gul ask' go' mk' frm t s nm) := by
  cases nm with
  | cons p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n0 _ => exact OptLe.refl _
  | n1 _ => exact OptLe.refl _
  | n2 p q info =>
    cases info with
    | none => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => hm _ _ _
    | some i => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => ha _ _ _
  | n3 p => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n4 p => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n5 p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n6 p q r =>
    refine OptLe.tbind (hg _ _ _) fun v => ?_
    split
    · exact hg _ _ _
    · exact hg _ _ _
    · exact OptLe.refl _
  | n7 p q => exact OptLe.tbind (hg _ _ _) fun _ => hg _ _ _
  | n10 a v q =>
    simp only [nommStepA]
    split
    · exact OptLe.refl _
    · exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11s _ q _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11d _ h q _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n12 p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | mean p _ q _ _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _

/-- **The answers grow with the fuel.** -/
structure CallAns.Mono (ans : CallAns) : Prop where
  ask : ∀ n t x b, OptLe (ans.ask n t x b) (ans.ask (n + 1) t x b)
  askN : ∀ n t u f, OptLe (ans.askN n t u f) (ans.askN (n + 1) t u f)

/-- The answers of the reference grow with the fuel. -/
theorem CallAns.ref_mono (code : Bell → Option Nomm) (gul : Noun) : (CallAns.ref code gul).Mono where
  ask := fun n t x b r h => by
    have h' : (code b).bind (fun nb => nommF libT gul code n t x nb) = some r := h
    show (code b).bind (fun nb => nommF libT gul code (n + 1) t x nb) = some r
    cases hb : code b with
    | none => rw [hb] at h'; cases h'
    | some nb => rw [hb] at h'; exact nommF_succ_le libT gul code n t x nb r h'
  askN := fun n t u f => minkF_succ libT gul n t u f

/-- Where the answers grow with the fuel, the reference over them grows with the fuel. -/
theorem nommA_succ_le (lib : Lib) (gul : Noun) {ans : CallAns} (h : ans.Mono) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommA lib gul ans n t s nm) (nommA lib gul ans (n + 1) t s nm)
  | 0, _, _, _ => fun _ h' => by cases h'
  | n + 1, t, s, nm =>
    nommStepA_mono lib gul ans.frm (fun t s b => h.ask n t s b)
      (fun t s nm => nommA_succ_le lib gul h n t s nm) (fun t s f => h.askN n t s f) t s nm

theorem nommA_le (lib : Lib) (gul : Noun) {ans : CallAns} (h : ans.Mono) {n m : Nat} (hle : n ≤ m)
    (t : Trace) (s : Noun) (nm : Nomm) : OptLe (nommA lib gul ans n t s nm) (nommA lib gul ans m t s nm) := by
  induction hle with
  | refl => exact OptLe.refl _
  | step _ ih => exact fun r hr => nommA_succ_le lib gul h _ t s nm r (ih r hr)

#print axioms nommA_ref
#print axioms nommA_le

end Formalization.SkaModel
