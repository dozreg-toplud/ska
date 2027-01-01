import proofs.Link.Restated.RevHops
import proofs.Link.Library.Lists
import proofs.Link.Library.JugOps
import proofs.Link.Molds.PoleList
import proofs.Link.Optimizer.OptPut

/-!
# `+remove-hops`: its two traps and its gate

`+remove-hops` rolls a gate over `topo`; the gate enters a trap over the chain of merges, and that trap a
trap over the arguments and the parameters.  Here each as one function with the cases written out (`hopSegO`,
`hopChainG`, `hopsStepG`), equal to the pieces of `removeHopsT` (`proofs/Link/Restated/RevHops.lean`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

variable {S : Type} [HoonSet S]

/-- The trap over `args-a`, `args-b`. -/
def hopSegO : List (Option Nat) → List Nat → List Pole → Option (List Pole)
  | [], [], ops => some ops
  | [], _ :: _, _ => none
  | _ :: _, [], _ => none
  | none :: as, p :: ps, ops => hopSegO as ps (Pole.imm (A 0) p :: ops)
  | some r :: as, p :: ps, ops => hopSegO as ps (Pole.mov r p :: ops)

theorem hopSegO_eq : ∀ (as : List (Option Nat)) (ps : List Nat) (ops : List Pole), hopSegO as ps ops = hopSeg as ps ops
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | none :: _, [], _ => rfl
  | some _ :: _, [], _ => rfl
  | none :: as, p :: ps, ops => by rw [hopSegO, hopSeg]; exact hopSegO_eq as ps _
  | some r :: as, p :: ps, ops => by rw [hopSegO, hopSeg]; exact hopSegO_eq as ps _

/-- The trap over the chain, with its `done`: the block put under `o-new`. -/
def hopChainG (bl : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat)) (onew : Nat)
    (new : TreapMap Hoon.mugF Blob) : Nat → Nat → Blob → List (List Pole) → S → Option (TreapMap Hoon.mugF Blob × S)
  | 0, _, _, _, _ => none
  | n + 1, o, ⟨par, body, fin⟩, segs, saw =>
    match fin with
    | .hop ⟨args, o1⟩ =>
      if getJa rev o1 = [] then none
      else if getJa rev o1 = [o] then
        match HoonMap.get bl o1 with
        | none => none
        | some ⟨p1, b1, f1⟩ =>
          match hopSegO args p1 b1 with
          | none => none
          | some seg => hopChainG bl rev onew new n o1 ⟨par, body, f1⟩ (seg :: segs) (HoonSet.put saw o1)
      else some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .hop ⟨args, o1⟩⟩, saw)
    | .clq s z o => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .clq s z o⟩, saw)
    | .eqq l r z o => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .eqq l r z o⟩, saw)
    | .brn s z o => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .brn s z o⟩, saw)
    | .brz s z o => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .brz s z o⟩, saw)
    | .jmp a v => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .jmp a v⟩, saw)
    | .jmf a v r => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .jmf a v r⟩, saw)
    | .jsp a s => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .jsp a s⟩, saw)
    | .jsf a s r => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .jsf a s r⟩, saw)
    | .don s => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .don s⟩, saw)
    | .dox v n => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .dox v n⟩, saw)
    | .bom r => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .bom r⟩, saw)
    | .lti a s z o => some (HoonMap.put new onew ⟨par, body ++ segs.reverse.flatten, .lti a s z o⟩, saw)

theorem hopChainG_eq (bl : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat)) (onew : Nat)
    (new : TreapMap Hoon.mugF Blob) : ∀ (n o : Nat) (b : Blob) (segs : List (List Pole)) (saw : S),
    hopChainG bl rev onew new n o b segs saw
      = (hopChainT bl rev n o b segs saw).map fun r => (HoonMap.put new onew r.1, r.2)
  | 0, _, _, _, _ => rfl
  | n + 1, o, ⟨par, body, fin⟩, segs, saw => by
    cases fin with
    | hop t =>
      obtain ⟨args, o1⟩ := t
      simp only [hopChainG, hopChainT]
      by_cases h1 : getJa rev o1 = []
      · simp only [ite_eq_left h1]; rfl
      · by_cases h2 : getJa rev o1 = [o]
        · have h2' : ¬ (getJa rev o1 ≠ [o]) := fun h => h h2
          simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h2']
          cases HoonMap.get bl o1 with
          | none => rfl
          | some b1 =>
            obtain ⟨p1, bb, f1⟩ := b1
            simp only [Option.bind_some, hopSegO_eq]
            cases hopSeg args p1 bb with
            | none => rfl
            | some seg => simp only [Option.bind_some]; exact hopChainG_eq bl rev onew new n o1 _ _ _
        · have h2' : getJa rev o1 ≠ [o] := h2
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h2']; rfl
    | _ => rfl

/-- The gate of the `+roll`. -/
def hopsStepG (fuel : Nat) (bl : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat)) (o : Nat)
    (new : TreapMap Hoon.mugF Blob) (saw : S) : Option (TreapMap Hoon.mugF Blob × S) :=
  if o ∈ HoonSet.toList saw then some (new, saw)
  else
    match HoonMap.get bl o with
    | none => none
    | some b => hopChainG bl rev o new fuel o b [] saw

/-- The gate where it returns. -/
theorem hopsStepG_cases {fuel : Nat} {bl : TreapMap Hoon.mugF Blob} {rev : TreapMap Hoon.mugF (List Nat)} {o : Nat}
    {new : TreapMap Hoon.mugF Blob} {saw : S} {r : TreapMap Hoon.mugF Blob × S}
    (h : hopsStepG fuel bl rev o new saw = some r) :
    (o ∈ HoonSet.toList saw ∧ r = (new, saw)) ∨
    (¬ o ∈ HoonSet.toList saw ∧ ∃ b, HoonMap.get bl o = some b ∧ hopChainG bl rev o new fuel o b [] saw = some r) := by
  unfold hopsStepG at h
  by_cases hm : o ∈ HoonSet.toList saw
  · rw [ite_eq_left hm] at h; cases h; exact Or.inl ⟨hm, rfl⟩
  · rw [ite_eq_right hm] at h
    cases hb : HoonMap.get bl o with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; exact Or.inr ⟨hm, b, rfl, h⟩

theorem hopsStepG_eq (fuel : Nat) (bl : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat))
    (acc : TreapMap Hoon.mugF Blob × S) (o : Nat) : hopsStepT fuel bl rev acc o = hopsStepG fuel bl rev o acc.1 acc.2 := by
  unfold hopsStepT hopsStepG
  simp only [hopChainG_eq]
  cases HoonMap.get bl o <;> rfl

/-- **`+remove-hops` as the fold of its gate.** -/
theorem removeHopsT_fold (fuel : Nat) (bl : TreapMap Hoon.mugF Blob) (rev : TreapMap Hoon.mugF (List Nat))
    (topo : List Nat) : removeHopsT S fuel bl rev topo
      = (topo.foldlM (fun (s : TreapMap Hoon.mugF Blob × S) o => hopsStepG fuel bl rev o s.1 s.2)
          (HoonMap.empty, HoonSet.empty)).map fun r => (!HoonSet.isEmpty r.2, r.1) := by
  unfold removeHopsT
  rw [show hopsStepT (S := S) fuel bl rev = (fun s o => hopsStepG fuel bl rev o s.1 s.2) from
    funext fun a => funext fun o => hopsStepG_eq fuel bl rev a o]

/-- The test `!=(~ saw.gen)`. -/
theorem nil_eq_lsNoun (s : LS) : (A 0 = HoonSet.toNoun s) = (HoonSet.isEmpty s = true) :=
  propext ⟨fun h => (ls_isEmpty_noun s).2 h.symm, fun h => ((ls_isEmpty_noun s).1 h).symm⟩

/-- The test `=(pre-o1 ~[o])`. -/
theorem listNoun_eq_one (l : List Nat) (o : Nat) : (listNoun A l = C (A o) (A 0)) = (l = [o]) := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [listNoun, A, C]

theorem one_eq_listNoun (l : List Nat) (o : Nat) : (C (A o) (A 0) = listNoun A l) = (l = [o]) := by
  rw [← listNoun_eq_one]; exact propext eq_comm

/-- `(zing [body segs])`, the list opened at its head. -/
theorem zing_cons_link (lib : Lib) {α : Type} (f : α → Noun) (b : List α) (ls : List (List α)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.zing.battery (C (C (listNoun f b) (listNoun (listNoun f) ls)) Pill.layer2)) Pill.zing.battery
      = some (Tone.zero (listNoun f (b ++ ls.flatten))) :=
  zing_link lib f (b :: ls) gul tr

end Link
end Formalization
