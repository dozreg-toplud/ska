import lemmas.Fin.Fin
import lemmas.RunS.RunStepSet
import lemmas.RunS.RunSimSet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Runs on stores with the same content (track FIN, 2026-12-17)

A store is a map; two maps with the same content need not be the same term.  The piece laws of (FIN) compare runs
from stores built in different orders (the parts of a need put in preorder, the loads of the baked registers put
after them), so each needs: a run does not see more of a store than its content.

1. `Same`: two stores with the same content.  `blockRest_same`, `blockStep_same`: one block.
2. `runFrom_same`: a whole run.  `runFrom_same_on`: two codes that have the same blocks on a set of labels closed
   under the jumps of its blocks. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- Two stores with the same content. -/
def Same (m m' : Regs) : Prop := ∀ x, HoonMap.get m' x = HoonMap.get m x

theorem Same.refl (m : Regs) : Same m m := fun _ => rfl

theorem Same.symm {m m' : Regs} (h : Same m m') : Same m' m := fun x => (h x).symm

theorem Same.trans {a b c : Regs} (h1 : Same a b) (h2 : Same b c) : Same a c := fun x => (h2 x).trans (h1 x)

theorem Same.agreeD {m m' : Regs} (h : Same m m') : AgreeD (fun _ => True) m m' := fun x _ => h x

theorem Same.put {m m' : Regs} (h : Same m m') (k : Nat) (v : Option Noun) :
    Same (HoonMap.put m k v) (HoonMap.put m' k v) := by
  intro x
  rw [HoonMap.get_put, HoonMap.get_put, h x]

/-- A block after its parameters, on two stores with the same content: the same outcome, stores with the same
content, the next jump one of the terminator's. -/
theorem blockRest_same (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (tr : Trace)
    {m m' : Regs} (h : Same m m') :
    ORel Same (fun j => j ∈ Opt.getJmps b.fin) (blockRest O scry b rqs st tr m) (blockRest O scry b rqs st tr m') := by
  unfold blockRest
  rcases (fills_agreeD rqs m m' h.agreeD).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA⟩
  · have e1' : rqs.foldlM fillReq m = none := e1
    have e2' : rqs.foldlM fillReq m' = none := e2
    rw [e1', e2']; exact rfl
  · have e1' : rqs.foldlM fillReq m = some a := e1
    have e2' : rqs.foldlM fillReq m' = some a' := e2
    rw [e1', e2']
    simp only []
    rcases (runOps_agreeD O scry b.body (fun _ _ _ _ => trivial) st a a' tr hA).cases with
      ⟨e3, e4⟩ | ⟨t, c, c', tr1, st1, e3, e4, hC, _, _⟩
    · rw [e3, e4]; trivial
    · rw [e3, e4]
      simp only [Option.bind_some]
      cases t with
      | zero v =>
        exact (finStep_agreeD hC O scry b.fin st1 tr1 (fun _ _ => trivial)).mono
          (fun x x' hx => by rw [hx.1, hx.2]; exact fun y => hC y trivial) (fun _ hj => hj)
      | one _ => exact rfl
      | two _ => exact rfl

theorem blockStep_same (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (tr : Trace) (j : Jmp)
    {m m' : Regs} (h : Same m m') :
    ORel Same (fun j => j ∈ Opt.getJmps b.fin) (blockStep O scry b rqs st m tr j) (blockStep O scry b rqs st m' tr j) := by
  rw [blockStep_rest, blockStep_rest]
  rcases (evalPass_agreeD j.args b.par m m' h.agreeD (fun _ _ => trivial)).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA⟩
  · rw [e1, e2]; trivial
  · rw [e1, e2]
    exact blockRest_same O scry b rqs st tr (fun y => hA y trivial)

/-- **Two codes with the same blocks on a set of labels**, closed under the jumps of its blocks: the runs from a
label of the set, on stores with the same content, are the same. -/
theorem runFrom_same_on (O : Oracle σ) (bl bl' : TM Blob) (rq : List Req) (scry : Noun) (C : Nat → Prop)
    (hbl : ∀ k, C k → HoonMap.get bl' k = HoonMap.get bl k)
    (hC : ∀ k b, C k → HoonMap.get bl k = some b → ∀ t ∈ finTargets b.fin, C t)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hj : C j.there) (h : Same m m') :
    runFrom O bl rq scry st m tr j = runFrom O bl' rq scry st m' tr j :=
  runFrom_sim (fun j => C j.there) Same
    (by
      intro j hj st m m' tr hS
      rw [hbl j.there hj]
      cases hb : HoonMap.get bl j.there with
      | none => trivial
      | some b =>
        simp only [Option.bind_some]
        refine (blockStep_same O scry b _ st tr j hS).mono (fun _ _ hx => hx) (fun i hi => ?_)
        refine hC j.there b hj hb i.there ?_
        rw [finTargets_getJmps]
        exact List.mem_map_of_mem hi)
    st m m' tr j hj h

/-- **A run does not see more of a store than its content.** -/
theorem runFrom_same (O : Oracle σ) (bl : TM Blob) (rq : List Req) (scry : Noun) (st : σ) (tr : Trace) (j : Jmp)
    {m m' : Regs} (h : Same m m') : runFrom O bl rq scry st m tr j = runFrom O bl rq scry st m' tr j :=
  runFrom_same_on O bl bl rq scry (fun _ => True) (fun _ _ => rfl) (fun _ _ _ _ _ _ => trivial) st m m' tr j trivial h

end Formalization.SkaModel.RunSpec
