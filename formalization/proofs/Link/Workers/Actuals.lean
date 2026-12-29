import proofs.Link.Workers.TrimArms

namespace Formalization.Link.Workers.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker

attribute [local irreducible] optimizeContext layer2

abbrev SetN := FinMap Nat Unit
abbrev Live := FinMap Bell SetN

noncomputable def masks (l : Live) : Masks := fun b =>
  match Treap.get l b with
  | none => fun _ => true
  | some used => mask used

noncomputable def context (s : Noun) (live : Noun) (m : Noun) :=
  C trimFol (C (C s (C live m)) optimizeContext)

theorem has (used : SetN) (i : Nat) :
    nock (C in.has.battery (C (A i) (C in.battery (C (FinMap.setNoun used) layer2))))
      in.has.battery = some (flag (mask used i)) :=
  nock_of_minkR (hasIn_link libP used i (A 0) [])

noncomputable def actFrame (s l m b : Noun) (used : SetN) (i : Nat) (v : List Nat) :=
  C actLoop (C (A i) (C (C (A 0) (FinMap.setNoun used))
    (C actBody (C (C b (listNoun A v)) (context s l m)))))

theorem act_loop (s l m b : Noun) (used : SetN) (i : Nat) (v : List Nat) :
    nock (actFrame s l m b used i v) actLoop = some (listNoun A (select (mask used) i v)) := by
  induction v generalizing i with
  | nil => simp [actFrame,actLoop,nock_exec,listNoun,select]
  | cons x xs ih =>
    conv => lhs; arg 2; unfold actLoop
    have hh := ih (i+1)
    simp only [actFrame,context] at hh
    cases e : mask used i <;>
      simp [actFrame,context,nock_exec,listNoun,select,hh,optimizeContext_layer2,
        in.arm_at,in.has.arm_at,has,e,flag]

theorem all_selected (v : List Nat) (i : Nat) : select (fun _ => true) i v = v := by
  induction v generalizing i with
  | nil => rfl
  | cons x xs ih => simp [select,ih]

theorem act_link (s m : Noun) (l : Live) (b : Bell) (v : List Nat) :
    nock (C actBody (C (C b.toNoun (listNoun A v)) (context s (FinMap.toNoun FinMap.setNoun l) m)))
      actBody = some (listNoun A (actuals (masks l) b v)) := by
  have hg := nock_of_minkR (getByB_link libP FinMap.setNoun l b (A 0) [])
  conv => lhs; arg 2; unfold actBody
  cases h : Treap.get l b with
  | none =>
    rw [h] at hg
    simp [context,nock_exec,optimizeContext_layer2, «by».arm_at,by_arm,«by».get.arm_at,get_arm,
      hg,unitNoun,actuals,masks,h,all_selected]
  | some used =>
    rw [h] at hg
    simp [context,nock_exec,optimizeContext_layer2, «by».arm_at,by_arm,«by».get.arm_at,get_arm,
      hg,unitNoun,actuals,masks,h]
    exact act_loop s _ m b.toNoun used 0 v

end Formalization.Link.Workers.Trim
