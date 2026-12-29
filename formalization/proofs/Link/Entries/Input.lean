import proofs.Link.Entries.UseNomm

namespace Formalization.Link.Entries.Input
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Nary SkaModel.Glue

attribute [local irreducible] ctx layer1 layer2
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem set_mem (xs : List Nat) (i : Nat) : i ∈ HoonSet.toList (set xs) ↔ i ∈ xs := by
  induction xs with
  | nil => exact iff_of_false (HoonSet.mem_empty i) (List.not_mem_nil)
  | cons x xs ih => rw [set,HoonSet.mem_put,ih,List.mem_cons]

theorem has (xs : List Nat) (i : Nat) :
    nock (C in.has.battery (C (A i) (C in.battery (C (keys xs) layer2)))) in.has.battery =
      some (flag (decide (i ∈ xs))) := by
  have h := nock_of_minkR (hasIn_link libP (set xs) i (A 0) [])
  simpa only [set_mem,keys] using h

noncomputable def frame (n v : Noun) (u : Usage) (a sib : Nat) :=
  C shapeBody (C (A sib) (C (A a) (C (C v (usage u)) (C shapeN (C n ctx)))))

theorem loop_link (n v : Noun) (u : Usage) (a sib : Nat) (pos : 0 < a) :
    nock (frame n v u a sib) shapeBody = some (shapeAt u a sib pos).toNoun := by
  conv => lhs; arg 2; unfold shapeBody
  rw [shapeAt]
  split
  · next ho =>
    have hh := loop_link n v u (2*a) (2*a+1) (by omega)
    have ht := loop_link n v u (2*a+1) (2*a) (by omega)
    simp only [frame,usage] at hh ht
    simp only [frame,usage,nock_exec,l2,in.arm_at,in.has.arm_at,has,ho,flag,decide_true,ite_true]
    by_cases h1 : 1 = a
    · subst a; simp [nock_exec,l1,mul.arm_at,double,hh,ht,stopAt,NeedOrd.toNoun]
    have ha := Ne.symm h1
    by_cases hw : a ∈ u.whole
    · simp [nock_exec,l2,in.arm_at,in.has.arm_at,has,flag,h1,ha,hw,stopAt,NeedOrd.toNoun,Tag.this]
    by_cases he : a ∈ u.edited
    · simp [nock_exec,l2,in.arm_at,in.has.arm_at,has,flag,h1,ha,hw,he,l1,mul.arm_at,double,hh,ht,stopAt,NeedOrd.toNoun]
    by_cases hs : sib ∈ u.whole
    · simp [nock_exec,l2,in.arm_at,in.has.arm_at,has,flag,h1,ha,hw,he,hs,stopAt,NeedOrd.toNoun,Tag.this]
    by_cases hr : sib ∈ u.opened <;>
      simp [nock_exec,l2,in.arm_at,in.has.arm_at,has,flag,h1,ha,hw,he,hs,hr,l1,mul.arm_at,double,hh,ht,stopAt,NeedOrd.toNoun,Tag.this]
  · next ho =>
    simp [frame,usage,nock_exec,l2,in.arm_at,in.has.arm_at,has,ho,flag,NeedOrd.toNoun,Tag.this]
termination_by u.opened.sum + 1 - a
decreasing_by all_goals have := axis_le (show a ∈ u.opened by assumption); omega

theorem shape_link {n : Nomm} {t : NeedOrd} (h : inputShape n = some t) :
    returns shapeN n.toNoun ctx t.toNoun := by
  simp only [inputShape,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨⟨v,u⟩,he,rfl⟩ := h
  have hn := nomm_link he
  have empty : usage {} = C (A 0) (C (A 0) (A 0)) := by simp [usage, keys, set, HoonSet.toNoun_empty]
  rw [empty] at hn
  unfold returns
  rw [congrArg (nock _) shapeN_body]
  simp only [shapeNBody,nock_exec,useN_at,useN_gate,hn,res,useV_at,useV_gate,use_link]
  exact loop_link n.toNoun v (useVal v u) 1 0 (by decide)

theorem shape_returns {n : Nomm} (ha : Total.Axis10 n) :
    ∃ t, returns shapeN n.toNoun ctx t.toNoun ∧ Complete t ∧ inputShape n = some t := by
  obtain ⟨t,h,hc⟩ := shape_total ha
  exact ⟨t,shape_link h,hc,h⟩

end Formalization.Link.Entries.Input
