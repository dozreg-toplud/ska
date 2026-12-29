import proofs.Link.Workers.UseValues

namespace Formalization.Link.Workers.Input
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Worker SkaModel.Glue

attribute [local irreducible] ctx layer1 layer2
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

noncomputable def slotFrame (n : Noun) (a : Nat) (v : Noun) (u : Usage) :=
  C slotBody (C (A a) (C useN (C (C n (C v (usage u))) ctx)))

theorem slot_link (n v : Noun) (u : Usage) (a : Nat) (path : List Bool)
    (hp : axisPath a = some path) :
    nock (slotFrame n a v u) slotBody = some (res (slotVal path v u)) := by
  induction a using Nat.strongRecOn generalizing path v u with
  | ind a ih =>
    by_cases ha : a = 1
    · subst a
      change some [] = some path at hp
      cases hp
      simp [slotFrame,slotBody,nock_exec,res,slotVal]
    have h2 : 2 ≤ a := by
      have h0 : a ≠ 0 := by rintro rfl; cases hp
      omega
    have hc := cap_gate layer1 arithmetic.2.2.2 a h2
    have hm := mas_gate layer1 arithmetic a h2
    rw [axisPath_cap_mas a h2] at hp
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hp
    have recur := fun w u' => ih (masF a) (masF_lt a h2) w u' t ht
    have ho := open_link v u false
    simp [flag] at ho
    conv => lhs; arg 2; unfold slotBody
    rcases capF_cases a h2 with he|he <;>
      simp [slotFrame,nock_exec,res,slotVal,show 1 ≠ a by omega,
        openV_at,openV_gate,ho,opened,l1,cap.arm_at,mas.arm_at,hc,hm,he]
    · exact recur (openVal false v u).1.1 (openVal false v u).2
    · exact recur (openVal false v u).1.2 (openVal false v u).2

private theorem encoded_cell (n : Nomm) : ∃ a b, n.toNoun = C a b := by
  cases n <;> exact ⟨_,_,rfl⟩

theorem nomm_link {n : Nomm} {v : Noun} {u : Usage} {p : Noun × Usage}
    (h : useNomm n v u = some p) :
    nock (C useN (C (C n.toNoun (C v (usage u))) ctx)) useN = some (res p) := by
  induction n generalizing v u p <;> rw [congrArg (nock _) useN_body]
  case n0 ax =>
    cases ax with
    | zero =>
      cases h
      simp [useNBody,nock_exec,Nomm.toNoun,res]
    | succ a =>
      simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
      obtain ⟨path,hp,rfl⟩ := h
      simp [useNBody,nock_exec,Nomm.toNoun]
      exact slot_link _ v u (a+1) path hp
  case n1 =>
    cases h
    simp [useNBody,nock_exec,Nomm.toNoun,res]
  case cons a b ih jh =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,⟨y,u''⟩,hb,rfl⟩ := h
    obtain ⟨r,s,he⟩ := encoded_cell a
    have hi := ih ha
    rw [he] at hi
    simp [useNBody,nock_exec,Nomm.toNoun,he,hi,jh hb,res]
  case n6 a b c ih jh kh =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,⟨y,u''⟩,hb,⟨z,u'''⟩,hc,rfl⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,kh hc,res,
      useV_at,useV_gate,use_link,joinV_at,joinV_gate,join_link]
  case n10 ax a b ih jh =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,⟨y,u''⟩,hb,path,hp,rfl⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,editV_at,editV_gate,edit_link y x u'' ax path hp]
  case n11s tag a w ih =>
    simp [useNBody,nock_exec,Nomm.toNoun,ih h]
  case n3 a ih | n4 a ih =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,rfl⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,res,useV_at,useV_gate,use_link]
  case n2 a b _ ih jh | n5 a b ih jh | n12 a b ih jh =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,⟨y,u''⟩,hb,rfl⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link]
  all_goals
    rename_i ih jh
    simp only [useNomm,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨x,u'⟩,ha,hb⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link,Tag.mean]

end Formalization.Link.Workers.Input
