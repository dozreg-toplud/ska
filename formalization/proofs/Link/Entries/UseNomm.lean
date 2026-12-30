import proofs.Link.Entries.UseValues

namespace Formalization.Link.Entries.Input
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Nary SkaModel.Glue

attribute [local irreducible] ctx layer1 layer2
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem set_mem (xs : List Nat) (i : Nat) : i ∈ HoonSet.toList (set xs) ↔ i ∈ xs := by
  induction xs with
  | nil => exact iff_of_false (HoonSet.mem_empty i) (List.not_mem_nil)
  | cons x xs ih => rw [set,HoonSet.mem_put,ih,List.mem_cons]

theorem has (xs : List Nat) (i : Nat) :
    nock (C in.has.battery (C (A i) (C in.battery (C (keys xs) layer2)))) in.has.battery =
      some (flag (decide (i ∈ xs))) := by
  have h := nock_of_minkR (hasIn_link libP (set xs) i (A 0) [])
  simpa only [set_mem,keys] using h

noncomputable def slotFrame (who : Bell) (n : Noun) (a : Nat) (v : Noun) (u : Usage) :=
  C slotBody (C (A a) (C useN (C (C n (C v (C (usage u) who.toNoun))) ctx)))

theorem slot_link (who : Bell) (n v : Noun) (u : Usage) (a : Nat) (path : List Bool)
    (hp : axisPath a = some path) :
    nock (slotFrame who n a v u) slotBody = some (res (slotVal path v u)) := by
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

noncomputable def forwardFrame (who : Bell) (n v y x : Noun) (a : Nat) (u : Usage) :=
  C forwardBody (C (A a) (C y (C x (C useN (C (C n (C v (C (usage u) who.toNoun))) ctx)))))

theorem forward_link (who : Bell) (n v y x : Noun) (a : Nat) (u : Usage) :
    nock (forwardFrame who n v y x a u) forwardBody = some (usage (forwardVal x a u)) := by
  induction x generalizing a u with
  | atom z =>
    by_cases hz : z = a
    · subst a
      by_cases he : z ∈ u.edited <;>
        simp [forwardFrame,forwardBody,nock_exec,forwardVal,usage,l2,in.arm_at,in.has.arm_at,
          has,he,flag,useV_at,useV_gate]
      exact use_link (A z) u
    · simp [forwardFrame,forwardBody,nock_exec,forwardVal,hz,useV_at,useV_gate,use_link]
  | cell l r ih jh =>
    simp only [forwardFrame] at ih jh ⊢
    conv => lhs; arg 2; unfold forwardBody
    have le : LteIn layer1 := ⟨lte.arm_at,lth.arm_at,dec.arm_at⟩
    have added := ih (2*a) { u with fresh := a :: u.fresh }
    simp only [usage] at ih jh added
    by_cases lower : 1 < a <;> by_cases upper : a ≤ 15 <;>
      simp [nock_exec,l1,l2,mul.arm_at,double,gth.arm_at,lte.arm_at,
        gth_gate layer1 le,lte_gate layer1 le.2,lower,upper,loob,usage,
        in.arm_at,in.put.arm_at,insert,added,ih,jh,forwardVal]

private theorem encoded_cell (n : Nomm) : ∃ a b, n.toNoun = C a b := by
  cases n <;> exact ⟨_,_,rfl⟩

theorem nomm_link {who : Bell} {n : Nomm} {v : Noun} {u : Usage} {p : Noun × Usage}
    (h : useNomm who n v u = some p) :
    nock (C useN (C (C n.toNoun (C v (C (usage u) who.toNoun))) ctx)) useN = some (res p) := by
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
      exact slot_link who _ v u (a+1) path hp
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
  case n2 a b info ih jh =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,⟨y,u''⟩,hb,rfl⟩ := h
    have hf := forward_link who (Nomm.n2 a b info).toNoun v y x 1 (useVal y u'')
    unfold forwardFrame at hf
    rcases info with _ | ⟨dst, _ | key, k⟩
    · simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link,
        callUsage,unitNoun]
    · by_cases he : who.toNoun = dst.toNoun
      · have hi := ih ha
        have hj := jh hb
        rw [he] at hi hj
        simp [useNBody,nock_exec,Nomm.toNoun,hi,hj,res,useV_at,useV_gate,use_link,
          callUsage,unitNoun,he] at hf ⊢
        exact congrArg (fun m : Option Noun => m.bind fun r => some (C (A 0) r)) hf
      · simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link,
          callUsage,unitNoun,he]
    · simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link,
        callUsage,unitNoun]
  case n5 a b ih jh | n12 a b ih jh =>
    simp only [useNomm,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨⟨x,u'⟩,ha,⟨y,u''⟩,hb,rfl⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link]
  all_goals
    rename_i ih jh
    simp only [useNomm,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨x,u'⟩,ha,hb⟩ := h
    simp [useNBody,nock_exec,Nomm.toNoun,ih ha,jh hb,res,useV_at,useV_gate,use_link,Tag.mean]

end Formalization.Link.Entries.Input
