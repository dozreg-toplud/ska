import proofs.Link.Entries.UseArms

namespace Formalization.Link.Entries.Input
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Nary SkaModel.Glue

attribute [local irreducible] ctx layer1 layer2
noncomputable section
def set : List Nat → FinMap Nat Unit
  | [] => HoonSet.empty
  | x :: xs => HoonSet.put (set xs) x

def keys (xs : List Nat) := HoonSet.toNoun (set xs)
def usage (u : Usage) := C (keys u.opened) (C (keys u.whole) (C (keys u.edited) (keys u.fresh)))
def res (p : Noun × Usage) := C p.1 (usage p.2)
def opened (p : (Noun × Noun) × Usage) := C (C p.1.1 p.1.2) (usage p.2)

theorem insert (xs : List Nat) (i : Nat) :
    nock (C in.put.battery (C (A i) (C in.battery (C (keys xs) layer2)))) in.put.battery =
      some (keys (i :: xs)) :=
  nock_of_minkR (putIn_link libP (set xs) i (A 0) [])

theorem double (i : Nat) :
    nock (C mul.battery (C (C (A 2) (A i)) layer1)) mul.battery = some (A (2*i)) :=
  nock_of_minkR (mul_link libP 2 i (A 0) [])

theorem use_link (v : Noun) (u : Usage) :
    nock (C useV (C (C v (usage u)) ctx)) useV = some (usage (useVal v u)) := by
  induction v generalizing u with
  | atom a =>
    rw [congrArg (nock _) useV_body]
    cases a <;> simp [useVBody,nock_exec,usage,useVal,l2,in.arm_at,in.put.arm_at,insert]
  | cell a b ih jh =>
    rw [congrArg (nock _) useV_body]
    simp only [useVBody,nock_exec,ih,jh,useVal]

theorem open_link (v : Noun) (u : Usage) (e : Bool) :
    nock (C openV (C (C v (C (usage u) (flag e))) ctx)) openV = some (opened (openVal e v u)) := by
  rw [congrArg (nock _) openV_body]
  rcases v with (_|a)|⟨x,y⟩ <;> cases e <;>
    simp [openVBody,nock_exec,usage,opened,openVal,flag,l2,l1,in.arm_at,in.put.arm_at,
      insert,mul.arm_at,double]

theorem join_link (v w : Noun) (u : Usage) :
    nock (C joinV (C (C v (C w (usage u))) ctx)) joinV = some (res (joinVal v w u)) := by
  induction v generalizing w u with
  | atom a =>
    rw [congrArg (nock _) joinV_body,joinVal.eq_def]
    by_cases he : Noun.atom a = w
    · subst w; simp [joinVBody,nock_exec,res]
    · simp [joinVBody,nock_exec,he,res,useV_at,useV_gate,use_link]
  | cell a b ih jh =>
    rw [congrArg (nock _) joinV_body,joinVal.eq_def]
    by_cases he : Noun.cell a b = w
    · subst w; simp [joinVBody,nock_exec,res]
    · cases w with
      | atom => simp [joinVBody,nock_exec,he,res,useV_at,useV_gate,use_link]
      | cell x y =>
        simp only [joinVBody,nock_exec,he,ite_false,ih,jh,res]

theorem arithmetic : AddIn layer1 ∧ ModIn layer1 ∧ MulIn layer1 ∧ DivIn layer1 := by
  obtain ⟨ha,_,hm,_,_,_,_,_,_,_,hdv,hmd⟩ := Hoon.arith_layer1
  exact ⟨ha,hmd,hm,hdv⟩

theorem edit_link (v x : Noun) (u : Usage) (a : Nat) (path : List Bool)
    (hp : axisPath a = some path) :
    nock (C editV (C (C v (C (A a) (C x (usage u)))) ctx)) editV =
      some (res (editVal x path v u)) := by
  induction a using Nat.strongRecOn generalizing path v u with
  | ind a ih =>
    rw [congrArg (nock _) editV_body]
    by_cases ha : a = 1
    · subst a
      change some [] = some path at hp
      cases hp
      simp [editVBody,nock_exec,res,editVal]
    have h2 : 2 ≤ a := by
      have h0 : a ≠ 0 := by rintro rfl; cases hp
      omega
    have hc := cap_gate layer1 arithmetic.2.2.2 a h2
    have hm := mas_gate layer1 arithmetic a h2
    rw [axisPath_cap_mas a h2] at hp
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hp
    have recur := fun w u' => ih (masF a) (masF_lt a h2) w u' t ht
    have ho := open_link v u true
    simp [flag] at ho
    rcases capF_cases a h2 with he|he <;>
      simp [editVBody,nock_exec,res,editVal,show 1 ≠ a by omega,
        openV_at,openV_gate,ho,opened,l1,cap.arm_at,mas.arm_at,hc,hm,he,recur]
end
end Formalization.Link.Entries.Input
