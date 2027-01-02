import proofs.Link.Analysis.RecCall
import proofs.Link.Analysis.Mi
import proofs.Link.Hoon.DelBy
import proofs.Link.Hoon.ListsMore
import proofs.Nock.KernelRfl

/-!
# `+fam-push` and `+fam-drop`

The stack of the analysis by formula (`fam` of `$ska-state`).  The gate `+fam-push` (arm `2730` of `ana`) is
`Ana.famPush`, and the gate `+fam-drop` (arm `3067` of `ana`) is `Ana.famDrop`, on every map of lists of identities.
Both arms are cut from `ana` here, by the kernel.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

set_option linter.unusedSimpArgs false

/-- The battery of the gate `+fam-push`. -/
def famPushBat : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 32767)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C
  (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 59)) (C (A 7) (C (C
  (A 0) (A 3)) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 32767)))) (C (A 9) (C
  (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6)
  (C (C (A 0) (A 59)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2))))))))))))) (C (A 0) (A
  2))))))))

/-- The sample of the gate `+fam-push` before it is slammed. -/
def famPushBunt : Noun := (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (A 0))))

/-- The arm `+fam-push`. -/
def famPushArm : Noun := C (A 8) (C (C (A 1) famPushBunt) (C (C (A 1) famPushBat) (C (A 0) (A 1))))

theorem fam_push_at : slot? 2730 ana = some famPushArm := by kernel_rfl

/-- The battery of the gate `|=(i=identity =(i i.dead))`. -/
def famNeBat : Noun := (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 122))))

/-- The battery of the gate `+fam-drop`. -/
def famDropBat : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9)
  (C (A 200245087) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C
  (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 32767)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A
  0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 117)) (C (A 7) (C (C (A
  0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A
  1) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) famNeBat) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2)
  (C (A 10) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 8) (C (C (A 8) (C (C
  (A 9) (C (A 6103) (C (A 0) (A 65535)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A
  2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 245))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8)
  (C (C (A 9) (C (A 6103) (C (A 0) (A 65535)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A
  0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 245)) (C (A 0) (A 6)))) (C (A 0) (A
  2))))))))))) (C (A 0) (A 59)))) (C (A 0) (A 3)))))))))))

/-- The sample of the gate `+fam-drop` before it is slammed. -/
def famDropBunt : Noun := (C (A 0) (A 0))

/-- The arm `+fam-drop`. -/
def famDropArm : Noun := C (A 8) (C (C (A 1) famDropBunt) (C (C (A 1) famDropBat) (C (A 0) (A 1))))

theorem fam_drop_at : slot? 3067 ana = some famDropArm := by kernel_rfl

@[nock_exec] theorem fam_push_arm (d : Noun) :
    nock d famPushArm = some (C famPushBat (C famPushBunt d)) := by
  unfold famPushArm; simp only [nock_exec]

@[nock_exec] theorem fam_drop_arm (d : Noun) :
    nock d famDropArm = some (C famDropBat (C famDropBunt d)) := by
  unfold famDropArm; simp only [nock_exec]

@[nock_exec] theorem skip_arm (d : Noun) :
    nock d skip.arm = some (C skip.battery (C (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) d)) := by
  nock_open skip.arm; simp only [nock_exec]

theorem empty_toNoun {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) :
    Treap.toNoun f (Treap.empty : FinMap κ ν) = A 0 := FinMap.toNoun_empty f

/-- `+gut:by` on the noun of a `FinMap`, with the noun of a default. -/
theorem gut_finMap {κ ν : Type} [DecidableEq κ] [TKey κ] (l2 : Noun)
    (hc : FallIn l2 ∧ SomeIn l2 ∧ GorIn mugF l2) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (d : ν) :
    nock (C by.gut.battery (C (C (TKey.enc k) (f d)) (C by.battery (C (m.toNoun f) l2)))) by.gut.battery
      = some (f ((m.get k).getD d)) := by
  have hg := FinMap.getF_toNoun f m k
  cases e : m.get k with
  | none =>
    rw [e] at hg
    simp only [unitNoun] at hg
    rw [gut_gate l2 hc _ _ _ _ hg (Or.inl rfl)]
    simp
  | some v =>
    rw [e] at hg
    simp only [unitNoun] at hg
    rw [gut_gate l2 hc _ _ _ _ hg (Or.inr ⟨_, rfl⟩)]
    simp

/-- `+gut:by` of `fam`. -/
theorem fam_gut (fam : FinMap Noun (List Ident)) (f : Noun) :
    nock (C by.gut.battery (C (C f (A 0)) (C by.battery (C (Treap.toNoun (listNoun identNoun) fam) layer2)))) by.gut.battery
      = some (listNoun identNoun (Treap.gut fam f [])) :=
  gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ (listNoun identNoun) fam f []

/-- `+put:by` of `fam`. -/
theorem fam_put (fam : FinMap Noun (List Ident)) (f : Noun) (l : List Ident) :
    nock (C by.put.battery (C (C f (listNoun identNoun l)) (C by.battery (C (Treap.toNoun (listNoun identNoun) fam) layer2)))) by.put.battery
      = some (Treap.toNoun (listNoun identNoun) (Treap.put fam f l)) :=
  put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun (listNoun identNoun) fam f l)

/-- `+del:by` of `fam`. -/
theorem fam_del (fam : FinMap Noun (List Ident)) (f : Noun) :
    nock (C by.del.battery (C f (C by.battery (C (Treap.toNoun (listNoun identNoun) fam) layer2)))) by.del.battery
      = some (Treap.toNoun (listNoun identNoun) (Treap.del fam f)) :=
  del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun (listNoun identNoun) fam f)

/-- **The gate `+fam-push`** is `Ana.famPush`. -/
theorem fam_push_gate (fam : FinMap Noun (List Ident)) (i : Ident) :
    nock (C famPushBat (C (C (Treap.toNoun (listNoun identNoun) fam) (identNoun i)) ana)) famPushBat
      = some (Treap.toNoun (listNoun identNoun) (Ana.famPush fam i)) := by
  have h1 := fam_gut fam i.2
  have h2 := fam_put fam i.2 (i :: Treap.gut fam i.2 [])
  simp only [listNoun, identNoun] at h2
  unfold famPushBat
  simp [nock_exec, identNoun, ana_layer2, by_arm, by.arm_at, by.gut.arm_at, gut_arm, by.put.arm_at, h1, h2, Ana.famPush]

/-- `+skip` of a list of identities with `|=(i=identity =(i i.dead))`. -/
theorem fam_skip (i : Ident) (l : List Ident) (bs bc : Noun) (h : slot? 26 bc = some (identNoun i)) :
    nock (C skip.battery (C (C (listNoun identNoun l) (C famNeBat (C bs bc))) layer2)) skip.battery
      = some (listNoun identNoun (l.filter (fun j => !decide (j = i)))) := by
  rw [listNoun_map_listN, listNoun_map_listN, skip_gate layer2 famNeBat bs bc
    (fun x => decide (x = identNoun i)) _ (by
      intro x hx
      unfold famNeBat
      by_cases e : x = identNoun i <;> simp [nock_exec, h, e, eqCode, loob])]
  simp [List.filter_map, Function.comp_def, show ∀ a b : Ident, identNoun a = identNoun b ↔ a = b from
    fun a b => ⟨TKey.enc_inj a b, fun h => h ▸ rfl⟩]

set_option maxHeartbeats 1000000 in
/-- **The gate `+fam-drop`** is `Ana.famDrop`. -/
theorem fam_drop_gate : ∀ (dead : List Ident) (fam : FinMap Noun (List Ident)),
    nock (C famDropBat (C (C (Treap.toNoun (listNoun identNoun) fam) (listNoun identNoun dead)) ana)) famDropBat
      = some (Treap.toNoun (listNoun identNoun) (Ana.famDrop fam dead))
  | [], fam => by
    unfold famDropBat
    simp [nock_exec, listNoun, Ana.famDrop]
  | i :: dead, fam => by
    have ih := fam_drop_gate dead
    have h1 := fam_gut fam i.2
    have h2 := fun bs bc h => fam_skip i (Treap.gut fam i.2 []) bs bc h
    have h3 := fam_put fam i.2 ((Treap.gut fam i.2 []).filter (fun j => !decide (j = i)))
    have h4 := fam_del fam i.2
    generalize hl : (Treap.gut fam i.2 []).filter (fun j => !decide (j = i)) = l at h2 h3
    have hd : Ana.famDrop fam (i :: dead) =
        Ana.famDrop (if l = [] then Treap.del fam i.2 else Treap.put fam i.2 l) dead := by
      rw [← hl]; rfl
    rw [hd]
    conv => lhs; arg 2; unfold famDropBat
    cases l with
    | nil =>
      have ih := ih (Treap.del fam i.2)
      simp only [identNoun, listNoun] at h2 h3 ih ⊢
      simp [nock_exec, ana_layer2, by_arm, by.arm_at, by.gut.arm_at, gut_arm, by.put.arm_at, by.del.arm_at, skip.arm_at,
        h1, h2, h3, h4, ih, eqCode]
    | cons a l =>
      have ih := ih (Treap.put fam i.2 (a :: l))
      simp only [identNoun, listNoun] at h2 h3 ih ⊢
      simp [nock_exec, ana_layer2, by_arm, by.arm_at, by.gut.arm_at, gut_arm, by.put.arm_at, by.del.arm_at, skip.arm_at,
        h1, h2, h3, h4, ih, eqCode]

end Compiler
end Formalization
