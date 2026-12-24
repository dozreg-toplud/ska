import lemmas.Link.Drv.SwGate
import lemmas.Link.Drv.MemShape
import lemmas.Link.Lib.Rep
import lemmas.Link.Lib.Arith
import lemmas.Link.Drv.OrderNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The gate of the roll of a sweep on the pill's formula (track DRV, run eight, 2026-12-24)

`swG` (`SwGate.lean`) is the Nock of the gate of the sweep's roll (Hoon 3731 to 3754) on the minimal core.  Here
it is RUN at an accumulator `[st m c]` whose `st` is `[any tick ned ran chg]` with `ran`, `chg` maps of the model:

* `swDirty kd ran chg b`: the test `dirty` (3733 to 3736): `b` was never compiled, or one of its kids in the SCC
  changed at or after its last compile (`+any:in` over `(~(get ju kids) b)` with `+gte`);
* `swFree ran ned b`: `free` (3743 to 3745);
* **`swG_no`**: not dirty: the accumulator comes back;
* **`swG_yes`**: dirty: where `member` on `[b %must !free m top c]` returns `[chg ray cache]` with an entry of
  `b` in `ray`, the gate returns `[[& t ?:(nee t ned) (put ran b t) ?:(chg (put chg b t) chg)] ray cache]`,
  `t = tick + 1`, `nee` the test of 3747 to 3749 on the needs of the old and the new entry.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-! ## `+any:in` with a test known on the members -/

/-- `+any:in` (as `anyInM`) with a test that returns a flag on every member of the tree. -/
theorem anyInM_on (g : Noun → Option Noun) (gB : Noun → Bool) :
    ∀ a : Noun, Tree a → (∀ x ∈ preorder a, g x = some (loob (gB x))) →
      anyInM g a = some (loob ((preorder a).any gB)) := by
  intro a ha
  induction ha with
  | nil =>
    intro _
    simp [anyInM, preorder, loob]
  | @node n l r _ _ ihl ihr =>
    intro hg
    have hn := hg n (by simp [preorder])
    have hl := ihl (fun x hx => hg x (by simp [preorder, hx]))
    have hr := ihr (fun x hx => hg x (by simp [preorder, hx]))
    cases e1 : gB n <;> cases e2 : (preorder l).any gB <;> cases e3 : (preorder r).any gB <;>
      rw [e1] at hn <;> rw [e2] at hl <;> rw [e3] at hr <;>
      simp [anyInM, preorder, hn, hl, hr, e1, e2, e3, List.any_append, loob, cond3]

/-- `+any:in` over the noun of a set of bells, with a test that returns the flag of `p` on every bell. -/
theorem anyInM_set (g : Noun → Option Noun) (s : FinMap Bell Unit) (p : Bell → Bool)
    (hg : ∀ k : Bell, g k.toNoun = some (flag (p k))) :
    anyInM g (FinMap.setNoun s) = some (flag ((Treap.rap s).any fun e => p e.1)) := by
  have h := anyInM_on g (fun x => match g x with | some (Noun.atom 0) => true | _ => false)
    (FinMap.setNoun s) (Tree.of_isSet (FinMap.isSet_setNoun s)) (fun x hx => by
      rw [preorder_setNoun] at hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      have h1 : g (TKey.enc e.1) = some (flag (p e.1)) := hg e.1
      rw [h1]
      cases p e.1 <;> rfl)
  rw [h, preorder_setNoun, List.any_map, flag_eq_loob]
  congr 2
  congr 1
  funext e
  have h1 : g (TKey.enc e.1) = some (flag (p e.1)) := hg e.1
  show (match g (TKey.enc e.1) with | some (Noun.atom 0) => true | _ => false) = p e.1
  rw [h1]
  cases p e.1 <;> rfl

/-! ## The tests of the gate -/

/-- The noun of a map of ticks (`ran.st`, `chg.st`). -/
noncomputable def natMapN (m : FinMap Bell Nat) : Noun := FinMap.toNoun (fun n : Nat => A n) m

/-- **`dirty`** (Hoon 3733 to 3736). -/
noncomputable def swDirty (kd : FinMap Bell (FinMap Bell Unit)) (ran chg : FinMap Bell Nat) (b : Bell) : Bool :=
  match Treap.get ran b with
  | Option.none => true
  | some r => (Treap.rap (getJuB kd b)).any fun e => decide (r ≤ (Treap.get chg e.1).getD 0)

/-- **`free`** (Hoon 3743 to 3745). -/
noncomputable def swFree (ran : FinMap Bell Nat) (ned : Nat) (b : Bell) : Bool :=
  match Treap.get ran b with
  | Option.none => true
  | some l => decide (l ≤ ned)

/-- **`nee`** (Hoon 3747 to 3749). -/
def swNee (old : Option (Straight TM)) (new : Straight TM) : Bool :=
  match old with
  | Option.none => true
  | some s => s.need != new.need

theorem need_noun_ne {a b : NeedOrd} (h : a ≠ b) : a.toNoun ≠ b.toNoun := by
  intro e
  have h1 := flag_bne_noun a b
  rw [if_pos e] at h1
  have h2 : (a != b) = true := by simp [h]
  rw [h2] at h1
  cases h1

/-! ## The gate -/

/-- **The gate of the sweep's roll at a member that is not dirty** (Hoon 3738): the accumulator. -/
theorem swG_no {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (mb mc topN : Noun)
    (kd : FinMap Bell (FinMap Bell Unit)) (b : Bell) (anyN : Noun) (tick ned : Nat) (ran chg : FinMap Bell Nat)
    (mlN cN : Noun) (hd : swDirty kd ran chg b = false) :
    swG mb mc (jugN kd) topN outC
        (C (C anyN (C (A tick) (C (A ned) (C (natMapN ran) (natMapN chg))))) (C mlN cN)) b.toNoun =
      some (C (C anyN (C (A tick) (C (A ned) (C (natMapN ran) (natMapN chg))))) (C mlN cN)) := by
  have hl1 : slot? 131071 outC = some layer1 := slot?_right (k := 65535) (x := layer2.battery) hl2
  have hgr : nock (C by.get.battery (C b.toNoun (C by.battery (C (natMapN ran) layer2)))) by.get.battery =
      some (unitNoun (fun n : Nat => A n) (Treap.get ran b)) :=
    nock_of_minkR (getByT_l2 rpLib (fun n : Nat => A n) ran b (A 0) [])
  have hju : nock (C ju.get.battery (C b.toNoun (C ju.battery (C (jugN kd) layer2)))) ju.get.battery =
      some (FinMap.setNoun (getJuB kd b)) := by
    have h := nock_of_minkR (getJuT_l2 rpLib (fun s : FinMap Bell Unit => Treap.setNoun s) kd b ju.battery (A 0) [])
    rw [getJu_setNounB] at h
    exact h
  have hgut : ∀ k : Bell, nock (C by.gut.battery (C (C k.toNoun (A 0)) (C by.battery (C (natMapN chg) layer2))))
      by.gut.battery = some (A ((Treap.get chg k).getD 0)) := fun k => by
    have h := nock_of_minkR (gutByT_l2 rpLib (fun n : Nat => A n) chg k (A 0) (A 0) [])
    cases hk : Treap.get chg k <;> rw [hk] at h <;> exact h
  have hgte : ∀ a c : Nat, nock (C gte.battery (C (C (A a) (A c)) layer1)) gte.battery =
      some (flag (decide (c ≤ a))) := fun a c => nock_of_minkR (gte_l2 rpLib a c (A 0) [])
  unfold swDirty at hd
  cases hr : Treap.get ran b with
  | none => rw [hr] at hd; cases hd
  | some r =>
    rw [hr] at hd hgr
    simp only at hd
    have hany := anyInM_set (fun x => (nock (C by.gut.battery (C (C x (A 0)) (C by.battery
        (C (natMapN chg) layer2)))) by.gut.battery).bind fun y =>
          nock (C gte.battery (C (C y (A r)) layer1)) gte.battery) (getJuB kd b)
      (fun k => decide (r ≤ (Treap.get chg k).getD 0)) (fun k => by
        show (nock _ _).bind _ = _
        rw [hgut k]
        exact hgte _ r)
    rw [hd] at hany
    generalize b.toNoun = bN at *
    generalize natMapN ran = ranN at *
    generalize natMapN chg = chgN at *
    generalize jugN kd = kdN at *
    generalize FinMap.setNoun (getJuB kd b) = setN at *
    unfold swG swLC
    rw [csiSwGate_skel]
    unfold csiSwGateL csiSwDirty csiSwYes csiSwMemF csiSwNeeF csiSwOutF
    simp [nock_exec, hl2, hl1, by.arm_at, in.arm_at, ju.arm_at, gte.arm_at, by.get.arm_at, by.gut.arm_at,
      by.put.arm_at, by.got.arm_at, in.any.arm_at, ju.get.arm_at, swAny_arm, any_in_gate_M, pick_bind,
      cond3_eqCode, nock_ite, Option.bind_assoc, csiSwAnyGate, hgr, unitNoun, hju, hany, flag]

/-- **The gate of the sweep's roll at a dirty member** (Hoon 3739 to 3754). -/
theorem swG_yes {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (mb mc topN : Noun)
    (kd : FinMap Bell (FinMap Bell Unit)) (b : Bell) (anyN : Noun) (tick ned : Nat) (ran chg : FinMap Bell Nat)
    (mN m' : FinMap Bell (Straight TM)) (cN cN' : Noun) (chgB : Bool) (s' : Straight TM)
    (hd : swDirty kd ran chg b = true)
    (hmem : nock (C mb (C (C b.toNoun (C (A 1953723757) (C (flag (!swFree ran ned b)) (C (mapN mN)
      (C topN cN))))) mc)) mb = some (C (flag chgB) (C (mapN m') cN')))
    (hgot : Treap.get m' b = some s') :
    swG mb mc (jugN kd) topN outC
        (C (C anyN (C (A tick) (C (A ned) (C (natMapN ran) (natMapN chg))))) (C (mapN mN) cN)) b.toNoun =
      some (C (C (A 0) (C (A (tick + 1)) (C (A (if swNee (Treap.get mN b) s' then tick + 1 else ned))
        (C (natMapN (Treap.put ran b (tick + 1)))
          (natMapN (if chgB then Treap.put chg b (tick + 1) else chg))))))
        (C (mapN m') cN')) := by
  have hl1 : slot? 131071 outC = some layer1 := slot?_right (k := 65535) (x := layer2.battery) hl2
  have hgr : nock (C by.get.battery (C b.toNoun (C by.battery (C (natMapN ran) layer2)))) by.get.battery =
      some (unitNoun (fun n : Nat => A n) (Treap.get ran b)) :=
    nock_of_minkR (getByT_l2 rpLib (fun n : Nat => A n) ran b (A 0) [])
  have hju : nock (C ju.get.battery (C b.toNoun (C ju.battery (C (jugN kd) layer2)))) ju.get.battery =
      some (FinMap.setNoun (getJuB kd b)) := by
    have h := nock_of_minkR (getJuT_l2 rpLib (fun s : FinMap Bell Unit => Treap.setNoun s) kd b ju.battery (A 0) [])
    rw [getJu_setNounB] at h
    exact h
  have hgut : ∀ k : Bell, nock (C by.gut.battery (C (C k.toNoun (A 0)) (C by.battery (C (natMapN chg) layer2))))
      by.gut.battery = some (A ((Treap.get chg k).getD 0)) := fun k => by
    have h := nock_of_minkR (gutByT_l2 rpLib (fun n : Nat => A n) chg k (A 0) (A 0) [])
    cases hk : Treap.get chg k <;> rw [hk] at h <;> exact h
  have hgte : ∀ a c : Nat, nock (C gte.battery (C (C (A a) (A c)) layer1)) gte.battery =
      some (flag (decide (c ≤ a))) := fun a c => nock_of_minkR (gte_l2 rpLib a c (A 0) [])
  have hgm : nock (C by.get.battery (C b.toNoun (C by.battery (C (mapN mN) layer2)))) by.get.battery =
      some (unitNoun Straight.toNoun (Treap.get mN b)) :=
    nock_of_minkR (getByT_l2 rpLib Straight.toNoun mN b (A 0) [])
  have hgotN : nock (C by.got.battery (C b.toNoun (C by.battery (C (mapN m') layer2)))) by.got.battery =
      some (Straight.toNoun s') :=
    nock_of_minkR (gotByT_l2 rpLib Straight.toNoun m' b s' (A 0) [] hgot)
  have hputr : nock (C by.put.battery (C (C b.toNoun (A (tick + 1))) (C by.battery (C (natMapN ran) layer2))))
      by.put.battery = some (natMapN (Treap.put ran b (tick + 1))) :=
    nock_of_minkR (putByT_l2 rpLib (fun n : Nat => A n) ran b (tick + 1) (A 0) [])
  have hputc : nock (C by.put.battery (C (C b.toNoun (A (tick + 1))) (C by.battery (C (natMapN chg) layer2))))
      by.put.battery = some (natMapN (Treap.put chg b (tick + 1))) :=
    nock_of_minkR (putByT_l2 rpLib (fun n : Nat => A n) chg b (tick + 1) (A 0) [])
  have hs6 : ∀ s : Straight TM, slot? 6 (C (A 0) (Straight.toNoun s)) = some s.need.toNoun := fun s => by
    simp [Straight.toNoun, slot?, axisPath, axisPathFuel, slotAtPath]
  have hs2 : slot? 2 (Straight.toNoun s') = some s'.need.toNoun := by
    simp [Straight.toNoun, slot?, axisPath, axisPathFuel, slotAtPath]
  -- the value of `dirty` and of `free`, as the Nock computes them
  have hdf : ∃ rN : Noun, unitNoun (fun n : Nat => A n) (Treap.get ran b) = rN ∧
      (if A 0 = rN then some (A 0)
        else anyInM (fun x => (nock (C by.gut.battery (C (C x (A 0)) (C by.battery
          (C (natMapN chg) layer2)))) by.gut.battery).bind fun y =>
            (slot? 3 rN).bind fun y_1 => nock (C gte.battery (C (C y y_1) layer1)) gte.battery)
          (FinMap.setNoun (getJuB kd b))) = some (A 0) ∧
      (if A 0 = rN then some (A 0)
        else (slot? 3 rN).bind fun y => nock (C gte.battery (C (C (A ned) y) layer1)) gte.battery) =
        some (flag (swFree ran ned b)) := by
    unfold swDirty at hd
    unfold swFree
    cases hr : Treap.get ran b with
    | none => exact ⟨A 0, rfl, by simp, by simp [flag]⟩
    | some r =>
      rw [hr] at hd
      simp only at hd
      have hany := anyInM_set (fun x => (nock (C by.gut.battery (C (C x (A 0)) (C by.battery
          (C (natMapN chg) layer2)))) by.gut.battery).bind fun y =>
            nock (C gte.battery (C (C y (A r)) layer1)) gte.battery) (getJuB kd b)
        (fun k => decide (r ≤ (Treap.get chg k).getD 0)) (fun k => by
          show (nock _ _).bind _ = _
          rw [hgut k]
          exact hgte _ r)
      rw [hd] at hany
      refine ⟨C (A 0) (A r), rfl, ?_, ?_⟩
      · simp [slot?, axisPath, axisPathFuel, slotAtPath]
        exact hany
      · simp [slot?, axisPath, axisPathFuel, slotAtPath]
        exact hgte ned r
  obtain ⟨rN, hrN, hdN, hfN⟩ := hdf
  rw [hrN] at hgr
  -- the old entry of `b`
  have hne : ∃ oN : Noun, unitNoun Straight.toNoun (Treap.get mN b) = oN ∧
      (if A 0 = oN then some (A 0)
        else (slot? 6 oN).bind fun y => if y = s'.need.toNoun then some (A 1) else some (A 0)) =
        some (flag (swNee (Treap.get mN b) s')) := by
    unfold swNee
    cases hm : Treap.get mN b with
    | none => exact ⟨A 0, rfl, by simp [flag]⟩
    | some s =>
      refine ⟨C (A 0) (Straight.toNoun s), rfl, ?_⟩
      rw [if_neg (by simp), hs6 s]
      by_cases e : s.need = s'.need
      · simp [e, flag]
      · have e' := need_noun_ne e
        simp [e, e', flag]
  obtain ⟨oN, hoN, hneN⟩ := hne
  rw [hoN] at hgm
  have hchg : natMapN (if chgB then Treap.put chg b (tick + 1) else chg) =
      if chgB then natMapN (Treap.put chg b (tick + 1)) else natMapN chg := by cases chgB <;> rfl
  rw [hchg]
  generalize swFree ran ned b = fr at *
  generalize swNee (Treap.get mN b) s' = nee at *
  generalize s'.need.toNoun = ndN at *
  generalize Straight.toNoun s' = sN' at *
  generalize b.toNoun = bN at *
  generalize natMapN ran = ranN at *
  generalize natMapN chg = chgN at *
  generalize jugN kd = kdN at *
  generalize FinMap.setNoun (getJuB kd b) = setN at *
  generalize mapN mN = mlN at *
  generalize mapN m' = mlN' at *
  generalize natMapN (Treap.put ran b (tick + 1)) = ranN' at *
  generalize natMapN (Treap.put chg b (tick + 1)) = chgN' at *
  unfold swG swLC
  rw [csiSwGate_skel]
  unfold csiSwGateL csiSwDirty csiSwYes csiSwMemF csiSwNeeF csiSwOutF
  cases fr <;> cases nee <;> cases chgB <;>
    simp only [flag, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_false, if_true] at hmem hfN hneN <;>
    simp [nock_exec, hl2, hl1, by.arm_at, in.arm_at, ju.arm_at, gte.arm_at, by.get.arm_at, by.gut.arm_at,
      by.put.arm_at, by.got.arm_at, in.any.arm_at, ju.get.arm_at, swAny_arm, any_in_gate_M, pick_bind,
      cond3_eqCode, nock_ite, Option.bind_assoc, csiSwAnyGate, hgr, hju, hdN, hfN, hmem, hgm, hgotN, hs2, hneN,
      hputr, hputc]

end Formalization.Link

#print axioms Formalization.Link.swG_yes
#print axioms Formalization.Link.anyInM_set
#print axioms Formalization.Link.swG_no
