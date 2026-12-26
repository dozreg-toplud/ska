import proofs.Link.Analysis.RegFast
import proofs.Link.Hoon.ScowUd

/-!
# `(sane %tas)` and `(scot %ud)`, the two library values that `+register-fast` reads

* **`rfSane_link`**: `((sane %tas) b)` is the flag of the model's `saneTas b`.  The run is
  `rfSaneTas_run`, with the value of the loop over the bytes (`saneFrom`) in the conclusion.
* **`rfScot_link`**: `(scot %ud m)` is the model's `scotUd m`.  `+scow %ud` is `scowUd m` (`rend_ud`,
  `proofs/Link/Hoon/ScowUd.lean`); here `scowUd m` is read as the digits with a dot after every three (`scowUd_eq`),
  and `(rap 3 ..)` as `cordOf` (`rap_cord`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link

open Nock Hoon Pill Compiler SkaModel SkaModel.Total

/-! ## `+sane` at `%tas` -/

/-- The battery of the gate `|=(b=@ ..)` that `(sane a)` returns. -/
def rfSaneIn : Noun := (slot? 29 ((slot? 29 armtab.«s13/sane».arm).getD (A 0))).getD (A 0)
/-- `(end 3 a)`. -/
def rfSaneEnd : Noun := (slot? 27 rfSaneIn).getD (A 0)
/-- `(met 3 b)`. -/
def rfSaneMet : Noun := (slot? 117 rfSaneIn).getD (A 0)
/-- The battery of the loop of `%tas`. -/
def rfSaneTas : Noun := (slot? 3829 rfSaneIn).getD (A 0)
/-- The battery of the loop of `%ta` (not run). -/
def rfSaneTa : Noun := (slot? 30709 rfSaneIn).getD (A 0)
/-- The battery of the loop of the other auras (not run). -/
def rfSaneUtf : Noun := (slot? 30717 rfSaneIn).getD (A 0)

theorem rfSaneIn_eq : rfSaneIn = (C (A 6) (C (C (A 5) (C (C (A 1) (A 116)) rfSaneEnd)) (C (C (A 8) (C (C (C (A 1) (A 0)) rfSaneMet) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x736174)) (C (A 0) (A 62)))) (C (C (A 8) (C (C (A 1) rfSaneTas) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6174)) (C (A 0) (A 62)))) (C (C (A 8) (C (C (A 1) rfSaneTa) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 1) rfSaneUtf) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))) (C (A 1) (A 0))))) := by kernel_rfl
theorem rfSaneEnd_eq : rfSaneEnd = (C (A 8) (C (C (A 9) (C (A 0x29d7) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfSaneMet_eq : rfSaneMet = (C (A 8) (C (C (A 9) (C (A 0x29d6) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfSaneTas_eq : rfSaneTas = (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 668) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 1) (A 1))))) (C (A 0) (A 62))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 97)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 122)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 45)) (C (A 0) (A 2)))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 29)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 48)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 57)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 4) (C (A 0) (A 28)))) (C (A 0) (A 3)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))))) := by kernel_rfl

/-- A byte that `%tas` takes after the first one. -/
def tasRest (c : Nat) : Bool := decide (97 ≤ c ∧ c ≤ 122) || c == 45 || decide (48 ≤ c ∧ c ≤ 57)

/-- What the loop of `%tas` returns at the byte `inx`, on what is left of the atom. -/
def saneFrom (inx x : Nat) : Bool := if inx = 0 then saneTas x else (bytes3 x).all tasRest

theorem saneFrom_zero (inx : Nat) : saneFrom inx 0 = true := by
  have h : bytes3 0 = [] := by rw [bytes3]; simp
  unfold saneFrom saneTas; rw [h]; simp

theorem saneFrom_step (inx x : Nat) (hx : x ≠ 0) :
    saneFrom inx x = ((decide (97 ≤ x % 256 ∧ x % 256 ≤ 122) ||
      (decide (inx ≠ 0) && (x % 256 == 45 || decide (48 ≤ x % 256 ∧ x % 256 ≤ 57)))) && saneFrom (inx + 1) (x / 256)) := by
  have h : bytes3 x = x % 256 :: bytes3 (x / 256) := by rw [bytes3, dite_eq_right hx]
  have hr : saneFrom (inx + 1) (x / 256) = (bytes3 (x / 256)).all tasRest := by simp [saneFrom]
  rw [hr]
  by_cases h0 : inx = 0
  · subst h0
    have ht : saneTas x = (decide (97 ≤ x % 256 ∧ x % 256 ≤ 122) && (bytes3 (x / 256)).all tasRest) := by
      unfold saneTas; rw [h]; rfl
    simp [saneFrom, ht]
  · simp [saneFrom, h0, h, tasRest, Bool.or_assoc]

theorem metF_div (b : Nat) : ∀ inx, inx < metF 3 b → b / 256 ^ inx ≠ 0 := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro inx h
    by_cases hb : b = 0
    · subst hb; rw [metF_zero] at h; omega
    · rw [metF_pos 3 b (Nat.pos_of_ne_zero hb)] at h
      cases inx with
      | zero => simpa using hb
      | succ i =>
        have := ih (b / 256) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)) i (by simpa using h)
        rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this

theorem metF_div_top (b : Nat) : b / 256 ^ metF 3 b = 0 := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases hb : b = 0
    · subst hb; simp
    · rw [metF_pos 3 b (Nat.pos_of_ne_zero hb)]
      have := ih (b / 256) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide))
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      simpa using this

/-- What `+sane` reads in layer 4. -/
theorem sane_layer4 : slot? 7 layer4 = some layer2 ∧ slot? 15 layer4 = some layer1 ∧
    (EndIn layer2 ∧ MetIn layer2 ∧ CutIn layer2) ∧ GteIn layer1 ∧ LteIn layer1 := by
  obtain ⟨ha, _, hm, hlt, hle, hge, _, _, _, _, hdi, hmd⟩ := arith_layer1
  have hl : Layers layer4 layer3 layer2 layer1 := ⟨layer4_layer3, layer3_layer2, layer2_layer1⟩
  have hbex : BexIn layer2 := ⟨bex.arm_at, hm⟩
  have hrsh : RshIn layer2 := ⟨rsh.arm_at, hbex, hdi⟩
  have hend : EndIn layer2 := ⟨end.arm_at, hbex, hmd⟩
  exact ⟨hl.l2, hl.l1, ⟨hend, ⟨met.arm_at, hrsh⟩, ⟨cut.arm_at, hend, hrsh⟩⟩, hge, hle⟩

set_option maxHeartbeats 4000000 in
/-- **The loop of `%tas`** from the byte `inx`: the flag of `saneFrom` on the bytes that are left. -/
theorem rfSaneTas_run (bat : Noun) (b : Nat) : ∀ k inx, metF 3 b - inx = k → inx ≤ metF 3 b →
    nock (C rfSaneTas (C (C (A inx) (A (metF 3 b))) (C rfSaneIn (C (A b) (C bat (C (A 7561588) layer4)))))) rfSaneTas =
      some (flag (saneFrom inx (b / 256 ^ inx))) := by
  obtain ⟨h7, h15, ⟨hend, hmet, hcut⟩, hge, hle⟩ := sane_layer4
  intro k
  induction k with
  | zero =>
    intro inx hk hi
    have e : inx = metF 3 b := by omega
    subst e
    rw [metF_div_top, saneFrom_zero, congrArg (nock (C rfSaneTas _)) rfSaneTas_eq]
    simp [nock_exec, eqCode, flag]
  | succ k ih =>
    intro inx hk hi
    have e1 := ih (inx + 1) (by omega) (by omega)
    have hne : inx ≠ metF 3 b := by omega
    rw [saneFrom_step inx _ (metF_div b inx (by omega)), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hc1 := hcut.1
    have hg1 := hge.1
    have hl1 := hle.1
    have hcg : nock (C cut.battery (C (C (A 3) (C (C (A inx) (A 1)) (A b))) layer2)) cut.battery =
        some (A (b / 256 ^ inx % 256)) := by
      rw [cut_gate layer2 hcut.2, show (2 : Nat) ^ (2 ^ 3 * inx) = 256 ^ inx by rw [Nat.pow_mul]]
    have hgg := gte_gate layer1 hge.2
    have hlg := lte_gate layer1 hle.2
    generalize saneFrom (inx + 1) (b / 256 ^ (inx + 1)) = z at e1 ⊢
    generalize b / 256 ^ inx % 256 = c at hcg ⊢
    rw [congrArg (nock (C rfSaneTas _)) rfSaneTas_eq]
    have hm0 : metF 3 b ≠ 0 := by omega
    rcases Nat.eq_zero_or_pos inx with a6 | a6
    · subst a6
      simp only [Nat.zero_add] at e1
      by_cases a1 : 97 ≤ c <;> by_cases a2 : c ≤ 122 <;> by_cases a3 : c = 45 <;> by_cases a4 : 48 ≤ c <;>
        by_cases a5 : c ≤ 57 <;> cases z <;>
        first
        | (exfalso; omega)
        | simp [nock_exec, eqCode, hm0, Ne.symm hm0, h7, h15, hc1, hg1, hl1, hcg, hgg, hlg, e1, loob, flag, a1, a2, a3, a4,
            a5, eq_comm (a := 45)]
    · have a7 : inx ≠ 0 := by omega
      by_cases a1 : 97 ≤ c <;> by_cases a2 : c ≤ 122 <;> by_cases a3 : c = 45 <;> by_cases a4 : 48 ≤ c <;>
        by_cases a5 : c ≤ 57 <;> cases z <;>
        first
        | (exfalso; omega)
        | simp [nock_exec, eqCode, hne, Ne.symm hne, h7, h15, hc1, hg1, hl1, hcg, hgg, hlg, e1, loob, flag, a1, a2, a3, a4,
            a5, a7, eq_comm (a := 45), eq_comm (a := 0)]

/-- **`((sane %tas) b)`** is the flag of `saneTas b`. -/
theorem rfSane_nock (bat : Noun) (b : Nat) :
    nock (C rfSaneIn (C (A b) (C bat (C (A 7561588) layer4)))) rfSaneIn = some (flag (saneTas b)) := by
  have e1 := rfSaneTas_run bat b (metF 3 b) 0 (by omega) (Nat.zero_le _)
  obtain ⟨h7, h15, ⟨hend, hmet, hcut⟩, hge, hle⟩ := sane_layer4
  rw [congrArg (nock (C rfSaneIn _)) rfSaneIn_eq]
  have he := end_gate layer2 hend (A 3) 3 1 7561588 (Or.inr ⟨rfl, rfl⟩)
  simp only [saneFrom, Nat.pow_zero, Nat.div_one, ite_true] at e1
  simp [nock_exec, eqCode, rfSaneEnd_eq, rfSaneMet_eq, h7, hend.1, hmet.1, he, met_gate layer2 hmet.2, e1]

/-! ## `+scot` at `%ud` -/

/-- The digits as characters, the low one first. -/
def digR (n : Nat) : List Nat := if h : n < 10 then [n + 48] else (n % 10 + 48) :: digR (n / 10)
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem digitChar_nat (d : Nat) (h : d < 10) : (Nat.digitChar d).toNat = d + 48 := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

theorem digR_eq (n : Nat) : (Nat.toDigits 10 n).reverse.map Char.toNat = digR n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digR]
    split
    · rename_i h
      rw [Nat.toDigits_of_lt_base h]
      simp [digitChar_nat n h]
    · rename_i h
      rw [Nat.toDigits_of_base_le (by decide) (by omega)]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons]
      rw [ih _ (Nat.div_lt_self (by omega) (by decide)), digitChar_nat _ (Nat.mod_lt _ (by decide))]

abbrev udG : Nat → Option Noun := fun d => some (A (d + 48))

theorem tape_cons (x : Nat) (l : List Nat) : C (A x) (tape l) = tape (x :: l) := rfl

/-- The digits of the top group. -/
theorem emLoop_top (seg : Nat) : ∀ r : List Nat, 0 < seg →
    emLoop 10 (digF udG) seg 0 (tape r) = some (tape ((digR seg).reverse ++ r)) := by
  induction seg using Nat.strongRecOn with
  | _ seg ih =>
    intro r h
    rw [emLoop, ite_eq_right (by omega), dite_eq_left (by decide)]
    show emLoop 10 (digF udG) (seg / 10) 0 (tape ((seg % 10 + 48) :: r)) = _
    rw [digR]
    split
    · rename_i h1
      rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, emLoop, ite_eq_left ⟨rfl, rfl⟩]; rfl
    · rename_i h1
      have := ih _ (Nat.div_lt_self h (by decide : 1 < 10)) ((seg % 10 + 48) :: r) (by omega)
      rw [this]
      simp

/-- The three digits of a group that is not the top one. -/
theorem emLoop_pad (seg : Nat) (r : List Nat) (h : seg < 1000) :
    emLoop 10 (digF udG) seg 3 (tape r) =
      some (tape ((seg / 10 / 10 % 10 + 48) :: (seg / 10 % 10 + 48) :: (seg % 10 + 48) :: r)) := by
  have h3 : seg / 10 / 10 / 10 = 0 := by omega
  rw [emLoop, ite_eq_right (by omega), dite_eq_left (by decide)]
  show emLoop 10 (digF udG) (seg / 10) 2 (tape ((seg % 10 + 48) :: r)) = _
  rw [emLoop, ite_eq_right (by omega), dite_eq_left (by decide)]
  show emLoop 10 (digF udG) (seg / 10 / 10) 1 (tape ((seg / 10 % 10 + 48) :: (seg % 10 + 48) :: r)) = _
  rw [emLoop, ite_eq_right (by omega), dite_eq_left (by decide)]
  show emLoop 10 (digF udG) (seg / 10 / 10 / 10) 0 (tape ((seg / 10 / 10 % 10 + 48) :: (seg / 10 % 10 + 48) :: (seg % 10 + 48) :: r)) = _
  rw [emLoop, ite_eq_left ⟨h3, rfl⟩]

theorem digR_small (n : Nat) (h : n < 1000) : udDots (digR n) = digR n := by
  have hs : ∀ m, m < 10 → digR m = [m + 48] := fun m hm => by rw [digR, dite_eq_left hm]
  by_cases h1 : n < 10
  · rw [hs n h1]; simp [udDots]
  · rw [digR, dite_eq_right h1]
    by_cases h2 : n / 10 < 10
    · rw [hs _ h2]; simp [udDots]
    · rw [digR, dite_eq_right h2, hs _ (by omega)]; simp [udDots]

theorem digR_big (n : Nat) (h : 1000 ≤ n) :
    digR n = (n % 10 + 48) :: (n / 10 % 10 + 48) :: (n / 10 / 10 % 10 + 48) :: digR (n / 1000) := by
  have e : n / 1000 = n / 10 / 10 / 10 := by omega
  rw [e]
  conv => lhs; rw [digR, dite_eq_right (by omega), digR, dite_eq_right (by omega), digR, dite_eq_right (by omega)]

theorem digR_cons (n : Nat) : ∃ d t, digR n = d :: t := by
  rw [digR]; split <;> exact ⟨_, _, rfl⟩

/-- The groups of three. -/
theorem emLoop_ud (m : Nat) : ∀ r : List Nat, 0 < m →
    emLoop 1000 (oxF 10 3 udG) m 0 (tape r) = some (tape ((udDots (digR m)).reverse ++ r)) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro r h
    rw [emLoop, ite_eq_right (by omega), dite_eq_left (by decide)]
    by_cases h1 : m < 1000
    · rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, show eqCode (A 0) (A 0) = A 0 by simp [eqCode]]
      show (emLoop 10 (digF udG) m 0 (tape r)).bind _ = _
      rw [emLoop_top m r h, digR_small m h1]
      simp only [Option.bind_some]
      rw [emLoop, ite_eq_left ⟨rfl, rfl⟩]
    · have hq : 0 < m / 1000 := by omega
      rw [show eqCode (A 0) (A (m / 1000)) = A 1 by simp only [eqCode]; rw [ite_eq_right (by simp; omega)]]
      show ((emLoop 10 (digF udG) (m % 1000) 3 (tape r)).bind fun r => some (C (A 46) r)).bind _ = _
      rw [emLoop_pad _ r (Nat.mod_lt _ (by decide))]
      simp only [Option.bind_some, tape_cons]
      rw [ih _ (Nat.div_lt_self h (by decide)) _ hq, digR_big m (by omega)]
      obtain ⟨d, t, e⟩ := digR_cons (m / 1000)
      rw [e, udDots, ← e]
      have a1 : m % 1000 % 10 = m % 10 := by omega
      have a2 : m % 1000 / 10 % 10 = m / 10 % 10 := by omega
      have a3 : m % 1000 / 10 / 10 % 10 = m / 10 / 10 % 10 := by omega
      simp [a1, a2, a3]

/-- **`(scow %ud m)`**, read as the model's digits. -/
theorem scowUd_eq (m : Nat) : scowUd m = some (tape (udDots (digR m)).reverse) := by
  unfold scowUd
  by_cases h : m = 0
  · subst h
    rw [emLoop, ite_eq_left ⟨rfl, rfl⟩, digR_small 0 (by decide), digR, dite_eq_left (by decide)]; rfl
  · have := emLoop_ud m [] (Nat.pos_of_ne_zero h)
    rw [List.append_nil] at this
    rw [show (A 0 : Noun) = tape [] from rfl, this]
    simp [Ne.symm h]

/-- A byte that is not zero. -/
def ByteP (x : Nat) : Prop := 0 < x ∧ x < 256

theorem digR_byte (n : Nat) : ∀ x ∈ digR n, ByteP x := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digR]
    split
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; constructor <;> omega
    · rename_i h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · constructor <;> omega
      · exact ih _ (Nat.div_lt_self (by omega) (by decide)) x hx

theorem udDots_byte (l : List Nat) (h : ∀ x ∈ l, ByteP x) : ∀ x ∈ udDots l, ByteP x := by
  fun_induction udDots l with
  | case1 a b c d t ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ (by simp)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ (by simp)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ (by simp)
    rcases List.mem_cons.1 hx with rfl | hx
    · constructor <;> decide
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))) x hx
  | case2 => exact h

/-- **`(rap 3 l)`** on bytes that are not zero is `cordOf l`. -/
theorem rap_cord (c : Noun) (hc : CatIn c) : ∀ l : List Nat, (∀ x ∈ l, ByteP x) →
    nock (C rapBat (C (C (A 3) (tape l)) c)) rapBat = some (A (cordOf l))
  | [], _ => by
    show nock (C rapBat (C (C (A 3) (A 0)) c)) rapBat = _
    nock_open rapBat; simp [nock_exec, cordOf]
  | x :: t, h => by
    have hv := rap_cord c hc t (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨h0, h1⟩ := h x (List.mem_cons_self ..)
    have hm : metF 3 x = 1 := by
      rw [metF_pos 3 x h0, Nat.div_eq_of_lt (by simpa using h1), metF_zero]
    show nock (C rapBat (C (C (A 3) (C (A x) (tape t))) c)) rapBat = _
    nock_open rapBat
    simp [nock_exec, hc.1, hv, cat_gate c hc.2, hm, cordOf, Nat.add_comm, Nat.mul_comm]

/-- The battery of the gate of `+scot`. -/
def rfScotBat : Noun := (slot? 109 armtab.«s13/scot».arm).getD (A 0)

theorem rfScotBat_eq : rfScotBat = (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 10) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl

/-- **`(scot %ud m)`** is `scotUd m`. -/
theorem rfScot_nock (m : Nat) :
    nock (C rfScotBat (C (C (A 25717) (A m)) layer4)) rfScotBat = some (A (scotUd m)) := by
  have h := scowIn_layer4
  have hc : CatIn layer2 := mugNeeds_layer2.2.2.2
  have hr : slot? armtab.«s15/rap».cax layer2 = some armtab.«s15/rap».arm := by kernel_rfl
  have hv := rap_cord layer2 hc (udDots (digR m)).reverse
    (fun x hx => udDots_byte _ (digR_byte m) x (List.mem_reverse.1 hx))
  have hs : scotUd m = cordOf (udDots (digR m)).reverse := by rw [scotUd, digR_eq]
  have hco := h.co
  have hd := rend_ud h m
  rw [scowUd_eq] at hd
  simp only [armtab.«s13/co».cax] at hco
  simp only [armtab.«s15/rap».cax] at hr
  simp only [coDoor] at hd
  have hl2 := h.layers.l2
  have hra : ∀ x, nock x armtab.«s15/rap».arm = some (C rapBat (C (C (A 0) (A 0)) x)) := fun x => by
    rw [rap_arm_eq]; simp [nock_exec]
  rw [congrArg (nock (C rfScotBat _)) rfScotBat_eq, hs]
  simp [nock_exec, hco, coArm, hl2, hr, hra, hd, hv]

/-! ## In the form of the links -/

theorem rfSane_link (lib : Lib) (b : Nat) (bat gul : Noun) (tr : Trace) :
    minkR lib gul tr (C rfSaneIn (C (A b) (C bat (C (A 7561588) layer4)))) rfSaneIn = some (Tone.zero (flag (saneTas b))) :=
  minkR_of_nock lib gul tr (rfSane_nock bat b)

theorem rfScot_link (lib : Lib) (m : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C rfScotBat (C (C (A 25717) (A m)) layer4)) rfScotBat = some (Tone.zero (A (scotUd m))) :=
  minkR_of_nock lib gul tr (rfScot_nock m)

end Link
end Formalization
