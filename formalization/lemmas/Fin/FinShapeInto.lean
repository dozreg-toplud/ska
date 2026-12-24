import lemmas.Fin.FinShapeBlocks
import lemmas.RunS.RunMedeSoft
import lemmas.Total.RetLeaf
import lemmas.RunS.RunSoftInto
import lemmas.RunS.RunSoftEmitRel
import lemmas.RunS.RunSoftCut

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arm `+laze-into` against `+into` with `+soft-into`: the algebra (track FIN, run twelve)

The relation by blocks (`RelB` of `FinShapeBlocks.lean`) reads one entry of the `laze` against a block of
entries of the lazy need whose needs are pieces pairwise apart.  For the arm `+laze-into` this file has the
algebra on shapes:

* `intoP`: the trap of `+laze-into-sure` as a function with no stack: the shape of the new part (`dn`) and the
  siblings of the way, top down; `rc` is the shape of the edited noun, their `+cons-need` chain.
  `intoNed_eq`: the model's `intoNed` is `(dn, rc)` at every axis not 0.
* `into_uni`: both halves go through the union of two pieces apart, and the halves are apart again;
  `into_blk`: through the union of a block of pieces.
* `SubO`, `apart_sub`: a shape inside another; shapes inside two shapes apart are apart.
* `embO`: a shape as the shape of the noun that holds it at an axis (`+from-path` on shapes, `ord_fromPath`);
  `emb_pair`: the shapes of the two children of an axis unite to the shape of the cell at the axis.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## The trap of `+laze-into-sure` with no stack -/

/-- One step of the trap of `+laze-into-sure` (and of the loop of `+into-need`, on shapes): the shape the way
goes into, and the shape of the sibling. -/
def stepO (h : Bool) : NeedOrd → NeedOrd × NeedOrd
  | NeedOrd.none => (NeedOrd.none, NeedOrd.none)
  | NeedOrd.this => (NeedOrd.this, NeedOrd.this)
  | NeedOrd.pair p q => if h then (p, q) else (q, p)
  | NeedOrd.lax p q => if h then (p, q) else (q, p)
  | NeedOrd.both l r => if h then (lazeMust l, lazeMust r) else (lazeMust r, lazeMust l)

/-- The trap down the axis: the shape of the part at the axis and the siblings of the way, top down. -/
def intoP (axe : Nat) (ned : NeedOrd) : NeedOrd × List (Bool × NeedOrd) :=
  if _h1 : axe ≤ 1 then (ned, []) else
    ((intoP (mas axe) (stepO (decide (cap axe = 2)) ned).1).1,
      (decide (cap axe = 2), (stepO (decide (cap axe = 2)) ned).2) ::
        (intoP (mas axe) (stepO (decide (cap axe = 2)) ned).1).2)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem intoP_le {axe : Nat} (h : axe ≤ 1) (ned : NeedOrd) : intoP axe ned = (ned, []) := by
  rw [intoP, dif_pos h]

theorem intoP_step {axe : Nat} (h : 2 ≤ axe) (ned : NeedOrd) :
    intoP axe ned = ((intoP (mas axe) (stepO (decide (cap axe = 2)) ned).1).1,
      (decide (cap axe = 2), (stepO (decide (cap axe = 2)) ned).2) ::
        (intoP (mas axe) (stepO (decide (cap axe = 2)) ned).1).2) := by
  conv => lhs; rw [intoP]
  rw [dif_neg (by omega)]

/-- `(roll tack ...)` of `+laze-into-sure` from the siblings top down. -/
def rollS : List (Bool × NeedOrd) → NeedOrd
  | [] => NeedOrd.none
  | (h, off) :: rest => if h then consOrd (rollS rest) off else consOrd off (rollS rest)

/-- The `roll` over the stack, as the model's `intoGo` has it. -/
def rollT (tack : List (Bool × NeedOrd)) : NeedOrd :=
  tack.foldl (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc) NeedOrd.none

theorem rollT_rev (sibs : List (Bool × NeedOrd)) : rollT sibs.reverse = rollS sibs := by
  unfold rollT
  rw [List.foldl_reverse]
  induction sibs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h, off⟩ := x
    simp only [List.foldr_cons, rollS]
    rw [ih]

/-- The shape of the new part. -/
def dn (axe : Nat) (ned : NeedOrd) : NeedOrd := (intoP axe ned).1

/-- The shape of the edited noun. -/
def rc (axe : Nat) (ned : NeedOrd) : NeedOrd := rollS (intoP axe ned).2

theorem dn_le {axe : Nat} (h : axe ≤ 1) (ned : NeedOrd) : dn axe ned = ned := by
  unfold dn; rw [intoP_le h]

theorem rc_le {axe : Nat} (h : axe ≤ 1) (ned : NeedOrd) : rc axe ned = NeedOrd.none := by
  unfold rc; rw [intoP_le h]; rfl

theorem dn_step {axe : Nat} (h : 2 ≤ axe) (ned : NeedOrd) :
    dn axe ned = dn (mas axe) (stepO (decide (cap axe = 2)) ned).1 := by
  unfold dn; rw [intoP_step h]

theorem rc_step {axe : Nat} (h : 2 ≤ axe) (ned : NeedOrd) :
    rc axe ned = if decide (cap axe = 2) = true
      then consOrd (rc (mas axe) (stepO (decide (cap axe = 2)) ned).1) (stepO (decide (cap axe = 2)) ned).2
      else consOrd (stepO (decide (cap axe = 2)) ned).2 (rc (mas axe) (stepO (decide (cap axe = 2)) ned).1) := by
  unfold rc; rw [intoP_step h]; rfl

/-- **The model's trap `intoGo` is `intoP` with the stack rolled behind.** -/
theorem intoGo_eq : ∀ (axe : Nat), axe ≠ 0 → ∀ (ned : NeedOrd) (tack : List (Bool × NeedOrd)),
    intoGo axe ned tack = some (dn axe ned, rollT ((intoP axe ned).2.reverse ++ tack)) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h0 ned tack
    by_cases h1 : axe = 1
    · rw [intoGo.eq_def, if_pos h1, dn_le (by omega), intoP_le (by omega)]
      rfl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_lt axe h2
      have hm0 : mas axe ≠ 0 := mas_ne0 h2
      rw [dn_step h2, intoP_step h2 ned, intoGo.eq_def, if_neg h1, if_neg h0]
      cases ned <;> by_cases hc : cap axe = 2 <;>
        simp [hc, stepO, ih _ hm hm0, List.reverse_cons, List.append_assoc]

/-- **`intoNed` of the model** at an axis not 0. -/
theorem intoNed_eq {axe : Nat} (h0 : axe ≠ 0) (ned : NeedOrd) : intoNed axe ned = some (dn axe ned, rc axe ned) := by
  unfold intoNed
  by_cases h1 : axe = 1
  · rw [if_pos h1, dn_le (by omega), rc_le (by omega)]
  · rw [if_neg h1, intoGo_eq axe h0, List.append_nil, rollT_rev]; rfl

/-! ## The halves and the union of pieces apart -/

theorem cons_none_none : consOrd NeedOrd.none NeedOrd.none = NeedOrd.none := by simp [consOrd]

/-- `+uni-need-ord` of two `+cons-need`s is the `+cons-need` of the unions. -/
theorem uni_cons_cons (r q r' q' : NeedOrd) :
    uniOrd (consOrd r q) (consOrd r' q') = consOrd (uniOrd r r') (uniOrd q q') := by
  by_cases h1 : r = NeedOrd.none ∧ q = NeedOrd.none
  · obtain ⟨rfl, rfl⟩ := h1
    rw [cons_none_none, uni_none_l, uni_none_l, uni_none_l]
  · by_cases h2 : r' = NeedOrd.none ∧ q' = NeedOrd.none
    · obtain ⟨rfl, rfl⟩ := h2
      rw [cons_none_none, uni_none_r, uni_none_r, uni_none_r]
    · rw [cons_pair_of h1, cons_pair_of h2, uni_pair_pair' h1]

theorem apart_cons {x x' y y' : NeedOrd} (h1 : Apart x x') (h2 : Apart y y') :
    Apart (consOrd x y) (consOrd x' y') := by
  by_cases e1 : x = NeedOrd.none ∧ y = NeedOrd.none
  · obtain ⟨rfl, rfl⟩ := e1
    rw [cons_none_none]; exact Apart.none_l _
  · by_cases e2 : x' = NeedOrd.none ∧ y' = NeedOrd.none
    · obtain ⟨rfl, rfl⟩ := e2
      rw [cons_none_none]; exact Apart.none_r _
    · rw [cons_pair_of e1, cons_pair_of e2]; exact ⟨h1, h2⟩

theorem pc_cons {x y : NeedOrd} (h1 : Pc x) (h2 : Pc y) : Pc (consOrd x y) := by
  by_cases e1 : x = NeedOrd.none ∧ y = NeedOrd.none
  · obtain ⟨rfl, rfl⟩ := e1
    rw [cons_none_none]; trivial
  · rw [cons_pair_of e1]; exact ⟨e1, h1, h2⟩

theorem pc_lazeMust {x : NeedOrd} (h : Pc x) : Pc (lazeMust x) := by
  cases x with
  | none => trivial
  | this => trivial
  | pair p q => exact ⟨h.2.1, h.2.2⟩
  | both a b => exact h
  | lax a b => exact h.elim

theorem stepO_pc (h : Bool) {a : NeedOrd} (ha : Pc a) : Pc (stepO h a).1 ∧ Pc (stepO h a).2 := by
  cases a with
  | none => exact ⟨trivial, trivial⟩
  | this => exact ⟨trivial, trivial⟩
  | pair p q => cases h <;> simp only [stepO] <;> first | exact ⟨ha.2.1, ha.2.2⟩ | exact ⟨ha.2.2, ha.2.1⟩
  | both l r =>
    cases h <;> simp only [stepO] <;>
      first | exact ⟨pc_lazeMust ha.1, pc_lazeMust ha.2⟩ | exact ⟨pc_lazeMust ha.2, pc_lazeMust ha.1⟩
  | lax l r => exact ha.elim

theorem stepO_none (h : Bool) : stepO h NeedOrd.none = (NeedOrd.none, NeedOrd.none) := rfl

theorem stepO_apart (h : Bool) {a b : NeedOrd} (hab : Apart a b) :
    Apart (stepO h a).1 (stepO h b).1 ∧ Apart (stepO h a).2 (stepO h b).2 := by
  rcases hab.cases with rfl | rfl | ⟨p, q, p', q', rfl, rfl, h1, h2⟩
  · rw [stepO_none]; exact ⟨Apart.none_l _, Apart.none_l _⟩
  · rw [stepO_none]; exact ⟨Apart.none_r _, Apart.none_r _⟩
  · cases h <;> simp only [stepO] <;> first | exact ⟨h1, h2⟩ | exact ⟨h2, h1⟩

theorem stepO_uni (h : Bool) {a b : NeedOrd} (hab : Apart a b) (ha : Pc a) (hb : Pc b) :
    stepO h (uniOrd a b) = (uniOrd (stepO h a).1 (stepO h b).1, uniOrd (stepO h a).2 (stepO h b).2) := by
  rcases hab.cases with rfl | rfl | ⟨p, q, p', q', rfl, rfl, h1, h2⟩
  · rw [uni_none_l, stepO_none, uni_none_l, uni_none_l]
  · rw [uni_none_r, stepO_none, uni_none_r, uni_none_r]
  · rw [(uni_apart_pair ha.norm hb.norm).1]
    cases h <;> simp [stepO]

/-- The halves of a piece are pieces. -/
theorem into_pc : ∀ (axe : Nat) (a : NeedOrd), Pc a → Pc (dn axe a) ∧ Pc (rc axe a) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro a ha
    by_cases h1 : axe ≤ 1
    · rw [dn_le h1, rc_le h1]; exact ⟨ha, trivial⟩
    · have h2 : 2 ≤ axe := by omega
      have i := ih _ (mas_lt axe h2) _ (stepO_pc (decide (cap axe = 2)) ha).1
      have j := (stepO_pc (decide (cap axe = 2)) ha).2
      rw [dn_step h2, rc_step h2]
      refine ⟨i.1, ?_⟩
      split
      · exact pc_cons i.2 j
      · exact pc_cons j i.2

/-- **Both halves go through the union of two pieces apart**, and the halves are apart. -/
theorem into_uni : ∀ (axe : Nat) (a b : NeedOrd), Apart a b → Pc a → Pc b →
    dn axe (uniOrd a b) = uniOrd (dn axe a) (dn axe b) ∧ rc axe (uniOrd a b) = uniOrd (rc axe a) (rc axe b) ∧
      Apart (dn axe a) (dn axe b) ∧ Apart (rc axe a) (rc axe b) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro a b hab ha hb
    by_cases h1 : axe ≤ 1
    · rw [dn_le h1, dn_le h1, dn_le h1, rc_le h1, rc_le h1, rc_le h1, uni_none_l]
      exact ⟨rfl, rfl, hab, Apart.none_l _⟩
    · have h2 : 2 ≤ axe := by omega
      have sa := stepO_pc (decide (cap axe = 2)) ha
      have sb := stepO_pc (decide (cap axe = 2)) hb
      have sp := stepO_apart (decide (cap axe = 2)) hab
      obtain ⟨i1, i2, i3, i4⟩ := ih _ (mas_lt axe h2) _ _ sp.1 sa.1 sb.1
      rw [dn_step h2, dn_step h2 a, dn_step h2 b, rc_step h2, rc_step h2 a, rc_step h2 b, stepO_uni _ hab ha hb]
      refine ⟨i1, ?_, i3, ?_⟩
      · split
        · rw [uni_cons_cons]; simp only []; rw [i2]
        · rw [uni_cons_cons]; simp only []; rw [i2]
      · split
        · exact apart_cons i4 sp.2
        · exact apart_cons sp.2 i4

theorem into_none (axe : Nat) : dn axe NeedOrd.none = NeedOrd.none ∧ rc axe NeedOrd.none = NeedOrd.none := by
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    by_cases h1 : axe ≤ 1
    · rw [dn_le h1, rc_le h1]; exact ⟨rfl, rfl⟩
    · have h2 : 2 ≤ axe := by omega
      obtain ⟨i1, i2⟩ := ih _ (mas_lt axe h2)
      rw [dn_step h2, rc_step h2, stepO_none]
      simp only []
      rw [i1, i2]
      exact ⟨rfl, by split <;> exact cons_none_none⟩

/-! ## Blocks of pieces -/

theorem Pieces.tail {x : NeedOrd} {l : List NeedOrd} (h : Pieces (x :: l)) : Pieces l :=
  ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.1 h.2).2⟩

theorem blkU_cons {x : NeedOrd} {l : List NeedOrd} (h : Pieces (x :: l)) : blkU (x :: l) = uniOrd (blkU l) x := by
  unfold blkU
  rw [List.foldl_cons, blk_acts h.tail, uni_none_r]
  rfl

/-- The union of a block of pieces is a piece, apart from what every piece of the block is apart from. -/
theorem blk_facts : ∀ (l : List NeedOrd), Pieces l →
    Pc (blkU l) ∧ ∀ y, (∀ x ∈ l, Apart y x) → Apart y (blkU l) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨trivial, fun y _ => Apart.none_r y⟩
  | cons x l ih =>
    intro h
    obtain ⟨pcl, apl⟩ := ih h.tail
    have hx : Pc x := h.1 x List.mem_cons_self
    have hxl : Apart x (blkU l) := apl x (fun z hz => (List.pairwise_cons.1 h.2).1 z hz)
    rw [blkU_cons h]
    exact ⟨pc_uni _ _ hxl.symm pcl hx, fun y hy =>
      apart_uni y _ _ (apl y (fun z hz => hy z (List.mem_cons_of_mem _ hz))) (hy x List.mem_cons_self) hxl.symm pcl hx⟩

theorem pieces_dn (axe : Nat) {l : List NeedOrd} (h : Pieces l) : Pieces (l.map (dn axe)) :=
  ⟨fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (into_pc axe x (h.1 x hx)).1,
    List.pairwise_map.2 (h.2.imp_of_mem (fun ha hb hab => (into_uni axe _ _ hab (h.1 _ ha) (h.1 _ hb)).2.2.1))⟩

theorem pieces_rc (axe : Nat) {l : List NeedOrd} (h : Pieces l) : Pieces (l.map (rc axe)) :=
  ⟨fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (into_pc axe x (h.1 x hx)).2,
    List.pairwise_map.2 (h.2.imp_of_mem (fun ha hb hab => (into_uni axe _ _ hab (h.1 _ ha) (h.1 _ hb)).2.2.2))⟩

/-- **Both halves go through the union of a block of pieces.** -/
theorem into_blk (axe : Nat) : ∀ (l : List NeedOrd), Pieces l →
    dn axe (blkU l) = blkU (l.map (dn axe)) ∧ rc axe (blkU l) = blkU (l.map (rc axe)) := by
  intro l
  induction l with
  | nil => intro _; exact into_none axe
  | cons x l ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih h.tail
    obtain ⟨pcl, apl⟩ := blk_facts l h.tail
    have hx : Pc x := h.1 x List.mem_cons_self
    have hxl : Apart x (blkU l) := apl x (fun z hz => (List.pairwise_cons.1 h.2).1 z hz)
    obtain ⟨u1, u2, _, _⟩ := into_uni axe _ _ hxl.symm pcl hx
    have hd := pieces_dn axe h
    have hr := pieces_rc axe h
    rw [List.map_cons] at hd hr
    rw [blkU_cons h, List.map_cons, List.map_cons, blkU_cons hd, blkU_cons hr, u1, u2, i1, i2]
    exact ⟨rfl, rfl⟩

/-! ## A shape inside another -/

/-- `x` is inside `r`: `%none`, or `r` itself, or a cell of shapes inside the halves of the cell `r`. -/
def SubO : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, _ => True
  | NeedOrd.pair p q, NeedOrd.pair p' q' => SubO p p' ∧ SubO q q'
  | x, r => x = r

theorem subO_none_l (r : NeedOrd) : SubO NeedOrd.none r := by cases r <;> simp [SubO]

theorem subO_none {x : NeedOrd} (h : SubO x NeedOrd.none) : x = NeedOrd.none := by
  cases x <;> simp [SubO] at h <;> rfl

theorem subO_refl : ∀ (x : NeedOrd), SubO x x
  | NeedOrd.none => by simp [SubO]
  | NeedOrd.this => by simp [SubO]
  | NeedOrd.pair p q => by simp only [SubO]; exact ⟨subO_refl p, subO_refl q⟩
  | NeedOrd.both _ _ => by simp [SubO]
  | NeedOrd.lax _ _ => by simp [SubO]

theorem subO_trans : ∀ {x y z : NeedOrd}, SubO x y → SubO y z → SubO x z := by
  intro x
  induction x with
  | none => intro y z _ _; exact subO_none_l z
  | pair a b iha ihb =>
    intro y z h1 h2
    cases y with
    | pair a' b' =>
      cases z with
      | pair a'' b'' => simp only [SubO] at h1 h2 ⊢; exact ⟨iha h1.1 h2.1, ihb h1.2 h2.2⟩
      | _ => simp [SubO] at h2
    | _ => simp [SubO] at h1
  | this => intro y z h1 h2; cases y <;> first | exact h2 | simp [SubO] at h1
  | both _ _ _ _ => intro y z h1 h2; cases y <;> first | (simp [SubO] at h1; obtain ⟨rfl, rfl⟩ := h1; exact h2) | simp [SubO] at h1
  | lax _ _ _ _ => intro y z h1 h2; cases y <;> first | (simp [SubO] at h1; obtain ⟨rfl, rfl⟩ := h1; exact h2) | simp [SubO] at h1

/-- **Shapes inside two shapes apart are apart.** -/
theorem apart_sub {r : NeedOrd} : ∀ {r' x x' : NeedOrd}, Apart r r' → SubO x r → SubO x' r' → Apart x x' := by
  induction r with
  | none => intro r' x x' _ hx _; rw [subO_none hx]; exact Apart.none_l _
  | pair p q ihp ihq =>
    intro r' x x' ha hx hx'
    cases r' with
    | none => rw [subO_none hx']; exact Apart.none_r _
    | pair p' q' =>
      simp only [Apart] at ha
      cases x with
      | none => exact Apart.none_l _
      | pair a b =>
        cases x' with
        | none => exact Apart.none_r _
        | pair a' b' =>
          simp only [SubO] at hx hx'
          exact ⟨ihp ha.1 hx.1 hx'.1, ihq ha.2 hx.2 hx'.2⟩
        | _ => simp [SubO] at hx'
      | _ => simp [SubO] at hx
    | _ => simp [Apart] at ha
  | this =>
    intro r' x x' ha hx hx'
    cases r' <;> simp [Apart] at ha
    rw [subO_none hx']; exact Apart.none_r _
  | both _ _ _ _ =>
    intro r' x x' ha hx hx'
    cases r' <;> simp [Apart] at ha
    rw [subO_none hx']; exact Apart.none_r _
  | lax _ _ _ _ =>
    intro r' x x' ha hx hx'
    cases r' <;> simp [Apart] at ha
    rw [subO_none hx']; exact Apart.none_r _

/-! ## A shape as the shape of the noun that holds it -/

/-- `+from-path` on shapes. -/
def embO (a : Nat) (x : NeedOrd) : NeedOrd :=
  if _h : a ≤ 1 then x
  else if cap a = 2 then NeedOrd.pair (embO (mas a) x) NeedOrd.none
  else NeedOrd.pair NeedOrd.none (embO (mas a) x)
termination_by a
decreasing_by all_goals exact mas_lt a (by omega)

theorem embO_le {a : Nat} (h : a ≤ 1) (x : NeedOrd) : embO a x = x := by rw [embO, dif_pos h]

theorem embO_step {a : Nat} (h : 2 ≤ a) (x : NeedOrd) :
    embO a x = if cap a = 2 then NeedOrd.pair (embO (mas a) x) NeedOrd.none
      else NeedOrd.pair NeedOrd.none (embO (mas a) x) := by
  conv => lhs; rw [embO]
  rw [dif_neg (by omega)]

theorem ord_fromPath (n : Need) : ∀ (a : Nat), needToOrd (fromPath n a) = embO a (needToOrd n) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [fromPath, dif_pos h1, embO_le h1]
    · have h2 : 2 ≤ a := by omega
      rw [fromPath, dif_neg h1, embO_step h2]
      by_cases hc : cap a = 2
      · rw [if_pos hc, if_pos hc]; simp only [needToOrd]; rw [ih _ (mas_lt a h2)]
      · rw [if_neg hc, if_neg hc]; simp only [needToOrd]; rw [ih _ (mas_lt a h2)]

theorem embO_ne {x : NeedOrd} (hx : x ≠ NeedOrd.none) : ∀ (a : Nat), embO a x ≠ NeedOrd.none := by
  intro a
  by_cases h1 : a ≤ 1
  · rw [embO_le h1]; exact hx
  · rw [embO_step (by omega)]; split <;> simp

theorem embO_pc {x : NeedOrd} (hx : x ≠ NeedOrd.none) (hp : Pc x) : ∀ (a : Nat), Pc (embO a x) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [embO_le h1]; exact hp
    · have h2 : 2 ≤ a := by omega
      rw [embO_step h2]
      have hn := embO_ne hx (mas a)
      split
      · exact ⟨fun h => hn h.1, ih _ (mas_lt a h2), trivial⟩
      · exact ⟨fun h => hn h.2, trivial, ih _ (mas_lt a h2)⟩

theorem embO_sub {u v : NeedOrd} (h : SubO u v) : ∀ (a : Nat), SubO (embO a u) (embO a v) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [embO_le h1, embO_le h1]; exact h
    · have h2 : 2 ≤ a := by omega
      rw [embO_step h2, embO_step h2]
      split
      · simp only [SubO]; exact ⟨ih _ (mas_lt a h2), trivial⟩
      · simp only [SubO]; exact ⟨trivial, ih _ (mas_lt a h2)⟩

theorem embO_apart {u v : NeedOrd} (h : Apart u v) : ∀ (a : Nat), Apart (embO a u) (embO a v) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [embO_le h1, embO_le h1]; exact h
    · have h2 : 2 ≤ a := by omega
      rw [embO_step h2, embO_step h2]
      split
      · exact ⟨ih _ (mas_lt a h2), trivial⟩
      · exact ⟨trivial, ih _ (mas_lt a h2)⟩

/-- The embedding goes through the union of two normal shapes, the first not `%none`. -/
theorem embO_uni {u v : NeedOrd} (hu : NormO u) (hv : NormO v) (hne : u ≠ NeedOrd.none) :
    ∀ (a : Nat), uniOrd (embO a u) (embO a v) = embO a (uniOrd u v) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [embO_le h1, embO_le h1, embO_le h1]
    · have h2 : 2 ≤ a := by omega
      have hn := embO_ne hne (mas a)
      have hn' := embO_ne (uniOrd_ne_none hu hv hne) (mas a)
      rw [embO_step h2, embO_step h2, embO_step h2]
      split
      · rw [uni_pair_pair' (fun h => hn h.1), ih _ (mas_lt a h2), uni_none_l, cons_pair_of (fun h => hn' h.1)]
      · rw [uni_pair_pair' (fun h => hn h.2), ih _ (mas_lt a h2), uni_none_l, cons_pair_of (fun h => hn' h.2)]

/-- The shape at a child of the axis `s` is the shape of the cell with it at `s`. -/
theorem embO_child {s : Nat} (hs : 1 ≤ s) (z : NeedOrd) :
    embO (2 * s + 0) z = embO s (NeedOrd.pair z NeedOrd.none) ∧
      embO (2 * s + 1) z = embO s (NeedOrd.pair NeedOrd.none z) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h1 : s = 1
    · subst h1
      have c2 : cap 2 = 2 := by simp [cap]
      have c3 : cap 3 = 3 := by simp [cap]
      have m2 : mas 2 = 1 := by simp [mas]
      have m3 : mas 3 = 1 := by simp [mas]
      show embO 2 z = embO 1 (NeedOrd.pair z NeedOrd.none) ∧ embO 3 z = embO 1 (NeedOrd.pair NeedOrd.none z)
      rw [embO_step (Nat.le_refl 2), embO_step (by omega : 2 ≤ 3), c2, c3, m2, m3]
      simp [embO_le]
    · have h2 : 2 ≤ s := by omega
      obtain ⟨i0, i1⟩ := ih _ (mas_lt s h2) (by have := mas_ne0 h2; omega)
      rw [embO_step (by omega : 2 ≤ 2 * s + 0), embO_step (by omega : 2 ≤ 2 * s + 1), embO_step h2, embO_step h2,
        cap_child h2 (by omega), cap_child h2 (by omega), mas_child h2 (by omega), mas_child h2 (by omega), i0, i1]
      exact ⟨rfl, rfl⟩

/-- The shape `x` of the part at `a`, as a shape of the whole: nothing for `%none` (`+need-from`). -/
def emb (a : Nat) (x : NeedOrd) : NeedOrd := if x = NeedOrd.none then NeedOrd.none else embO a x

theorem emb_none (a : Nat) : emb a NeedOrd.none = NeedOrd.none := if_pos rfl

theorem emb_ne {x : NeedOrd} (h : x ≠ NeedOrd.none) (a : Nat) : emb a x = embO a x := if_neg h

theorem emb_one (x : NeedOrd) : emb 1 x = x := by
  unfold emb
  by_cases h : x = NeedOrd.none
  · rw [if_pos h, h]
  · rw [if_neg h, embO_le (Nat.le_refl 1)]

theorem emb_pc {x : NeedOrd} (hp : Pc x) (a : Nat) : Pc (emb a x) := by
  unfold emb
  by_cases h : x = NeedOrd.none
  · rw [if_pos h]; trivial
  · rw [if_neg h]; exact embO_pc h hp a

/-- **The shapes at the two children of an axis unite to the shape of their cell at the axis**, are apart, and
each is inside it. -/
theorem emb_pair {s : Nat} (hs : 1 ≤ s) {x y : NeedOrd} (hx : NormO x) (hy : NormO y) :
    uniOrd (emb (2 * s + 0) x) (emb (2 * s + 1) y) = emb s (consOrd x y) ∧
      Apart (emb (2 * s + 0) x) (emb (2 * s + 1) y) ∧
      SubO (emb (2 * s + 0) x) (emb s (consOrd x y)) ∧ SubO (emb (2 * s + 1) y) (emb s (consOrd x y)) := by
  obtain ⟨c0, _⟩ := embO_child hs x
  obtain ⟨_, c1⟩ := embO_child hs y
  by_cases ex : x = NeedOrd.none
  · by_cases ey : y = NeedOrd.none
    · subst ex; subst ey
      rw [cons_none_none, emb_none, emb_none, emb_none, uni_none_l]
      exact ⟨rfl, Apart.none_l _, subO_none_l _, subO_none_l _⟩
    · subst ex
      have hc : consOrd NeedOrd.none y = NeedOrd.pair NeedOrd.none y := cons_pair_of (fun h => ey h.2)
      rw [hc, emb_none, emb_ne ey, emb_ne (by simp : NeedOrd.pair NeedOrd.none y ≠ NeedOrd.none), c1, uni_none_l]
      exact ⟨rfl, Apart.none_l _, subO_none_l _, subO_refl _⟩
  · have hc : consOrd x y = NeedOrd.pair x y := cons_pair_of (fun h => ex h.1)
    by_cases ey : y = NeedOrd.none
    · subst ey
      rw [hc, emb_ne ex, emb_none, emb_ne (by simp : NeedOrd.pair x NeedOrd.none ≠ NeedOrd.none), c0, uni_none_r]
      exact ⟨rfl, Apart.none_r _, subO_refl _, subO_none_l _⟩
    · rw [hc, emb_ne ex, emb_ne ey, emb_ne (by simp : NeedOrd.pair x y ≠ NeedOrd.none), c0, c1]
      have n1 : NormO (NeedOrd.pair x NeedOrd.none) := ⟨fun h => ex h.1, hx, trivial⟩
      have n2 : NormO (NeedOrd.pair NeedOrd.none y) := ⟨fun h => ey h.2, trivial, hy⟩
      have eu : uniOrd (NeedOrd.pair x NeedOrd.none) (NeedOrd.pair NeedOrd.none y) = NeedOrd.pair x y := by
        rw [uni_pair_pair' (fun h => ex h.1), uni_none_r, uni_none_l, hc]
      have ap : Apart (NeedOrd.pair x NeedOrd.none) (NeedOrd.pair NeedOrd.none y) :=
        ⟨Apart.none_r _, Apart.none_l _⟩
      refine ⟨by rw [embO_uni n1 n2 (by simp), eu], embO_apart ap s,
        embO_sub ?_ s, embO_sub ?_ s⟩
      · simp only [SubO]; exact ⟨subO_refl _, trivial⟩
      · simp only [SubO]; exact ⟨trivial, subO_refl _⟩

/-! ## The run side read on shapes -/

theorem ord_eq_none {n : Need} : needToOrd n = NeedOrd.none ↔ n = Need.none := by
  cases n <;> simp [needToOrd]

theorem ord_consNeed (a b : Need) : needToOrd (consNeed a b) = consOrd (needToOrd a) (needToOrd b) := by
  unfold consNeed consOrd
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h, if_pos ⟨ord_eq_none.2 h.1, ord_eq_none.2 h.2⟩]; rfl
  · rw [if_neg h, if_neg (fun h' => h ⟨ord_eq_none.1 h'.1, ord_eq_none.1 h'.2⟩)]; rfl

/-- A sibling of the way, on shapes. -/
def er (e : Bool × Need) : Bool × NeedOrd := (e.1, needToOrd e.2)

theorem ord_rollSibs : ∀ (sibs : List (Bool × Need)), needToOrd (rollSibs sibs) = rollS (sibs.map er)
  | [] => rfl
  | (h, off) :: rest => by
    show needToOrd (Comp.side h (rollSibs rest) off) =
      if h = true then consOrd (rollS (rest.map er)) (needToOrd off) else consOrd (needToOrd off) (rollS (rest.map er))
    unfold Comp.side
    cases h
    · simp only [Bool.false_eq_true, if_false]; rw [ord_consNeed, ord_rollSibs rest]
    · simp only [if_true]; rw [ord_consNeed, ord_rollSibs rest]

/-- The flags of the way to an axis: the siblings top down, each with whether the way went into the head. -/
inductive Wy : Nat → List (Bool × Need) → Prop
  | stop (rut : Nat) : rut ≤ 1 → Wy rut []
  | step (rut : Nat) (h : Bool) (off : Need) (rest : List (Bool × Need)) : 2 ≤ rut → h = decide (cap rut = 2) →
      Wy (mas rut) rest → Wy rut ((h, off) :: rest)

theorem addOps_bo {o : Nat} {ops : List Pole} {g g1 : Gen TM} {u : Unit} (e : addOps o ops g = some (u, g1)) :
    g1.bo = g.bo := by
  unfold addOps at e
  split at e
  · cases e; rfl
  · obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.1 e
    cases hb; rfl

theorem mustAt_ord {o : Nat} {n n' : Need} {r : Nat} {g g' : Gen TM} (e : mustAt o n g = some ((r, n'), g')) :
    needToOrd n' = lazeMust (needToOrd n) ∧ g'.bo = g.bo := by
  cases n with
  | lax gg rr h t =>
    obtain ⟨w, g1, e1, e⟩ := bindC_some e
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (w, g1) := e1
    cases e1'
    obtain ⟨u, g2, e2, e3⟩ := bindC_some e
    have e' : some ((g.re, Need.this g.re), g2) = some ((r, n'), g') := e3
    cases e'
    exact ⟨rfl, (addOps_bo e2).trans rfl⟩
  | both r0 h t =>
    have e' : some ((r0, Need.both r0 h t), g) = some ((r, n'), g') := e
    cases e'; exact ⟨rfl, rfl⟩
  | this r0 =>
    have e' : some ((r0, Need.this r0), g) = some ((r, n'), g') := e
    cases e'; exact ⟨rfl, rfl⟩
  | pair p q =>
    obtain ⟨w, g1, e1, e⟩ := bindC_some e
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (w, g1) := e1
    cases e1'
    have e' : some ((g.re, Need.both g.re p q), ({ g with re := g.re + 1 } : Gen TM)) = some ((r, n'), g') := e
    cases e'; exact ⟨rfl, rfl⟩
  | none =>
    obtain ⟨w, g1, e1, e⟩ := bindC_some e
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (w, g1) := e1
    cases e1'
    have e' : some ((g.re, Need.this g.re), ({ g with re := g.re + 1 } : Gen TM)) = some ((r, n'), g') := e
    cases e'; exact ⟨rfl, rfl⟩

/-- **The loop of `+into-need` read on shapes**, in any state (dropping or not, `%lax` or not): the need of the
new part has the shape `dn`, the siblings of the way those of `intoP`, and `bo-gen` is kept. -/
theorem intoLoop_ord (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g g' : Gen TM) (nd nr : Need), intoLoop o axe ned tack ops g = some ((nd, nr), g') →
    needToOrd nd = dn axe (needToOrd ned) ∧ g'.bo = g.bo ∧
      ∃ sibs, Wy axe sibs ∧ nr = rollTack (sibs.reverse ++ tack) ∧
        sibs.map er = (intoP axe (needToOrd ned)).2 := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned tack ops g g' nd nr h
    by_cases h1 : axe ≤ 1
    · unfold intoLoop at h
      rw [dif_pos h1] at h
      obtain ⟨u, g1, e1, h⟩ := bindC_some h
      have h' : some ((ned, rollTack tack), g1) = some ((nd, nr), g') := h
      cases h'
      exact ⟨by rw [dn_le h1], addOps_bo e1, [], Wy.stop _ h1, rfl, by rw [intoP_le h1]; rfl⟩
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_lt axe h2
      unfold intoLoop at h
      rw [dif_neg h1] at h
      have fin : ∀ (hb : Bool) (on off : Need) (ops' : List Pole) (g2 : Gen TM), hb = decide (cap axe = 2) →
          g2.bo = g.bo → stepO hb (needToOrd ned) = (needToOrd on, needToOrd off) →
          intoLoop o (mas axe) on ((hb, off) :: tack) ops' g2 = some ((nd, nr), g') →
          needToOrd nd = dn axe (needToOrd ned) ∧ g'.bo = g.bo ∧
            ∃ sibs, Wy axe sibs ∧ nr = rollTack (sibs.reverse ++ tack) ∧
              sibs.map er = (intoP axe (needToOrd ned)).2 := by
        intro hb on off ops' g2 ehb hbo hstep hrun
        obtain ⟨i1, i2, sibs, w, enr, es⟩ := ih (mas axe) hm on _ _ g2 g' nd nr hrun
        subst ehb
        refine ⟨by rw [dn_step h2, hstep]; exact i1, by rw [i2, hbo], (_, off) :: sibs,
          Wy.step _ _ off sibs h2 rfl w, by rw [enr, List.reverse_cons, List.append_assoc]; rfl, ?_⟩
        rw [intoP_step h2, hstep, List.map_cons, es]; rfl
      cases ned with
      | none =>
        refine fin _ Need.none Need.none ops g ?_ ?_ ?_ h
        · rfl
        · rfl
        · rfl
      | this r =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (l, g1) := e1
        cases e1'
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (r', g2) := e2
        cases e2'
        refine fin _ _ _ _ _ ?_ ?_ ?_ h
        · rfl
        · rfl
        · rfl
      | pair p q =>
        refine fin _ _ _ ops g ?_ ?_ ?_ h
        · rfl
        · rfl
        · generalize decide (cap axe = 2) = b; cases b <;> rfl
      | both r hh t =>
        obtain ⟨⟨r1, n1⟩, g1, e1, h⟩ := bindC_some h
        obtain ⟨⟨r2, n2⟩, g2, e2, h⟩ := bindC_some h
        obtain ⟨m1, b1⟩ := mustAt_ord e1
        obtain ⟨m2, b2⟩ := mustAt_ord e2
        refine fin _ _ _ _ g2 ?_ ?_ ?_ h
        · rfl
        · rw [b2, b1]
        · simp only [needToOrd, stepO]
          generalize decide (cap axe = 2) = b; cases b <;> simp [m1, m2]
      | lax gg r hh t =>
        refine fin _ _ _ _ g ?_ ?_ ?_ h
        · rfl
        · rfl
        · generalize decide (cap axe = 2) = b; cases b <;> rfl

/-- The looks of the new part, of the edited noun, and no crash of `+gep`. -/
def DLk (axe : Nat) (lok : LS) (y : Nat) : Prop :=
  ∃ a ∈ HoonSet.toList lok, gep axe a = some (some y) ∧ y ≠ 1

def RLk (axe : Nat) (lok : LS) (y : Nat) : Prop :=
  (axe ≠ 1 ∧ y = axe) ∨ ∃ a ∈ HoonSet.toList lok, gep axe a = some Option.none ∧ y = a

def GLk (axe : Nat) (lok : LS) : Prop := ∀ a ∈ HoonSet.toList lok, ∃ v, gep axe a = some v

theorem lok_char {axe : Nat} {lok ld lr : LS}
    (e : (looks lok).foldl (intoStep axe) (some (HoonSet.empty, HoonSet.empty)) = some (ld, lr)) :
    GLk axe lok ∧ (∀ y, y ∈ HoonSet.toList ld ↔ DLk axe lok y) ∧
      (∀ y, y ∈ HoonSet.toList (if axe = 1 then lr else HoonSet.put lr axe) ↔ RLk axe lok y) := by
  obtain ⟨k1, k2, k3⟩ := IntoLook.foldl_intoStep axe _ _ _ _ _ e
  simp only [mem_looks] at k1 k2 k3
  refine ⟨k1, fun y => ?_, fun y => ?_⟩
  · rw [k2]; constructor
    · rintro (e | e)
      · exact absurd e (HoonSet.mem_empty y)
      · exact e
    · exact Or.inr
  · unfold RLk
    by_cases a1 : axe = 1
    · rw [if_pos a1, k3]; constructor
      · rintro (e | e)
        · exact absurd e (HoonSet.mem_empty y)
        · exact Or.inr e
      · rintro (e | e)
        · exact absurd a1 e.1
        · exact Or.inr e
    · rw [if_neg a1, HoonSet.mem_put, k3]; constructor
      · rintro (e | e | e)
        · exact Or.inl ⟨a1, e⟩
        · exact absurd e (HoonSet.mem_empty y)
        · exact Or.inr e
      · rintro (e | e)
        · exact Or.inl e.2
        · exact Or.inr (Or.inr e)

/-- **`+into-sure` read on shapes.** -/
theorem intoSure_ord {axe o : Nat} {sur sd sr : Sure LS} {g g' : Gen TM}
    (h : intoSure axe sur o g = some ((sd, sr), g')) :
    axe ≠ 0 ∧ g'.bo = g.bo ∧ needToOrd sd.ned = dn axe (needToOrd sur.ned) ∧
      needToOrd sr.ned = rc axe (needToOrd sur.ned) ∧
      (∃ sibs, Wy axe sibs ∧ sr.ned = rollSibs sibs ∧ sibs.map er = (intoP axe (needToOrd sur.ned)).2) ∧
      GLk axe sur.lok ∧ (∀ y, y ∈ HoonSet.toList sd.lok ↔ DLk axe sur.lok y) ∧
      (∀ y, y ∈ HoonSet.toList sr.lok ↔ RLk axe sur.lok y) := by
  unfold intoSure at h
  obtain ⟨⟨ld, lr⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨⟨nd, nr⟩, g1⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have hl' := hl
  unfold intoLok at hl'
  obtain ⟨k1, hd, hr⟩ := lok_char hl'
  unfold intoNeed at hs
  by_cases h0 : axe = 0
  · rw [if_pos h0] at hs; cases hs
  · rw [if_neg h0] at hs
    by_cases h1 : axe = 1
    · rw [if_pos h1] at hs
      have hs' : some ((sur.ned, Need.none), g) = some ((nd, nr), g') := hs
      cases hs'
      exact ⟨h0, rfl, by rw [dn_le (by omega)], by rw [rc_le (by omega)]; rfl,
        ⟨[], Wy.stop _ (by omega), rfl, by rw [intoP_le (by omega)]; rfl⟩, k1, hd, hr⟩
    · rw [if_neg h1] at hs
      obtain ⟨i1, i2, sibs, w, enr, es⟩ := intoLoop_ord o axe _ _ _ _ _ _ _ hs
      rw [List.append_nil, rollTack_rev] at enr
      exact ⟨h0, i2, i1, by show needToOrd nr = _; rw [enr, ord_rollSibs, es]; rfl, ⟨sibs, w, enr, es⟩, k1, hd, hr⟩

theorem foldl_intoStep_some (axe : Nat) (h0 : axe ≠ 0) : ∀ (xs : List Nat) (d r : LS),
    (∀ x ∈ xs, ∃ v, gep axe x = some v) → ∃ ld lr, xs.foldl (intoStep axe) (some (d, r)) = some (ld, lr) := by
  intro xs
  induction xs with
  | nil => intro d r _; exact ⟨d, r, rfl⟩
  | cons x xs ih =>
    intro d r hg
    obtain ⟨v, hv⟩ := hg x List.mem_cons_self
    have hrest : ∀ y ∈ xs, ∃ v, gep axe y = some v := fun y hy => hg y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    have : ∃ d' r', intoStep axe (some (d, r)) x = some (d', r') := by
      unfold intoStep
      simp only [Option.bind_some, if_neg h0, hv]
      cases v with
      | none => exact ⟨_, _, rfl⟩
      | some u =>
        by_cases hu : u = 1
        · exact ⟨d, r, by simp [hu]⟩
        · exact ⟨HoonSet.put d u, r, by simp [hu]⟩
    obtain ⟨d', r', e⟩ := this
    rw [e]; exact ih d' r' hrest

theorem intoLokS_eq {axe : Nat} (h0 : axe ≠ 0) (lok : LS) :
    intoLokS axe lok = ((looks lok).foldl (intoStep axe) (some (HoonSet.empty, HoonSet.empty))).map
      fun (d, r) => (d, if axe = 1 then r else HoonSet.put r axe) := by
  unfold intoLokS
  have key : ∀ (l : List Nat) (init : Option (LS × LS)) (F : Option (LS × LS) → Nat → Option (LS × LS)),
      (∀ acc a, F acc a = intoStep axe acc a) → l.foldl F init = l.foldl (intoStep axe) init := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a r ih => intro init F hF; rw [List.foldl_cons, List.foldl_cons, hF, ih _ F hF]
  rw [key]
  intro acc l
  unfold intoStep
  cases acc with
  | none => rfl
  | some pr =>
    obtain ⟨d, r⟩ := pr
    simp only [Option.bind_some, if_neg h0]
    cases gep axe l with
    | none => rfl
    | some u =>
      cases u with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        split <;> rfl

/-- **`+laze-into-sure`** where `+gep` does not crash on the looks. -/
theorem lazeIntoSure_char {axe : Nat} (h0 : axe ≠ 0) (s : SureO LS) (hg : GLk axe s.lok) :
    ∃ ld lr, lazeIntoSure axe s = some (⟨dn axe s.ned, ld⟩, ⟨rc axe s.ned, lr⟩) ∧
      (∀ y, y ∈ HoonSet.toList ld ↔ DLk axe s.lok y) ∧ (∀ y, y ∈ HoonSet.toList lr ↔ RLk axe s.lok y) := by
  obtain ⟨ld, lr, e⟩ := foldl_intoStep_some axe h0 (looks s.lok) HoonSet.empty HoonSet.empty
    (fun a ha => hg a ((mem_looks _ _).1 ha))
  obtain ⟨_, k2, k3⟩ := lok_char e
  refine ⟨ld, if axe = 1 then lr else HoonSet.put lr axe, ?_, k2, k3⟩
  unfold lazeIntoSure
  rw [if_neg h0, intoLokS_eq h0, e, intoNed_eq h0]; rfl

/-! ## The clauses of the looks through `+into-sure` (run thirteen)

`LkSs` (a look is at a `%none` of the need) of the new part and of the edited noun from that of the whole, and
(DC) of a piece against its entry through the looks of the new part (`DLk`) and of the edited noun (`RLk`). -/

theorem noneAt_none (a : Nat) : NoneAt NeedOrd.none a := by simp [NoneAt]

theorem noneAt_cons {x y : NeedOrd} {a : Nat} (h2 : 2 ≤ a)
    (h : if cap a = 2 then NoneAt x (mas a) else NoneAt y (mas a)) : NoneAt (consOrd x y) a := by
  unfold consOrd
  split
  · exact noneAt_none a
  · exact noneAt_pair.2 ⟨h2, h⟩

/-- The new part: `%none` at `(peg axe u)` of the whole is `%none` at `u` of the part at `axe`. -/
theorem noneAt_dn : ∀ (axe : Nat), 1 ≤ axe → ∀ (ned : NeedOrd) (u : Nat), 1 ≤ u →
    NoneAt ned (Hoon.pegF axe u) → NoneAt (dn axe ned) u := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h1 ned u hu h
    by_cases ha : axe = 1
    · subst ha; rw [dn_le (Nat.le_refl 1)]; rw [zpeg_left u hu] at h; exact h
    · have h2 : 2 ≤ axe := by omega
      obtain ⟨c1, c2⟩ := capmas_zpeg axe h2 u hu
      rw [dn_step h2]
      apply ih (mas axe) (mas_lt axe h2) (ax_mas_pos axe h2) _ u hu
      cases ned with
      | none => exact noneAt_none _
      | pair p q =>
        obtain ⟨_, hh⟩ := noneAt_pair.1 h
        rw [c1, c2] at hh
        by_cases hc : cap axe = 2
        · have e : (stepO (decide (cap axe = 2)) (NeedOrd.pair p q)).1 = p := by simp [stepO, hc]
          rw [if_pos hc] at hh; rw [e]; exact hh
        · have e : (stepO (decide (cap axe = 2)) (NeedOrd.pair p q)).1 = q := by simp [stepO, hc]
          rw [if_neg hc] at hh; rw [e]; exact hh
      | this => simp [NoneAt] at h
      | both l r => simp [NoneAt] at h
      | lax l r => simp [NoneAt] at h

/-- The edited noun is `%none` at the axis of the edit. -/
theorem noneAt_rc_self : ∀ (axe : Nat), 2 ≤ axe → ∀ (ned : NeedOrd), NoneAt (rc axe ned) axe := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h2 ned
    rw [rc_step h2]
    have hR : NoneAt (rc (mas axe) (stepO (decide (cap axe = 2)) ned).1) (mas axe) := by
      by_cases hm : 2 ≤ mas axe
      · exact ih (mas axe) (mas_lt axe h2) hm _
      · rw [rc_le (by omega)]; exact noneAt_none _
    by_cases hc : cap axe = 2
    · rw [if_pos (decide_eq_true hc)]
      exact noneAt_cons h2 (by rw [if_pos hc]; exact hR)
    · rw [if_neg (fun h => hc (of_decide_eq_true h))]
      exact noneAt_cons h2 (by rw [if_neg hc]; exact hR)

/-- An axis that is not under `axe`, one step down the same side. -/
theorem gep_down {axe a : Nat} (h2 : 2 ≤ axe) (ha : 2 ≤ a) (hc : cap axe = 2 ↔ cap a = 2)
    (hg : gep axe a = some Option.none) : gep (mas axe) (mas a) = some Option.none := by
  apply gep_not_under (ax_mas_pos axe h2) (ax_mas_pos a ha)
  rintro ⟨r, hr, e⟩
  obtain ⟨c1, c2⟩ := capmas_zpeg axe h2 r hr
  have : a = Hoon.pegF axe r :=
    ax_inj a _ ha (pegF_ge axe h2 r hr) (by rw [c1]; exact hc.symm) (by rw [c2]; exact e)
  rw [gep_under (by omega) hr this] at hg
  cases hg

/-- The edited noun: `%none` at an axis that is not under the axis of the edit stays. -/
theorem noneAt_rc : ∀ (axe : Nat), 1 ≤ axe → ∀ (ned : NeedOrd) (a : Nat), 1 ≤ a → gep axe a = some Option.none →
    NoneAt ned a → NoneAt (rc axe ned) a := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h1 ned a ha hg h
    by_cases hax : axe = 1
    · subst hax; rw [gep_one ha] at hg; cases hg
    · have h2 : 2 ≤ axe := by omega
      cases ned with
      | none => rw [(into_none axe).2]; exact noneAt_none _
      | pair p q =>
        obtain ⟨ha2, hh⟩ := noneAt_pair.1 h
        rw [rc_step h2]
        by_cases hc : cap axe = 2
        · have e1 : (stepO (decide (cap axe = 2)) (NeedOrd.pair p q)).1 = p := by simp [stepO, hc]
          have e2 : (stepO (decide (cap axe = 2)) (NeedOrd.pair p q)).2 = q := by simp [stepO, hc]
          rw [if_pos (decide_eq_true hc), e1, e2]
          refine noneAt_cons ha2 ?_
          by_cases hd : cap a = 2
          · rw [if_pos hd] at hh ⊢
            exact ih (mas axe) (mas_lt axe h2) (ax_mas_pos axe h2) p (mas a) (ax_mas_pos a ha2)
              (gep_down h2 ha2 (by rw [hc, hd]) hg) hh
          · rw [if_neg hd] at hh ⊢; exact hh
        · have e1 : (stepO (decide (cap axe = 2)) (NeedOrd.pair p q)).1 = q := by simp [stepO, hc]
          have e2 : (stepO (decide (cap axe = 2)) (NeedOrd.pair p q)).2 = p := by simp [stepO, hc]
          rw [if_neg (fun h => hc (of_decide_eq_true h)), e1, e2]
          refine noneAt_cons ha2 ?_
          by_cases hd : cap a = 2
          · rw [if_pos hd] at hh ⊢; exact hh
          · rw [if_neg hd] at hh ⊢
            exact ih (mas axe) (mas_lt axe h2) (ax_mas_pos axe h2) q (mas a) (ax_mas_pos a ha2)
              (gep_down h2 ha2 ⟨fun x => absurd x hc, fun x => absurd x hd⟩ hg) hh
      | this => simp [NoneAt] at h
      | both l r => simp [NoneAt] at h
      | lax l r => simp [NoneAt] at h

theorem lkS_dn {axe : Nat} {s : SureO LS} {ld : LS} (hS : LkSs s)
    (k : ∀ y, y ∈ HoonSet.toList ld ↔ DLk axe s.lok y) : LkSs (⟨dn axe s.ned, ld⟩ : SureO LS) := by
  intro a ha
  obtain ⟨a0, ha0, hg, hne⟩ := (k a).1 ha
  obtain ⟨h1, hr, e, _⟩ := gep_some' hg
  refine ⟨by omega, noneAt_dn axe h1 s.ned a hr ?_⟩
  rw [← e]; exact (hS a0 ha0).2

theorem lkS_rc {axe : Nat} (h0 : axe ≠ 0) {s : SureO LS} {lr : LS} (hS : LkSs s)
    (k : ∀ y, y ∈ HoonSet.toList lr ↔ RLk axe s.lok y) : LkSs (⟨rc axe s.ned, lr⟩ : SureO LS) := by
  intro a ha
  rcases (k a).1 ha with ⟨h1, e⟩ | ⟨a0, ha0, hg, e⟩
  · rw [e]; exact ⟨by omega, noneAt_rc_self axe (by omega) s.ned⟩
  · rw [e]
    obtain ⟨h2, hn⟩ := hS a0 ha0
    exact ⟨h2, noneAt_rc axe (by omega) s.ned a0 (by omega) hg hn⟩

/-- (DC) through the looks of the new part. -/
theorem dc_dn {axe : Nat} {le lx : LS}
    (h : ∀ u ∈ HoonSet.toList lx, ∀ w ∈ HoonSet.toList le, Und u w → w ∈ HoonSet.toList lx)
    {u w : Nat} (hu : DLk axe lx u) (hw : DLk axe le w) (huw : Und u w) : DLk axe lx w := by
  obtain ⟨a0, ha0, hg, _⟩ := hu
  obtain ⟨b0, hb0, hg', hne'⟩ := hw
  obtain ⟨r, hr, e⟩ := huw
  obtain ⟨h1, hu1, ea, _⟩ := gep_some' hg
  obtain ⟨_, hw1, eb, _⟩ := gep_some' hg'
  have : Und a0 b0 := ⟨r, hr, by rw [eb, e, ea, mpeg_assoc axe hu1 r (by omega)]⟩
  exact ⟨b0, h a0 ha0 b0 hb0 this, hg', hne'⟩

/-- (DC) through the looks of the edited noun. -/
theorem dc_rc {axe : Nat} (h0 : axe ≠ 0) {le lx : LS}
    (h : ∀ u ∈ HoonSet.toList lx, ∀ w ∈ HoonSet.toList le, Und u w → w ∈ HoonSet.toList lx)
    {u w : Nat} (hu : RLk axe lx u) (hw : RLk axe le w) (huw : Und u w) : RLk axe lx w := by
  rcases hw with ⟨h1, e⟩ | ⟨b, hb, hg, e⟩
  · exact Or.inl ⟨h1, e⟩
  · rcases hu with ⟨_, eu⟩ | ⟨a, ha, _, eu⟩
    · obtain ⟨r, hr, er⟩ := huw
      rw [e, eu] at er
      rw [gep_under (by omega) (by omega) er] at hg; cases hg
    · rw [eu, e] at huw
      exact Or.inr ⟨b, h a ha b hb huw, hg, e⟩

/-! ## One soft entry: the pieces of `+soft-into` -/

set_option maxHeartbeats 800000 in
/-- **The loop of `+soft-into`** on the need of the edited noun, by the flags of the way alone (RN1's
`softIntoLoop_spec` asks `IntoN`, which is of a state that emits code and of a need with no `%lax`). -/
theorem softIntoLoop_wy (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ {rut : Nat} {sibs : List (Bool × Need)}, Wy rut sibs →
    ∀ (s : Nat) (out : List (LazyEnt LS)) (st st' : GenSf TM) (res : List (LazyEnt LS) × List (LazyEnt LS)),
      1 ≤ s → softIntoLoop p way bd (rollSibs sibs) s rut out st = some (res, st') →
      ∃ L : PieceL, res = (bd, L.reverse.flatMap (·.2.2) ++ out) ∧ Mk p.o way st L st' ∧ SibL p s sibs L := by
  intro rut sibs I
  induction I with
  | stop rut h1 =>
    intro s out st st' res hs hrun
    unfold softIntoLoop at hrun
    rw [dif_pos h1] at hrun
    have hrun' : some ((bd, out), st) = some (res, st') := hrun
    cases hrun'
    exact ⟨[], rfl, Mk.nil _, SibL.nil s⟩
  | step rut h off sibs h2 eh I ih =>
    intro s out st st' res hs hrun
    by_cases hnn : rollSibs sibs = Need.none ∧ off = Need.none
    · have e0 : rollSibs ((h, off) :: sibs) = Need.none := by
        show Comp.side h (rollSibs sibs) _ = _
        unfold Comp.side consNeed; rw [hnn.1, hnn.2]; cases h <;> simp
      rw [e0] at hrun
      unfold softIntoLoop at hrun
      rw [dif_neg (by omega)] at hrun
      have hrun' : some ((bd, out), st) = some (res, st') := hrun
      cases hrun'
      obtain ⟨L, e1, m1, s1⟩ := sibL_pad p way ((h, off) :: sibs) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hnn.2
        · exact rollSibs_none hnn.1 x hx) s st
      exact ⟨L, by rw [e1]; rfl, m1, s1⟩
    · have e0 : rollSibs ((h, off) :: sibs) =
          Need.pair (if h then rollSibs sibs else off) (if h then off else rollSibs sibs) := by
        show Comp.side h (rollSibs sibs) _ = _
        unfold Comp.side consNeed
        cases h
        · simp only [Bool.false_eq_true, if_false]
          rw [if_neg (fun hh => hnn ⟨hh.2, hh.1⟩)]
        · simp only [if_true]
          rw [if_neg hnn]
      rw [e0] at hrun
      obtain ⟨b, st1, d, e, hd, hrest⟩ := softIntoLoop_pair h2 hs eh hrun
      have eoff : (if h then (if h then off else rollSibs sibs) else (if h then rollSibs sibs else off)) = off := by
        cases h <;> rfl
      have eon : (if h then (if h then rollSibs sibs else off) else (if h then off else rollSibs sibs)) =
          rollSibs sibs := by
        cases h <;> rfl
      rw [eoff] at e hd
      rw [eon] at hrest
      obtain ⟨L, e1, m1, s1⟩ := ih (2 * s + (if h then 0 else 1)) (b ++ out) st1 st' res (by omega) hrest
      refine ⟨(d, _, b) :: L, ?_, Mk.cons e m1, SibL.cons s h _ sibs L d b hd s1⟩
      rw [e1]; simp

theorem pc_rollS : ∀ (sibs : List (Bool × NeedOrd)), (∀ y ∈ sibs, Pc y.2) → Pc (rollS sibs)
  | [], _ => trivial
  | (h, off) :: rest, hp => by
    have i := pc_rollS rest (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have ho : Pc off := hp (h, off) List.mem_cons_self
    show Pc (if h = true then consOrd (rollS rest) off else consOrd off (rollS rest))
    split
    · exact pc_cons i ho
    · exact pc_cons ho i

theorem intoP_pc : ∀ (axe : Nat) (a : NeedOrd), Pc a → ∀ y ∈ (intoP axe a).2, Pc y.2 := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro a ha y hy
    by_cases h1 : axe ≤ 1
    · rw [intoP_le h1] at hy; cases hy
    · have h2 : 2 ≤ axe := by omega
      rw [intoP_step h2] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (stepO_pc _ ha).2
      · exact ih _ (mas_lt axe h2) _ (stepO_pc _ ha).1 y hy

/-- `emb_pair` by the flag of the way: the piece of the sibling and the shape of the rest of the way. -/
theorem emb_side {s : Nat} (hs : 1 ≤ s) (h : Bool) {R o : NeedOrd} (hR : NormO R) (ho : NormO o) :
    uniOrd (emb (2 * s + (if h then 1 else 0)) o) (emb (2 * s + (if h then 0 else 1)) R) =
        emb s (if h = true then consOrd R o else consOrd o R) ∧
      Apart (emb (2 * s + (if h then 0 else 1)) R) (emb (2 * s + (if h then 1 else 0)) o) ∧
      SubO (emb (2 * s + (if h then 0 else 1)) R) (emb s (if h = true then consOrd R o else consOrd o R)) ∧
      SubO (emb (2 * s + (if h then 1 else 0)) o) (emb s (if h = true then consOrd R o else consOrd o R)) := by
  cases h
  · obtain ⟨u, a, s1, s2⟩ := emb_pair hs ho hR
    exact ⟨u, a.symm, s2, s1⟩
  · obtain ⟨u, a, s1, s2⟩ := emb_pair hs hR ho
    exact ⟨by rw [uniOrd_comm]; exact u, a, s1, s2⟩

/-- The shape of a piece that `+soft-make` was asked for, and of an entry. -/
def pcO (x : (Nat × Nat) × Sure LS × List (LazyEnt LS)) : NeedOrd := needToOrd x.2.1.ned

def ndO (y : LazyEnt LS) : NeedOrd := needToOrd y.sure.ned

/-- **The pieces of the siblings of the way** are pieces pairwise apart, unite to the shape of the edited noun
(placed at the axis the loop starts from), are inside it, and have no looks. -/
theorem sibL_pieces {p : SoftPart} : ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L → 1 ≤ s →
    (∀ y ∈ sibs, Pc (needToOrd y.2)) →
    Pieces (L.reverse.map pcO) ∧ blkU (L.reverse.map pcO) = emb s (rollS (sibs.map er)) ∧
      (∀ x ∈ L, SubO (pcO x) (emb s (rollS (sibs.map er)))) ∧ ∀ x ∈ L, x.2.1.lok = HoonSet.empty := by
  intro s sibs L hL
  induction hL with
  | nil s =>
    intro _ _
    refine ⟨⟨fun x hx => absurd hx List.not_mem_nil, List.Pairwise.nil⟩, ?_, fun x hx => absurd hx List.not_mem_nil,
      fun x hx => absurd hx List.not_mem_nil⟩
    show NeedOrd.none = emb s NeedOrd.none
    exact (emb_none s).symm
  | cons s h off rest L pl b hpl hrest ih =>
    intro hs hpc
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) (fun y hy => hpc y (List.mem_cons_of_mem _ hy))
    have hoff : Pc (needToOrd off) := hpc (h, off) List.mem_cons_self
    have hR : Pc (rollS (rest.map er)) := pc_rollS _ (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hpc z (List.mem_cons_of_mem _ hz))
    obtain ⟨u, ap, s1, s2⟩ := emb_side hs h hR.norm hoff.norm
    have eR : rollS (((h, off) :: rest).map er) = if h = true then consOrd (rollS (rest.map er)) (needToOrd off)
        else consOrd (needToOrd off) (rollS (rest.map er)) := rfl
    have e0 : pcO (pl, (⟨if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)),
        HoonSet.empty⟩ : Sure LS), b) = emb (2 * s + (if h then 1 else 0)) (needToOrd off) := by
      show needToOrd (if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0))) = _
      by_cases ho : off = Need.none
      · rw [if_pos ho, ho]; exact (emb_none _).symm
      · rw [if_neg ho, emb_ne (fun e => ho (ord_eq_none.1 e)), ord_fromPath]
    rw [eR]
    have erev : (((pl, (⟨if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)),
        HoonSet.empty⟩ : Sure LS), b) :: L).reverse.map pcO) =
        L.reverse.map pcO ++ [emb (2 * s + (if h then 1 else 0)) (needToOrd off)] := by
      rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, e0]
    rw [erev]
    refine ⟨⟨fun z hz => ?_, List.pairwise_append.2 ⟨i1.2, List.pairwise_singleton _ _, fun a ha c hc => ?_⟩⟩, ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact i1.1 z hz
      · rw [List.mem_singleton.1 hz]; exact emb_pc hoff _
    · rw [List.mem_singleton.1 hc]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact apart_sub ap (i3 x (List.mem_reverse.1 hx)) (subO_refl _)
    · show (L.reverse.map pcO ++ [emb (2 * s + (if h then 1 else 0)) (needToOrd off)]).foldl
        (fun a x => uniOrd x a) NeedOrd.none = _
      rw [List.foldl_append]
      show uniOrd _ (blkU (L.reverse.map pcO)) = _
      rw [i2]; exact u
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [e0]; exact s2
      · exact subO_trans (i3 x hx) s1
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact i4 x hx

/-- What `Mk.st` says of every piece: no entry for a piece that asks nothing, else the one entry of the piece. -/
def Made (way : LazyWay) (M : PieceL) : Prop :=
  ∀ x ∈ M, (x.2.2 = [] ∧ sureEmpty x.2.1 = true) ∨ ∃ l, x.2.2 = [⟨l, way, x.2.1⟩]

theorem sureEmpty_ned {s : Sure LS} (h : sureEmpty s = true) : s.ned = Need.none := by
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem sureEmpty_lok {s : Sure LS} (h : sureEmpty s = true) : ∀ y ∈ HoonSet.toList s.lok, y = 1 := by
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (HoonSet.small_iff _).1 h.2

theorem made_sub {way : LazyWay} : ∀ (M : PieceL), Made way M → ((M.flatMap (·.2.2)).map ndO).Sublist (M.map pcO)
  | [], _ => List.Sublist.slnil
  | x :: M, h => by
    have ih := made_sub M (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.map_append, List.map_cons]
    rcases h x List.mem_cons_self with ⟨e, _⟩ | ⟨l, e⟩
    · rw [e]; exact List.Sublist.cons _ ih
    · rw [e]; exact List.Sublist.cons_cons _ ih

theorem made_fold {way : LazyWay} : ∀ (M : PieceL), Made way M → ∀ (acc : NeedOrd),
    ((M.flatMap (·.2.2)).map ndO).foldl (fun a z => uniOrd z a) acc = (M.map pcO).foldl (fun a z => uniOrd z a) acc
  | [], _, _ => rfl
  | x :: M, h, acc => by
    have ih := made_fold M (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons]
    rcases h x List.mem_cons_self with ⟨e, he⟩ | ⟨l, e⟩
    · have : pcO x = NeedOrd.none := by unfold pcO; rw [sureEmpty_ned he]; rfl
      rw [e, this, uni_none_l]; exact ih acc
    · rw [e]; exact ih _

/-- A decomposition: `E` are pieces pairwise apart, unite to the union of the roots `rs`, each inside a root. -/
def Dec (E rs : List NeedOrd) : Prop := Pieces E ∧ blkU E = blkU rs ∧ ∀ z ∈ E, ∃ r ∈ rs, SubO z r

theorem blkU_one (r : NeedOrd) : blkU [r] = r := by
  show uniOrd r NeedOrd.none = r
  exact uni_none_r r

theorem Dec.nil_none : Dec [] [NeedOrd.none] :=
  ⟨⟨fun x hx => absurd hx List.not_mem_nil, List.Pairwise.nil⟩, (by rw [blkU_one]; rfl),
    fun z hz => absurd hz List.not_mem_nil⟩

theorem Dec.one {r : NeedOrd} (h : Pc r) : Dec [r] [r] :=
  ⟨⟨fun x hx => (by rw [List.mem_singleton.1 hx]; exact h), List.pairwise_singleton _ _⟩, rfl,
    fun z hz => ⟨r, List.mem_cons_self, (by rw [List.mem_singleton.1 hz]; exact subO_refl _)⟩⟩

theorem Dec.app {E1 E2 rs : List NeedOrd} {r : NeedOrd} (h1 : Dec E1 [r]) (h2 : Dec E2 rs) (hp : Pieces (r :: rs)) :
    Dec (E1 ++ E2) (r :: rs) := by
  refine ⟨⟨fun z hz => ?_, List.pairwise_append.2 ⟨h1.1.2, h2.1.2, fun a ha b hb => ?_⟩⟩, ?_, fun z hz => ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    · exact h1.1.1 z hz
    · exact h2.1.1 z hz
  · obtain ⟨r1, hr1, s1⟩ := h1.2.2 a ha
    obtain ⟨r2, hr2, s2⟩ := h2.2.2 b hb
    rw [List.mem_singleton.1 hr1] at s1
    exact apart_sub ((List.pairwise_cons.1 hp.2).1 r2 hr2) s1 s2
  · have e1 : blkU (E1 ++ E2) = uniOrd (blkU E2) (blkU E1) := by
      show (E1 ++ E2).foldl (fun a x => uniOrd x a) NeedOrd.none = _
      rw [List.foldl_append]; exact blk_acts h2.1 _
    rw [e1, h1.2.1, h2.2.1, blkU_one, blkU_cons hp]
  · rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨r1, hr1, s1⟩ := h1.2.2 z hz
      rw [List.mem_singleton.1 hr1] at s1
      exact ⟨r, List.mem_cons_self, s1⟩
    · obtain ⟨r2, hr2, s2⟩ := h2.2.2 z hz
      exact ⟨r2, List.mem_cons_of_mem _ hr2, s2⟩

/-- An entry that `+soft-make` made asks something. -/
theorem Mk.ne {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    ∀ x ∈ L, ∀ y ∈ x.2.2, sureEmpty y.sure = false := by
  induction h with
  | nil s => intro x hx; exact absurd hx List.not_mem_nil
  | @cons s s1 s2 d sur b L e hrest ih =>
    intro x hx y hy
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold mkPiece at e
      by_cases he : sureEmpty sur = true
      · rw [if_pos he] at e
        have eb : b = [] := (Prod.mk.inj e).1
        have hy' : y ∈ b := hy
        rw [eb] at hy'; exact absurd hy' List.not_mem_nil
      · rw [if_neg he] at e
        have eb : b = [⟨s.g.bo, way, sur⟩] := (Prod.mk.inj e).1
        have hy' : y ∈ b := hy
        rw [eb] at hy'
        rw [List.mem_singleton.1 hy']
        exact Bool.eq_false_iff.2 he
    · exact ih x hx y hy

/-- **What `+soft-into` does with one soft entry**, read on shapes: the labels made are new and name the call of
the entry, the old labels but the entry's stay; the entries of the new part are a decomposition of `dn`, those of
the edited noun a decomposition of `rc`; the looks are those of `+into-sure`. -/
structure SoftOut (axe : Nat) (x : LazyEnt LS) (c : Nat) (st st' : GenSf TM) (bd out : List (LazyEnt LS)) :
    Prop where
  ax : axe ≠ 0
  bo : st.g.bo ≤ st'.g.bo
  lab : ∀ lb q, HoonMap.get st'.sofp lb = some q → lb < st'.g.bo
  old : ∀ lb, lb < st.g.bo → lb ≠ x.o → HoonMap.get st'.sofp lb = HoonMap.get st.sofp lb
  new : ∀ y ∈ bd ++ out, y.way = x.way ∧ st.g.bo ≤ y.o ∧ y.o < st'.g.bo ∧
    ∃ q, HoonMap.get st'.sofp y.o = some q ∧ q.o = c
  dnd : Dec (bd.map ndO) [dn axe (needToOrd x.sure.ned)]
  rcd : Dec (out.map ndO) [rc axe (needToOrd x.sure.ned)]
  glk : GLk axe x.sure.lok
  dlk : ∀ y, (∃ e ∈ bd, y ∈ HoonSet.toList e.sure.lok) ↔ DLk axe x.sure.lok y
  rlk : ∀ y, (∃ e ∈ out, y ∈ HoonSet.toList e.sure.lok) ↔ RLk axe x.sure.lok y
  nemp : ∀ y ∈ bd ++ out, sureEmpty y.sure = false
  dpc : ∀ y ∈ bd, needToOrd y.sure.ned = dn axe (needToOrd x.sure.ned) ∧
    ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ DLk axe x.sure.lok a
  rpc : ∀ y ∈ out, HoonSet.toList y.sure.lok = [] ∨
    (y.sure.ned = Need.none ∧ ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ RLk axe x.sure.lok a)
  nod : ∀ lb, ((bd ++ out).map (·.o)).count lb ≤ 1

set_option maxHeartbeats 1600000 in
theorem softInto_blk {x : LazyEnt LS} {axe : Nat} {st st' : GenSf TM} {bd out : List (LazyEnt LS)} {p : SoftPart}
    (hp : HoonMap.get st.sofp x.o = some p) (hlab : ∀ l q, HoonMap.get st.sofp l = some q → l < st.g.bo)
    (hpc : Pc (needToOrd x.sure.ned)) (h : softInto x axe st = some ((bd, out), st')) :
    SoftOut axe x p.o st st' bd out := by
  obtain ⟨p', don, rec, g1, dd, dl, bd', bl, s3, sl, hg, _, hsure, emk1, _, emk2, _, hloop⟩ := softInto_eq h
  have ep : p' = p := by rw [hp] at hg; exact (Option.some.inj hg).symm
  subst ep
  obtain ⟨h0, hbo, ed, erc, ⟨sibs, w, esib, es⟩, glk, kd, kr⟩ := intoSure_ord hsure
  rw [esib] at hloop
  obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_wy p' x.way bd' w 1 bl sl st' _ (Nat.le_refl 1) hloop
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eres
  have mAll : Mk p'.o x.way ⟨g1, st.soft, HoonMap.del st.sofp x.o⟩
      ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L) st' := Mk.cons emk1 (Mk.cons emk2 mL)
  obtain ⟨_, _, m3, m4, m5, m6, m7⟩ := mAll.st (fun l q hq => by
    have hq' : HoonMap.get (HoonMap.del st.sofp x.o) l = some q := hq
    rw [HoonMap.get_del] at hq'
    split at hq'
    · cases hq'
    · show l < g1.bo
      rw [hbo]; exact hlab l q hq')
  have m3' : g1.bo ≤ st'.g.bo := m3
  have b1 : st.g.bo ≤ st'.g.bo := by rw [← hbo]; exact m3'
  have hxd : (dd, don, bd) ∈ ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L) :=
    List.mem_cons_self
  have hxl : (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) ∈
      ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L) :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hL : ∀ x' ∈ L, x' ∈ ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L) :=
    fun x' hx' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')
  have hmade : ∀ x' ∈ ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L), ∀ y ∈ x'.2.2,
      y.way = x.way ∧ y.sure = x'.2.1 ∧ st.g.bo ≤ y.o ∧ y.o < st'.g.bo ∧
        ∃ q, HoonMap.get st'.sofp y.o = some q ∧ q.o = p'.o := by
    intro x' hx' y hy
    rcases m6 x' hx' with ⟨e, _⟩ | ⟨l, e, c1, c2, c3⟩
    · rw [e] at hy; cases hy
    · rw [e] at hy
      rw [List.mem_singleton.1 hy]
      have c1' : g1.bo ≤ l := c1
      exact ⟨rfl, rfl, by rw [← hbo]; exact c1', c2, _, c3, rfl⟩
  have hMade : ∀ (M : PieceL),
      (∀ x' ∈ M, x' ∈ ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L)) → Made x.way M := by
    intro M hM x' hx'
    rcases m6 x' (hM x' hx') with ⟨e, he⟩ | ⟨l, e, _⟩
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨l, e⟩
  have hsp : ∀ y ∈ sibs, Pc (needToOrd y.2) := fun y hy => by
    have : er y ∈ (intoP axe (needToOrd x.sure.ned)).2 := by rw [← es]; exact List.mem_map_of_mem hy
    exact intoP_pc axe _ hpc _ this
  obtain ⟨q1, q2, q3, q4⟩ := sibL_pieces sL (Nat.le_refl 1) hsp
  rw [emb_one, es] at q2 q3
  refine ⟨h0, b1, ?_, ?_, ?_, ?_, ?_, glk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lb q hq
    by_cases hl : lb < g1.bo
    · exact Nat.lt_of_lt_of_le hl m3'
    · exact (m5 lb q (Nat.le_of_not_lt hl) hq).2.1
  · intro lb hl hne
    have e1 : HoonMap.get st'.sofp lb = HoonMap.get (HoonMap.del st.sofp x.o) lb :=
      m4 lb (by show lb < g1.bo; rw [hbo]; exact hl)
    rw [e1, HoonMap.get_del, if_neg hne]
  · intro y hy
    have : ∃ x' ∈ ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L), y ∈ x'.2.2 := by
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨_, hxd, hy⟩
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨x', hx', hy'⟩ := List.mem_flatMap.1 hy
          exact ⟨x', hL x' (List.mem_reverse.1 hx'), hy'⟩
        · exact ⟨_, hxl, hy⟩
    obtain ⟨x', hx', hy'⟩ := this
    obtain ⟨a1, _, a3, a4, a5⟩ := hmade x' hx' y hy'
    exact ⟨a1, a3, a4, a5⟩
  · rcases m6 _ hxd with ⟨e, he⟩ | ⟨l, e, _⟩
    · have e' : bd = [] := e
      have hn : don.ned = Need.none := sureEmpty_ned he
      have : dn axe (needToOrd x.sure.ned) = NeedOrd.none := by rw [← ed, hn]; rfl
      rw [this, e']; exact Dec.nil_none
    · have e' : bd = [⟨l, x.way, don⟩] := e
      rw [e']
      show Dec [needToOrd don.ned] _
      rw [ed]; exact Dec.one (into_pc axe _ hpc).1
  · have hMr : Made x.way (L.reverse ++ [(dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl)]) := hMade _ (fun x' hx' => by
      rcases List.mem_append.1 hx' with hx' | hx'
      · exact hL x' (List.mem_reverse.1 hx')
      · rw [List.mem_singleton.1 hx']; exact hxl)
    have eflat : (L.reverse ++ [(dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl)]).flatMap (·.2.2) =
        L.reverse.flatMap (·.2.2) ++ bl := by simp
    have ePM : (L.reverse ++ [(dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl)]).map pcO =
        L.reverse.map pcO ++ [NeedOrd.none] := by rw [List.map_append]; rfl
    have hPM : Pieces ((L.reverse ++ [(dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl)]).map pcO) := by
      rw [ePM]
      refine ⟨fun z hz => ?_, List.pairwise_append.2 ⟨q1.2, List.pairwise_singleton _ _, fun a _ c hc => ?_⟩⟩
      · rcases List.mem_append.1 hz with hz | hz
        · exact q1.1 z hz
        · rw [List.mem_singleton.1 hz]; trivial
      · rw [List.mem_singleton.1 hc]; exact Apart.none_r a
    have sub := made_sub _ hMr
    have fo := made_fold _ hMr NeedOrd.none
    rw [eflat] at sub fo
    refine ⟨⟨fun z hz => hPM.1 z (sub.subset hz), hPM.2.sublist sub⟩, ?_, fun z hz => ?_⟩
    · show ((L.reverse.flatMap (·.2.2) ++ bl).map ndO).foldl (fun a z => uniOrd z a) NeedOrd.none = _
      rw [fo, ePM, List.foldl_append, blkU_one]
      show uniOrd NeedOrd.none (blkU (L.reverse.map pcO)) = _
      rw [uni_none_l, q2]; rfl
    · have hz' := sub.subset hz
      rw [ePM] at hz'
      rcases List.mem_append.1 hz' with hz' | hz'
      · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hz'
        exact ⟨_, List.mem_cons_self, q3 x' (List.mem_reverse.1 hx')⟩
      · rw [List.mem_singleton.1 hz']; exact ⟨_, List.mem_cons_self, subO_none_l _⟩
  · intro y
    constructor
    · rintro ⟨e, he, hy⟩
      obtain ⟨_, a2, _⟩ := hmade _ hxd e he
      rw [a2] at hy
      exact (kd y).1 hy
    · intro hy
      have hy' := (kd y).2 hy
      obtain ⟨_, _, _, hne⟩ := hy
      rcases m6 _ hxd with ⟨_, he⟩ | ⟨l, e, _⟩
      · exact absurd (sureEmpty_lok he y hy') hne
      · have e' : bd = [⟨l, x.way, don⟩] := e
        exact ⟨_, by rw [e']; exact List.mem_singleton.2 rfl, hy'⟩
  · intro y
    constructor
    · rintro ⟨e, he, hy⟩
      rcases List.mem_append.1 he with he | he
      · obtain ⟨x', hx', he'⟩ := List.mem_flatMap.1 he
        obtain ⟨_, a2, _⟩ := hmade x' (hL x' (List.mem_reverse.1 hx')) e he'
        rw [a2, q4 x' (List.mem_reverse.1 hx')] at hy
        exact absurd hy (HoonSet.mem_empty y)
      · obtain ⟨_, a2, _⟩ := hmade _ hxl e he
        rw [a2] at hy
        exact (kr y).1 hy
    · intro hy
      have hy' := (kr y).2 hy
      rcases m6 _ hxl with ⟨_, he⟩ | ⟨l, e, _⟩
      · have hall : ∀ z ∈ HoonSet.toList rec.lok, z = 1 :=
          sureEmpty_lok (s := (⟨Need.none, rec.lok⟩ : Sure LS)) he
        have y1 : y = 1 := hall y hy'
        exfalso
        by_cases a1 : axe = 1
        · rcases hy with ⟨ha, _⟩ | ⟨a, ha, hg, rfl⟩
          · exact ha a1
          · rw [a1, y1, gep_one (Nat.le_refl 1)] at hg; cases hg
        · have : axe ∈ HoonSet.toList rec.lok := (kr axe).2 (Or.inl ⟨a1, rfl⟩)
          exact a1 (hall axe this)
      · have e' : bl = [⟨l, x.way, (⟨Need.none, rec.lok⟩ : Sure LS)⟩] := e
        exact ⟨_, List.mem_append_right _ (by rw [e']; exact List.mem_singleton.2 rfl), hy'⟩

  · intro y hy
    have : ∃ x' ∈ ((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L), y ∈ x'.2.2 := by
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨_, hxd, hy⟩
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨x', hx', hy'⟩ := List.mem_flatMap.1 hy
          exact ⟨x', hL x' (List.mem_reverse.1 hx'), hy'⟩
        · exact ⟨_, hxl, hy⟩
    obtain ⟨x', hx', hy'⟩ := this
    exact Mk.ne mAll x' hx' y hy'
  · intro y hy
    obtain ⟨_, a2, _⟩ := hmade _ hxd y hy
    rw [a2]; exact ⟨ed, kd⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x', hx', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, a2, _⟩ := hmade x' (hL x' (List.mem_reverse.1 hx')) y hy'
      refine Or.inl (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
      rw [a2, q4 x' (List.mem_reverse.1 hx')] at ha
      exact HoonSet.mem_empty a ha
    · obtain ⟨_, a2, _⟩ := hmade _ hxl y hy
      rw [a2]; exact Or.inr ⟨rfl, kr⟩
  · intro lb
    have hperm : (bd ++ (L.reverse.flatMap (·.2.2) ++ bl)).Perm
        (((dd, don, bd) :: (dl, (⟨Need.none, rec.lok⟩ : Sure LS), bl) :: L).flatMap (·.2.2)) := by
      simp only [List.flatMap_cons]
      refine List.Perm.append_left bd ?_
      exact (List.Perm.append_right bl ((List.reverse_perm L).flatMap_right _)).trans List.perm_append_comm
    rw [(hperm.map (·.o)).count_eq lb]
    exact List.nodup_iff_count.1 m7 lb

/-! ## The spin of the gate of `+into` over the entries -/

/-- Every soft label is below `bo-gen`. -/
def LabOK (st : GenSf TM) : Prop := ∀ l q, HoonMap.get st.sofp l = some q → l < st.g.bo

/-- The frame of a run of the gate of `+into` over the entries `ze`: `bo-gen` does not go down, the soft labels stay
below it, an old label that is no label of `ze` names what it named, an old block that was no soft label is none. -/
structure Frm (ze : List (LazyEnt LS)) (st st' : GenSf TM) : Prop where
  bo : st.g.bo ≤ st'.g.bo
  lab : LabOK st'
  old : ∀ lb, lb < st.g.bo → (∀ x ∈ ze, x.o ≠ lb) → HoonMap.get st'.sofp lb = HoonMap.get st.sofp lb
  non : ∀ lb, lb < st.g.bo → HoonMap.get st.sofp lb = Option.none → HoonMap.get st'.sofp lb = Option.none

theorem liftS_inv {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : liftS m s = some (a, s')) :
    ∃ g1, m s.g = some (a, g1) ∧ s' = { s with g := g1 } := by
  unfold liftS at h
  obtain ⟨⟨a', g1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨g1, e, rfl⟩

theorem intoEntS_none {axe : Nat} {x : LazyEnt LS} {st st1 : GenSf TM} {b c : List (LazyEnt LS)}
    (hn : HoonMap.get st.sofp x.o = Option.none) (h : intoEntS axe x st = some ((b, c), st1)) :
    ∃ sd sr g1, intoSure axe x.sure x.o st.g = some ((sd, sr), g1) ∧ st1 = { st with g := g1 } ∧
      b = entIf x.o x.way sd ∧ c = entIf x.o x.way sr := by
  unfold intoEntS at h
  obtain ⟨sof, s0, e0, h⟩ := bind_some h
  have e0' : some (HoonMap.get st.sofp x.o, st) = some (sof, s0) := e0
  cases e0'
  rw [hn] at h
  have h' : liftS (intoEnt axe x) st = some ((b, c), st1) := h
  obtain ⟨g1, e1, rfl⟩ := liftS_inv h'
  unfold intoEnt at e1
  obtain ⟨⟨sd, sr⟩, g2, e2, e3⟩ := bindC_some e1
  have e3' : some ((entIf x.o x.way sd, entIf x.o x.way sr), g2) = some ((b, c), g1) := e3
  cases e3'
  exact ⟨sd, sr, _, e2, rfl, rfl, rfl⟩

theorem intoEntS_some {axe : Nat} {x : LazyEnt LS} {st st1 : GenSf TM}
    {r : List (LazyEnt LS) × List (LazyEnt LS)} {p : SoftPart} (hp : HoonMap.get st.sofp x.o = some p)
    (h : intoEntS axe x st = some (r, st1)) : softInto x axe st = some (r, st1) := by
  unfold intoEntS at h
  obtain ⟨sof, s0, e0, h⟩ := bind_some h
  have e0' : some (HoonMap.get st.sofp x.o, st) = some (sof, s0) := e0
  cases e0'
  rw [hp] at h
  exact h

theorem spin_cons {f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))} {a : LazyEnt LS}
    {rest : List (LazyEnt LS)} {st st' : GenSf TM} {don rec : List (List (LazyEnt LS))}
    (h : spinSplit f (a :: rest) st = some ((don, rec), st')) :
    ∃ b c st1 bs cs, f a st = some ((b, c), st1) ∧ spinSplit f rest st1 = some ((bs, cs), st') ∧
      don = b :: bs ∧ rec = c :: cs := by
  unfold spinSplit at h
  obtain ⟨⟨b, c⟩, st1, e1, h⟩ := bind_some h
  obtain ⟨⟨bs, cs⟩, st2, e2, h⟩ := bind_some h
  have h' : some ((b :: bs, c :: cs), st2) = some ((don, rec), st') := h
  cases h'
  exact ⟨b, c, st1, bs, cs, e1, e2, rfl, rfl⟩

theorem Dec.nil : Dec [] [] :=
  ⟨⟨fun x hx => absurd hx List.not_mem_nil, List.Pairwise.nil⟩, rfl, fun z hz => absurd hz List.not_mem_nil⟩

set_option maxHeartbeats 1600000 in
/-- **A block of soft entries of one call under the gate of `+into`**: the entries made decompose the halves of
the pieces of the block, are new labels of the call, and the looks are those of the entries of the block. -/
theorem soft_run {axe c : Nat} : ∀ (blk rs : List (LazyEnt LS)) (st st' : GenSf TM)
    (don rec : List (List (LazyEnt LS))),
    (∀ x ∈ blk, ∃ p, HoonMap.get st.sofp x.o = some p ∧ p.o = c) → Pieces (blk.map ndO) → LabOK st →
    (∀ x ∈ blk, x.o < st.g.bo) → blk.Pairwise (fun x y => x.o ≠ y.o) →
    spinSplit (intoEntS axe) (blk ++ rs) st = some ((don, rec), st') →
    ∃ ds rcs st1 don' rec', don = ds ++ don' ∧ rec = rcs ++ rec' ∧
      spinSplit (intoEntS axe) rs st1 = some ((don', rec'), st') ∧ Frm blk st st1 ∧
      (∀ y ∈ ds.flatten ++ rcs.flatten, st.g.bo ≤ y.o ∧ y.o < st1.g.bo ∧ sureEmpty y.sure = false ∧
        (∃ q, HoonMap.get st1.sofp y.o = some q ∧ q.o = c) ∧ ∃ x ∈ blk, y.way = x.way) ∧
      Dec (ds.flatten.map ndO) ((blk.map ndO).map (dn axe)) ∧
      Dec (rcs.flatten.map ndO) ((blk.map ndO).map (rc axe)) ∧
      (∀ x ∈ blk, GLk axe x.sure.lok) ∧
      (∀ y, (∃ e ∈ ds.flatten, y ∈ HoonSet.toList e.sure.lok) ↔ ∃ x ∈ blk, DLk axe x.sure.lok y) ∧
      (∀ y, (∃ e ∈ rcs.flatten, y ∈ HoonSet.toList e.sure.lok) ↔ ∃ x ∈ blk, RLk axe x.sure.lok y) ∧
      (∀ y ∈ ds.flatten, ∃ x ∈ blk, needToOrd y.sure.ned = dn axe (needToOrd x.sure.ned) ∧
        ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ DLk axe x.sure.lok a) ∧
      (∀ y ∈ rcs.flatten, HoonSet.toList y.sure.lok = [] ∨ ∃ x ∈ blk, y.sure.ned = Need.none ∧
        ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ RLk axe x.sure.lok a) := by
  intro blk
  induction blk with
  | nil =>
    intro rs st st' don rec _ _ hlab _ _ hrun
    refine ⟨[], [], st, don, rec, rfl, rfl, hrun, ⟨Nat.le_refl _, hlab, fun _ _ _ => rfl, fun _ _ h => h⟩,
      fun y hy => absurd hy List.not_mem_nil, Dec.nil, Dec.nil, fun x hx => absurd hx List.not_mem_nil, ?_, ?_,
      fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
    · intro y; constructor
      · rintro ⟨e, he, _⟩; exact absurd he List.not_mem_nil
      · rintro ⟨x, hx, _⟩; exact absurd hx List.not_mem_nil
    · intro y; constructor
      · rintro ⟨e, he, _⟩; exact absurd he List.not_mem_nil
      · rintro ⟨x, hx, _⟩; exact absurd hx List.not_mem_nil
  | cons x blk ih =>
    intro rs st st' don rec hsoft hpcs hlab hfr hnd hrun
    obtain ⟨b, c', st1, bs, cs, e1, e2, rfl, rfl⟩ := spin_cons hrun
    obtain ⟨p, hp, hpo⟩ := hsoft x List.mem_cons_self
    have hpx : Pc (needToOrd x.sure.ned) := hpcs.1 (ndO x) (List.mem_map_of_mem List.mem_cons_self)
    have SO := softInto_blk hp hlab hpx (intoEntS_some hp e1)
    rw [hpo] at SO
    have hx_ne : ∀ y ∈ blk, x.o ≠ y.o := (List.pairwise_cons.1 hnd).1
    obtain ⟨ds, rcs, st2, don', rec', rfl, rfl, e3, F, new', dD, dR, gl, dl, rl, pd, pr⟩ := ih rs st1 st' bs cs
      (fun y hy => by
        obtain ⟨q, hq, hqo⟩ := hsoft y (List.mem_cons_of_mem _ hy)
        exact ⟨q, by rw [SO.old y.o (hfr y (List.mem_cons_of_mem _ hy)) (fun e => hx_ne y hy e.symm)]; exact hq, hqo⟩)
      hpcs.tail SO.lab (fun y hy => Nat.lt_of_lt_of_le (hfr y (List.mem_cons_of_mem _ hy)) SO.bo)
      (List.pairwise_cons.1 hnd).2 e2
    refine ⟨b :: ds, c' :: rcs, st2, don', rec', rfl, rfl, e3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Nat.le_trans SO.bo F.bo, F.lab, fun lb hl hne => ?_, fun lb hl hn => ?_⟩
      · rw [F.old lb (Nat.lt_of_lt_of_le hl SO.bo) (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
        exact SO.old lb hl (fun e => hne x List.mem_cons_self e.symm)
      · apply F.non lb (Nat.lt_of_lt_of_le hl SO.bo)
        rw [SO.old lb hl (fun e => by rw [e, hp] at hn; cases hn)]; exact hn
    · intro y hy
      have hy' : y ∈ b ++ c' ∨ y ∈ ds.flatten ++ rcs.flatten := by
        rw [List.flatten_cons, List.flatten_cons] at hy
        rcases List.mem_append.1 hy with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · exact Or.inr (List.mem_append_left _ h)
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl (List.mem_append_right _ h)
          · exact Or.inr (List.mem_append_right _ h)
      rcases hy' with hy' | hy'
      · obtain ⟨w1, w2, w3, q, hq, hqo⟩ := SO.new y hy'
        refine ⟨w2, Nat.lt_of_lt_of_le w3 F.bo, SO.nemp y hy', ⟨q, ?_, hqo⟩, x, List.mem_cons_self, w1⟩
        rw [F.old y.o w3 (fun z hz e => by have := hfr z (List.mem_cons_of_mem _ hz); omega)]; exact hq
      · obtain ⟨w2, w3, w4, w5, z, hz, w6⟩ := new' y hy'
        exact ⟨Nat.le_trans SO.bo w2, w3, w4, w5, z, List.mem_cons_of_mem _ hz, w6⟩
    · have := Dec.app SO.dnd dD (pieces_dn axe hpcs)
      rw [List.flatten_cons, List.map_append]
      exact this
    · have := Dec.app SO.rcd dR (pieces_rc axe hpcs)
      rw [List.flatten_cons, List.map_append]
      exact this
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact SO.glk
      · exact gl z hz
    · intro y
      rw [List.flatten_cons]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.1 he with he | he
        · exact ⟨x, List.mem_cons_self, (SO.dlk y).1 ⟨e, he, hy⟩⟩
        · obtain ⟨z, hz, hd⟩ := (dl y).1 ⟨e, he, hy⟩
          exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩
      · rintro ⟨z, hz, hd⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨e, he, hy⟩ := (SO.dlk y).2 hd
          exact ⟨e, List.mem_append_left _ he, hy⟩
        · obtain ⟨e, he, hy⟩ := (dl y).2 ⟨z, hz, hd⟩
          exact ⟨e, List.mem_append_right _ he, hy⟩
    · intro y
      rw [List.flatten_cons]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.1 he with he | he
        · exact ⟨x, List.mem_cons_self, (SO.rlk y).1 ⟨e, he, hy⟩⟩
        · obtain ⟨z, hz, hd⟩ := (rl y).1 ⟨e, he, hy⟩
          exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩
      · rintro ⟨z, hz, hd⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨e, he, hy⟩ := (SO.rlk y).2 hd
          exact ⟨e, List.mem_append_left _ he, hy⟩
        · obtain ⟨e, he, hy⟩ := (rl y).2 ⟨z, hz, hd⟩
          exact ⟨e, List.mem_append_right _ he, hy⟩
    · intro y hy
      rw [List.flatten_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨x, List.mem_cons_self, SO.dpc y hy⟩
      · obtain ⟨z, hz, hd⟩ := pd y hy
        exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩
    · intro y hy
      rw [List.flatten_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases SO.rpc y hy with h | h
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, h⟩
      · rcases pr y hy with h | ⟨z, hz, hd⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hd⟩

theorem sureEmptyO_eq {s : SureO LS} {t : Sure LS} (hn : s.ned = needToOrd t.ned) (hl : SetEq s.lok t.lok) :
    sureEmptyO s = sureEmpty t := by
  unfold sureEmptyO sureEmpty
  have e1 : decide (s.ned = NeedOrd.none) = decide (t.ned = Need.none) :=
    decide_eq_decide.2 (by rw [hn]; exact ord_eq_none)
  have e2 : HoonSet.small s.lok = HoonSet.small t.lok :=
    Bool.eq_iff_iff.2 (by rw [HoonSet.small_iff, HoonSet.small_iff, toList_ext hl])
  rw [e1, e2]

theorem blkU_none : ∀ (l : List NeedOrd), Pieces l → blkU l = NeedOrd.none → ∀ z ∈ l, z = NeedOrd.none
  | [], _, _, z, hz => absurd hz List.not_mem_nil
  | x :: l, h, e, z, hz => by
    rw [blkU_cons h] at e
    obtain ⟨e1, e2⟩ := uni_eq_none (blk_facts l h.tail).1.norm (h.1 x List.mem_cons_self).norm e
    rcases List.mem_cons.1 hz with rfl | hz
    · exact e2
    · exact blkU_none l h.tail e1 z hz

/-- An entry of the `laze` that is not soft, with a sure part related to that of one entry of the lazy need. -/
theorem one_ent {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {e : LazeEnt LS} {x : LazyEnt LS} {s : SureO LS}
    {t : Sure LS} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)} (h1 : sofsHas sofs e.o = false)
    (h2 : HoonMap.get sofp x.o = Option.none) (h3 : ρ.mo e.o x.o) (h4 : WayR ρ.mf e.way x.way)
    (hn : s.ned = needToOrd t.ned) (hl : SetEq s.lok t.lok) (hAB : BlkE sofs sofp ρ A B) :
    BlkE sofs sofp ρ (lazeEntIf e.o e.way s ++ A) (entIf x.o x.way t ++ B) := by
  unfold lazeEntIf entIf
  rw [sureEmptyO_eq hn hl]
  by_cases hs : sureEmpty t = true
  · rw [if_pos hs, if_pos hs]; exact hAB
  · rw [if_neg hs, if_neg hs]
    exact BlkE.one ⟨e.o, e.way, s⟩ ⟨x.o, x.way, t⟩ h1 h2 h3 h4 hn hl hAB

/-- A soft entry of the `laze` with a sure part that a block of entries made by `+soft-make` decomposes: the
entry is there exactly when the block is not empty. -/
theorem soft_ent {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {e : LazeEnt LS} {c : Nat} {s : SureO LS}
    {D : List (LazyEnt LS)} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)} (h1 : sofsHas sofs e.o = true)
    (hms : ρ.ms e.o c)
    (hD : ∀ y ∈ D, (∃ p, HoonMap.get sofp y.o = some p ∧ p.o = c) ∧ WayR ρ.mf e.way y.way)
    (hne : ∀ y ∈ D, sureEmpty y.sure = false) (hp : Pieces (D.map ndO)) (hn : s.ned = blkU (D.map ndO))
    (hl : ∀ y, y ∈ HoonSet.toList s.lok ↔ ∃ x ∈ D, y ∈ HoonSet.toList x.sure.lok)
    (hS : LkSs s) (hQ : ∀ y ∈ D, LkQs y.sure ∧ LkDs s y.sure)
    (hAB : BlkE sofs sofp ρ A B) : BlkE sofs sofp ρ (lazeEntIf e.o e.way s ++ A) (D ++ B) := by
  unfold lazeEntIf
  by_cases hs : sureEmptyO s = true
  · rw [if_pos hs]
    have hD0 : D = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro y hy
      unfold sureEmptyO at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hn0 : ndO y = NeedOrd.none := blkU_none _ hp (by rw [← hn]; exact hs.1) _ (List.mem_map_of_mem hy)
      have hsm : ∀ a ∈ HoonSet.toList y.sure.lok, a = 1 := fun a ha =>
        (HoonSet.small_iff _).1 hs.2 a ((hl a).2 ⟨y, hy, ha⟩)
      have : sureEmpty y.sure = true := by
        unfold sureEmpty
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨ord_eq_none.1 hn0, (HoonSet.small_iff _).2 hsm⟩
      rw [hne y hy] at this; cases this
    rw [hD0]; exact hAB
  · rw [if_neg hs]
    have hD1 : D ≠ [] := by
      intro e0; subst e0
      apply hs
      unfold sureEmptyO
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hn, (HoonSet.small_iff _).2 fun a ha => by
        obtain ⟨x, hx, _⟩ := (hl a).1 ha
        exact absurd hx List.not_mem_nil⟩
    exact BlkE.soft ⟨e.o, e.way, s⟩ D c h1 hD1 hms hD hp hn hl hS hQ hAB

set_option maxHeartbeats 3200000 in
/-- **The spin of the gate of `+into` keeps the relation by blocks**: where the spin of `+into` (with `+soft-into`
at the soft labels) answers on the entries of the lazy need, the `turn` of `+laze-into` answers on the entries of
the `laze`, and the two lists of new parts, and the two of edited nouns, are related by blocks in the state
behind. -/
theorem spin_rel {sofs : LS} {ρ : Rens} {axe : Nat} {sofp : TM SoftPart} {le : List (LazeEnt LS)}
    {ze : List (LazyEnt LS)} (hB : BlkE sofs sofp ρ le ze) (h0 : axe ≠ 0) :
    ∀ (st st' : GenSf TM) (don rec : List (List (LazyEnt LS))),
      (∀ x ∈ ze, HoonMap.get st.sofp x.o = HoonMap.get sofp x.o) → LabOK st → (∀ x ∈ ze, x.o < st.g.bo) →
      ze.Pairwise (fun x y => x.o = y.o → HoonMap.get sofp x.o = Option.none) →
      spinSplit (intoEntS axe) ze st = some ((don, rec), st') →
      ∃ halves, le.mapM (fun e => (lazeIntoSure axe e.sure).map fun (ed, er) =>
          (lazeEntIf e.o e.way ed, lazeEntIf e.o e.way er)) = some halves ∧
        BlkE sofs st'.sofp ρ (halves.map Prod.fst).flatten don.flatten ∧
        BlkE sofs st'.sofp ρ (halves.map Prod.snd).flatten rec.flatten ∧
        Frm ze st st' ∧ ∀ y ∈ don.flatten ++ rec.flatten, y.o < st'.g.bo := by
  induction hB with
  | nil =>
    intro st st' don rec _ hlab _ _ hrun
    have hrun' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), st) =
        some ((don, rec), st') := hrun
    cases hrun'
    exact ⟨[], rfl, BlkE.nil, BlkE.nil, ⟨Nat.le_refl _, hlab, fun _ _ _ => rfl, fun _ _ h => h⟩,
      fun y hy => absurd hy List.not_mem_nil⟩
  | @one e x r rs h1 h2 h3 h4 h5 h6 hrest ih =>
    intro st st' don rec hag hlab hfr hnd hrun
    obtain ⟨b, c, st1, bs, cs, e1, e2, rfl, rfl⟩ := spin_cons hrun
    have hxn : HoonMap.get st.sofp x.o = Option.none := by rw [hag x List.mem_cons_self]; exact h2
    obtain ⟨sd, sr, g1, es, rfl, rfl, rfl⟩ := intoEntS_none hxn e1
    obtain ⟨_, hbo, ed, erc, _, glk, kd, kr⟩ := intoSure_ord es
    have tl := toList_ext h6
    obtain ⟨ld, lr, eL, k2, k3⟩ := lazeIntoSure_char h0 e.sure (by unfold GLk; rw [tl]; exact glk)
    obtain ⟨halves, eH, B1, B2, F, new'⟩ := ih ({ st with g := g1 }) st' bs cs
      (fun y hy => hag y (List.mem_cons_of_mem _ hy))
      (fun lb q hq => by show lb < g1.bo; rw [hbo]; exact hlab lb q hq)
      (fun y hy => by show y.o < g1.bo; rw [hbo]; exact hfr y (List.mem_cons_of_mem _ hy))
      (List.pairwise_cons.1 hnd).2 e2
    have hxlt : x.o < g1.bo := by rw [hbo]; exact hfr x List.mem_cons_self
    have hx' : HoonMap.get st'.sofp x.o = Option.none := F.non x.o hxlt hxn
    have fbo : g1.bo ≤ st'.g.bo := F.bo
    have nD : (⟨dn axe e.sure.ned, ld⟩ : SureO LS).ned = needToOrd sd.ned := by
      show dn axe e.sure.ned = _; rw [h5, ed]
    have nR : (⟨rc axe e.sure.ned, lr⟩ : SureO LS).ned = needToOrd sr.ned := by
      show rc axe e.sure.ned = _; rw [h5, erc]
    have lD : SetEq (⟨dn axe e.sure.ned, ld⟩ : SureO LS).lok sd.lok := fun y => by
      show y ∈ HoonSet.toList ld ↔ _
      rw [k2 y, kd y]; unfold DLk; rw [tl]
    have lR : SetEq (⟨rc axe e.sure.ned, lr⟩ : SureO LS).lok sr.lok := fun y => by
      show y ∈ HoonSet.toList lr ↔ _
      rw [k3 y, kr y]; unfold RLk; rw [tl]
    refine ⟨(lazeEntIf e.o e.way ⟨dn axe e.sure.ned, ld⟩, lazeEntIf e.o e.way ⟨rc axe e.sure.ned, lr⟩) :: halves,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.mapM_cons, eL, eH]; rfl
    · rw [List.map_cons, List.flatten_cons, List.flatten_cons]
      exact one_ent h1 hx' h3 h4 nD lD B1
    · rw [List.map_cons, List.flatten_cons, List.flatten_cons]
      exact one_ent h1 hx' h3 h4 nR lR B2
    · refine ⟨Nat.le_trans (Nat.le_of_eq hbo.symm) fbo, F.lab, fun lb hl hne => ?_, fun lb hl hn => ?_⟩
      · exact F.old lb (by show lb < g1.bo; rw [hbo]; exact hl) (fun y hy => hne y (List.mem_cons_of_mem _ hy))
      · exact F.non lb (by show lb < g1.bo; rw [hbo]; exact hl) hn
    · intro y hy
      rw [List.flatten_cons, List.flatten_cons] at hy
      have hent : ∀ (t : Sure LS), y ∈ entIf x.o x.way t → y.o < st'.g.bo := fun t ht => by
        unfold entIf at ht
        split at ht
        · exact absurd ht List.not_mem_nil
        · rw [List.mem_singleton.1 ht]
          exact Nat.lt_of_lt_of_le hxlt fbo
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact hent _ hy
        · exact new' y (List.mem_append_left _ hy)
      · rcases List.mem_append.1 hy with hy | hy
        · exact hent _ hy
        · exact new' y (List.mem_append_right _ hy)
  | @soft e blk c r rs h1 hne hms hall hpcs hned hlok hSe hQe hrest ih =>
    intro st st' don rec hag hlab hfr hnd hrun
    have hsoft : ∀ x ∈ blk, ∃ p, HoonMap.get st.sofp x.o = some p ∧ p.o = c := fun x hx => by
      obtain ⟨p, hp, hpo⟩ := (hall x hx).1
      exact ⟨p, by rw [hag x (List.mem_append_left _ hx)]; exact hp, hpo⟩
    obtain ⟨hnd1, hnd2, hnd3⟩ := List.pairwise_append.1 hnd
    have hdist : blk.Pairwise (fun x y => x.o ≠ y.o) := hnd1.imp_of_mem (fun {a} {b} ha hb hab e => by
      obtain ⟨p, hp, _⟩ := (hall a ha).1
      rw [hab e] at hp; cases hp)
    obtain ⟨ds, rcs, st1, don', rec', rfl, rfl, e2, F1, new1, dD, dR, gl, dl, rl, pd, pr⟩ :=
      soft_run blk rs st st' don rec hsoft hpcs hlab (fun x hx => hfr x (List.mem_append_left _ hx)) hdist hrun
    obtain ⟨halves, eH, B1, B2, F, new'⟩ := ih st1 st' don' rec'
      (fun y hy => by
        rw [F1.old y.o (hfr y (List.mem_append_right _ hy)) (fun x hx e => by
          obtain ⟨p, hp, _⟩ := (hall x hx).1
          rw [hnd3 x hx y hy e] at hp; cases hp)]
        exact hag y (List.mem_append_right _ hy))
      F1.lab (fun y hy => Nat.lt_of_lt_of_le (hfr y (List.mem_append_right _ hy)) F1.bo) hnd2 e2
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil blk hne
    have hgl : GLk axe e.sure.lok := fun a ha => by
      obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
      exact gl x hx a hax
    obtain ⟨ld, lr, eL, k2, k3⟩ := lazeIntoSure_char h0 e.sure hgl
    have hpcs' : Pieces (blk.map ndO) := hpcs
    have hned' : e.sure.ned = blkU (blk.map ndO) := hned
    obtain ⟨ib1, ib2⟩ := into_blk axe _ hpcs'
    have hnew : ∀ y ∈ ds.flatten ++ rcs.flatten,
        ((∃ p, HoonMap.get st'.sofp y.o = some p ∧ p.o = c) ∧ WayR ρ.mf e.way y.way) ∧
          sureEmpty y.sure = false ∧ y.o < st'.g.bo := fun y hy => by
      obtain ⟨w1, w2, w3, ⟨q, hq, hqo⟩, x, hx, w5⟩ := new1 y hy
      refine ⟨⟨⟨q, ?_, hqo⟩, by rw [w5]; exact (hall x hx).2⟩, w3, Nat.lt_of_lt_of_le w2 F.bo⟩
      rw [F.old y.o w2 (fun z hz e => by have := hfr z (List.mem_append_right _ hz); omega)]; exact hq
    refine ⟨(lazeEntIf e.o e.way ⟨dn axe e.sure.ned, ld⟩, lazeEntIf e.o e.way ⟨rc axe e.sure.ned, lr⟩) :: halves,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.mapM_cons, eL, eH]; rfl
    · rw [List.map_cons, List.flatten_cons, List.flatten_append]
      refine soft_ent h1 hms (fun y hy => (hnew y (List.mem_append_left _ hy)).1)
        (fun y hy => (hnew y (List.mem_append_left _ hy)).2.1) dD.1 ?_ (fun y => ?_) (lkS_dn hSe k2)
        (fun y hy => ?_) B1
      · show dn axe e.sure.ned = _
        rw [hned', ib1, dD.2.1]
      · show y ∈ HoonSet.toList ld ↔ _
        rw [k2 y, dl y]
        constructor
        · rintro ⟨a, ha, hg, hy1⟩
          obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
          exact ⟨x, hx, a, hax, hg, hy1⟩
        · rintro ⟨x, hx, a, hax, hg, hy1⟩
          exact ⟨a, (hlok a).2 ⟨x, hx, hax⟩, hg, hy1⟩
      · obtain ⟨x, hx, en, el⟩ := pd y hy
        obtain ⟨hq, hdc⟩ := hQe x hx
        refine ⟨?_, ?_⟩
        · unfold LkQs
          rcases hq with hq | hq
          · refine Or.inl (ord_eq_none.1 ?_)
            rw [hq] at en; exact en.trans (into_none axe).1
          · refine Or.inr (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
            obtain ⟨a0, ha0, _⟩ := (el a).1 ha
            rw [hq] at ha0; cases ha0
        · intro u hu w hw huw
          exact (el w).2 (dc_dn hdc ((el u).1 hu) ((k2 w).1 hw) huw)
    · rw [List.map_cons, List.flatten_cons, List.flatten_append]
      refine soft_ent h1 hms (fun y hy => (hnew y (List.mem_append_right _ hy)).1)
        (fun y hy => (hnew y (List.mem_append_right _ hy)).2.1) dR.1 ?_ (fun y => ?_) (lkS_rc h0 hSe k3)
        (fun y hy => ?_) B2
      · show rc axe e.sure.ned = _
        rw [hned', ib2, dR.2.1]
      · show y ∈ HoonSet.toList lr ↔ _
        rw [k3 y, rl y]
        constructor
        · rintro (⟨ha, hy⟩ | ⟨a, ha, hg, hy⟩)
          · exact ⟨x0, hx0, Or.inl ⟨ha, hy⟩⟩
          · obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
            exact ⟨x, hx, Or.inr ⟨a, hax, hg, hy⟩⟩
        · rintro ⟨x, hx, (h | ⟨a, hax, hg, hy⟩)⟩
          · exact Or.inl h
          · exact Or.inr ⟨a, (hlok a).2 ⟨x, hx, hax⟩, hg, hy⟩
      · refine ⟨?_, ?_⟩
        · unfold LkQs
          rcases pr y hy with h | ⟨x, hx, hn, _⟩
          · exact Or.inr h
          · exact Or.inl hn
        · intro u hu w hw huw
          rcases pr y hy with h | ⟨x, hx, _, el⟩
          · rw [h] at hu; cases hu
          · exact (el w).2 (dc_rc h0 (hQe x hx).2 ((el u).1 hu) ((k3 w).1 hw) huw)
    · refine ⟨Nat.le_trans F1.bo F.bo, F.lab, fun lb hl hne' => ?_, fun lb hl hn => ?_⟩
      · rw [F.old lb (Nat.lt_of_lt_of_le hl F1.bo) (fun y hy => hne' y (List.mem_append_right _ hy))]
        exact F1.old lb hl (fun y hy => hne' y (List.mem_append_left _ hy))
      · exact F.non lb (Nat.lt_of_lt_of_le hl F1.bo) (F1.non lb hl hn)
    · intro y hy
      rw [List.flatten_append, List.flatten_append] at hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact (hnew y (List.mem_append_left _ hy)).2.2
        · exact new' y (List.mem_append_left _ hy)
      · rcases List.mem_append.1 hy with hy | hy
        · exact (hnew y (List.mem_append_right _ hy)).2.2
        · exact new' y (List.mem_append_right _ hy)

/-- **The arm `+laze-into` against `+into` with `+soft-into`: the step law of the relation by blocks.**  Where
the body of `+into` answers on a lazy need related by blocks to a `laze`, `+laze-into` answers on the `laze`, and
the new parts are related by blocks, and the edited nouns are, in the state behind, under the same renamings.
The premises beside the relation: every soft label is below `bo-gen`, every label of an entry is, and a soft label
is the label of one entry only.  The frame `Frm` says what the step does to the labels. -/
theorem into_rel {sofs : LS} {ρ : Rens} {axe o : Nat} {l : Laze LS} {z zd zr : Lazy LS} {st st' : GenSf TM}
    (hR : RelB sofs st.sofp ρ l z) (hlab : LabOK st) (hfr : ∀ x ∈ z.ents, x.o < st.g.bo)
    (hnd : z.ents.Pairwise (fun x y => x.o = y.o → HoonMap.get st.sofp x.o = Option.none))
    (hrun : intoLoopLS axe z o st = some ((zd, zr), st')) :
    ∃ ld lr, lazeInto axe l = some (ld, lr) ∧ RelB sofs st'.sofp ρ ld zd ∧ RelB sofs st'.sofp ρ lr zr ∧
      Frm z.ents st st' ∧ ∀ y ∈ zd.ents ++ zr.ents, y.o < st'.g.bo := by
  unfold intoLoopLS at hrun
  obtain ⟨⟨sd, sr⟩, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, es, rfl⟩ := liftS_inv e1
  obtain ⟨h0, hbo, ed, erc, _, glk, kd, kr⟩ := intoSure_ord es
  have tl := toList_ext hR.lok
  obtain ⟨ld, lr, eL, k2, k3⟩ := lazeIntoSure_char h0 l.sure (by unfold GLk; rw [tl]; exact glk)
  have nD : dn axe l.sure.ned = needToOrd sd.ned := by rw [hR.ned, ed]
  have nR : rc axe l.sure.ned = needToOrd sr.ned := by rw [hR.ned, erc]
  have lD : SetEq ld sd.lok := fun y => by rw [k2 y, kd y]; unfold DLk; rw [tl]
  have lR : SetEq lr sr.lok := fun y => by rw [k3 y, kr y]; unfold RLk; rw [tl]
  have spin : ∃ don rec, spinSplit (intoEntS axe) z.ents ({ st with g := g1 }) = some ((don, rec), st') ∧
      zd = ⟨sd, don.flatten⟩ ∧ zr = ⟨sr, rec.flatten⟩ := by
    dsimp only at hrun
    by_cases he : z.ents.isEmpty = true
    · rw [if_pos he] at hrun
      have hrun' : some (((⟨sd, []⟩ : Lazy LS), (⟨sr, []⟩ : Lazy LS)), ({ st with g := g1 } : GenSf TM)) =
          some ((zd, zr), st') := hrun
      cases hrun'
      have e0 : z.ents = [] := List.isEmpty_iff.1 he
      exact ⟨[], [], by rw [e0]; rfl, rfl, rfl⟩
    · rw [if_neg he] at hrun
      obtain ⟨⟨don, rec⟩, s2, e2, hrun⟩ := bind_some hrun
      have hrun' : some (((⟨sd, don.flatten⟩ : Lazy LS), (⟨sr, rec.flatten⟩ : Lazy LS)), s2) =
          some ((zd, zr), st') := hrun
      cases hrun'
      exact ⟨don, rec, e2, rfl, rfl⟩
  obtain ⟨don, rec, e2, rfl, rfl⟩ := spin
  obtain ⟨halves, eH, B1, B2, F, new'⟩ := spin_rel hR.ents h0 ({ st with g := g1 }) st' don rec (fun _ _ => rfl)
    (fun lb q hq => by show lb < g1.bo; rw [hbo]; exact hlab lb q hq)
    (fun y hy => by show y.o < g1.bo; rw [hbo]; exact hfr y hy) hnd e2
  have fbo : g1.bo ≤ st'.g.bo := F.bo
  have eI : lazeInto axe l = some (⟨⟨dn axe l.sure.ned, ld⟩, (halves.map Prod.fst).flatten⟩,
      ⟨⟨rc axe l.sure.ned, lr⟩, (halves.map Prod.snd).flatten⟩) := by
    unfold lazeInto
    rw [eL]
    simp only [Option.bind_some]
    by_cases he : l.ents.isEmpty = true
    · have e0 : l.ents = [] := List.isEmpty_iff.1 he
      rw [e0] at eH
      have : halves = [] := by rw [List.mapM_nil] at eH; exact (Option.some.inj eH).symm
      rw [if_pos he, this]; rfl
    · rw [if_neg he, eH]; rfl
  exact ⟨_, _, eI, ⟨nD, lD, B1⟩, ⟨nR, lR, B2⟩,
    ⟨Nat.le_trans (Nat.le_of_eq hbo.symm) fbo, F.lab,
      fun lb hl hne => F.old lb (by show lb < g1.bo; rw [hbo]; exact hl) hne,
      fun lb hl hn => F.non lb (by show lb < g1.bo; rw [hbo]; exact hl) hn⟩, new'⟩

/-! ## The arm `+laze-split` against `+split` with `+soft-split`

The same walk as for `+into`: `splitNed` is `stepO true`, so the algebra is that of one step of the trap.  The spin
(`split_run`, `splitspin_rel`) and the step law (`split_rel`) are those of `+into` with the halves `hdO`, `tlO`. -/

theorem splitNed_eq (a : NeedOrd) : splitNed a = stepO true a := by cases a <;> rfl

/-- The shapes of the halves. -/
def hdO (a : NeedOrd) : NeedOrd := (stepO true a).1

def tlO (a : NeedOrd) : NeedOrd := (stepO true a).2

theorem pieces_hd {l : List NeedOrd} (h : Pieces l) : Pieces (l.map hdO) :=
  ⟨fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (stepO_pc true (h.1 x hx)).1,
    List.pairwise_map.2 (h.2.imp_of_mem (fun ha hb hab => (stepO_apart true hab).1))⟩

theorem pieces_tl {l : List NeedOrd} (h : Pieces l) : Pieces (l.map tlO) :=
  ⟨fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (stepO_pc true (h.1 x hx)).2,
    List.pairwise_map.2 (h.2.imp_of_mem (fun ha hb hab => (stepO_apart true hab).2))⟩

/-- Both halves go through the union of a block of pieces. -/
theorem split_blk : ∀ (l : List NeedOrd), Pieces l →
    hdO (blkU l) = blkU (l.map hdO) ∧ tlO (blkU l) = blkU (l.map tlO) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih h.tail
    obtain ⟨pcl, apl⟩ := blk_facts l h.tail
    have hx : Pc x := h.1 x List.mem_cons_self
    have hxl : Apart x (blkU l) := apl x (fun z hz => (List.pairwise_cons.1 h.2).1 z hz)
    have u := stepO_uni true hxl.symm pcl hx
    have e1 : hdO (uniOrd (blkU l) x) = uniOrd (hdO (blkU l)) (hdO x) := congrArg Prod.fst u
    have e2 : tlO (uniOrd (blkU l) x) = uniOrd (tlO (blkU l)) (tlO x) := congrArg Prod.snd u
    have hd := pieces_hd h
    have hr := pieces_tl h
    rw [List.map_cons] at hd hr
    rw [blkU_cons h, List.map_cons, List.map_cons, blkU_cons hd, blkU_cons hr, e1, e2, i1, i2]
    exact ⟨rfl, rfl⟩

/-- `+split-need` read on shapes, in any state. -/
theorem splitNeed_ord {ned nh nt : Need} {o : Nat} {g g' : Gen TM} (e : splitNeed ned o g = some ((nh, nt), g')) :
    needToOrd nh = hdO (needToOrd ned) ∧ needToOrd nt = tlO (needToOrd ned) ∧ g'.bo = g.bo := by
  cases ned with
  | pair p q =>
    have e' : some ((p, q), g) = some ((nh, nt), g') := e
    cases e'; exact ⟨rfl, rfl, rfl⟩
  | none =>
    have e' : some ((Need.none, Need.none), g) = some ((nh, nt), g') := e
    cases e'; exact ⟨rfl, rfl, rfl⟩
  | this r =>
    obtain ⟨rh, g1, e1, ea⟩ := bindC_some e
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (rh, g1) := e1
    cases e1'
    obtain ⟨rt, g2, e2, eb⟩ := bindC_some ea
    have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (rt, g2) := e2
    cases e2'
    obtain ⟨u, g3, e3, ec⟩ := bindC_some eb
    have ec' : some ((Need.this g.re, Need.this (g.re + 1)), g3) = some ((nh, nt), g') := ec
    cases ec'
    exact ⟨rfl, rfl, (addOps_bo e3).trans rfl⟩
  | both r h t =>
    obtain ⟨⟨r1, n1⟩, g1, e1, ea⟩ := bindC_some e
    obtain ⟨⟨r2, n2⟩, g2, e2, eb⟩ := bindC_some ea
    obtain ⟨u, g3, e3, ec⟩ := bindC_some eb
    have ec' : some ((n1, n2), g3) = some ((nh, nt), g') := ec
    cases ec'
    obtain ⟨m1, b1⟩ := mustAt_ord e1
    obtain ⟨m2, b2⟩ := mustAt_ord e2
    exact ⟨m1, m2, by rw [addOps_bo e3, b2, b1]⟩
  | lax gg r h t =>
    obtain ⟨u, g1, e1, ea⟩ := bindC_some e
    have ea' : some ((h, t), g1) = some ((nh, nt), g') := ea
    cases ea'
    exact ⟨rfl, rfl, addOps_bo e1⟩

/-- The looks of the head half, of the tail half, and no crash on the axis 0. -/
def HLk (lok : LS) (y : Nat) : Prop := ∃ a ∈ HoonSet.toList lok, 4 ≤ a ∧ cap a = 2 ∧ y = mas a

def TLk (lok : LS) (y : Nat) : Prop := ∃ a ∈ HoonSet.toList lok, 4 ≤ a ∧ cap a ≠ 2 ∧ y = mas a

def ZLk (lok : LS) : Prop := ∀ a ∈ HoonSet.toList lok, a ≠ 0

/-- `+split-sure` read on shapes (the clauses in the places of those of `intoSure_ord`). -/
theorem splitSure_ord {o : Nat} {sur sh sT : Sure LS} {g g' : Gen TM}
    (h : splitSure sur o g = some ((sh, sT), g')) :
    True ∧ g'.bo = g.bo ∧ needToOrd sh.ned = hdO (needToOrd sur.ned) ∧
      needToOrd sT.ned = tlO (needToOrd sur.ned) ∧ True ∧ ZLk sur.lok ∧
      (∀ y, y ∈ HoonSet.toList sh.lok ↔ HLk sur.lok y) ∧ (∀ y, y ∈ HoonSet.toList sT.lok ↔ TLk sur.lok y) := by
  unfold splitSure at h
  obtain ⟨⟨lh, lt⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨k1, k2, k3⟩ := splitLok_spec hl
  obtain ⟨a1, a2, a3⟩ := splitNeed_ord hs
  exact ⟨trivial, a3, a1, a2, trivial, k1, k2, k3⟩

theorem lazeSplitSure_char (s : SureO LS) (hg : ZLk s.lok) :
    ∃ lh lt, lazeSplitSure s = some (⟨hdO s.ned, lh⟩, ⟨tlO s.ned, lt⟩) ∧
      (∀ y, y ∈ HoonSet.toList lh ↔ HLk s.lok y) ∧ (∀ y, y ∈ HoonSet.toList lt ↔ TLk s.lok y) := by
  obtain ⟨lh, lt, e, _, _⟩ := splitLokS_ret s.lok (fun h => hg 0 h rfl)
  have e' : splitLok s.lok = some (lh, lt) := e
  obtain ⟨_, k2, k3⟩ := splitLok_spec e'
  refine ⟨lh, lt, ?_, k2, k3⟩
  unfold lazeSplitSure
  rw [e, splitNed_eq]; rfl

/-! ## The clauses of the looks through `+split-sure` (run thirteen) -/

theorem noneAt_hd {ned : NeedOrd} {a : Nat} (h : NoneAt ned a) (hc : cap a = 2) : NoneAt (hdO ned) (mas a) := by
  cases ned with
  | none => exact noneAt_none _
  | pair p q =>
    obtain ⟨_, hh⟩ := noneAt_pair.1 h
    rw [if_pos hc] at hh
    have e : hdO (NeedOrd.pair p q) = p := rfl
    rw [e]; exact hh
  | this => simp [NoneAt] at h
  | both l r => simp [NoneAt] at h
  | lax l r => simp [NoneAt] at h

theorem noneAt_tl {ned : NeedOrd} {a : Nat} (h : NoneAt ned a) (hc : cap a ≠ 2) : NoneAt (tlO ned) (mas a) := by
  cases ned with
  | none => exact noneAt_none _
  | pair p q =>
    obtain ⟨_, hh⟩ := noneAt_pair.1 h
    rw [if_neg hc] at hh
    have e : tlO (NeedOrd.pair p q) = q := rfl
    rw [e]; exact hh
  | this => simp [NoneAt] at h
  | both l r => simp [NoneAt] at h
  | lax l r => simp [NoneAt] at h

theorem lkS_hd {s : SureO LS} {lh : LS} (hS : LkSs s) (k : ∀ y, y ∈ HoonSet.toList lh ↔ HLk s.lok y) :
    LkSs (⟨hdO s.ned, lh⟩ : SureO LS) := by
  intro y hy
  obtain ⟨a, ha, h4, hc, e⟩ := (k y).1 hy
  rw [e]; exact ⟨ax_mas_ge2 h4, noneAt_hd (hS a ha).2 hc⟩

theorem lkS_tl {s : SureO LS} {lt : LS} (hS : LkSs s) (k : ∀ y, y ∈ HoonSet.toList lt ↔ TLk s.lok y) :
    LkSs (⟨tlO s.ned, lt⟩ : SureO LS) := by
  intro y hy
  obtain ⟨a, ha, h4, hc, e⟩ := (k y).1 hy
  rw [e]; exact ⟨ax_mas_ge2 h4, noneAt_tl (hS a ha).2 hc⟩

/-- (DC) through the looks of the head half. -/
theorem dc_hd {le lx : LS}
    (h : ∀ u ∈ HoonSet.toList lx, ∀ w ∈ HoonSet.toList le, Und u w → w ∈ HoonSet.toList lx)
    {u w : Nat} (hu : HLk lx u) (hw : HLk le w) (huw : Und u w) : HLk lx w := by
  obtain ⟨a, ha, h4, hc, eu⟩ := hu
  obtain ⟨b, hb, h4', hc', ew⟩ := hw
  obtain ⟨r, hr, e⟩ := huw
  obtain ⟨c1, c2⟩ := capmas_zpeg a (by omega) r (by omega)
  have eb : b = Hoon.pegF a r :=
    ax_inj b _ (by omega) (pegF_ge a (by omega) r (by omega)) (by rw [c1, hc, hc'])
      (by rw [c2, ← eu, ← e, ew])
  exact ⟨b, h a ha b hb ⟨r, hr, eb⟩, h4', hc', ew⟩

/-- (DC) through the looks of the tail half. -/
theorem dc_tl {le lx : LS}
    (h : ∀ u ∈ HoonSet.toList lx, ∀ w ∈ HoonSet.toList le, Und u w → w ∈ HoonSet.toList lx)
    {u w : Nat} (hu : TLk lx u) (hw : TLk le w) (huw : Und u w) : TLk lx w := by
  obtain ⟨a, ha, h4, hc, eu⟩ := hu
  obtain ⟨b, hb, h4', hc', ew⟩ := hw
  obtain ⟨r, hr, e⟩ := huw
  obtain ⟨c1, c2⟩ := capmas_zpeg a (by omega) r (by omega)
  have eb : b = Hoon.pegF a r :=
    ax_inj b _ (by omega) (pegF_ge a (by omega) r (by omega))
      (by rw [c1]; exact ⟨fun x => absurd x hc', fun x => absurd x hc⟩) (by rw [c2, ← eu, ← e, ew])
  exact ⟨b, h a ha b hb ⟨r, hr, eb⟩, h4', hc', ew⟩

/-- A run of two `+soft-make`s. -/
theorem two_made {j : Nat} {way : LazyWay} {s0 st' : GenSf TM} {d1 d2 : Nat × Nat} {s1 s2 : Sure LS}
    {b1 b2 : List (LazyEnt LS)} (m : Mk j way s0 [(d1, s1, b1), (d2, s2, b2)] st')
    (hlab0 : ∀ l q, HoonMap.get s0.sofp l = some q → l < s0.g.bo) :
    s0.g.bo ≤ st'.g.bo ∧ LabOK st' ∧ (∀ lb, lb < s0.g.bo → HoonMap.get st'.sofp lb = HoonMap.get s0.sofp lb) ∧
      (∀ y ∈ b1 ++ b2, y.way = way ∧ s0.g.bo ≤ y.o ∧ y.o < st'.g.bo ∧ sureEmpty y.sure = false ∧
        ∃ q, HoonMap.get st'.sofp y.o = some q ∧ q.o = j) ∧
      ((b1 = [] ∧ sureEmpty s1 = true) ∨ ∃ l, b1 = [⟨l, way, s1⟩]) ∧
      ((b2 = [] ∧ sureEmpty s2 = true) ∨ ∃ l, b2 = [⟨l, way, s2⟩]) := by
  obtain ⟨_, _, m3, m4, m5, m6, _⟩ := m.st hlab0
  have ne := Mk.ne m
  have h1 := m6 _ List.mem_cons_self
  have h2 := m6 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨m3, fun lb q hq => ?_, m4, fun y hy => ?_, ?_, ?_⟩
  · by_cases hl : lb < s0.g.bo
    · exact Nat.lt_of_lt_of_le hl m3
    · exact (m5 lb q (Nat.le_of_not_lt hl) hq).2.1
  · rcases List.mem_append.1 hy with hy | hy
    · rcases h1 with ⟨e, _⟩ | ⟨l, e, c1, c2, c3⟩
      · have e' : b1 = [] := e
        rw [e'] at hy; exact absurd hy List.not_mem_nil
      · have e' : b1 = [⟨l, way, s1⟩] := e
        have hn := ne _ List.mem_cons_self y hy
        rw [e'] at hy
        rw [List.mem_singleton.1 hy] at hn ⊢
        exact ⟨rfl, c1, c2, hn, _, c3, rfl⟩
    · rcases h2 with ⟨e, _⟩ | ⟨l, e, c1, c2, c3⟩
      · have e' : b2 = [] := e
        rw [e'] at hy; exact absurd hy List.not_mem_nil
      · have e' : b2 = [⟨l, way, s2⟩] := e
        have hn := ne _ (List.mem_cons_of_mem _ List.mem_cons_self) y hy
        rw [e'] at hy
        rw [List.mem_singleton.1 hy] at hn ⊢
        exact ⟨rfl, c1, c2, hn, _, c3, rfl⟩
  · rcases h1 with ⟨e, he⟩ | ⟨l, e, _⟩
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨l, e⟩
  · rcases h2 with ⟨e, he⟩ | ⟨l, e, _⟩
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨l, e⟩

/-- What `+soft-split` does with one soft entry, read on shapes (the fields of `SoftOut`). -/
structure SplitOut (x : LazyEnt LS) (c : Nat) (st st' : GenSf TM) (bd out : List (LazyEnt LS)) : Prop where
  bo : st.g.bo ≤ st'.g.bo
  lab : ∀ lb q, HoonMap.get st'.sofp lb = some q → lb < st'.g.bo
  old : ∀ lb, lb < st.g.bo → lb ≠ x.o → HoonMap.get st'.sofp lb = HoonMap.get st.sofp lb
  new : ∀ y ∈ bd ++ out, y.way = x.way ∧ st.g.bo ≤ y.o ∧ y.o < st'.g.bo ∧
    ∃ q, HoonMap.get st'.sofp y.o = some q ∧ q.o = c
  dnd : Dec (bd.map ndO) [hdO (needToOrd x.sure.ned)]
  rcd : Dec (out.map ndO) [tlO (needToOrd x.sure.ned)]
  glk : ZLk x.sure.lok
  dlk : ∀ y, (∃ e ∈ bd, y ∈ HoonSet.toList e.sure.lok) ↔ HLk x.sure.lok y
  rlk : ∀ y, (∃ e ∈ out, y ∈ HoonSet.toList e.sure.lok) ↔ TLk x.sure.lok y
  nemp : ∀ y ∈ bd ++ out, sureEmpty y.sure = false
  dpc : ∀ y ∈ bd, needToOrd y.sure.ned = hdO (needToOrd x.sure.ned) ∧
    ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ HLk x.sure.lok a
  rpc : ∀ y ∈ out, needToOrd y.sure.ned = tlO (needToOrd x.sure.ned) ∧
    ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ TLk x.sure.lok a
  nod : ∀ lb, ((bd ++ out).map (·.o)).count lb ≤ 1

/-- The entries of one made piece decompose its shape, and carry its looks but the look at the noun itself. -/
theorem piece_dec {way : LazyWay} {t : Sure LS} {b : List (LazyEnt LS)} {r : NeedOrd} (hr : needToOrd t.ned = r)
    (hp : Pc r) (hb : (b = [] ∧ sureEmpty t = true) ∨ ∃ l, b = [⟨l, way, t⟩]) :
    Dec (b.map ndO) [r] ∧ ∀ y, y ≠ 1 → ((∃ e ∈ b, y ∈ HoonSet.toList e.sure.lok) ↔ y ∈ HoonSet.toList t.lok) := by
  rcases hb with ⟨e, he⟩ | ⟨l, e⟩
  · subst e
    have hn : r = NeedOrd.none := by rw [← hr, sureEmpty_ned he]; rfl
    refine ⟨by rw [hn]; exact Dec.nil_none, fun y hy => ⟨?_, fun h => absurd (sureEmpty_lok he y h) hy⟩⟩
    rintro ⟨e, he', _⟩; exact absurd he' List.not_mem_nil
  · subst e
    refine ⟨by show Dec [needToOrd t.ned] [r]; rw [hr]; exact Dec.one hp, fun y _ => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨e, he', hy⟩
      rw [List.mem_singleton.1 he'] at hy; exact hy
    · exact ⟨_, List.mem_singleton.2 rfl, h⟩

set_option maxHeartbeats 800000 in
theorem softSplit_blk {x : LazyEnt LS} {st st' : GenSf TM} {bd out : List (LazyEnt LS)} {p : SoftPart}
    (hp : HoonMap.get st.sofp x.o = some p) (hlab : ∀ l q, HoonMap.get st.sofp l = some q → l < st.g.bo)
    (hpc : Pc (needToOrd x.sure.ned)) (h : softSplit x st = some ((bd, out), st')) :
    SplitOut x p.o st st' bd out := by
  obtain ⟨p', sh, sT, g1, hg, _, hsure, s3, emk1, emk2⟩ := softSplit_eq h
  have ep : p' = p := by rw [hp] at hg; exact (Option.some.inj hg).symm
  subst ep
  obtain ⟨_, hbo, ed, erc, _, glk, kd, kr⟩ := splitSure_ord hsure
  have mAll : Mk p'.o x.way ⟨g1, st.soft, HoonMap.del st.sofp x.o⟩
      [(descend (p'.node, p'.pre) 0, sh, bd), (descend (p'.node, p'.pre) 1, sT, out)] st' :=
    Mk.cons emk1 (Mk.cons emk2 (Mk.nil _))
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := two_made mAll (fun l q hq => by
    have hq' : HoonMap.get (HoonMap.del st.sofp x.o) l = some q := hq
    rw [HoonMap.get_del] at hq'
    split at hq'
    · cases hq'
    · show l < g1.bo
      rw [hbo]; exact hlab l q hq')
  have m1' : g1.bo ≤ st'.g.bo := m1
  have m7 := (mAll.st (fun l q hq => by
    have hq' : HoonMap.get (HoonMap.del st.sofp x.o) l = some q := hq
    rw [HoonMap.get_del] at hq'
    split at hq'
    · cases hq'
    · show l < g1.bo
      rw [hbo]; exact hlab l q hq')).2.2.2.2.2.2
  have pcs := stepO_pc true hpc
  obtain ⟨dD, lD⟩ := piece_dec ed.symm.symm pcs.1 m5
  obtain ⟨dR, lR⟩ := piece_dec erc.symm.symm pcs.2 m6
  refine ⟨by rw [← hbo]; exact m1', m2, ?_, ?_, dD, dR, glk, ?_, ?_, fun y hy => (m4 y hy).2.2.2.1, ?_, ?_, ?_⟩
  · intro lb hl hne
    have e1 : HoonMap.get st'.sofp lb = HoonMap.get (HoonMap.del st.sofp x.o) lb :=
      m3 lb (by show lb < g1.bo; rw [hbo]; exact hl)
    rw [e1, HoonMap.get_del, if_neg hne]
  · intro y hy
    obtain ⟨a1, a2, a3, _, a5⟩ := m4 y hy
    have a2' : g1.bo ≤ y.o := a2
    exact ⟨a1, by rw [← hbo]; exact a2', a3, a5⟩
  · intro y
    constructor
    · rintro ⟨e, he, hy⟩
      by_cases y1 : y = 1
      · exfalso
        rcases m5 with ⟨e0, _⟩ | ⟨l, e0⟩
        · rw [e0] at he; exact absurd he List.not_mem_nil
        · rw [e0] at he; rw [List.mem_singleton.1 he] at hy
          obtain ⟨a, _, h4, _, hm⟩ := (kd y).1 hy
          have := mas_ge2 h4; omega
      · exact (kd y).1 ((lD y y1).1 ⟨e, he, hy⟩)
    · intro hy
      obtain ⟨a, _, h4, _, hm⟩ := hy
      have y1 : y ≠ 1 := by have := mas_ge2 h4; omega
      exact (lD y y1).2 ((kd y).2 ⟨a, ‹_›, h4, ‹_›, hm⟩)
  · intro y
    constructor
    · rintro ⟨e, he, hy⟩
      by_cases y1 : y = 1
      · exfalso
        rcases m6 with ⟨e0, _⟩ | ⟨l, e0⟩
        · rw [e0] at he; exact absurd he List.not_mem_nil
        · rw [e0] at he; rw [List.mem_singleton.1 he] at hy
          obtain ⟨a, _, h4, _, hm⟩ := (kr y).1 hy
          have := mas_ge2 h4; omega
      · exact (kr y).1 ((lR y y1).1 ⟨e, he, hy⟩)
    · intro hy
      obtain ⟨a, _, h4, _, hm⟩ := hy
      have y1 : y ≠ 1 := by have := mas_ge2 h4; omega
      exact (lR y y1).2 ((kr y).2 ⟨a, ‹_›, h4, ‹_›, hm⟩)
  · intro y hy
    rcases m5 with ⟨e0, _⟩ | ⟨l, e0⟩
    · rw [e0] at hy; exact absurd hy List.not_mem_nil
    · rw [e0] at hy; rw [List.mem_singleton.1 hy]; exact ⟨ed, kd⟩
  · intro y hy
    rcases m6 with ⟨e0, _⟩ | ⟨l, e0⟩
    · rw [e0] at hy; exact absurd hy List.not_mem_nil
    · rw [e0] at hy; rw [List.mem_singleton.1 hy]; exact ⟨erc, kr⟩
  · intro lb
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at m7
    exact List.nodup_iff_count.1 m7 lb

theorem splitEntS_none {x : LazyEnt LS} {st st1 : GenSf TM} {b c : List (LazyEnt LS)}
    (hn : HoonMap.get st.sofp x.o = Option.none) (h : splitEntS x st = some ((b, c), st1)) :
    ∃ sd sr g1, splitSure x.sure x.o st.g = some ((sd, sr), g1) ∧ st1 = { st with g := g1 } ∧
      b = entIf x.o x.way sd ∧ c = entIf x.o x.way sr := by
  unfold splitEntS at h
  obtain ⟨sof, s0, e0, h⟩ := bind_some h
  have e0' : some (HoonMap.get st.sofp x.o, st) = some (sof, s0) := e0
  cases e0'
  rw [hn] at h
  have h' : liftS (splitEnt x) st = some ((b, c), st1) := h
  obtain ⟨g1, e1, rfl⟩ := liftS_inv h'
  unfold splitEnt at e1
  obtain ⟨⟨sd, sr⟩, g2, e2, e3⟩ := bindC_some e1
  have e3' : some ((entIf x.o x.way sd, entIf x.o x.way sr), g2) = some ((b, c), g1) := e3
  cases e3'
  exact ⟨sd, sr, _, e2, rfl, rfl, rfl⟩

theorem splitEntS_some {x : LazyEnt LS} {st st1 : GenSf TM}
    {r : List (LazyEnt LS) × List (LazyEnt LS)} {p : SoftPart} (hp : HoonMap.get st.sofp x.o = some p)
    (h : splitEntS x st = some (r, st1)) : softSplit x st = some (r, st1) := by
  unfold splitEntS at h
  obtain ⟨sof, s0, e0, h⟩ := bind_some h
  have e0' : some (HoonMap.get st.sofp x.o, st) = some (sof, s0) := e0
  cases e0'
  rw [hp] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **A block of soft entries of one call under the gate of `+split`**: the entries made decompose the halves of
the pieces of the block, are new labels of the call, and the looks are those of the entries of the block. -/
theorem split_run {c : Nat} : ∀ (blk rs : List (LazyEnt LS)) (st st' : GenSf TM)
    (don rec : List (List (LazyEnt LS))),
    (∀ x ∈ blk, ∃ p, HoonMap.get st.sofp x.o = some p ∧ p.o = c) → Pieces (blk.map ndO) → LabOK st →
    (∀ x ∈ blk, x.o < st.g.bo) → blk.Pairwise (fun x y => x.o ≠ y.o) →
    spinSplit splitEntS (blk ++ rs) st = some ((don, rec), st') →
    ∃ ds rcs st1 don' rec', don = ds ++ don' ∧ rec = rcs ++ rec' ∧
      spinSplit splitEntS rs st1 = some ((don', rec'), st') ∧ Frm blk st st1 ∧
      (∀ y ∈ ds.flatten ++ rcs.flatten, st.g.bo ≤ y.o ∧ y.o < st1.g.bo ∧ sureEmpty y.sure = false ∧
        (∃ q, HoonMap.get st1.sofp y.o = some q ∧ q.o = c) ∧ ∃ x ∈ blk, y.way = x.way) ∧
      Dec (ds.flatten.map ndO) ((blk.map ndO).map hdO) ∧
      Dec (rcs.flatten.map ndO) ((blk.map ndO).map tlO) ∧
      (∀ x ∈ blk, ZLk x.sure.lok) ∧
      (∀ y, (∃ e ∈ ds.flatten, y ∈ HoonSet.toList e.sure.lok) ↔ ∃ x ∈ blk, HLk x.sure.lok y) ∧
      (∀ y, (∃ e ∈ rcs.flatten, y ∈ HoonSet.toList e.sure.lok) ↔ ∃ x ∈ blk, TLk x.sure.lok y) ∧
      (∀ y ∈ ds.flatten, ∃ x ∈ blk, needToOrd y.sure.ned = hdO (needToOrd x.sure.ned) ∧
        ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ HLk x.sure.lok a) ∧
      (∀ y ∈ rcs.flatten, ∃ x ∈ blk, needToOrd y.sure.ned = tlO (needToOrd x.sure.ned) ∧
        ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ TLk x.sure.lok a) := by
  intro blk
  induction blk with
  | nil =>
    intro rs st st' don rec _ _ hlab _ _ hrun
    refine ⟨[], [], st, don, rec, rfl, rfl, hrun, ⟨Nat.le_refl _, hlab, fun _ _ _ => rfl, fun _ _ h => h⟩,
      fun y hy => absurd hy List.not_mem_nil, Dec.nil, Dec.nil, fun x hx => absurd hx List.not_mem_nil, ?_, ?_,
      fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
    · intro y; constructor
      · rintro ⟨e, he, _⟩; exact absurd he List.not_mem_nil
      · rintro ⟨x, hx, _⟩; exact absurd hx List.not_mem_nil
    · intro y; constructor
      · rintro ⟨e, he, _⟩; exact absurd he List.not_mem_nil
      · rintro ⟨x, hx, _⟩; exact absurd hx List.not_mem_nil
  | cons x blk ih =>
    intro rs st st' don rec hsoft hpcs hlab hfr hnd hrun
    obtain ⟨b, c', st1, bs, cs, e1, e2, rfl, rfl⟩ := spin_cons hrun
    obtain ⟨p, hp, hpo⟩ := hsoft x List.mem_cons_self
    have hpx : Pc (needToOrd x.sure.ned) := hpcs.1 (ndO x) (List.mem_map_of_mem List.mem_cons_self)
    have SO := softSplit_blk hp hlab hpx (splitEntS_some hp e1)
    rw [hpo] at SO
    have hx_ne : ∀ y ∈ blk, x.o ≠ y.o := (List.pairwise_cons.1 hnd).1
    obtain ⟨ds, rcs, st2, don', rec', rfl, rfl, e3, F, new', dD, dR, gl, dl, rl, pd, pr⟩ := ih rs st1 st' bs cs
      (fun y hy => by
        obtain ⟨q, hq, hqo⟩ := hsoft y (List.mem_cons_of_mem _ hy)
        exact ⟨q, by rw [SO.old y.o (hfr y (List.mem_cons_of_mem _ hy)) (fun e => hx_ne y hy e.symm)]; exact hq, hqo⟩)
      hpcs.tail SO.lab (fun y hy => Nat.lt_of_lt_of_le (hfr y (List.mem_cons_of_mem _ hy)) SO.bo)
      (List.pairwise_cons.1 hnd).2 e2
    refine ⟨b :: ds, c' :: rcs, st2, don', rec', rfl, rfl, e3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Nat.le_trans SO.bo F.bo, F.lab, fun lb hl hne => ?_, fun lb hl hn => ?_⟩
      · rw [F.old lb (Nat.lt_of_lt_of_le hl SO.bo) (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
        exact SO.old lb hl (fun e => hne x List.mem_cons_self e.symm)
      · apply F.non lb (Nat.lt_of_lt_of_le hl SO.bo)
        rw [SO.old lb hl (fun e => by rw [e, hp] at hn; cases hn)]; exact hn
    · intro y hy
      have hy' : y ∈ b ++ c' ∨ y ∈ ds.flatten ++ rcs.flatten := by
        rw [List.flatten_cons, List.flatten_cons] at hy
        rcases List.mem_append.1 hy with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · exact Or.inr (List.mem_append_left _ h)
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl (List.mem_append_right _ h)
          · exact Or.inr (List.mem_append_right _ h)
      rcases hy' with hy' | hy'
      · obtain ⟨w1, w2, w3, q, hq, hqo⟩ := SO.new y hy'
        refine ⟨w2, Nat.lt_of_lt_of_le w3 F.bo, SO.nemp y hy', ⟨q, ?_, hqo⟩, x, List.mem_cons_self, w1⟩
        rw [F.old y.o w3 (fun z hz e => by have := hfr z (List.mem_cons_of_mem _ hz); omega)]; exact hq
      · obtain ⟨w2, w3, w4, w5, z, hz, w6⟩ := new' y hy'
        exact ⟨Nat.le_trans SO.bo w2, w3, w4, w5, z, List.mem_cons_of_mem _ hz, w6⟩
    · have := Dec.app SO.dnd dD (pieces_hd hpcs)
      rw [List.flatten_cons, List.map_append]
      exact this
    · have := Dec.app SO.rcd dR (pieces_tl hpcs)
      rw [List.flatten_cons, List.map_append]
      exact this
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact SO.glk
      · exact gl z hz
    · intro y
      rw [List.flatten_cons]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.1 he with he | he
        · exact ⟨x, List.mem_cons_self, (SO.dlk y).1 ⟨e, he, hy⟩⟩
        · obtain ⟨z, hz, hd⟩ := (dl y).1 ⟨e, he, hy⟩
          exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩
      · rintro ⟨z, hz, hd⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨e, he, hy⟩ := (SO.dlk y).2 hd
          exact ⟨e, List.mem_append_left _ he, hy⟩
        · obtain ⟨e, he, hy⟩ := (dl y).2 ⟨z, hz, hd⟩
          exact ⟨e, List.mem_append_right _ he, hy⟩
    · intro y
      rw [List.flatten_cons]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.1 he with he | he
        · exact ⟨x, List.mem_cons_self, (SO.rlk y).1 ⟨e, he, hy⟩⟩
        · obtain ⟨z, hz, hd⟩ := (rl y).1 ⟨e, he, hy⟩
          exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩
      · rintro ⟨z, hz, hd⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨e, he, hy⟩ := (SO.rlk y).2 hd
          exact ⟨e, List.mem_append_left _ he, hy⟩
        · obtain ⟨e, he, hy⟩ := (rl y).2 ⟨z, hz, hd⟩
          exact ⟨e, List.mem_append_right _ he, hy⟩
    · intro y hy
      rw [List.flatten_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨x, List.mem_cons_self, SO.dpc y hy⟩
      · obtain ⟨z, hz, hd⟩ := pd y hy
        exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩
    · intro y hy
      rw [List.flatten_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨x, List.mem_cons_self, SO.rpc y hy⟩
      · obtain ⟨z, hz, hd⟩ := pr y hy
        exact ⟨z, List.mem_cons_of_mem _ hz, hd⟩

set_option maxHeartbeats 3200000 in
/-- **The spin of the gate of `+split` keeps the relation by blocks**: where the spin of `+split` (with `+soft-split`
at the soft labels) answers on the entries of the lazy need, the `turn` of `+laze-split` answers on the entries of
the `laze`, and the two lists of head halves, and the two of tail halves, are related by blocks in the state
behind. -/
theorem splitspin_rel {sofs : LS} {ρ : Rens} {sofp : TM SoftPart} {le : List (LazeEnt LS)}
    {ze : List (LazyEnt LS)} (hB : BlkE sofs sofp ρ le ze) :
    ∀ (st st' : GenSf TM) (don rec : List (List (LazyEnt LS))),
      (∀ x ∈ ze, HoonMap.get st.sofp x.o = HoonMap.get sofp x.o) → LabOK st → (∀ x ∈ ze, x.o < st.g.bo) →
      ze.Pairwise (fun x y => x.o = y.o → HoonMap.get sofp x.o = Option.none) →
      spinSplit splitEntS ze st = some ((don, rec), st') →
      ∃ halves, le.mapM (fun e => (lazeSplitSure e.sure).map fun (ed, er) =>
          (lazeEntIf e.o e.way ed, lazeEntIf e.o e.way er)) = some halves ∧
        BlkE sofs st'.sofp ρ (halves.map Prod.fst).flatten don.flatten ∧
        BlkE sofs st'.sofp ρ (halves.map Prod.snd).flatten rec.flatten ∧
        Frm ze st st' ∧ ∀ y ∈ don.flatten ++ rec.flatten, y.o < st'.g.bo := by
  induction hB with
  | nil =>
    intro st st' don rec _ hlab _ _ hrun
    have hrun' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), st) =
        some ((don, rec), st') := hrun
    cases hrun'
    exact ⟨[], rfl, BlkE.nil, BlkE.nil, ⟨Nat.le_refl _, hlab, fun _ _ _ => rfl, fun _ _ h => h⟩,
      fun y hy => absurd hy List.not_mem_nil⟩
  | @one e x r rs h1 h2 h3 h4 h5 h6 hrest ih =>
    intro st st' don rec hag hlab hfr hnd hrun
    obtain ⟨b, c, st1, bs, cs, e1, e2, rfl, rfl⟩ := spin_cons hrun
    have hxn : HoonMap.get st.sofp x.o = Option.none := by rw [hag x List.mem_cons_self]; exact h2
    obtain ⟨sd, sr, g1, es, rfl, rfl, rfl⟩ := splitEntS_none hxn e1
    obtain ⟨_, hbo, ed, erc, _, glk, kd, kr⟩ := splitSure_ord es
    have tl := toList_ext h6
    obtain ⟨ld, lr, eL, k2, k3⟩ := lazeSplitSure_char e.sure (by unfold ZLk; rw [tl]; exact glk)
    obtain ⟨halves, eH, B1, B2, F, new'⟩ := ih ({ st with g := g1 }) st' bs cs
      (fun y hy => hag y (List.mem_cons_of_mem _ hy))
      (fun lb q hq => by show lb < g1.bo; rw [hbo]; exact hlab lb q hq)
      (fun y hy => by show y.o < g1.bo; rw [hbo]; exact hfr y (List.mem_cons_of_mem _ hy))
      (List.pairwise_cons.1 hnd).2 e2
    have hxlt : x.o < g1.bo := by rw [hbo]; exact hfr x List.mem_cons_self
    have hx' : HoonMap.get st'.sofp x.o = Option.none := F.non x.o hxlt hxn
    have fbo : g1.bo ≤ st'.g.bo := F.bo
    have nD : (⟨hdO e.sure.ned, ld⟩ : SureO LS).ned = needToOrd sd.ned := by
      show hdO e.sure.ned = _; rw [h5, ed]
    have nR : (⟨tlO e.sure.ned, lr⟩ : SureO LS).ned = needToOrd sr.ned := by
      show tlO e.sure.ned = _; rw [h5, erc]
    have lD : SetEq (⟨hdO e.sure.ned, ld⟩ : SureO LS).lok sd.lok := fun y => by
      show y ∈ HoonSet.toList ld ↔ _
      rw [k2 y, kd y]; unfold HLk; rw [tl]
    have lR : SetEq (⟨tlO e.sure.ned, lr⟩ : SureO LS).lok sr.lok := fun y => by
      show y ∈ HoonSet.toList lr ↔ _
      rw [k3 y, kr y]; unfold TLk; rw [tl]
    refine ⟨(lazeEntIf e.o e.way ⟨hdO e.sure.ned, ld⟩, lazeEntIf e.o e.way ⟨tlO e.sure.ned, lr⟩) :: halves,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.mapM_cons, eL, eH]; rfl
    · rw [List.map_cons, List.flatten_cons, List.flatten_cons]
      exact one_ent h1 hx' h3 h4 nD lD B1
    · rw [List.map_cons, List.flatten_cons, List.flatten_cons]
      exact one_ent h1 hx' h3 h4 nR lR B2
    · refine ⟨Nat.le_trans (Nat.le_of_eq hbo.symm) fbo, F.lab, fun lb hl hne => ?_, fun lb hl hn => ?_⟩
      · exact F.old lb (by show lb < g1.bo; rw [hbo]; exact hl) (fun y hy => hne y (List.mem_cons_of_mem _ hy))
      · exact F.non lb (by show lb < g1.bo; rw [hbo]; exact hl) hn
    · intro y hy
      rw [List.flatten_cons, List.flatten_cons] at hy
      have hent : ∀ (t : Sure LS), y ∈ entIf x.o x.way t → y.o < st'.g.bo := fun t ht => by
        unfold entIf at ht
        split at ht
        · exact absurd ht List.not_mem_nil
        · rw [List.mem_singleton.1 ht]
          exact Nat.lt_of_lt_of_le hxlt fbo
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact hent _ hy
        · exact new' y (List.mem_append_left _ hy)
      · rcases List.mem_append.1 hy with hy | hy
        · exact hent _ hy
        · exact new' y (List.mem_append_right _ hy)
  | @soft e blk c r rs h1 hne hms hall hpcs hned hlok hSe hQe hrest ih =>
    intro st st' don rec hag hlab hfr hnd hrun
    have hsoft : ∀ x ∈ blk, ∃ p, HoonMap.get st.sofp x.o = some p ∧ p.o = c := fun x hx => by
      obtain ⟨p, hp, hpo⟩ := (hall x hx).1
      exact ⟨p, by rw [hag x (List.mem_append_left _ hx)]; exact hp, hpo⟩
    obtain ⟨hnd1, hnd2, hnd3⟩ := List.pairwise_append.1 hnd
    have hdist : blk.Pairwise (fun x y => x.o ≠ y.o) := hnd1.imp_of_mem (fun {a} {b} ha hb hab e => by
      obtain ⟨p, hp, _⟩ := (hall a ha).1
      rw [hab e] at hp; cases hp)
    obtain ⟨ds, rcs, st1, don', rec', rfl, rfl, e2, F1, new1, dD, dR, gl, dl, rl, pd, pr⟩ :=
      split_run blk rs st st' don rec hsoft hpcs hlab (fun x hx => hfr x (List.mem_append_left _ hx)) hdist hrun
    obtain ⟨halves, eH, B1, B2, F, new'⟩ := ih st1 st' don' rec'
      (fun y hy => by
        rw [F1.old y.o (hfr y (List.mem_append_right _ hy)) (fun x hx e => by
          obtain ⟨p, hp, _⟩ := (hall x hx).1
          rw [hnd3 x hx y hy e] at hp; cases hp)]
        exact hag y (List.mem_append_right _ hy))
      F1.lab (fun y hy => Nat.lt_of_lt_of_le (hfr y (List.mem_append_right _ hy)) F1.bo) hnd2 e2
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil blk hne
    have hgl : ZLk e.sure.lok := fun a ha => by
      obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
      exact gl x hx a hax
    obtain ⟨ld, lr, eL, k2, k3⟩ := lazeSplitSure_char e.sure hgl
    have hpcs' : Pieces (blk.map ndO) := hpcs
    have hned' : e.sure.ned = blkU (blk.map ndO) := hned
    obtain ⟨ib1, ib2⟩ := split_blk _ hpcs'
    have hnew : ∀ y ∈ ds.flatten ++ rcs.flatten,
        ((∃ p, HoonMap.get st'.sofp y.o = some p ∧ p.o = c) ∧ WayR ρ.mf e.way y.way) ∧
          sureEmpty y.sure = false ∧ y.o < st'.g.bo := fun y hy => by
      obtain ⟨w1, w2, w3, ⟨q, hq, hqo⟩, x, hx, w5⟩ := new1 y hy
      refine ⟨⟨⟨q, ?_, hqo⟩, by rw [w5]; exact (hall x hx).2⟩, w3, Nat.lt_of_lt_of_le w2 F.bo⟩
      rw [F.old y.o w2 (fun z hz e => by have := hfr z (List.mem_append_right _ hz); omega)]; exact hq
    refine ⟨(lazeEntIf e.o e.way ⟨hdO e.sure.ned, ld⟩, lazeEntIf e.o e.way ⟨tlO e.sure.ned, lr⟩) :: halves,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.mapM_cons, eL, eH]; rfl
    · rw [List.map_cons, List.flatten_cons, List.flatten_append]
      refine soft_ent h1 hms (fun y hy => (hnew y (List.mem_append_left _ hy)).1)
        (fun y hy => (hnew y (List.mem_append_left _ hy)).2.1) dD.1 ?_ (fun y => ?_) (lkS_hd hSe k2)
        (fun y hy => ?_) B1
      · show hdO e.sure.ned = _
        rw [hned', ib1, dD.2.1]
      · show y ∈ HoonSet.toList ld ↔ _
        rw [k2 y, dl y]
        constructor
        · rintro ⟨a, ha, hg, hy1⟩
          obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
          exact ⟨x, hx, a, hax, hg, hy1⟩
        · rintro ⟨x, hx, a, hax, hg, hy1⟩
          exact ⟨a, (hlok a).2 ⟨x, hx, hax⟩, hg, hy1⟩
      · obtain ⟨x, hx, en, el⟩ := pd y hy
        obtain ⟨hq, hdc⟩ := hQe x hx
        refine ⟨?_, ?_⟩
        · unfold LkQs
          rcases hq with hq | hq
          · refine Or.inl (ord_eq_none.1 ?_)
            rw [hq] at en; exact en
          · refine Or.inr (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
            obtain ⟨a0, ha0, _⟩ := (el a).1 ha
            rw [hq] at ha0; cases ha0
        · intro u hu w hw huw
          exact (el w).2 (dc_hd hdc ((el u).1 hu) ((k2 w).1 hw) huw)
    · rw [List.map_cons, List.flatten_cons, List.flatten_append]
      refine soft_ent h1 hms (fun y hy => (hnew y (List.mem_append_right _ hy)).1)
        (fun y hy => (hnew y (List.mem_append_right _ hy)).2.1) dR.1 ?_ (fun y => ?_) (lkS_tl hSe k3)
        (fun y hy => ?_) B2
      · show tlO e.sure.ned = _
        rw [hned', ib2, dR.2.1]
      · show y ∈ HoonSet.toList lr ↔ _
        rw [k3 y, rl y]
        constructor
        · rintro ⟨a, ha, hg, hy1⟩
          obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
          exact ⟨x, hx, a, hax, hg, hy1⟩
        · rintro ⟨x, hx, a, hax, hg, hy1⟩
          exact ⟨a, (hlok a).2 ⟨x, hx, hax⟩, hg, hy1⟩
      · obtain ⟨x, hx, en, el⟩ := pr y hy
        obtain ⟨hq, hdc⟩ := hQe x hx
        refine ⟨?_, ?_⟩
        · unfold LkQs
          rcases hq with hq | hq
          · refine Or.inl (ord_eq_none.1 ?_)
            rw [hq] at en; exact en
          · refine Or.inr (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
            obtain ⟨a0, ha0, _⟩ := (el a).1 ha
            rw [hq] at ha0; cases ha0
        · intro u hu w hw huw
          exact (el w).2 (dc_tl hdc ((el u).1 hu) ((k3 w).1 hw) huw)
    · refine ⟨Nat.le_trans F1.bo F.bo, F.lab, fun lb hl hne' => ?_, fun lb hl hn => ?_⟩
      · rw [F.old lb (Nat.lt_of_lt_of_le hl F1.bo) (fun y hy => hne' y (List.mem_append_right _ hy))]
        exact F1.old lb hl (fun y hy => hne' y (List.mem_append_left _ hy))
      · exact F.non lb (Nat.lt_of_lt_of_le hl F1.bo) (F1.non lb hl hn)
    · intro y hy
      rw [List.flatten_append, List.flatten_append] at hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact (hnew y (List.mem_append_left _ hy)).2.2
        · exact new' y (List.mem_append_left _ hy)
      · rcases List.mem_append.1 hy with hy | hy
        · exact (hnew y (List.mem_append_right _ hy)).2.2
        · exact new' y (List.mem_append_right _ hy)

/-- **The arm `+laze-split` against `+split` with `+soft-split`: the step law of the relation by blocks.**  Where
the body of `+split` answers on a lazy need related by blocks to a `laze`, `+laze-split` answers on the `laze`, and
the head halves are related by blocks, and the tail halves are, in the state behind, under the same renamings.
The premises beside the relation: every soft label is below `bo-gen`, every label of an entry is, and a soft label
is the label of one entry only.  The frame `Frm` says what the step does to the labels. -/
theorem split_rel {sofs : LS} {ρ : Rens} {o : Nat} {l : Laze LS} {z zd zr : Lazy LS} {st st' : GenSf TM}
    (hR : RelB sofs st.sofp ρ l z) (hlab : LabOK st) (hfr : ∀ x ∈ z.ents, x.o < st.g.bo)
    (hnd : z.ents.Pairwise (fun x y => x.o = y.o → HoonMap.get st.sofp x.o = Option.none))
    (hrun : splitLoopS z o st = some ((zd, zr), st')) :
    ∃ ld lr, lazeSplit l = some (ld, lr) ∧ RelB sofs st'.sofp ρ ld zd ∧ RelB sofs st'.sofp ρ lr zr ∧
      Frm z.ents st st' ∧ ∀ y ∈ zd.ents ++ zr.ents, y.o < st'.g.bo := by
  unfold splitLoopS at hrun
  obtain ⟨⟨sd, sr⟩, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, es, rfl⟩ := liftS_inv e1
  obtain ⟨h0, hbo, ed, erc, _, glk, kd, kr⟩ := splitSure_ord es
  have tl := toList_ext hR.lok
  obtain ⟨ld, lr, eL, k2, k3⟩ := lazeSplitSure_char l.sure (by unfold ZLk; rw [tl]; exact glk)
  have nD : hdO l.sure.ned = needToOrd sd.ned := by rw [hR.ned, ed]
  have nR : tlO l.sure.ned = needToOrd sr.ned := by rw [hR.ned, erc]
  have lD : SetEq ld sd.lok := fun y => by rw [k2 y, kd y]; unfold HLk; rw [tl]
  have lR : SetEq lr sr.lok := fun y => by rw [k3 y, kr y]; unfold TLk; rw [tl]
  have spin : ∃ don rec, spinSplit splitEntS z.ents ({ st with g := g1 }) = some ((don, rec), st') ∧
      zd = ⟨sd, don.flatten⟩ ∧ zr = ⟨sr, rec.flatten⟩ := by
    dsimp only at hrun
    by_cases he : z.ents.isEmpty = true
    · rw [if_pos he] at hrun
      have hrun' : some (((⟨sd, []⟩ : Lazy LS), (⟨sr, []⟩ : Lazy LS)), ({ st with g := g1 } : GenSf TM)) =
          some ((zd, zr), st') := hrun
      cases hrun'
      have e0 : z.ents = [] := List.isEmpty_iff.1 he
      exact ⟨[], [], by rw [e0]; rfl, rfl, rfl⟩
    · rw [if_neg he] at hrun
      obtain ⟨⟨don, rec⟩, s2, e2, hrun⟩ := bind_some hrun
      have hrun' : some (((⟨sd, don.flatten⟩ : Lazy LS), (⟨sr, rec.flatten⟩ : Lazy LS)), s2) =
          some ((zd, zr), st') := hrun
      cases hrun'
      exact ⟨don, rec, e2, rfl, rfl⟩
  obtain ⟨don, rec, e2, rfl, rfl⟩ := spin
  obtain ⟨halves, eH, B1, B2, F, new'⟩ := splitspin_rel hR.ents ({ st with g := g1 }) st' don rec (fun _ _ => rfl)
    (fun lb q hq => by show lb < g1.bo; rw [hbo]; exact hlab lb q hq)
    (fun y hy => by show y.o < g1.bo; rw [hbo]; exact hfr y hy) hnd e2
  have fbo : g1.bo ≤ st'.g.bo := F.bo
  have eI : lazeSplit l = some (⟨⟨hdO l.sure.ned, ld⟩, (halves.map Prod.fst).flatten⟩,
      ⟨⟨tlO l.sure.ned, lr⟩, (halves.map Prod.snd).flatten⟩) := by
    unfold lazeSplit
    rw [eL]
    simp only [Option.bind_some]
    by_cases he : l.ents.isEmpty = true
    · have e0 : l.ents = [] := List.isEmpty_iff.1 he
      rw [e0] at eH
      have : halves = [] := by rw [List.mapM_nil] at eH; exact (Option.some.inj eH).symm
      rw [if_pos he, this]; rfl
    · rw [if_neg he, eH]; rfl
  exact ⟨_, _, eI, ⟨nD, lD, B1⟩, ⟨nR, lR, B2⟩,
    ⟨Nat.le_trans (Nat.le_of_eq hbo.symm) fbo, F.lab,
      fun lb hl hne => F.old lb (by show lb < g1.bo; rw [hbo]; exact hl) hne,
      fun lb hl hn => F.non lb (by show lb < g1.bo; rw [hbo]; exact hl) hn⟩, new'⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms intoNed_eq
open Formalization.SkaModel.RunSpec.Drv in
#print axioms into_blk
open Formalization.SkaModel.RunSpec.Drv in
#print axioms apart_sub
open Formalization.SkaModel.RunSpec.Drv in
#print axioms emb_pair
open Formalization.SkaModel.RunSpec.Drv in
#print axioms softInto_blk
open Formalization.SkaModel.RunSpec.Drv in
#print axioms into_rel
open Formalization.SkaModel.RunSpec.Drv in
#print axioms split_rel
