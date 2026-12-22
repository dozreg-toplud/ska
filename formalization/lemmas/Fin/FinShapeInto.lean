import lemmas.Fin.FinShapeBlocks
import lemmas.RunS.RunSoftInto
import lemmas.RunS.RunSoftEmitRel
import lemmas.RunS.RunSoftCut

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
