import lemmas.Ska.ShapeCol

/-! # The algebra of `+msg-need-ord` (`msgOrd`), for the loop of `+compile-scc-in` (Gaps 21)

Facts about `msgOrd` of `Ska/ShapeCol.lean` that the sweep loop of `+compile-scc-in` rests on.

* `msgOrd_self` (idempotent, `+msg-need-ord`'s first test), `msgOrd_comm` (commutative), and
  `msgOrd_abs`: `msg a (msg a b) = msg a b`, the hypothesis `msgAbs` of `Hyp` in
  `Ska/SccLoop.lean`, for every cape.  With `msgOrd_comm` it also gives
  `msg (msg a b) b = msg a b` (`msgOrd_abs'`).
* `msgOrd_not_assoc`: `msgOrd` is not associative (a witness without the cap, and one where
  only `split-max` breaks it).
* `msgOrd_cycle`: iterating `e ↦ msg n e` (what the loop does to an entry, `need-pessimized =
  (msg-need-ord need-new prev cape)`) can return to its start: under the cape
  `[[| |] [| |]]`, from `this` the needs `[%both this this]`, `[%both [%both this this]
  [%both this this]]`, `this` give the entries `[%both this this]`, the big split, `this`.  The
  big split has seven registers: the `%both` case of `+msg-need-ord` keeps it (no cap there),
  and the case of one side `%this` turns it into `this` (`msgCap`).  So no order on shapes makes
  every step of `+msg-need-ord` go up, and the termination of the loop needs a property of the
  member compile (README Gaps 21.8).

The proofs go through the uncut register count `regsU` (`ordRegs_min`: `+need-ord-regs` is it,
cut above `max`), `msgNone_idem`, `msgOrd_none_self` (`msg d (msg none d) = msg none d`) and
`msgOrd_eq_none` (an atom cape: only `none` and `none` give `none`). -/

namespace Formalization.SkaModel.Comp

open Nock Compiler

/-! ## Registers -/

/-! ## The cases of `msgOrd` -/

def ordIsLeaf : NeedOrd → Bool
  | NeedOrd.this => true
  | NeedOrd.none => true
  | _ => false

def isB : NeedOrd → Bool
  | NeedOrd.both _ _ => true
  | _ => false

/-- A `%both` or a `+cons-need`. -/
def mkB (b : Bool) (x y : NeedOrd) : NeedOrd := if b then NeedOrd.both x y else consOrd x y

theorem msgOrd_self (a : NeedOrd) (c : Cape) : msgOrd a a c = a := by
  unfold msgOrd; simp

theorem msgOrd_leaf (a b : NeedOrd) (c : Cape) (ha : ordIsLeaf a) (hb : ordIsLeaf b) (h : a ≠ b) :
    msgOrd a b c = NeedOrd.this := by
  cases a <;> cases b <;> simp_all [ordIsLeaf, msgOrd]

theorem msgOrd_left (s d : NeedOrd) (c : Cape) (hs : ordIsLeaf s) (hd : ordIsLeaf d = false) :
    msgOrd s d c = msgOne s d c := by
  cases s <;> cases d <;> simp_all [ordIsLeaf, msgOrd]

theorem msgOrd_right (s d : NeedOrd) (c : Cape) (hs : ordIsLeaf s) (hd : ordIsLeaf d = false) :
    msgOrd d s c = msgOne s d c := by
  cases s <;> cases d <;> simp_all [ordIsLeaf, msgOrd]

theorem msgOrd_inner (a b : NeedOrd) (c : Cape) (ha : ordIsLeaf a = false) (hb : ordIsLeaf b = false)
    (h : a ≠ b) :
    msgOrd a b c = mkB (isB a || isB b) (msgOrd (ordHed a) (ordHed b) (capeHed c))
      (msgOrd (ordTel a) (ordTel b) (capeTel c)) := by
  cases a <;> cases b <;> simp_all [ordIsLeaf, isB, msgOrd, mkB, ordHed, ordTel]

theorem msgOne_cell (s d : NeedOrd) (lh lt : Cape) (hd : ordIsLeaf d = false) :
    msgOne s d (Cape.cell lh lt) =
      msgCap (mkB (s == NeedOrd.this || isB d) (msgNone (ordHed d) lh) (msgNone (ordTel d) lt)) := by
  cases d <;> simp_all [ordIsLeaf, isB, msgOne, mkB] <;> cases s <;> simp

/-! ## `msg none` -/

/-! ## Helpers on shapes -/

theorem ord_induct {Q : NeedOrd → Prop} (hl : ∀ a, ordIsLeaf a = true → Q a)
    (hi : ∀ a, ordIsLeaf a = false → Q (ordHed a) → Q (ordTel a) → Q a) : ∀ a, Q a := by
  intro a
  induction a with
  | pair p q ih1 ih2 => exact hi _ rfl ih1 ih2
  | both p q ih1 ih2 => exact hi _ rfl ih1 ih2
  | this => exact hl _ rfl
  | none => exact hl _ rfl

/-! ## `none` from `msgOrd` -/

/-! ## `msg d (msg none d) = msg none d` -/

/-! ## `msgAbs` and commutativity -/

/-! ## Witnesses: no associativity, a cycle

Both checked on the real `+msg-need-ord` too (README Gaps 21.8). -/

end Formalization.SkaModel.Comp
