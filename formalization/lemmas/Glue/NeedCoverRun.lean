import lemmas.Glue.NeedCoverLaze
import lemmas.Glue.NeedCoverDrop

/-! # The claim of the induction over `runShape`, and `NeedCoverImp` from it (track SR5, README Gaps 38)

* **`GoalHolds g p q`**: what a goal of `+run-shape` asks of two products (`%done`: one noun; `%pick`:
  one noun or two cells; `[%next l]`: `LzHolds l`).  **`GoalRel g`**: two results of `+mink`, both none,
  two products the goal relates, or one and the same other tone.
* **`ShapeOK lib env P f nm n`** (THE CLAIM, kind C, open): at fuel `n`, every run of `+run-shape` on the
  nomm `nm` (any goal, any start) gives a laze such that `+mink` on `f`, on two subjects of `P` that the
  laze holds of, gives two results that the goal relates.  The induction proves it for every
  annotated formula at every fuel, one fuel at a time (a subformula and a call run one level down).
* **`needCoverImp_of_shapeOK`**: `ShapeOK` at the top (`P` the sock, the impure environment) and a
  normal cape give `NeedCoverImp` (the top bridge `lzHolds_of_may`, `%done` asks one noun);
  **`rebuildMink_of_shapeOK`**: F2 at the pessimized need of a drop-free run.
* Cases done: **`shapeOK_n1`** (a literal), **`shapeOK_n0_zero`** (`[0 0]`, a crash).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Compiler

section
variable {S : Type} [HoonSet S]

mutual
theorem lzHolds_refl : ∀ (l : Laze S) (x : Noun), LzHolds l x x
  | Laze.mk s f b, x => ⟨⟨diff_refl _ x, fun _ _ => lookHolds_of_eq rfl⟩, lzHoldsF_refl f x, lzHoldsB_refl b x⟩
theorem lzHoldsF_refl : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))) (x : Noun), LzHoldsF f x x
  | [], _ => trivial
  | ((_, a), (_, c)) :: r, x => ⟨lzHolds_refl a x, lzHolds_refl c x, lzHoldsF_refl r x⟩
theorem lzHoldsB_refl : ∀ (b : List (Nat × Laze S)) (x : Noun), LzHoldsB b x x
  | [], _ => trivial
  | (_, a) :: r, x => ⟨lzHolds_refl a x, lzHoldsB_refl r x⟩
end

/-- **What a goal asks of two products.** -/
def GoalHolds : GoalS S → Noun → Noun → Prop
  | GoalS.pick, p, q => Diff (NeedOrd.pair NeedOrd.none NeedOrd.none) p q
  | GoalS.done, p, q => p = q
  | GoalS.next l, p, q => LzHolds l p q

theorem goalHolds_refl : ∀ (g : GoalS S) (p : Noun), GoalHolds g p p
  | GoalS.pick, p => diff_refl _ p
  | GoalS.done, _ => rfl
  | GoalS.next l, p => lzHolds_refl l p

/-- **Two results of `+mink` under a goal.** -/
inductive GoalRel (g : GoalS S) : Option Tone → Option Tone → Prop
  | none : GoalRel g Option.none Option.none
  | zero {p q : Noun} : GoalHolds g p q → GoalRel g (some (Tone.zero p)) (some (Tone.zero q))
  | other {u : Tone} : (∀ p, u ≠ Tone.zero p) → GoalRel g (some u) (some u)

theorem goalRel_refl (g : GoalS S) : ∀ r : Option Tone, GoalRel g r r
  | Option.none => GoalRel.none
  | some (Tone.zero p) => GoalRel.zero (goalHolds_refl g p)
  | some (Tone.one p) => GoalRel.other (fun _ h => by cases h)
  | some (Tone.two t) => GoalRel.other (fun _ h => by cases h)

/-- **`%done` asks one result.** -/
theorem eq_of_goalRel_done {r1 r2 : Option Tone} (h : GoalRel (GoalS.done : GoalS S) r1 r2) : r1 = r2 := by
  cases h with
  | none => rfl
  | zero hp => rw [show _ = _ from hp]
  | other _ => rfl

/-- **Through a bind**: related results, continued by continuations that relate related products. -/
theorem goalRel_tbind {g1 g : GoalS S} {r1 r2 : Option Tone} {k1 k2 : Noun → Option Tone}
    (h : GoalRel g1 r1 r2) (hk : ∀ p q, GoalHolds g1 p q → GoalRel g (k1 p) (k2 q)) :
    GoalRel g (tbind r1 k1) (tbind r2 k2) := by
  cases h with
  | none => exact GoalRel.none
  | zero hp => exact hk _ _ hp
  | @other u hu =>
    cases u with
    | zero p => exact absurd rfl (hu p)
    | one p => exact GoalRel.other (fun _ h => by cases h)
    | two t => exact GoalRel.other (fun _ h => by cases h)

/-- **THE CLAIM OF THE INDUCTION** (kind C, OPEN) at fuel `n`, for the formula `f` on the subjects `P`
and the nomm `nm`: every run of `+run-shape` on `nm` gives a laze such that two subjects of `P` it holds
of give two results of `+mink` on `f` that the goal relates. -/
def ShapeOK (lib : Lib) (env : ShapeEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) (n : Nat) : Prop :=
  ∀ (sup : Option Nomm) (goal : GoalS S) (st : RSt S) (l : Laze S) (st1 : RSt S),
    runShape env sup nm goal st = some (l, st1) → ∀ x y, P x → P y → LzHolds l x y →
    ∀ gul tm, GoalRel goal (minkF lib gul n tm x f) (minkF lib gul n tm y f)

/-- **`NeedCoverImp` FROM THE CLAIM** at the top: the sock's subjects, the impure environment, every
fuel, a normal cape. -/
theorem needCoverImp_of_shapeOK {lib : Lib} {k : Sock} {f : Noun} {env : ShapeEnv} {sup : Option Nomm}
    {nm : Nomm} {st : RSt S} (hn : CapeNorm (sockCape k))
    (hS : ∀ n, ShapeOK (S := S) lib (impureEnv env) (Fits k) f nm n) :
    NeedCoverImp lib k f env sup nm st := by
  intro m hm x y hx hy hd gul n tm
  unfold mayOfRun at hm
  cases e : runShape (impureEnv env) sup nm GoalS.done st with
  | none => rw [e] at hm; cases hm
  | some p =>
    obtain ⟨l, st1⟩ := p
    rw [e] at hm
    simp only [Option.bind_some] at hm
    exact eq_of_goalRel_done (hS n sup GoalS.done st l st1 e x y hx hy (lzHolds_of_may hn hm hd hx hy) gul tm)

/-! ## Cases -/

/-- **A literal**: its laze is empty, both runs give the literal. -/
theorem shapeOK_n1 (lib : Lib) (env : ShapeEnv) (P : Noun → Prop) (k : Noun) (n : Nat) :
    ShapeOK (S := S) lib env P (quote k) (Nomm.n1 k) n := by
  intro sup goal st l st1 _ x y _ _ _ gul tm
  cases n with
  | zero => exact GoalRel.none
  | succ n =>
    show GoalRel goal (some (Tone.zero k)) (some (Tone.zero k))
    exact GoalRel.zero (goalHolds_refl goal k)

/-- **`[0 0]`**: both runs crash with the trace as it is. -/
theorem shapeOK_n0_zero (lib : Lib) (env : ShapeEnv) (P : Noun → Prop) (n : Nat) :
    ShapeOK (S := S) lib env P (slot 0) (Nomm.n0 0) n := by
  intro sup goal st l st1 _ x y _ _ _ gul tm
  cases n with
  | zero => exact GoalRel.none
  | succ n =>
    show GoalRel goal (some (Tone.two tm)) (some (Tone.two tm))
    exact GoalRel.other (fun _ h => by cases h)

end

/-- **F2 AT THE PESSIMIZED NEED OF A DROP-FREE RUN, FROM THE CLAIM**: `DropFree` (executed), a normal
cape (executable) and `ShapeOK` at the top for every fuel (open). -/
theorem rebuildMink_of_shapeOK {lib : Lib} {b : Bell} {env : ShapeEnv} {sup : Option Nomm} {nm : Nomm}
    {st st1 : RSt CSet} {l : Laze CSet} (hN : NeedNormal env)
    (h : runShape env sup nm GoalS.done st = some (l, st1)) {mode : SccLoop.Mode} {c m old : NeedOrd}
    {less : Cape} (hc : SccLoop.collapseOf mode l (sockCape b.less) = some c)
    (hm : lazeMay l (sockCape b.less) = some m) (hD : DropFree env sup nm st (sockCape b.less) = true)
    (hn : CapeNorm (sockCape b.less))
    (hS : ∀ n, ShapeOK (S := CSet) lib (impureEnv env) (Fits b.less) b.fol nm n) :
    RebuildMink lib b (bakeNeedOrd c b.less) (msgOrdKept (bakeNeedOrd c b.less) old less) :=
  rebuildMink_of_dropFree hN h hc hm hD (needCoverImp_of_shapeOK hn hS)

#check @GoalHolds
#check @GoalRel
#check @ShapeOK
#check @goalRel_tbind
#check @needCoverImp_of_shapeOK
#check @rebuildMink_of_shapeOK
#check @shapeOK_n1
#check @shapeOK_n0_zero
#print axioms needCoverImp_of_shapeOK
#print axioms rebuildMink_of_shapeOK
#print axioms shapeOK_n1
#print axioms goalRel_tbind

end Glue
end SkaModel
end Formalization
