import proofs.Total.RetRun
import proofs.Total.RetsDrv

/-!
# The returning leaves fit the shape of every member (`DoneFit`)

`+run` asserts `?>  =(~ mine)` where it compiles `[%3 p]`, `[%4 p]` or `[%5 p q]` toward the goal `%done`
(`DoneFit mine nm`, `proofs/Total/RetRun.lean`).  The shape `mine` of a member compile is the member's entry of
`rets.cache`, and `+rets-scc` gives the shape `~` to a function whose formula has such a leaf where the goal
`%done` reaches (`RetsGood.tailAtom_one`, `proofs/Sound/Rets/RetsLeaf.lean`).

* `doneFit_of_tail`: `DoneFit mine nm` of a shape that is `~` whenever the formula has such a leaf;
* **`doneFit_mine`**: `DoneFit` of the shape `mine` of a member compile of the driver, at the inlined nomm.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec

/-- A formula with no `%3`, `%4`, `%5` where the goal `%done` reaches fits every shape. -/
theorem doneFit_of_noTail (mine : Rets) : ∀ nm : Nomm, tailAtom nm = false → DoneFit mine nm
  | Nomm.cons _ _, _ => trivial
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n2 _ _ _, _ => trivial
  | Nomm.n3 _, h => by cases h
  | Nomm.n4 _, h => by cases h
  | Nomm.n5 _ _, h => by cases h
  | Nomm.n6 _ q r, h => by
    have h' : (tailAtom q || tailAtom r) = false := h
    rw [Bool.or_eq_false_iff] at h'
    exact ⟨doneFit_of_noTail mine q h'.1, doneFit_of_noTail mine r h'.2⟩
  | Nomm.n7 _ q, h => doneFit_of_noTail mine q h
  | Nomm.n10 _ _ _, _ => trivial
  | Nomm.n11s _ q _, h => Or.inr (doneFit_of_noTail mine q h)
  | Nomm.n11d _ _ q _, h => Or.inr (doneFit_of_noTail mine q h)
  | Nomm.mean _ _ _ _ _, _ => trivial
  | Nomm.n12 _ _, _ => trivial

/-- **`DoneFit` from the forms**: a shape that is `~` whenever the formula hands back an atom at a returning leaf
fits the formula. -/
theorem doneFit_of_tail {mine : Rets} {nm : Nomm} (h : tailAtom nm = true → mine = Rets.one) :
    DoneFit mine nm := by
  cases ht : tailAtom nm with
  | true => rw [h ht]; exact DoneFit.one nm
  | false => exact doneFit_of_noTail mine nm ht

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {D : Bell → Prop} {rk : Bell → Nat}

/-- **(O9) The returning leaves of a member fit its shape `mine`**, at a cache whose `rets` is a table that
`+rets-scc` left: the asserts `?>  =(~ mine)` of `+run` never fire at a member compile of the driver. -/
theorem doneFit_mine (hK : KidRank D (retsKids T) (fun b => (S b).1) rk) {rt : RTbl}
    (hg : RetsGood T.inl (fun b => (T.hot b).isSome) D (retsKids T) (fun b => (S b).1) rt) {c : Drv.Cache}
    (hc : c.rets = rt) {b : Bell} {mi : Rets} (hm : Drv.mineOf c b = some mi) {nm : Nomm}
    (hnm : T.inl b = some nm) : DoneFit mi nm :=
  doneFit_of_tail (mine_one_of_tailAtom hK hg hc hm hnm)

end Formalization.SkaModel.Total
