import proofs.Model.Ska.CompModel
import proofs.Link.Support.ModelAux
import proofs.Link.Support.StdLib
import proofs.Link.Support.MoldsGen

/-!
# `+into-need`: the restated function of its loop by the recursion of the Hoon

The loop of `+into-need` (Hoon `desk/lib/nock-compilation.hoon`, `++  into-need`) meets a `%lax` need by going
round once more at the SAME axis, with the need of its parts `[h.ned t.ned]` and the ops of `+lax-parts` in front:

    %lax  $(ned [h.ned t.ned], ops (weld (lax-parts ned) ops))

The model `intoLoop` (`proofs/Model/Ska/CompModel.lean`) takes the two rounds in one step.  `intoLoopH` is the
loop as the Hoon goes round (and crashes at the axis 0, where the Hoon's `+cap` crashes: the model's loop never
sees 0); `intoLoop_eqH` says the two agree on every axis but 0, `intoNeed_eqH` that `+into-need` is the same with
either loop.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-- The measure of a need for `intoLoopH`: a `%lax` need goes round once more. -/
def intoLaxW : Need → Nat
  | Need.lax .. => 1
  | _ => 0

theorem intoLaxW_le : ∀ n, intoLaxW n ≤ 1 := by intro n; cases n <;> simp [intoLaxW]

/-- The loop of `+into-need` as the Hoon goes round: a `%lax` need goes round once more at the same axis. -/
def intoLoopH (o : Nat) (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole) :
    CM Map (Need × Need) :=
  if _h1 : axe = 1 then do
    addOps o ops
    pure (ned, rollTack tack)
  else if _h0 : axe = 0 then fun _ => Option.none
  else if _hc : cap axe = 2 then
    match ned with
    | Need.none => intoLoopH o (mas axe) Need.none ((true, Need.none) :: tack) ops
    | Need.this r => do
        let l ← re
        let r' ← re
        intoLoopH o (mas axe) (Need.this l) ((true, Need.this r') :: tack) (Pole.con l r' r :: ops)
    | Need.pair p q => intoLoopH o (mas axe) p ((true, q) :: tack) ops
    | Need.both r hh t => do
        let (lp, lq) ← mustAt o hh
        let (rp, rq) ← mustAt o t
        intoLoopH o (mas axe) lq ((true, rq) :: tack) (Pole.con lp rp r :: ops)
    | Need.lax g r hh t => intoLoopH o axe (Need.pair hh t) tack (laxPartsOps g r ++ ops)
  else
    match ned with
    | Need.none => intoLoopH o (mas axe) Need.none ((false, Need.none) :: tack) ops
    | Need.this r => do
        let l ← re
        let r' ← re
        intoLoopH o (mas axe) (Need.this r') ((false, Need.this l) :: tack) (Pole.con l r' r :: ops)
    | Need.pair p q => intoLoopH o (mas axe) q ((false, p) :: tack) ops
    | Need.both r hh t => do
        let (lp, lq) ← mustAt o hh
        let (rp, rq) ← mustAt o t
        intoLoopH o (mas axe) rq ((false, lq) :: tack) (Pole.con lp rp r :: ops)
    | Need.lax g r hh t => intoLoopH o axe (Need.pair hh t) tack (laxPartsOps g r ++ ops)
termination_by 2 * axe + intoLaxW ned
decreasing_by
  all_goals (have := mas_lt axe (by omega); simp_wf; (try simp only [intoLaxW]))
  all_goals first | omega | (refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (intoLaxW_le _) _) ?_; omega)

/-- `+into-need` with the loop of the Hoon. -/
def intoNeedH (axe : Nat) (ned : Need) (o : Nat) : CM Map (Need × Need) :=
  if axe = 0 then fun _ => Option.none else
  if axe = 1 then pure (ned, Need.none) else
  intoLoopH o axe ned [] []

theorem masK9_pos : ∀ a, 2 ≤ a → 1 ≤ mas a
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by simp [mas]
  | 3, _ => by simp [mas]
  | a + 4, _ => by
    have ih := masK9_pos ((a + 4) / 2) (by omega)
    rw [mas]
    omega
decreasing_by omega

theorem intoLoop_eqH (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    axe ≠ 0 → (intoLoop o axe ned tack ops : CM Map (Need × Need)) = intoLoopH o axe ned tack ops := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ops h0
    by_cases h1 : axe = 1
    · subst h1
      rw [intoLoop.eq_def, intoLoopH.eq_def]
      simp
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_lt axe h2
      have hm0 : mas axe ≠ 0 := by
        have := masK9_pos axe h2
        omega
      have hl : ¬ axe ≤ 1 := by omega
      by_cases hc : cap axe = 2 <;> cases ned with
      | none =>
        rw [intoLoop.eq_def, intoLoopH.eq_def]
        simp only [hl, h1, h0, hc, dite_false, dite_true, decide_true, decide_false, ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
        exact ih _ hm _ _ _ hm0
      | this r =>
        rw [intoLoop.eq_def, intoLoopH.eq_def]
        simp only [hl, h1, h0, hc, dite_false, dite_true, decide_true, decide_false, ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
        funext g
        simp only [bind, StateT.bind]
        cases re g with
        | none => rfl
        | some a =>
          simp only [Option.bind_some]
          cases re a.2 with
          | none => rfl
          | some b => simp only [Option.bind_some]; rw [ih _ hm _ _ _ hm0]
      | pair p q =>
        rw [intoLoop.eq_def, intoLoopH.eq_def]
        simp only [hl, h1, h0, hc, dite_false, dite_true, decide_true, decide_false, ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
        exact ih _ hm _ _ _ hm0
      | both r hh t =>
        rw [intoLoop.eq_def, intoLoopH.eq_def]
        simp only [hl, h1, h0, hc, dite_false, dite_true, decide_true, decide_false, ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
        funext g
        simp only [bind, StateT.bind]
        cases mustAt o hh g with
        | none => rfl
        | some a =>
          obtain ⟨⟨a1, a2⟩, ga⟩ := a
          simp only [Option.bind_some]
          cases mustAt o t ga with
          | none => rfl
          | some b =>
            obtain ⟨⟨b1, b2⟩, gb⟩ := b
            simp only [Option.bind_some]; rw [ih _ hm _ _ _ hm0]
      | lax g r hh t =>
        rw [intoLoop.eq_def, intoLoopH.eq_def]
        simp only [hl, h1, h0, hc, dite_false, dite_true, decide_true, decide_false, ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
        rw [intoLoopH.eq_def]
        simp only [h1, h0, hc, dite_false, dite_true]
        exact ih _ hm _ _ _ hm0

theorem intoNeed_eqH (axe : Nat) (ned : Need) (o : Nat) :
    (intoNeed axe ned o : CM Map (Need × Need)) = intoNeedH axe ned o := by
  unfold intoNeed intoNeedH
  by_cases h0 : axe = 0
  · simp [h0]
  · by_cases h1 : axe = 1
    · simp [h1]
    · simp only [h0, h1, ite_false]
      exact intoLoop_eqH o axe ned [] [] h0

/-- **`+weld`** of the two ops of `+lax-parts` in front of `ops`, the first list in the OPEN form in which the run
builds it (the arm's simp set opens `listNoun`). -/
theorem weld_laxParts (lib : Lib) (g r : Nat) (ops : List Pole) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (C (C (A 7171433) (C (A 1) (A g))) (C (C (A 7171433) (C (A 0) (A r))) (A 0)))
        (listNoun Pole.toNoun ops)) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (laxPartsOps g r ++ ops))) :=
  weld_link lib Pole.toNoun (laxPartsOps g r) ops c gul tr

/-- What the bells of the loop of `+into-need` know of `gen` (`%run`, the frame by `kF`), for a `gen` that is a value
of the model (after `+must-at`): its mode from `w.drop = false`.  Stated with the knowledge written out, so that no
tactic has to compute `Knowledge.slotP` over the store (the check is `Knowledge.le` by the kernel where it is used). -/
theorem fits_genRun {st : Store} {w : Gen Map} {fr : Noun} {kF : Knowledge} (hd : w.drop = false) (hf : fits st kF fr) :
    fits st (Knowledge.cell Knowledge.any (Knowledge.cell Knowledge.any (Knowledge.cell Knowledge.any (Knowledge.cell (Knowledge.atom 0x6e7572)
      (Knowledge.cell Knowledge.any (Knowledge.cell Knowledge.any (Knowledge.cell Knowledge.any kF))))))) (genNoun w fr) := by
  unfold genNoun
  rw [hd]
  exact ⟨_, _, rfl, trivial, _, _, rfl, trivial, _, _, rfl, trivial, _, _, rfl, rfl, _, _, rfl, trivial,
    _, _, rfl, trivial, _, _, rfl, trivial, hf⟩

/-- The gate of the `+roll` of `+into-sure` on an accumulator `[lok-don lok-rec]`: `intoStep` of the
model at a returned accumulator.  `axe` is the sample of `+into-sure`, read from the gate's context. -/
def intoStepG {S : Type} [HoonSet S] (axe l : Nat) (ld lr : S) : Option (S × S) :=
  intoStep axe (some (ld, lr)) l

/-- The fold of `+into-sure` over the looks is `foldlM` of its gate. -/
theorem intoLok_eq {S : Type} [HoonSet S] (axe : Nat) (lok : S) :
    intoLok axe lok = (looks lok).foldlM (fun s l => intoStepG axe l s.1 s.2) (HoonSet.empty, HoonSet.empty) := by
  unfold intoLok
  have e : intoStep (S := S) axe = fun acc l => acc.bind fun (s : S × S) => intoStepG axe l s.1 s.2 := by
    funext acc l
    rcases acc with _ | ⟨a, b⟩ <;> rfl
  rw [e]
  exact foldl_bind (fun l (s : S × S) => intoStepG axe l s.1 s.2) (looks lok) (some (HoonSet.empty, HoonSet.empty))

end Link
end Formalization
