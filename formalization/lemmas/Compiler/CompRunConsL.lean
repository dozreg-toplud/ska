import lemmas.Compiler.CompRunLeafL
import lemmas.Ska.CompNC
import lemmas.Compiler.CompRunStTen

/-!
# The cons case of `+run` on lazy goals, with lazy results

The cons `[p q]` on every goal with `GInv`, for `p` and `q` that may call
(no direct call: `+hinted` reads no code table, `hinted_plain`).  The Nock
is the old one (`crcHead`, `crcPick`, `crcNTail`, `crc_eq`); what changes is
the class of goals and results:

* `+split` of any lazy need (`comp_split_all`, the looks of `GInv`);
* `+past` with its bond branch (`comp_past`): the head's goal is
  `+past` of the first half over `q`, and `q`'s result goes through
  `+past` over `p`, either of which parks a need in a bond when the nomm
  calls;
* the runs of `q` and `p` on lazy goals with lazy results, taken as
  hypotheses on every goal with `GInv`;
* `+copy` of two lazy needs (`comp_copy_all`), its side condition `CopyH`
  from the runs' results (`tail_copyH`, `RunResL`).

Since track M15 the case is proved once (`linkT_cons`, `CompRunStTen.lean`: the
tail `linkM_consTail`, `+split` `linkM_consNext`, the branch `%pick`
`linkM_consPick`), and `comp_run_consL` is its instance at `runLC env msup`, the
model equation by unfolding `runLC`, the parts by `PartL.partM`, the link by
`crR_of_linkM` (the old tails `crc_ntailL`, `crc_nextL`, `crc_pickL` and the
equations `runLC_cons_next`, `runLC_cons_pick` are gone).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-! ## No direct call -/

theorem plainOk_noDirect : ∀ (n : Nomm), PlainOk n = true → NoDirect n
  | Nomm.cons p q, h => by
    simp only [PlainOk, Bool.and_eq_true] at h; exact ⟨plainOk_noDirect p h.1, plainOk_noDirect q h.2⟩
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n2 p q Option.none, h => by
    simp only [PlainOk, Bool.and_eq_true] at h; exact ⟨plainOk_noDirect p h.1, plainOk_noDirect q h.2⟩
  | Nomm.n3 p, h => by simp only [PlainOk] at h; exact plainOk_noDirect p h
  | Nomm.n4 p, h => by simp only [PlainOk] at h; exact plainOk_noDirect p h
  | Nomm.n5 p q, h => by
    simp only [PlainOk, Bool.and_eq_true] at h; exact ⟨plainOk_noDirect p h.1, plainOk_noDirect q h.2⟩
  | Nomm.n7 p q, h => by
    simp only [PlainOk, Bool.and_eq_true] at h; exact ⟨plainOk_noDirect p h.1, plainOk_noDirect q h.2⟩
  | Nomm.n10 a v q, h => by
    simp only [PlainOk, Bool.and_eq_true] at h; exact ⟨plainOk_noDirect v h.1.2, plainOk_noDirect q h.2⟩
  | Nomm.n2 _ _ (some _), h => by simp [PlainOk] at h
  | Nomm.n6 _ _ _, h => by simp [PlainOk] at h
  | Nomm.n11s _ _ _, h => by simp [PlainOk] at h
  | Nomm.n11d _ _ _ _, h => by simp [PlainOk] at h
  | Nomm.n12 _ _, h => by simp [PlainOk] at h
  | Nomm.mean _ _ _ _ _, h => by simp [PlainOk] at h

/-- **`+hinted` of a nomm of the plain class** reads no code table and does
not crash. -/
theorem hinted_plain (cod : Bell → Option Bool) {n : Nomm} (h : PlainOk n = true) :
    hinted cod n = hinted noCode n ∧ hinted noCode n ≠ Option.none := by
  have hn := plainOk_noDirect n h
  rw [hinted_noDirect cod n hn, hinted_noDirect noCode n hn]
  exact ⟨rfl, by simp⟩

/-- **`+hinted` of a nomm with no direct call** reads no code table and does
not crash. -/
theorem hinted_nd (cod : Bell → Option Bool) {n : Nomm} (hn : NoDirect n) :
    hinted cod n = hinted noCode n ∧ hinted noCode n ≠ Option.none := by
  rw [hinted_noDirect cod n hn, hinted_noDirect noCode n hn]
  exact ⟨rfl, by simp⟩

theorem pastL_plain {cod : Bell → Option Bool} {n : Nomm} (h : PlainOk n = true) (nex : NextL CSet)
    (region : List Nat) : (pastL cod nex n region : CM (TreapMap mugF) (NextL CSet)) = pastL noCode nex n region :=
  pastL_cod (hinted_plain cod h).1 nex region

/-- What the cases take of a part: the link and the result on every goal
with the invariant. -/
structure PartL (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (n : Nomm) (region : List Nat) : Prop where
  link : ∀ (goal : CGoalL CSet) (g : Gen (TreapMap mugF)), GInv g goal → CompRunAtR (runLC env msup) ctx n goal region g
  res : ResFor env msup n region
  nd : NoDirect n

/-- The link with `Y = (· = ·)` and the rest predicate `True` is `CompRunAtR`. -/
theorem crR_of_linkM {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {n : Nomm}
    {goal : CGoalL CSet} {region : List Nat} {g : Gen (TreapMap mugF)}
    (h : LinkM MT R ctx (fun _ _ _ => True) (· = ·) n goal region g) : CompRunAtR R ctx n goal region g := by
  intro x mono sup hx
  obtain ⟨_, rfl, e⟩ := h x mono sup hx trivial
  exact e

/-- **A part of the plain class is a part on `MT`** (the rest predicate `True`, `Y = (· = ·)`;
`+past` over a nomm with no direct call is `pastL env.cod`). -/
theorem PartL.partM (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) {env : CallEnv}
    {msup : Option Nomm} {n : Nomm} {region : List Nat} (P : PartL env msup ctx n region) :
    PartM MT (runLC env msup n) ctx env.cod (fun _ _ _ => True) (· = ·) n region :=
  .ofT (fun goal g hi x mono sup hx _ => ⟨x, rfl, P.link goal g hi x mono sup hx⟩) P.res fun x g nex region => by
    rw [pastL_cod (hinted_nd env.cod P.nd).1]
    exact comp_past h7 hcode x g nex n region (hinted_nd env.cod P.nd).2

/-- **The cons case of `+run` on every goal with the invariant**, for `p`
and `q` of the plain class, given their links and results on every goal
with the invariant (`PartL`): the instance of `linkT_cons` at the model. -/
theorem comp_run_consL (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (P : PartL env msup ctx p region) (Q : PartL env msup ctx q region)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtR (runLC env msup) ctx (Nomm.cons p q) goal region g :=
  crR_of_linkM <| linkT_cons yOkM_eq h7 hcode env.cod (runLC env msup) p q region
    (fun goal => by
      cases goal <;> simp only [runLC, consM, consNextM, consTailM, consPickM, lift_T, bind_assoc, pure_bind])
    (P.partM h7 hcode) (Q.partM h7 hcode) goal g hinv

end Compiler
end Formalization
