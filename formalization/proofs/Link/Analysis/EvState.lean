import proofs.Sound.Analysis.EvModel
import proofs.Link.Analysis.EvEval
import proofs.Sound.Analysis.SockFacts
import proofs.Link.Analysis.Pi

/-!
# The state of the door `+ev` as a noun
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock SkaModel.Comp

/-- `+$ev-st` as a noun: `[fel rid cal fas faz mem shy]`. -/
noncomputable def EvSt.toNoun (st : EvSt Compiler.FinMap) : Noun :=
  C (A st.fel) (C st.rid.toNoun (C (Treap.setNoun st.cal) (C (Compiler.fasNoun st.fas) (C (Treap.setNoun st.faz)
    (C (Treap.toNoun EvVal.toNoun st.mem) (Treap.setNoun st.shy))))))

/-! ## Reading and editing the noun of a state

The state stays folded in a run: these equations read a field and edit one.  They are in the
simp set that runs Nock. -/

@[nock_exec] theorem EvSt.slot_fel (st : EvSt Compiler.FinMap) : slot? 2 st.toNoun = some (A st.fel) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_fel (st : EvSt Compiler.FinMap) (x : Nat) :
    edit? 2 (A x) st.toNoun = some (EvSt.toNoun { st with fel := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.slot_rid (st : EvSt Compiler.FinMap) : slot? 6 st.toNoun = some st.rid.toNoun := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_rid (st : EvSt Compiler.FinMap) (x : Cape) :
    edit? 6 x.toNoun st.toNoun = some (EvSt.toNoun { st with rid := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.slot_cal (st : EvSt Compiler.FinMap) : slot? 14 st.toNoun = some (Treap.setNoun st.cal) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_cal (st : EvSt Compiler.FinMap) (x : Compiler.FinMap Nat Unit) :
    edit? 14 (Treap.setNoun x) st.toNoun = some (EvSt.toNoun { st with cal := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.slot_fas (st : EvSt Compiler.FinMap) : slot? 30 st.toNoun = some (Compiler.fasNoun st.fas) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_fas (st : EvSt Compiler.FinMap) (x : List (Sock × Sock)) :
    edit? 30 (Compiler.fasNoun x) st.toNoun = some (EvSt.toNoun { st with fas := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.slot_faz (st : EvSt Compiler.FinMap) : slot? 62 st.toNoun = some (Treap.setNoun st.faz) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_faz (st : EvSt Compiler.FinMap) (x : Compiler.FinMap Noun Unit) :
    edit? 62 (Treap.setNoun x) st.toNoun = some (EvSt.toNoun { st with faz := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.slot_mem (st : EvSt Compiler.FinMap) : slot? 126 st.toNoun = some (Treap.toNoun EvVal.toNoun st.mem) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_mem (st : EvSt Compiler.FinMap) (x : Compiler.FinMap (EvVal × Noun) EvVal) :
    edit? 126 (Treap.toNoun EvVal.toNoun x) st.toNoun = some (EvSt.toNoun { st with mem := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.slot_shy (st : EvSt Compiler.FinMap) : slot? 127 st.toNoun = some (Treap.setNoun st.shy) := by
  unfold EvSt.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvSt.edit_shy (st : EvSt Compiler.FinMap) (x : Compiler.FinMap Nat Unit) :
    edit? 127 (Treap.setNoun x) st.toNoun = some (EvSt.toNoun { st with shy := x }) := by
  unfold EvSt.toNoun; simp only [nock_exec]

@[nock_exec] theorem EvSt.fold (n : Nat) (r : Cape) (c : Compiler.FinMap Nat Unit) (l : List (Sock × Sock))
    (z : Compiler.FinMap Noun Unit) (m : Compiler.FinMap (EvVal × Noun) EvVal) (y : Compiler.FinMap Nat Unit) :
    C (A n) (C r.toNoun (C (Treap.setNoun c) (C (Compiler.fasNoun l) (C (Treap.setNoun z)
      (C (Treap.toNoun EvVal.toNoun m) (Treap.setNoun y)))))) = EvSt.toNoun ⟨n, r, c, l, z, m, y⟩ := rfl

/-- `$@(@ud [* ev-st])` as a noun. -/
noncomputable def EvRan.toNoun {α : Type} (f : α → Noun) : EvRan Compiler.FinMap α → Noun
  | EvRan.stop n => A n
  | EvRan.ran v st => C (f v) st.toNoun

@[nock_exec] theorem EvRan.toNoun_stop {α : Type} (f : α → Noun) (n : Nat) : (EvRan.stop n : EvRan Compiler.FinMap α).toNoun f = A n := rfl
@[nock_exec] theorem EvRan.toNoun_ran {α : Type} (f : α → Noun) (v : α) (st : EvSt Compiler.FinMap) :
    (EvRan.ran v st).toNoun f = C (f v) st.toNoun := rfl

/-- `+get:ev` (Hoon 2719), as the arm recurses. -/
def evGet (n : Noun) (b : Nat) : Option Noun :=
  if b = 1 then some n else
  match n with
  | Noun.atom _ => none
  | Noun.cell l r => if cap b = 2 then evGet l (mas b) else evGet r (mas b)

theorem evGet_eq (n : Noun) : ∀ b, b ≠ 0 → evGet n b = slot? b n := by
  induction n with
  | atom a => intro b h0; unfold evGet; split
              · subst b; simp
              · rw [slot?_cap (by omega)]
  | cell l r ihl ihr =>
    intro b h0; unfold evGet; split
    · subst b; simp
    · have := mas_pos b (by omega)
      rw [slot?_cap (by omega)]; simp only
      split
      · exact ihl _ (by omega)
      · exact ihr _ (by omega)

theorem wut_evGet (n : Noun) (b : Nat) (h : b ≠ 0) : wut (unitNoun id (evGet n b)) = flag (slot? b n).isSome := by
  rw [evGet_eq n b h]; cases slot? b n <;> rfl

/-! ## The ways a chain of steps can go -/

/-- Where a chain returns, its first step stopped and the chain with it, or the step has a value and the rest returns. -/
theorem EvR.andThen_cases {α β : Type} {a : EvR Compiler.FinMap α} {f : α → EvSt Compiler.FinMap → EvR Compiler.FinMap β}
    {r : EvRan Compiler.FinMap β} (h : a.andThen f = some r) :
    (∃ n, a = some (EvRan.stop n) ∧ r = EvRan.stop n) ∨ ∃ v st, a = some (EvRan.ran v st) ∧ f v st = some r := by
  unfold EvR.andThen at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  cases x with
  | stop n => exact Or.inl ⟨n, hx, (Option.some.inj h).symm⟩
  | ran v st => exact Or.inr ⟨v, st, hx, h⟩

open Lean.Parser.Tactic in
/-- One step of the inversion of "this model returns": the last hypothesis `X = some r` whose `X` is a chain, a bind, a
map, a test or a value is opened (as it stands: a call of a model is not unfolded to find one).  Repeated before a run, it leaves one goal for each way the model goes. -/
macro "ev_step" : tactic => `(tactic| first
  | ((with_reducible rename EvR.andThen _ _ = some _ => hev_)
     rcases EvR.andThen_cases hev_ with ⟨_, _, hev1_⟩ | ⟨_, _, _, hev1_⟩ <;> clear hev_ <;> (try subst hev1_))
  | ((with_reducible rename Option.bind _ _ = some _ => hev_); obtain ⟨_, _, hev1_⟩ := Option.bind_eq_some_iff.1 hev_; clear hev_)
  | ((with_reducible rename Option.map _ _ = some _ => hev_); obtain ⟨_, _, hev1_⟩ := Option.map_eq_some_iff.1 hev_; clear hev_)
  | ((with_reducible rename (some _ = some _) => hev_); cases hev_)
  | ((with_reducible rename (none = some _) => hev_); cases hev_)
  | ((with_reducible rename ite _ _ _ = some _ => hev_); split at hev_)
  | ((with_reducible rename ite _ _ _ = _ => hev_); split at hev_)
  | ((with_reducible rename EvSt.read _ _ = some _ => hev_); unfold EvSt.read at hev_)
  | link_hyp_split)

/-- A read of the subject at an axis that is not 0. -/
theorem EvSt.read_eq (st : EvSt Compiler.FinMap) {a : Nat} (h0 : a ≠ 0) :
    ∃ p, Ca.pat Cape.yes a = some p ∧ st.read a = some { st with rid := Ca.uni st.rid p } := by
  unfold EvSt.read
  simp [Ca.pat, h0]

/-! ## No part of a value is at axis 0 -/

theorem peg_ne_zero {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : peg a b ≠ 0 := by
  rw [← Compiler.pegF_eq_peg]; exact Nat.ne_of_gt (Hoon.pegF_pos a (by omega) b (by omega))

theorem cap_ne_zero : ∀ (a : Nat), 2 ≤ a → cap a ≠ 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | h4
    · simp [cap]
    · simp [cap]
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
      rw [cap]; exact ih _ (by omega) (by omega)

theorem evCons_noAx0 {h t : EvVal} (hh : h.NoAx0) (ht : t.NoAx0) : (evCons h t).NoAx0 := by
  unfold evCons; split
  · trivial
  · exact ⟨hh, ht⟩

theorem EvDoor.slotLoop_noAx0 {M : Type → Type → Type} [Treap M] (D : EvDoor) : ∀ (v : EvVal) (b : Nat) (st : EvSt M)
    (r : EvVal) (rst : EvSt M), v.NoAx0 → b ≠ 0 → D.slotLoop v b st = EvRan.ran r rst → r.NoAx0
  | EvVal.konst n, b, st, r, rst, _, _, h => by
    unfold EvDoor.slotLoop at h
    split at h
    · cases h; trivial
    · split at h
      · cases h
      · cases h; trivial
  | EvVal.pair p q, b, st, r, rst, hv, hb, h => by
    unfold EvDoor.slotLoop at h
    split at h
    · cases h; exact hv
    · have hm : mas b ≠ 0 := Nat.ne_of_gt (mas_pos b (by omega))
      split at h
      · exact EvDoor.slotLoop_noAx0 D p _ st r rst hv.1 hm h
      · exact EvDoor.slotLoop_noAx0 D q _ st r rst hv.2 hm h
  | EvVal.rest a, b, st, r, rst, hv, hb, h => by
    unfold EvDoor.slotLoop at h
    split at h
    · cases h; exact hv
    · simp only at h
      split at h
      · cases h; exact peg_ne_zero hv hb
      · cases h

theorem EvDoor.slot_noAx0 {M : Type → Type → Type} [Treap M] (D : EvDoor) {v : EvVal} {b : Nat} {st : EvSt M} {r : EvVal}
    {rst : EvSt M} (hv : v.NoAx0) (h : D.slot v b st = EvRan.ran r rst) : r.NoAx0 := by
  unfold EvDoor.slot at h
  split at h
  · cases h
  · exact EvDoor.slotLoop_noAx0 D v b st r rst hv (by assumption) h

theorem EvDoor.editLoop_noAx0 {M : Type → Type → Type} [Treap M] (D : EvDoor) (new : EvVal) (hn : new.NoAx0) :
    ∀ (b : Nat) (v : EvVal) (st : EvSt M) (r : EvVal) (rst : EvSt M), v.NoAx0 → D.editLoop new v b st = EvRan.ran r rst →
      r.NoAx0 := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro v st r rst hv h
  rw [EvDoor.editLoop.eq_def] at h
  split at h
  · cases h; exact hn
  · have hm := mas_lt b (by omega)
    split at h
    · cases h
    · rename_i l lst hl
      split at h
      · cases h
      · rename_i q qst hq
        have h1 := EvDoor.slotLoop_noAx0 D v 2 st l lst hv (by omega) hl
        have h2 := EvDoor.slotLoop_noAx0 D v 3 lst q qst hv (by omega) hq
        split at h
        · split at h
          · cases h
          · rename_i e est he
            cases h; exact evCons_noAx0 (ih _ hm l qst e _ h1 he) h2
        · split at h
          · cases h
          · rename_i e est he
            cases h; exact evCons_noAx0 h1 (ih _ hm q qst e _ h2 he)

theorem EvDoor.edit_noAx0 {M : Type → Type → Type} [Treap M] (D : EvDoor) {v new : EvVal} {b : Nat} {st : EvSt M} {r : EvVal}
    {rst : EvSt M} (hv : v.NoAx0) (hn : new.NoAx0) (h : D.edit v b new st = EvRan.ran r rst) : r.NoAx0 := by
  unfold EvDoor.edit at h
  split at h
  · cases h
  · exact EvDoor.editLoop_noAx0 D new hn b v st r rst hv h

end Ana
end SkaModel
end Formalization
