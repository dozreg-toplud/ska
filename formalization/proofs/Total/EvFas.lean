import proofs.Total.EvReturns

/-!
# What a run of `+eval:ev` registers is loosely tidy

A run of `+ev` that goes through a `%fast` hint puts two socks on the list `fas`: what is known of the clue and of the
core (`+sock:ev`).  Both are made of parts of the sock of the call and of constants, so they are loosely tidy where that
sock is (`evSockOf_tidy`).  The analysis hands the list to `+register-fast`, which returns on loosely tidy socks.

* `evalM_fas`: the list of an answer of `evalM` at a loosely tidy sock is loosely tidy.
-/

set_option autoImplicit false

namespace Formalization

namespace Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Compiler

/-- Every registration on the list of the state is of two loosely tidy socks. -/
def FasT (st : EvSt FinMap) : Prop := ∀ x ∈ st.fas, TidyLoose x.1 ∧ TidyLoose x.2

/-- `FasT` of the state that a run ends with. -/
def FasR {A : Type} : EvRan FinMap A → Prop
  | EvRan.stop _ => True
  | EvRan.ran _ st => FasT st

theorem FasT.keep {st st' : EvSt FinMap} (h : FasT st) (e : st'.fas = st.fas) : FasT st' := by
  unfold FasT; rw [e]; exact h

theorem FasT.setFel {st : EvSt FinMap} (h : FasT st) (n : Nat) : FasT { st with fel := n } := h
theorem FasT.setCal {st : EvSt FinMap} (h : FasT st) (c : FinMap Nat Unit) : FasT { st with cal := c } := h
theorem FasT.setMem {st : EvSt FinMap} (h : FasT st) (m : FinMap (EvVal × Noun) EvVal) : FasT { st with mem := m } := h

theorem FasT.cons {D : EvDoor} (hD : TidyLoose D.suk) {st : EvSt FinMap} (h : FasT st) {x y : EvVal} {clue cor : Sock}
    (h1 : evSockOf D.suk x = some clue) (h2 : evSockOf D.suk y = some cor) (z : FinMap Noun Unit) :
    FasT { st with faz := z, fas := (clue, cor) :: st.fas } := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨evSockOf_tidy hD x _ h1, evSockOf_tidy hD y _ h2⟩
  · exact h p hp

/-! ## The arms that do not register -/

theorem read_fas {st st' : EvSt FinMap} {a : Nat} (h : st.read a = some st') : st'.fas = st.fas := by
  unfold EvSt.read at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

theorem real_fas (D : EvDoor) : ∀ (v : EvVal) (st : EvSt FinMap) (cod : Bool) (z : Noun) (zst : EvSt FinMap),
    D.real v st cod = some (EvRan.ran z zst) → zst.fas = st.fas
  | EvVal.konst n, st, cod, z, zst, h => by unfold EvDoor.real at h; cases h; rfl
  | EvVal.pair a b, st, cod, z, zst, h => by
    unfold EvDoor.real at h
    split at h
    · cases h
    · rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
      · cases e
      rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨y, yst, hy, h⟩
      · cases e
      cases h
      exact (real_fas D b _ cod y _ hy).trans (real_fas D a { st with fel := st.fel - 1 } cod x xst hx)
  | EvVal.rest a, st, cod, z, zst, h => by
    unfold EvDoor.real at h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨s', hr, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact read_fas hr

theorem FasT.real {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {cod : Bool} {z : Noun} (h : FasT st)
    (e : D.real v st cod = some (EvRan.ran z zst)) : FasT zst := h.keep (real_fas D v st cod z zst e)

theorem FasT.flag {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {z : Noun} (h : FasT st)
    (e : D.flag v st = some (EvRan.ran z zst)) : FasT zst := by
  unfold EvDoor.flag at e
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · split at e
      · obtain ⟨_, hs, e⟩ := Option.map_eq_some_iff.1 e
        cases e
        exact h.keep (read_fas hs)
      · cases e
    · cases e
  · cases e; exact h.real hr

theorem FasT.cell {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {z : Bool} (h : FasT st)
    (e : D.cell v st = some (EvRan.ran z zst)) : FasT zst := by
  unfold EvDoor.cell at e
  split at e
  · cases e; exact h
  · cases e; exact h
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e; exact h
    · obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 e
      split at e
      · cases e
      · cases e; exact h.real hr

theorem slotLoop_fas (D : EvDoor) : ∀ (v : EvVal) (b : Nat) (st : EvSt FinMap) (r : EvVal) (rst : EvSt FinMap),
    D.slotLoop v b st = EvRan.ran r rst → rst.fas = st.fas
  | EvVal.konst n, b, st, r, rst, e => by
    unfold EvDoor.slotLoop at e
    repeat' split at e
    all_goals (cases e; try rfl)
  | EvVal.pair x y, b, st, r, rst, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · cases e; rfl
    · split at e
      · exact slotLoop_fas D x _ st r rst e
      · exact slotLoop_fas D y _ st r rst e
  | EvVal.rest a, b, st, r, rst, e => by
    unfold EvDoor.slotLoop at e
    dsimp only at e
    repeat' split at e
    all_goals (cases e; try rfl)

theorem FasT.slot {D : EvDoor} {v : EvVal} {b : Nat} {st rst : EvSt FinMap} {r : EvVal} (h : FasT st)
    (e : D.slot v b st = EvRan.ran r rst) : FasT rst := by
  unfold EvDoor.slot at e
  split at e
  · cases e
  · exact h.keep (slotLoop_fas D v b st r rst e)

theorem editLoop_fas {D : EvDoor} {new : EvVal} : ∀ (n : Nat) (v : EvVal) (b : Nat)
    (st : EvSt FinMap) (r : EvVal) (rst : EvSt FinMap), b ≤ n →
    D.editLoop new v b st = EvRan.ran r rst → rst.fas = st.fas := by
  intro n
  induction n with
  | zero =>
    intro v b st r rst hb e
    unfold EvDoor.editLoop at e
    rw [dite_eq_left (by omega)] at e
    cases e; rfl
  | succ n ih =>
    intro v b st r rst hb e
    unfold EvDoor.editLoop at e
    split at e
    · cases e; rfl
    · have hm := mas_lt b (by omega)
      split at e
      · cases e
      · rename_i l lst hl
        have h1 := slotLoop_fas D v 2 st l lst hl
        split at e
        · cases e
        · rename_i x xst hx
          have h2 := slotLoop_fas D v 3 lst x xst hx
          split at e
          · split at e
            · cases e
            · rename_i w est he
              cases e
              exact (ih l _ xst w _ (by omega) he).trans (h2.trans h1)
          · split at e
            · cases e
            · rename_i w est he
              cases e
              exact (ih x _ xst w _ (by omega) he).trans (h2.trans h1)

theorem FasT.edit {D : EvDoor} {v new : EvVal} {b : Nat} {st rst : EvSt FinMap} {r : EvVal} (h : FasT st)
    (e : D.edit v b new st = EvRan.ran r rst) : FasT rst := by
  unfold EvDoor.edit at e
  split at e
  · cases e
  · exact h.keep (editLoop_fas b v b st r rst (Nat.le_refl b) e)

/-! ## The run -/

/-- `run` keeps the registrations loosely tidy. -/
def GoFas (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) : Prop :=
  ∀ s f st r, run s f st = some r → FasT st → FasR r

theorem GoFas.st {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (h : GoFas run) {s x : EvVal}
    {f : Noun} {st xst : EvSt FinMap} (e : run s f st = some (EvRan.ran x xst)) (hst : FasT st) : FasT xst :=
  h _ _ _ _ e hst

/-- `FasT` of a state of a run, from the equations that made it. -/
syntax "fas_ok" : tactic
macro_rules
  | `(tactic| fas_ok) => `(tactic| first
    | assumption
    | exact trivial
    | (refine GoFas.st (by assumption) (by assumption) ?_; fas_ok)
    | (refine FasT.real ?_ (by assumption); fas_ok)
    | (refine FasT.flag ?_ (by assumption); fas_ok)
    | (refine FasT.cell ?_ (by assumption); fas_ok)
    | (refine FasT.slot ?_ (by assumption); fas_ok)
    | (refine FasT.edit ?_ (by assumption); fas_ok)
    | (is_built; refine FasT.setFel ?_ _; fas_ok)
    | (is_built; refine FasT.setCal ?_ _; fas_ok)
    | (is_built; refine FasT.setMem ?_ _; fas_ok)
    | (is_built; refine FasT.cons (by assumption) ?_ (by assumption) (by assumption) _; fas_ok))

theorem slot_fasR {D : EvDoor} {v : EvVal} {b : Nat} {st : EvSt FinMap} (h : FasT st) : FasR (D.slot v b st) := by
  cases e : D.slot v b st with
  | stop _ => trivial
  | ran r rst => exact h.slot e

theorem edit_fasR {D : EvDoor} {v new : EvVal} {b : Nat} {st : EvSt FinMap} (h : FasT st) : FasR (D.edit v b new st) := by
  cases e : D.edit v b new st with
  | stop _ => trivial
  | ran r rst => exact h.edit e

theorem FasT.cal2 {x y : EvVal} {st : EvSt FinMap} (h : FasT st) : FasT (goCal2 x y st) := by
  unfold goCal2; split
  · split <;> exact h
  · exact h

theorem FasT.cal9 {x : EvVal} {st : EvSt FinMap} (h : FasT st) : FasT (goCal9 x st) := by
  unfold goCal9; split <;> exact h

theorem goStep_fas {D : EvDoor} (hD : TidyLoose D.suk) {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (hk : GoFas run)
    {s : EvVal} {f : Noun} {st : EvSt FinMap} {r : EvRan FinMap EvVal} (e : goStep D run s f st = some r)
    (hst : FasT st) : FasR r := by
  unfold goStep at e
  split at e
  all_goals (try unfold EvDoor.hint at e)
  all_goals (repeat' go_step)
  all_goals (try subst_vars)
  all_goals first
    | exact trivial
    | (refine slot_fasR ?_; fas_ok)
    | (refine edit_fasR ?_; fas_ok)
    | (refine hk _ _ _ _ (by assumption) ?_; first
        | (refine FasT.cal2 ?_; fas_ok)
        | (refine FasT.cal9 ?_; fas_ok)
        | fas_ok)
    | (show FasT _; fas_ok)

theorem goF_fas {D : EvDoor} (hD : TidyLoose D.suk) : ∀ g, GoFas (D.goF g)
  | 0 => fun s f st r e _ => by rw [EvDoor.goF.eq_def] at e; cases e; exact trivial
  | g + 1 => fun s f st r e h => by
    rw [goF_succ] at e
    unfold goTop at e
    split at e
    · cases e; exact trivial
    · exact goStep_fas hD (goF_fas hD g) e (h.setFel _)

/-- **The registrations of an answer of `+eval:ev` are loosely tidy**, where the sock of the call is. -/
theorem eval_fas {D : EvDoor} (hD : TidyLoose D.suk) {fol : Noun} {fel : Nat} {cor : Bool} {e : EvEnd}
    (h : D.eval FinMap fol fel cor = some e) {rid : Cape} {fas : List (Sock × Sock)} (hr : e.red = some (rid, fas)) :
    ∀ x ∈ fas, TidyLoose x.1 ∧ TidyLoose x.2 := by
  unfold EvDoor.eval EvDoor.go at h
  obtain ⟨r, hrun, h⟩ := Option.bind_eq_some_iff.1 h
  have h1 := goF_fas hD _ _ _ _ _ hrun (by intro x hx; cases hx)
  split at h
  · cases h; cases hr
  · rename_i v rst
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split at h
      · cases h; cases hr
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
        cases hr; exact h1
    · obtain ⟨p, _, h⟩ := Option.map_eq_some_iff.1 h
      split at h
      · subst h; cases hr
      · subst h; cases hr; exact FasT.real h1 hz

end Link

namespace SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.Link

/-- **The registrations of an answer of `evalM` are loosely tidy**, where the sock of the call is. -/
theorem evalM_fas {c : EvCall Regs} {e : EvEnd} (hk : TidyLoose c.suk) (h : evalM c = some e) {rid : Cape}
    {fas : List (Sock × Sock)} (hr : e.red = some (rid, fas)) : ∀ x ∈ fas, TidyLoose x.1 ∧ TidyLoose x.2 := by
  unfold evalM at h
  split at h
  · cases h
  · exact eval_fas hk h hr

end SkaModel.Total
end Formalization
