import lemmas.Ska.CompUnproxyBelow
import lemmas.Ska.CollapseSpecU

/-!
# Fact (i5) for `run`

Fact (i5) of README Gaps 12.2 (`BelowIn g0.bo g1`, `CompUnproxyBelow.lean`)
for every run of `run`, the model of `+comp` without forks, by induction on
the nomm as `run_clean` is.  The induction carries a stronger invariant than
(i5): a run keeps `BelowIn lo` for every `lo` (`Keeps`), because every block
it emits and every op it puts in front of a block mentions only registers
below the current `re`, when the registers of its goal are below `re` at the
start (`GoalIn`).  So a sub-run composes with what comes before it with no
condition on which blocks it changes, and (i5) of a run is `Keeps` applied to
`belowIn_start`.

* `NB n ned`: the registers of `ned` are below `n`.
* `Keeps g g'`: every `BelowIn lo` of `g` holds of `g'`, `re` and `bo`
  grew, `drop` stayed.  The steps: `keeps_re`, `keeps_emit`, `keeps_addOps`.
* The arms: `keeps_must`, `keeps_splitNeed`, `keeps_copyNeed`,
  `keeps_sureRequireLook`, `keeps_medeLoop`, `keeps_crashNeed`,
  `keeps_intoLoop`, ...
* `run_keeps`: every run of `run` from a state that does not drop, for a
  goal whose registers are below `re`, keeps `BelowIn lo` for every `lo`, and
  returns a `next` whose registers are below the new `re`; `run_below`: fact
  (i5) of the run.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Needs and goals below a bound -/

/-- The registers of `ned` are below `n`. -/
def NB (n : Nat) (ned : Need) : Prop := ∀ r, NMem ned r → r < n

theorem NB.mono {n m : Nat} {ned : Need} (h : NB n ned) (hm : n ≤ m) : NB m ned :=
  fun r hr => Nat.lt_of_lt_of_le (h r hr) hm

theorem nb_none (n : Nat) : NB n Need.none := fun _ h => absurd h (by simp [NMem])

theorem nb_this {n r : Nat} (h : r < n) : NB n (Need.this r) := fun _ e => by
  simp only [NMem] at e; rw [e]; exact h

/-- The registers of a goal (its need and the arguments of its jumps) are
below `n`. -/
def GoalIn (n : Nat) : CGoal S → Prop
  | CGoal.next laz th => NB n laz.ned ∧ JmpIn (· < n) th
  | CGoal.pick z o => JmpIn (· < n) z ∧ JmpIn (· < n) o
  | CGoal.done => True

/-- The registers of a `next` are below `n`. -/
def NextIn (n : Nat) (nex : Next S) : Prop := NB n nex.laz.ned ∧ JmpIn (· < n) nex.th

theorem NextIn.mono {n m : Nat} {nex : Next S} (h : NextIn n nex) (hm : n ≤ m) : NextIn m nex :=
  ⟨h.1.mono hm, h.2.mono fun _ hx => Nat.lt_of_lt_of_le hx hm⟩

theorem GoalIn.mono {n m : Nat} {goal : CGoal S} (h : GoalIn n goal) (hm : n ≤ m) : GoalIn m goal := by
  have k : ∀ x, x < n → x < m := fun _ hx => Nat.lt_of_lt_of_le hx hm
  cases goal with
  | next laz th => exact ⟨h.1.mono hm, h.2.mono k⟩
  | pick z o => exact ⟨h.1.mono k, h.2.mono k⟩
  | done => trivial

/-! ## Runs that keep (i5) -/

/-- **`g'` keeps every `BelowIn lo` of `g`**, has at least its registers, and
the same mode. -/
structure Keeps (g g' : Gen Map) : Prop where
  bel : ∀ lo, BelowIn lo g → BelowIn lo g'
  le : g.re ≤ g'.re
  drop : g'.drop = g.drop
  bo : g.bo ≤ g'.bo

theorem Keeps.refl (g : Gen Map) : Keeps g g := ⟨fun _ h => h, Nat.le_refl _, rfl, Nat.le_refl _⟩

theorem Keeps.trans {g0 g1 g2 : Gen Map} (a : Keeps g0 g1) (b : Keeps g1 g2) : Keeps g0 g2 :=
  ⟨fun lo h => b.bel lo (a.bel lo h), Nat.le_trans a.le b.le, b.drop.trans a.drop, Nat.le_trans a.bo b.bo⟩

theorem Keeps.dropF {g g' : Gen Map} (k : Keeps g g') (hd : g.drop = false) : g'.drop = false := k.drop.trans hd

theorem keeps_reg (g : Gen Map) (k : Nat) (hk : g.re ≤ k) : Keeps g { g with re := k } :=
  ⟨fun _ h => belowIn_re h k hk, hk, rfl, Nat.le_refl _⟩

theorem keeps_re {g g' : Gen Map} {r : Nat} (h : (re : CM Map Nat) g = some (r, g')) :
    r = g.re ∧ g'.re = g.re + 1 ∧ Keeps g g' := by
  rw [re_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, keeps_reg g _ (Nat.le_succ _)⟩

theorem keeps_emit {g g' : Gen Map} {b : Blob} {o : Nat} (hd : g.drop = false) (hb : BlobIn (· < g.re) b)
    (h : (emit b : CM Map Nat) g = some (o, g')) : Keeps g g' ∧ g'.re = g.re := by
  have e := h
  rw [emit_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, rfl⟩ := e
  exact ⟨⟨fun _ hl => belowIn_emit hl hd hb h, Nat.le_refl _, rfl, Nat.le_succ _⟩, rfl⟩

theorem addOps_re {g g' : Gen Map} {o : Nat} {ops : List Pole} {u : Unit} (h : addOps o ops g = some (u, g')) :
    g'.re = g.re ∧ g'.drop = g.drop ∧ g'.bo = g.bo := by
  unfold addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg hd] at h
    obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    rw [← e.2]; exact ⟨rfl, rfl, rfl⟩

theorem keeps_addOps {g g' : Gen Map} {o : Nat} {ops : List Pole} {u : Unit} (hA : RegsIn (· < g.re) ops)
    (h : addOps o ops g = some (u, g')) : Keeps g g' ∧ g'.re = g.re := by
  cases u
  obtain ⟨e1, e2, e3⟩ := addOps_re h
  exact ⟨⟨fun _ hl => belowIn_addOps hl (Or.inr hA) h, Nat.le_of_eq e1.symm, e2, Nat.le_of_eq e3.symm⟩, e1⟩

/-- The registers of an op, by cases. -/
theorem regsIn_one {P : Nat → Prop} {p : Pole} (h : ∀ x ∈ poleRegs p, P x) : RegsIn P [p] :=
  RegsIn.cons (p := p) h (RegsIn.nil P)

/-- A block with no parameters and no body whose terminator mentions only
registers that satisfy `P`. -/
theorem blobIn_fin {P : Nat → Prop} {f : Termin} (h : FinIn P f) : BlobIn P ⟨[], [], f⟩ :=
  ⟨fun _ hx => absurd hx (List.not_mem_nil), RegsIn.nil P, h⟩

theorem keeps_of_gen {g g' : Gen Map} (e : g' = { g with re := g'.re }) (le : g.re ≤ g'.re) : Keeps g g' := by
  rw [e]; exact keeps_reg g _ le

theorem regsIn_mov {P : Nat → Prop} {s d : Nat} {ops : List Pole} (hs : P s) (hd : P d) (hA : RegsIn P ops) :
    RegsIn P (Pole.mov s d :: ops) :=
  RegsIn.cons (p := Pole.mov s d) (fun x hx => by
    simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with e | e <;> rw [e] <;> assumption) hA

theorem regsIn_con {P : Nat → Prop} {h t d : Nat} {ops : List Pole} (hh : P h) (ht : P t) (hd : P d)
    (hA : RegsIn P ops) : RegsIn P (Pole.con h t d :: ops) :=
  RegsIn.cons (p := Pole.con h t d) (fun x hx => by
    simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with e | e | e <;> rw [e] <;> assumption) hA

/-! ## The arms that take needs apart and copy them -/

theorem keeps_must {ned n : Need} {r : Nat} {g g' : Gen Map} (hn : NB g.re ned) (h : must ned g = some ((r, n), g')) :
    Keeps g g' ∧ NB g'.re n ∧ r < g'.re := by
  obtain ⟨e, le, m1, m2, _⟩ := must_spec h
  refine ⟨keeps_of_gen e le, fun y hy => ?_, ?_⟩
  · rcases m1 y hy with h1 | h1
    · exact Nat.lt_of_lt_of_le (hn y h1) le
    · exact h1.2
  · rcases m2 with h1 | h1
    · exact Nat.lt_of_lt_of_le (hn r h1) le
    · exact h1.2

theorem keeps_splitNeed {ned : Need} {o : Nat} {g g' : Gen Map} {x : Need × Need} (hn : NB g.re ned)
    (h : splitNeed ned o g = some (x, g')) : Keeps g g' ∧ NB g'.re x.1 ∧ NB g'.re x.2 := by
  cases ned with
  | pair p q =>
    simp only [splitNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Keeps.refl _, fun r hr => hn r (Or.inl hr), fun r hr => hn r (Or.inr hr)⟩
  | none =>
    simp only [splitNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Keeps.refl _, nb_none _, nb_none _⟩
  | this r =>
    simp only [splitNeed] at h
    obtain ⟨hh, g1, h1, h⟩ := bind_some h
    obtain ⟨t, g2, h2, h⟩ := bind_some h
    obtain ⟨u, g3, h3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e1, r1, k1⟩ := keeps_re h1
    obtain ⟨e2, r2, k2⟩ := keeps_re h2
    have hr : r < g.re := hn r rfl
    obtain ⟨k3, r3⟩ := keeps_addOps (regsIn_con (by omega) (by omega) (by omega) (RegsIn.nil _)) h3
    exact ⟨k1.trans (k2.trans k3), nb_this (by omega), nb_this (by omega)⟩
  | both r hd tl =>
    simp only [splitNeed] at h
    obtain ⟨⟨r1, n1⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨r2, n2⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨u, g3, h3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hr : r < g.re := hn r (Or.inl rfl)
    obtain ⟨k1, n1b, r1b⟩ := keeps_must (fun y hy => hn y (Or.inr (Or.inl hy))) h1
    obtain ⟨k2, n2b, r2b⟩ := keeps_must (NB.mono (n := g.re) (fun y hy => hn y (Or.inr (Or.inr hy))) k1.le) h2
    have l1 := k1.le
    have l2 := k2.le
    obtain ⟨k3, r3⟩ := keeps_addOps (regsIn_con (by omega) (by omega) (by omega) (RegsIn.nil _)) h3
    exact ⟨k1.trans (k2.trans k3), (n1b.mono l2).mono (Nat.le_of_eq r3.symm), n2b.mono (Nat.le_of_eq r3.symm)⟩

/-- **The ops of `+copy-need-make-ops` mention registers of the two needs
or fresh ones.** -/
theorem copyNeed_regs : ∀ (a b : Need) (ops : List Pole) (g g' : Gen Map) (x : Need × List Pole),
    copyNeed a b ops g = some (x, g') → NB g.re a → NB g.re b → RegsIn (· < g.re) ops → RegsIn (· < g'.re) x.2 := by
  intro a
  induction a with
  | none =>
    intro b ops g g' x h _ _ hA
    simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hA
  | this rl =>
    intro b ops g g' x h ha hb hA
    have hl : rl < g.re := ha rl rfl
    cases b with
    | none =>
      simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | this rr =>
      simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact regsIn_mov hl (hb rr rfl) hA
    | both xr hr tr =>
      simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact regsIn_mov (hb xr (Or.inl rfl)) hl hA
    | pair p q =>
      simp only [copyNeed, bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact regsIn_mov (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hl) (hA.mono fun _ e => Nat.lt_succ_of_lt e)
  | pair pl ql ihp ihq =>
    intro b ops g g' x h ha hb hA
    cases b with
    | none =>
      simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | this rr =>
      simp only [copyNeed, bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact regsIn_mov (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (hb rr rfl)) (hA.mono fun _ e => Nat.lt_succ_of_lt e)
    | pair pr qr =>
      simp only [copyNeed] at h
      obtain ⟨⟨a1, o1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨a2, o2⟩, g2, h2, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, c1⟩ := copyNeed_spec _ _ _ _ _ _ h1
      have l1 := c1.le
      exact ihq _ _ _ _ (a2, o2) h2 (fun y hy => Nat.lt_of_lt_of_le (ha y (Or.inr hy)) l1)
        (fun y hy => Nat.lt_of_lt_of_le (hb y (Or.inr hy)) l1)
        (ihp _ _ _ _ _ h1 (fun y hy => ha y (Or.inl hy)) (fun y hy => hb y (Or.inl hy)) hA)
    | both xr hr tr =>
      simp only [copyNeed] at h
      obtain ⟨⟨a1, o1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨a2, o2⟩, g2, h2, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, c1⟩ := copyNeed_spec _ _ _ _ _ _ h1
      have l1 := c1.le
      exact ihq _ _ _ _ (a2, o2) h2 (fun y hy => Nat.lt_of_lt_of_le (ha y (Or.inr hy)) l1)
        (fun y hy => Nat.lt_of_lt_of_le (hb y (Or.inr (Or.inr hy))) l1)
        (ihp _ _ _ _ _ h1 (fun y hy => ha y (Or.inl hy)) (fun y hy => hb y (Or.inr (Or.inl hy))) hA)
  | both rl hl tl ihh iht =>
    intro b ops g g' x h ha hb hA
    have hrl : rl < g.re := ha rl (Or.inl rfl)
    cases b with
    | none =>
      simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | this rr =>
      simp only [copyNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact regsIn_mov hrl (hb rr rfl) hA
    | pair pr qr =>
      simp only [copyNeed] at h
      obtain ⟨xr, g0', h0, h⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      obtain ⟨⟨a1, o1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨a2, o2⟩, g2, h2, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, c1⟩ := copyNeed_spec _ _ _ _ _ _ h1
      have l1 := c1.le
      have s : ∀ y, y < g.re → y < g.re + 1 := fun _ e => Nat.lt_succ_of_lt e
      exact iht _ _ _ _ (a2, o2) h2 (fun y hy => Nat.lt_of_lt_of_le (s _ (ha y (Or.inr (Or.inr hy)))) l1)
        (fun y hy => Nat.lt_of_lt_of_le (s _ (hb y (Or.inr hy))) l1)
        (ihh _ _ _ _ _ h1 (fun y hy => s _ (ha y (Or.inr (Or.inl hy)))) (fun y hy => s _ (hb y (Or.inl hy)))
          (regsIn_mov (Nat.lt_succ_self _) (s _ hrl) (hA.mono s)))
    | both xr hr tr =>
      simp only [copyNeed] at h
      obtain ⟨⟨a1, o1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨a2, o2⟩, g2, h2, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, c1⟩ := copyNeed_spec _ _ _ _ _ _ h1
      have l1 := c1.le
      exact iht _ _ _ _ (a2, o2) h2 (fun y hy => Nat.lt_of_lt_of_le (ha y (Or.inr (Or.inr hy))) l1)
        (fun y hy => Nat.lt_of_lt_of_le (hb y (Or.inr (Or.inr hy))) l1)
        (ihh _ _ _ _ _ h1 (fun y hy => ha y (Or.inr (Or.inl hy))) (fun y hy => hb y (Or.inr (Or.inl hy)))
          (regsIn_mov (hb xr (Or.inl rfl)) hrl hA))

theorem keeps_copyNeed {a b : Need} {g g' : Gen Map} {x : Need × List Pole} (h : copyNeed a b [] g = some (x, g'))
    (ha : NB g.re a) (hb : NB g.re b) : Keeps g g' ∧ NB g'.re x.1 ∧ RegsIn (· < g'.re) x.2 := by
  obtain ⟨_, _, c⟩ := copyNeed_spec _ _ _ _ _ _ h
  refine ⟨keeps_of_gen c.gen c.le, fun y hy => ?_, copyNeed_regs _ _ _ _ _ _ h ha hb (RegsIn.nil _)⟩
  rcases c.mem y hy with e | e
  · rcases e with e | e
    · exact Nat.lt_of_lt_of_le (ha y e) c.le
    · exact Nat.lt_of_lt_of_le (hb y e) c.le
  · exact e.2

theorem keeps_sureRequireLook {sur : Sure S} {ned : Need} {g g' : Gen Map} (hn : NB g.re sur.ned)
    (h : sureRequireLook sur g = some (ned, g')) : Keeps g g' ∧ NB g'.re ned := by
  have L := sureRequireLook_spec h
  obtain ⟨k, e⟩ := L.gen
  refine ⟨by rw [e]; exact keeps_reg g k (by have := L.le; rw [e] at this; exact this), fun y hy => ?_⟩
  rcases L.mem y hy with e' | e'
  · exact Nat.lt_of_lt_of_le (hn y e') L.le
  · exact e'.2

theorem regsIn_single {P : Nat → Prop} {p : Pole} (h : ∀ x ∈ poleRegs p, P x) (A : List Pole) (hA : RegsIn P A) :
    RegsIn P (p :: A) := RegsIn.cons (p := p) h hA

theorem jmpIn_one {P : Nat → Prop} {r o : Nat} (h : P r) : JmpIn P ⟨[some r], o⟩ := fun x hx => by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Option.some.injEq] at hx
  rw [hx]; exact h

theorem fill_regs {n : Nat} {ned : Need} (hn : NB n ned) : RegsIn (· < n) ((flattenNeed ned).map fun x => Pole.imm (A 0) x) := by
  intro q hq x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rw [hx]; exact hn y ((mem_flatten ned y).mp hy)

/-! ## Constants and crashes -/

theorem keeps_crashNeed {o : Nat} {atom : Sum Nat Nat} {ned : Need} {g g' : Gen Map} {u : Unit}
    (hn : NB g.re ned) (ha : ∀ p, atom = Sum.inr p → p < g.re) (h : crashNeed o atom ned g = some (u, g')) :
    Keeps g g' := by
  cases atom with
  | inr p =>
    simp only [crashNeed] at h
    exact (keeps_addOps (regsIn_single (p := Pole.cel p) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rw [hx]; exact ha p rfl) _ (fun q hq => fill_regs hn q (crashFill_sub p ned hq))) h).1
  | inl n =>
    simp only [crashNeed, bind_apply, re_apply, Option.bind_some] at h
    have s : g.re < g.re + 1 := Nat.lt_succ_self _
    refine (keeps_reg g _ (Nat.le_succ _)).trans (keeps_addOps (regsIn_single (p := Pole.imm (A n) g.re) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rw [hx]; exact s) _ (regsIn_single (p := Pole.cel g.re) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rw [hx]; exact s) _ (fill_regs (hn.mono (Nat.le_succ _))))) h).1

theorem keeps_medeLoop {o : Nat} : ∀ (som : Noun) (ned : Need) (g g' : Gen Map) (u : Unit),
    NB g.re ned → medeLoop o som ned g = some (u, g') → Keeps g g'
  | _, Need.none, g, g', u, _, h => by
    simp only [medeLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact Keeps.refl g
  | som, Need.this r, g, g', u, hn, h => by
    simp only [medeLoop] at h
    exact (keeps_addOps (regsIn_single (p := Pole.imm som r) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rw [hx]; exact hn r rfl) _ (RegsIn.nil _)) h).1
  | Noun.atom n, Need.pair p q, g, g', u, hn, h => by
    simp only [medeLoop] at h
    exact keeps_crashNeed hn (fun _ e => by cases e) h
  | Noun.cell a b, Need.pair p q, g, g', u, hn, h => by
    simp only [medeLoop] at h
    obtain ⟨u1, g1, h1, h2⟩ := bind_some h
    have k1 := keeps_medeLoop a p g g1 u1 (fun y hy => hn y (Or.inl hy)) h1
    exact k1.trans (keeps_medeLoop b q g1 g' u (NB.mono (n := g.re) (fun y hy => hn y (Or.inr hy)) k1.le) h2)
  | Noun.atom n, Need.both r hh t, g, g', u, hn, h => by
    simp only [medeLoop] at h
    exact keeps_crashNeed hn (fun _ e => by cases e) h
  | Noun.cell a b, Need.both r hh t, g, g', u, hn, h => by
    simp only [medeLoop] at h
    obtain ⟨u0, g0, h0, h⟩ := bind_some h
    obtain ⟨k0, _⟩ := keeps_addOps (regsIn_single (p := Pole.imm (C a b) r) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rw [hx]; exact hn r (Or.inl rfl)) _ (RegsIn.nil _)) h0
    obtain ⟨u1, g1, h1, h2⟩ := bind_some h
    have k1 := keeps_medeLoop a hh g0 g1 u1 (NB.mono (n := g.re) (fun y hy => hn y (Or.inr (Or.inl hy))) k0.le) h1
    exact k0.trans (k1.trans (keeps_medeLoop b t g1 g' u
      (NB.mono (n := g.re) (fun y hy => hn y (Or.inr (Or.inr hy))) (Nat.le_trans k0.le k1.le)) h2))

theorem keeps_mede {th : Jmp} {som : Noun} {laz : Sure S} {g g' : Gen Map} {o : Nat} (hd : g.drop = false)
    (hn : NB g.re laz.ned) (hj : JmpIn (· < g.re) th) (h : mede th som laz g = some (o, g')) : Keeps g g' := by
  unfold mede at h
  obtain ⟨o1, g1, h1, h⟩ := bind_some h
  obtain ⟨k1, _⟩ := keeps_emit hd (blobIn_fin (f := Termin.hop th) hj) h1
  obtain ⟨g2, g2', h2, h⟩ := bind_some h
  rw [get_apply] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rw [k1.dropF hd] at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨ned, g3, h3, h⟩ := bind_some h
  obtain ⟨k3, n3⟩ := keeps_sureRequireLook (hn.mono k1.le) h3
  obtain ⟨u4, g4, h4, h⟩ := bind_some h
  have k4 := keeps_medeLoop _ _ _ _ _ n3 h4
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact k1.trans (k3.trans k4)

/-! ## The blocks of `%3`, `%5` and `+simple-next` -/

theorem keeps_forl {r o : Nat} {g g' : Gen Map} {x : Nat × Nat} (hd : g.drop = false) (hr : r < g.re)
    (h : forl r o g = some (x, g')) : Keeps g g' := by
  unfold forl at h
  obtain ⟨r0, g1, h1, h⟩ := bind_some h
  obtain ⟨e1, q1, k1⟩ := keeps_re h1
  obtain ⟨r1, g2, h2, h⟩ := bind_some h
  obtain ⟨e2, q2, k2⟩ := keeps_re h2
  have d2 := (k1.trans k2).dropF hd
  obtain ⟨barg, g3, h3, h⟩ := bind_some h
  obtain ⟨k3, q3⟩ := keeps_emit (b := ⟨[r], [], Termin.hop (jmp0 o)⟩) d2 ⟨fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rw [hx]; omega, RegsIn.nil _, jmpIn_jmp0 _ o⟩ h3
  obtain ⟨if0, g4, h4, h⟩ := bind_some h
  obtain ⟨k4, q4⟩ := keeps_emit (b := ⟨[], [Pole.imm (A 0) r0], Termin.hop ⟨[some r0], barg⟩⟩) (k3.dropF d2) ⟨fun x hx => absurd hx (List.not_mem_nil),
    regsIn_single (p := Pole.imm (A 0) r0) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; rw [hx]; omega) _ (RegsIn.nil _),
    jmpIn_one (P := (· < g3.re)) (by omega)⟩ h4
  obtain ⟨if1, g5, h5, h⟩ := bind_some h
  obtain ⟨k5, q5⟩ := keeps_emit (b := ⟨[], [Pole.imm (A 1) r1], Termin.hop ⟨[some r1], barg⟩⟩) (k4.dropF (k3.dropF d2)) ⟨fun x hx => absurd hx (List.not_mem_nil),
    regsIn_single (p := Pole.imm (A 1) r1) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; rw [hx]; omega) _ (RegsIn.nil _),
    jmpIn_one (P := (· < g4.re)) (by omega)⟩ h5
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact k1.trans (k2.trans (k3.trans (k4.trans k5)))

theorem keeps_doneBlocks {g g' : Gen Map} {x : Nat × Nat} (hd : g.drop = false)
    (h : (doneBlocks : CM Map (Nat × Nat)) g = some (x, g')) : Keeps g g' := by
  unfold doneBlocks at h
  obtain ⟨r0, g1, h1, h⟩ := bind_some h
  obtain ⟨e1, q1, k1⟩ := keeps_re h1
  obtain ⟨r1, g2, h2, h⟩ := bind_some h
  obtain ⟨e2, q2, k2⟩ := keeps_re h2
  have d2 := (k1.trans k2).dropF hd
  obtain ⟨o0, g3, h3, h⟩ := bind_some h
  obtain ⟨k3, q3⟩ := keeps_emit (b := ⟨[], [Pole.imm (A 0) r0], Termin.don r0⟩) d2 ⟨fun x hx => absurd hx (List.not_mem_nil),
    regsIn_single (p := Pole.imm (A 0) r0) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; rw [hx]; omega) _ (RegsIn.nil _),
    show r0 < g2.re by omega⟩ h3
  obtain ⟨o1, g4, h4, h⟩ := bind_some h
  obtain ⟨k4, q4⟩ := keeps_emit (b := ⟨[], [Pole.imm (A 1) r1], Termin.don r1⟩) (k3.dropF d2) ⟨fun x hx => absurd hx (List.not_mem_nil),
    regsIn_single (p := Pole.imm (A 1) r1) (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; rw [hx]; omega) _ (RegsIn.nil _),
    show r1 < g3.re by omega⟩ h4
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact k1.trans (k2.trans (k3.trans k4))

theorem keeps_simpleNext {goal : CGoal S} {g g' : Gen Map} {nex : Next S} (hd : g.drop = false)
    (hg : GoalIn g.re goal) (h : simpleNext goal g = some (nex, g')) : Keeps g g' ∧ NextIn g'.re nex := by
  cases goal with
  | next laz th =>
    simp only [simpleNext, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Keeps.refl _, hg⟩
  | done =>
    simp only [simpleNext] at h
    obtain ⟨r, g1, h1, h⟩ := bind_some h
    obtain ⟨e1, q1, k1⟩ := keeps_re h1
    obtain ⟨o, g2, h2, h⟩ := bind_some h
    obtain ⟨k2, q2⟩ := keeps_emit (k1.dropF hd) (blobIn_fin (f := Termin.don r) (show r < g1.re by omega)) h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k1.trans k2, nb_this (by omega), jmpIn_jmp0 _ _⟩
  | pick z o =>
    simp only [simpleNext] at h
    obtain ⟨r, g1, h1, h⟩ := bind_some h
    obtain ⟨e1, q1, k1⟩ := keeps_re h1
    obtain ⟨o', g2, h2, h⟩ := bind_some h
    have kk : ∀ x, x < g.re → x < g1.re := fun x hx => by omega
    obtain ⟨k2, q2⟩ := keeps_emit (k1.dropF hd)
      (blobIn_fin (f := Termin.brn r z o) ⟨show r < g1.re by omega, hg.1.mono kk, hg.2.mono kk⟩) h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k1.trans k2, nb_this (by omega), jmpIn_jmp0 _ _⟩

theorem keeps_bomb {miss : Option Nat} {g g' : Gen Map} {nex : Next S} (hd : g.drop = false)
    (h : (bomb miss : CM Map (Next S)) g = some (nex, g')) : Keeps g g' ∧ NextIn g'.re nex := by
  simp only [bomb] at h
  obtain ⟨o, g1, h1, h⟩ := bind_some h
  obtain ⟨k1, _⟩ := keeps_emit hd (blobIn_fin (f := Termin.bom miss) trivial) h1
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨k1, nb_none _, jmpIn_jmp0 _ _⟩

/-! ## `+split`, `+into`, `+copy` -/

theorem nb_rollTack {n : Nat} : ∀ (tack : List (Bool × Need)) (acc : Need), NB n acc → (∀ e ∈ tack, NB n e.2) →
    NB n (tack.foldl (fun acc e => side e.1 acc e.2) acc)
  | [], _, ha, _ => ha
  | e :: tack, _, ha, ht => nb_rollTack tack _
      (fun y hy => ((nmem_side _ _ _ y).mp hy).elim (ha y) (ht e (List.mem_cons_self ..) y))
      (fun x hx => ht x (List.mem_cons_of_mem _ hx))

theorem keeps_intoLoop {o : Nat} : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g g' : Gen Map) (x : Need × Need), intoLoop o axe ned tack ops g = some (x, g') →
    NB g.re ned → (∀ e ∈ tack, NB g.re e.2) → RegsIn (· < g.re) ops → Keeps g g' ∧ NB g'.re x.1 ∧ NB g'.re x.2 := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
  intro ned tack ops g g' x h hc ht hA
  rw [intoLoop] at h
  by_cases h1 : axe ≤ 1
  · rw [dif_pos h1] at h
    obtain ⟨u, g1, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, e⟩ := keeps_addOps hA h2
    exact ⟨k, hc.mono (Nat.le_of_eq e.symm),
      nb_rollTack tack Need.none (nb_none _) (fun e' he => (ht e' he).mono (Nat.le_of_eq e.symm))⟩
  rw [dif_neg h1] at h
  have lt := mas_lt axe (by omega)
  cases ned with
  | none =>
    exact ih _ lt _ _ _ _ _ _ h (nb_none _) (by
      intro e he; rcases List.mem_cons.mp he with e' | he
      · rw [e']; exact nb_none _
      · exact ht e he) hA
  | this r =>
    simp only at h
    obtain ⟨l, g1, h1', h⟩ := bind_some h
    obtain ⟨r', g2, h2, h⟩ := bind_some h
    obtain ⟨e1, q1, k1⟩ := keeps_re h1'
    obtain ⟨e2, q2, k2⟩ := keeps_re h2
    have hr : r < g.re := hc r rfl
    obtain ⟨k, n1, n2⟩ := ih _ lt _ _ _ _ _ _ h (nb_this (by split <;> omega)) (by
      intro e he; rcases List.mem_cons.mp he with e' | he
      · rw [e']; exact nb_this (by split <;> omega)
      · exact (ht e he).mono (by omega)) (regsIn_con (by omega) (by omega) (by omega) (hA.mono fun _ e => by omega))
    exact ⟨k1.trans (k2.trans k), n1, n2⟩
  | pair p q =>
    simp only at h
    exact ih _ lt _ _ _ _ _ _ h (by split <;> first | exact fun y hy => hc y (Or.inl hy) | exact fun y hy => hc y (Or.inr hy))
      (by
        intro e he; rcases List.mem_cons.mp he with e' | he
        · rw [e']; show NB _ (if _ then _ else _); split
          · exact fun y hy => hc y (Or.inr hy)
          · exact fun y hy => hc y (Or.inl hy)
        · exact ht e he) hA
  | both r hh t =>
    simp only at h
    obtain ⟨⟨lr, ln⟩, g1, h1', h⟩ := bind_some h
    obtain ⟨⟨rr, rn⟩, g2, h2, h⟩ := bind_some h
    have hr : r < g.re := hc r (Or.inl rfl)
    obtain ⟨k1, nl, rl⟩ := keeps_must (fun y hy => hc y (Or.inr (Or.inl hy))) h1'
    obtain ⟨k2, nr, rr2⟩ := keeps_must (NB.mono (n := g.re) (fun y hy => hc y (Or.inr (Or.inr hy))) k1.le) h2
    have l1 := k1.le
    have l2 := k2.le
    obtain ⟨k, n1, n2⟩ := ih _ lt _ _ _ _ _ _ h (by split; exact nl.mono l2; exact nr) (by
      intro e he; rcases List.mem_cons.mp he with e' | he
      · rw [e']; show NB _ (if _ then _ else _); split
        · exact nr
        · exact nl.mono l2
      · exact (ht e he).mono (by omega)) (regsIn_con (by omega) (by omega) (by omega) (hA.mono fun _ e => by omega))
    exact ⟨k1.trans (k2.trans k), n1, n2⟩

theorem keeps_split {laz : Sure S} {th : Jmp} {g g' : Gen Map} {x : Sure S × Sure S × Nat} (hd : g.drop = false)
    (hn : NB g.re laz.ned) (hj : JmpIn (· < g.re) th) (h : Comp.split ⟨laz, th⟩ g = some (x, g')) :
    Keeps g g' ∧ NB g'.re x.1.ned ∧ NB g'.re x.2.1.ned := by
  simp only [Comp.split] at h
  obtain ⟨o, g0, h0, h⟩ := bind_some h
  obtain ⟨k0, _⟩ := keeps_emit hd (blobIn_fin (f := Termin.hop th) hj) h0
  obtain ⟨⟨sh, st⟩, g1, h2, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [splitSure] at h2
  obtain ⟨⟨lh, lt⟩, _, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨⟨⟨nh, nt⟩, g2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  obtain ⟨k3, n1, n2⟩ := keeps_splitNeed (hn.mono k0.le) h3
  exact ⟨k0.trans k3, n1, n2⟩

theorem keeps_copy {first : Next S} {second : Sure S} {g g' : Gen Map} {nex : Next S} (hd : g.drop = false)
    (h1 : NextIn g.re first) (h2 : NB g.re second.ned) (h : copy first second g = some (nex, g')) :
    Keeps g g' ∧ NextIn g'.re nex := by
  simp only [copy] at h
  obtain ⟨o, g0, h0, h⟩ := bind_some h
  obtain ⟨k0, _⟩ := keeps_emit hd (blobIn_fin (f := Termin.hop first.th) h1.2) h0
  obtain ⟨laz, g1, h1', h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [copyLazy] at h1'
  obtain ⟨⟨n1, o1⟩, g2, h2', h1'⟩ := bind_some h1'
  obtain ⟨k2, nb2, rg2⟩ := keeps_copyNeed h2' (h1.1.mono k0.le) (h2.mono k0.le)
  obtain ⟨u, g3, h3, h1'⟩ := bind_some h1'
  obtain ⟨k3, e3⟩ := keeps_addOps rg2 h3
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  exact ⟨k0.trans (k2.trans k3), nb2.mono (Nat.le_of_eq e3.symm), jmpIn_jmp0 _ _⟩

theorem keeps_into {nex : Next S} {axe : Nat} {g g' : Gen Map} {x : Sure S × Sure S × Nat} (hd : g.drop = false)
    (hn : NextIn g.re nex) (h : into nex axe g = some (x, g')) :
    Keeps g g' ∧ NB g'.re x.1.ned ∧ NB g'.re x.2.1.ned := by
  simp only [into] at h
  obtain ⟨o, g0, h0, h⟩ := bind_some h
  obtain ⟨k0, _⟩ := keeps_emit hd (blobIn_fin (f := Termin.hop nex.th) hn.2) h0
  obtain ⟨⟨sd, sr⟩, g1, h2, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [intoSure] at h2
  obtain ⟨⟨ld, lr⟩, _, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨⟨⟨nd, nr⟩, g2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  simp only [intoNeed] at h3
  by_cases a0 : axe = 0
  · simp [a0] at h3
  rw [if_neg a0] at h3
  by_cases a1 : axe = 1
  · rw [if_pos a1] at h3
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
    exact ⟨k0, hn.1.mono k0.le, nb_none _⟩
  rw [if_neg a1] at h3
  obtain ⟨k3, n1, n2⟩ := keeps_intoLoop _ _ _ _ _ _ _ h3 (hn.1.mono k0.le) (fun e he => by simp at he) (RegsIn.nil _)
  exact ⟨k0.trans k3, n1, n2⟩

/-! ## `+collapse-lazy-atom` -/

/-- The registers of the ops of one call of the gate: the source and the need's. -/
theorem colOps_regsIn {P : Nat → Prop} {r src : Nat} {ned : Need} (hs : colPut r ned = true → P src)
    (hn : ∀ x, NMem ned x → P x) : RegsIn P (colOps r src ned) := by
  by_cases hp : colPut r ned = true
  · have fill : RegsIn P (((flattenNeed ned).filter (· != src)).map fun x => Pole.imm (A 0) x) := by
      intro q hq x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      simp only [poleRegs, List.mem_singleton] at hx
      subst hx
      exact hn _ ((mem_flatten ned _).mp (List.mem_filter.mp hy).1)
    have cel : ∀ x ∈ poleRegs (Pole.cel src), P x := fun x hx => by
      simp only [poleRegs, List.mem_singleton] at hx; rw [hx]; exact hs hp
    cases ned with
    | none => simp [colPut] at hp
    | this r' => rw [colOps_this (by simpa [colPut] using hp)]; exact regsIn_mov (hs hp) (hn r' rfl) (RegsIn.nil P)
    | pair p q => rw [colOps_pair]; exact RegsIn.cons cel fill
    | both x p q => rw [colOps_both]; exact RegsIn.cons cel fill
  · rw [colOps_nil (by simpa using hp)]; exact RegsIn.nil P

/-- **The registers the walk of the gate puts at a block** satisfy any `P` that holds of `r`,
of the visits' needs and of the walk's fresh registers. -/
theorem ColWalk.regsP {P : Nat → Prop} {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)}
    (W : ColWalk r there g g' vs) (hr : P r) (hs : ∀ v ∈ vs, ∀ x, NMem v.s.ned x → P x)
    (hf : ∀ x, g.re ≤ x → x < g'.re → P x) (k : Nat) : RegsIn P (colOpsAt r k vs) := by
  intro p hp x hx
  obtain ⟨v, hv, -, hpv⟩ := colOpsAt_mem hp
  have R := W.rng.2 v hv
  refine colOps_regsIn (P := P) (fun hp' => ?_) (fun y hy => ?_) p hpv x hx
  · rcases W.src hv hp' with e | ⟨h1, h2, -⟩
    · rw [e]; exact hr
    · exact hf _ h1 h2
  · rcases ((W.vis v hv).sureOK ({ g with re := v.lo } : Gen Map) rfl).mem y hy with h | ⟨h1, h2⟩
    · exact hs v hv y h
    · simp only at h1 h2; exact hf _ (by omega) (by omega)

/-- **The walk of the gate keeps (i5)** when `r` and the visits' needs are below `re`. -/
theorem ColWalk.keeps {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)} (W : ColWalk r there g g' vs)
    (hr : r < g.re) (hs : ∀ v ∈ vs, NB g.re v.s.ned) : Keeps g g' := by
  have k : ∀ x, x < g.re → x < g'.re := fun x hx => Nat.lt_of_lt_of_le hx W.le
  refine ⟨fun lo hl o b h1 h2 hb => ?_, W.le, W.drop, Nat.le_of_eq W.bo.symm⟩
  obtain ⟨b0, hb0, rfl⟩ := W.back hb
  have B := hl o b0 h1 (by rw [← W.bo]; exact h2) hb0
  exact ⟨fun x hx => k x (B.1 x hx), (W.regsP (k r hr) (fun v hv x hx => k x (hs v hv x hx))
    (fun x _ h => h) o).append (B.2.1.mono k), B.2.2.mono k⟩

/-- **The head of `+collapse-lazy-atom` keeps (i5)**, and its register is below `re`. -/
theorem ColHead.keeps {g1 gH : Gen Map} {t r there : Nat} {nedS : Need} (H : ColHead g1 t nedS r there gH)
    (hd : g1.drop = false) (hn : NB g1.re nedS) : Keeps g1 gH ∧ r < gH.re := by
  cases nedS with
  | this d => obtain ⟨rfl, -, rfl⟩ := H; exact ⟨Keeps.refl _, hn _ rfl⟩
  | none => obtain ⟨rfl, -, rfl⟩ := H; exact ⟨keeps_reg _ _ (Nat.le_succ _), Nat.lt_succ_self _⟩
  | pair p q =>
    obtain ⟨rfl, -, rfl⟩ := H
    exact ⟨(keeps_reg _ _ (Nat.le_succ _)).trans (keeps_emit (g := { g1 with re := g1.re + 1 }) hd
      (blobIn_fin (f := Termin.bom Option.none) trivial) (emit_apply _ _)).1, Nat.lt_succ_self _⟩
  | both x p q =>
    obtain ⟨rfl, -, rfl⟩ := H
    exact ⟨(keeps_emit hd (blobIn_fin (f := Termin.bom Option.none) trivial) (emit_apply _ _)).1, hn _ (Or.inl rfl)⟩

theorem keeps_collapseLazyAtom {nex : Next S} {g g' : Gen Map} {a : Option (Nat × Nat)} (hd : g.drop = false)
    (hn : NB g.re nex.laz.ned) (h : collapseLazyAtom nex g = some (a, g')) :
    Keeps g g' ∧ ∀ r o, a = some (r, o) → r < g'.re := by
  rw [← collapseLazyAtomL_toL] at h
  obtain ⟨-, ⟨-, rfl, rfl⟩ | ⟨-, nedS, k, r, there, gH, rfl, h1, HH, hD, hW⟩⟩ := collapse_spec h
  · exact ⟨Keeps.refl _, fun _ _ e => by cases e⟩
  obtain ⟨k1, n1⟩ := keeps_sureRequireLook hn h1
  obtain ⟨kH, rH⟩ := HH.keeps hd n1
  have KH := k1.trans kH
  by_cases dH : gH.drop = true
  · rw [hD dH]; exact ⟨KH, fun _ _ e => by cases e; exact rH⟩
  obtain ⟨vs, hvs, W⟩ := hW (by simpa using dH)
  have hs : ∀ v ∈ vs, NB gH.re v.s.ned := fun v hv => by
    have hm : (v.o, v.s) ∈ visits there (ofSure ⟨Need.this r, nex.laz.lok⟩) := hvs ▸ List.mem_map_of_mem hv
    rw [ofSure, visits_ofSure, List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.2]; intro y hy; cases hy; exact rH
  exact ⟨KH.trans (W.keeps rH hs), fun _ _ e => by cases e; exact Nat.lt_of_lt_of_le rH W.le⟩

/-! ## `run` -/

theorem nb_fromSure {n axe : Nat} {sur sur' : Sure S} (h : fromSure axe sur = some sur') (hc : NB n sur.ned) :
    NB n sur'.ned := by
  unfold fromSure at h
  by_cases h0 : axe = 0
  · simp [h0] at h
  simp only [h0, if_false] at h
  by_cases hn : sur.ned = Need.none
  · simp only [hn, if_true] at h
    by_cases h1 : axe = 1
    · simp [h1] at h
    simp only [h1, if_false, Option.some.injEq] at h
    subst h; exact nb_none _
  · simp only [hn, if_false, Option.some.injEq] at h
    subst h; exact fun r hr => hc r (nmem_fromPath _ _ _ hr)

/-- What `run_keeps` proves of one nomm. -/
def KeepIH (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (p : Nomm) : Prop :=
  ∀ (goal : CGoal S) (g g' : Gen Map) (nex : Next S), g.drop = false → GoalIn g.re goal →
    run p goal g = some (nex, g') → Keeps g g' ∧ NextIn g'.re nex

/-- The two runs and the copy of a cons, for a goal `%next`. -/
theorem cons_next_keeps {p q : Nomm} (ihp : KeepIH S Map p) (ihq : KeepIH S Map q)
    {laz : Sure S} {th : Jmp} {g0 g1 : Gen Map} {nex : Next S} (hd : g0.drop = false) (hg : NB g0.re laz.ned)
    (hj : JmpIn (· < g0.re) th)
    (h : (do
      let (hed, tel, o) ← Comp.split ⟨laz, th⟩
      let nexh ← past noCode ⟨hed, jmp0 o⟩ q
      let nex2 ← run q (CGoal.next tel nexh.th)
      let nex2 ← past noCode nex2 p
      let nex1 ← run p (CGoal.next nexh.laz nex2.th)
      copy nex1 nex2.laz : CM Map (Next S)) g0 = some (nex, g1)) : Keeps g0 g1 ∧ NextIn g1.re nex := by
  obtain ⟨⟨hed, tel, o⟩, g2, h2, h⟩ := bind_some h
  obtain ⟨k2, nh, nt⟩ := keeps_split hd hg hj h2
  obtain ⟨nexh, g2', hph, h⟩ := bind_some h
  obtain ⟨rfl, rfl⟩ := past_some hph
  obtain ⟨nex2, g3, h3, h⟩ := bind_some h
  obtain ⟨k3, n3⟩ := ihq (CGoal.next _ _) g2 g3 nex2 (k2.dropF hd) ⟨nt, jmpIn_jmp0 _ _⟩ h3
  obtain ⟨nex2', g3', hp2, h⟩ := bind_some h
  obtain ⟨rfl, rfl⟩ := past_some hp2
  obtain ⟨nex1, g4, h4, h⟩ := bind_some h
  obtain ⟨k4, n4⟩ := ihp (CGoal.next _ _) g3 g4 nex1 (k3.dropF (k2.dropF hd)) ⟨nh.mono k3.le, n3.2⟩ h4
  obtain ⟨k5, n5⟩ := keeps_copy (k4.dropF (k3.dropF (k2.dropF hd))) n4 (n3.1.mono k4.le) h
  exact ⟨k2.trans (k3.trans (k4.trans k5)), n5⟩

/-- The block of a unary op whose register `d` is fresh, then the run of the
operand for that register. -/
theorem unary_keeps {p : Nomm} (ihp : KeepIH S Map p) {b : Blob} {arg : Nat} {g g1 g2 : Gen Map} {o : Nat}
    {nex : Next S} (hd : g.drop = false) (hb : BlobIn (· < g.re) b) (ha : arg < g.re)
    (h1 : (emit b : CM Map Nat) g = some (o, g1))
    (h : run p (CGoal.next (lazyReg arg) (jmp0 o)) g1 = some (nex, g2)) : Keeps g g2 ∧ NextIn g2.re nex := by
  obtain ⟨k1, q1⟩ := keeps_emit hd hb h1
  obtain ⟨k2, n2⟩ := ihp (CGoal.next _ _) _ _ _ (k1.dropF hd) ⟨nb_this (by rw [q1]; exact ha), jmpIn_jmp0 _ _⟩ h
  exact ⟨k1.trans k2, n2⟩

theorem blobIn_one {P : Nat → Prop} {p : Pole} {f : Termin} (hp : ∀ x ∈ poleRegs p, P x) (hf : FinIn P f) :
    BlobIn P ⟨[], [p], f⟩ :=
  ⟨fun _ hx => absurd hx (List.not_mem_nil), regsIn_one hp, hf⟩

theorem poleRegs_lt {n : Nat} {p : Pole} (h : ∀ x ∈ poleRegs p, x < n) : ∀ x ∈ poleRegs p, x < n := h

/-- **Every run of `run` keeps (i5) and returns a `next` below its end**,
from a state that does not drop and for a goal whose registers are below
`re`. -/
theorem run_keeps : ∀ (nm : Nomm), KeepIH S Map nm := by
  intro nm
  induction nm with
  | n0 ax =>
    intro goal g g' nex hd hg h
    simp only [run] at h
    by_cases h0 : ax = 0
    · rw [if_pos h0] at h; exact keeps_bomb hd h
    rw [if_neg h0] at h
    obtain ⟨nex0, g1, h1, h⟩ := bind_some h
    obtain ⟨k1, n1⟩ := keeps_simpleNext hd hg h1
    by_cases ha : ax = 1
    · rw [if_pos ha] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨k1, n1⟩
    rw [if_neg ha] at h
    cases e : «from» ax nex0.laz with
    | none => rw [e] at h; cases h
    | some laz =>
      rw [e] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k1, nb_fromSure e n1.1, n1.2⟩
  | n1 k =>
    intro goal g g' nex hd hg h
    cases goal with
    | done =>
      simp only [run] at h
      obtain ⟨r, g1, h1, h⟩ := bind_some h
      obtain ⟨e1, q1, k1⟩ := keeps_re h1
      obtain ⟨o, g2, h2, h⟩ := bind_some h
      obtain ⟨k2, _⟩ := keeps_emit (k1.dropF hd) (blobIn_one (p := Pole.imm k r) (f := Termin.don r)
        (fun x hx => by simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; omega)
        (show r < g1.re by omega)) h2
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k1.trans k2, nb_none _, jmpIn_jmp0 _ _⟩
    | pick z o =>
      simp only [run] at h
      by_cases h0 : k = A 0
      · rw [if_pos h0] at h
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Keeps.refl _, nb_none _, hg.1⟩
      rw [if_neg h0] at h
      by_cases h1 : k = A 1
      · rw [if_pos h1] at h
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Keeps.refl _, nb_none _, hg.2⟩
      rw [if_neg h1] at h
      exact keeps_bomb hd h
    | next laz th =>
      simp only [run] at h
      obtain ⟨o, g1, h1, h⟩ := bind_some h
      have k1 := keeps_mede hd hg.1 hg.2 h1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k1, nb_none _, jmpIn_jmp0 _ _⟩
  | n7 p q ihp ihq =>
    intro goal g g' nex hd hg h
    simp only [run] at h
    obtain ⟨nexq, g1, h1, h⟩ := bind_some h
    obtain ⟨k1, n1⟩ := ihq goal g g1 nexq hd hg h1
    obtain ⟨k2, n2⟩ := ihp nexq.goal _ _ _ (k1.dropF hd) n1 h
    exact ⟨k1.trans k2, n2⟩
  | n4 p ih =>
    intro goal g g' nex hd hg h
    cases goal with
    | done =>
      simp only [run] at h
      obtain ⟨pro, g1, h1, h⟩ := bind_some h
      obtain ⟨e1, q1, k1⟩ := keeps_re h1
      obtain ⟨arg, g2, h2, h⟩ := bind_some h
      obtain ⟨e2, q2, k2⟩ := keeps_re h2
      obtain ⟨o, g3, h3, h⟩ := bind_some h
      obtain ⟨k3, n3⟩ := unary_keeps ih ((k1.trans k2).dropF hd)
        (blobIn_one (p := Pole.inc arg pro) (f := Termin.don pro)
          (fun x hx => by simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; omega)
          (show pro < g2.re by omega)) (by omega) h3 h
      exact ⟨k1.trans (k2.trans k3), n3⟩
    | pick z o =>
      simp only [run] at h
      obtain ⟨pro, g1, h1, h⟩ := bind_some h
      obtain ⟨e1, q1, k1⟩ := keeps_re h1
      obtain ⟨arg, g2, h2, h⟩ := bind_some h
      obtain ⟨e2, q2, k2⟩ := keeps_re h2
      obtain ⟨o', g3, h3, h⟩ := bind_some h
      have kk : ∀ x, x < g.re → x < g2.re := fun x hx => by omega
      obtain ⟨k3, n3⟩ := unary_keeps ih ((k1.trans k2).dropF hd)
        (blobIn_one (p := Pole.inc arg pro) (f := Termin.brn pro z o)
          (fun x hx => by simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; omega)
          ⟨show pro < g2.re by omega, hg.1.mono kk, hg.2.mono kk⟩) (by omega) h3 h
      exact ⟨k1.trans (k2.trans k3), n3⟩
    | next laz th =>
      simp only [run] at h
      obtain ⟨a, g1, h1, h⟩ := bind_some h
      obtain ⟨k1, r1⟩ := keeps_collapseLazyAtom (nex := ⟨laz, th⟩) hd hg.1 h1
      obtain ⟨⟨pro, th'⟩, g2, h2, h⟩ := bind_some h
      have hp : Keeps g1 g2 ∧ pro < g2.re := by
        cases a with
        | some x =>
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨Keeps.refl _, r1 _ _ rfl⟩
        | none =>
          simp only at h2
          obtain ⟨r, g3, h3, h2⟩ := bind_some h2
          obtain ⟨e3, q3, k3⟩ := keeps_re h3
          by_cases ht : th.args = []
          · rw [if_pos ht] at h2
            simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
            exact ⟨k3, by omega⟩
          · rw [if_neg ht] at h2; cases h2
      obtain ⟨k2, p2⟩ := hp
      obtain ⟨arg, g3, h3, h⟩ := bind_some h
      obtain ⟨e3, q3, k3⟩ := keeps_re h3
      obtain ⟨o, g4, h4, h⟩ := bind_some h
      obtain ⟨k4, n4⟩ := unary_keeps ih ((k1.trans (k2.trans k3)).dropF hd)
        (blobIn_one (p := Pole.inc arg pro) (f := Termin.hop (jmp0 th'))
          (fun x hx => by simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; omega)
          (jmpIn_jmp0 _ _)) (by omega) h4 h
      exact ⟨k1.trans (k2.trans (k3.trans k4)), n4⟩
  | n3 p ih =>
    intro goal g g' nex hd hg h
    cases goal with
    | done =>
      simp only [run] at h
      obtain ⟨⟨o0, o1⟩, g1, h1, h⟩ := bind_some h
      have k1 := keeps_doneBlocks hd h1
      obtain ⟨r, g2, h2, h⟩ := bind_some h
      obtain ⟨e2, q2, k2⟩ := keeps_re h2
      obtain ⟨oc, g3, h3, h⟩ := bind_some h
      obtain ⟨k3, n3⟩ := unary_keeps ih ((k1.trans k2).dropF hd)
        (blobIn_fin (f := Termin.clq r (jmp0 o0) (jmp0 o1)) ⟨show r < g2.re by omega, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)
        (by omega) h3 h
      exact ⟨k1.trans (k2.trans k3), n3⟩
    | pick z o =>
      simp only [run] at h
      obtain ⟨r, g2, h2, h⟩ := bind_some h
      obtain ⟨e2, q2, k2⟩ := keeps_re h2
      obtain ⟨oc, g3, h3, h⟩ := bind_some h
      have kk : ∀ x, x < g.re → x < g2.re := fun x hx => by omega
      obtain ⟨k3, n3⟩ := unary_keeps ih (k2.dropF hd)
        (blobIn_fin (f := Termin.clq r z o) ⟨show r < g2.re by omega, hg.1.mono kk, hg.2.mono kk⟩) (by omega) h3 h
      exact ⟨k2.trans k3, n3⟩
    | next laz th =>
      simp only [run] at h
      by_cases en : noneEquivalent laz = true
      · rw [if_pos en] at h; exact ih _ _ _ _ hd hg h
      rw [if_neg en] at h
      obtain ⟨a, g1, h1, h⟩ := bind_some h
      obtain ⟨k1, r1⟩ := keeps_collapseLazyAtom (nex := ⟨laz, th⟩) hd hg.1 h1
      cases a with
      | none => cases h
      | some x =>
        obtain ⟨r, o⟩ := x
        simp only at h
        obtain ⟨⟨z, o'⟩, g2, h2, h⟩ := bind_some h
        have k2 := keeps_forl (k1.dropF hd) (r1 r o rfl) h2
        obtain ⟨r', g3, h3, h⟩ := bind_some h
        obtain ⟨e3, q3, k3⟩ := keeps_re h3
        obtain ⟨oc, g4, h4, h⟩ := bind_some h
        obtain ⟨k4, n4⟩ := unary_keeps ih ((k1.trans (k2.trans k3)).dropF hd)
          (blobIn_fin (f := Termin.clq r' (jmp0 z) (jmp0 o')) ⟨show r' < g3.re by omega, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)
          (by omega) h4 h
        exact ⟨k1.trans (k2.trans (k3.trans k4)), n4⟩
  | n5 p q ihp ihq =>
    intro goal g g' nex hd hg h
    simp only [run] at h
    obtain ⟨rp, g1, h1, h⟩ := bind_some h
    obtain ⟨e1, q1, k1⟩ := keeps_re h1
    obtain ⟨rq, g2, h2, h⟩ := bind_some h
    obtain ⟨e2, q2, k2⟩ := keeps_re h2
    have d2 := (k1.trans k2).dropF hd
    have kk : ∀ x, x < g.re → x < g2.re := fun x hx => by omega
    obtain ⟨o, g3, h3, h⟩ := bind_some h
    have k3 : Keeps g2 g3 := by
      cases goal with
      | pick z o =>
        exact (keeps_emit d2 (blobIn_fin (f := Termin.eqq rp rq z o)
          ⟨show rp < g2.re by omega, show rq < g2.re by omega, hg.1.mono kk, hg.2.mono kk⟩) h3).1
      | done =>
        obtain ⟨⟨o0, o1⟩, g4, h4, h3⟩ := bind_some h3
        have k4 := keeps_doneBlocks d2 h4
        exact k4.trans (keeps_emit (k4.dropF d2) (blobIn_fin (f := Termin.eqq rp rq (jmp0 o0) (jmp0 o1))
          ⟨show rp < g4.re by have := k4.le; omega, show rq < g4.re by have := k4.le; omega,
            jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩) h3).1
      | next laz th =>
        obtain ⟨a, g4, h4, h3⟩ := bind_some h3
        obtain ⟨k4, r4⟩ := keeps_collapseLazyAtom (nex := ⟨laz, th⟩) d2 (hg.1.mono (by omega)) h4
        have l4 := k4.le
        cases a with
        | none =>
          simp only at h3
          by_cases ht : th.args = []
          · rw [if_pos ht] at h3
            exact k4.trans (keeps_emit (k4.dropF d2) (blobIn_one (p := Pole.equ rp rq) (f := Termin.hop (jmp0 th.there))
              (fun x hx => by simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx; omega)
              (jmpIn_jmp0 _ _)) h3).1
          · rw [if_neg ht] at h3; cases h3
        | some x =>
          obtain ⟨r, o⟩ := x
          simp only at h3
          obtain ⟨⟨z, o'⟩, g5, h5, h3⟩ := bind_some h3
          have k5 := keeps_forl (k4.dropF d2) (r4 r o rfl) h5
          have l5 := k5.le
          exact k4.trans (k5.trans (keeps_emit ((k4.trans k5).dropF d2) (blobIn_fin (f := Termin.eqq rp rq (jmp0 z) (jmp0 o'))
            ⟨show rp < g5.re by omega, show rq < g5.re by omega, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩) h3).1)
    have d3 := k3.dropF d2
    obtain ⟨nexq, g4, h4, h⟩ := bind_some h
    obtain ⟨k4, n4⟩ := ihq (CGoal.next _ _) _ _ _ d3 ⟨nb_this (by have := k3.le; omega), jmpIn_jmp0 _ _⟩ h4
    obtain ⟨nexq', g4', hp, h⟩ := bind_some h
    obtain ⟨rfl, rfl⟩ := past_some hp
    obtain ⟨nexp, g5, h5, h⟩ := bind_some h
    obtain ⟨k5, n5⟩ := ihp (CGoal.next _ _) _ _ _ (k4.dropF d3) ⟨nb_this (by have := k3.le; have := k4.le; omega), n4.2⟩ h5
    obtain ⟨k6, n6⟩ := keeps_copy (k5.dropF (k4.dropF d3)) n5 (n4.1.mono k5.le) h
    exact ⟨k1.trans (k2.trans (k3.trans (k4.trans (k5.trans k6)))), n6⟩
  | cons p q ihp ihq =>
    intro goal g g' nex hd hg h
    cases goal with
    | done =>
      simp only [run] at h
      obtain ⟨gl, g1, h1, h⟩ := bind_some h
      obtain ⟨r, g2, h2, h1⟩ := bind_some h1
      obtain ⟨e2, q2, k2⟩ := keeps_re h2
      obtain ⟨o, g3, h3, h1⟩ := bind_some h1
      obtain ⟨k3, q3⟩ := keeps_emit (k2.dropF hd) (blobIn_fin (f := Termin.don r) (show r < g2.re by omega)) h3
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only at h
      obtain ⟨k4, n4⟩ := cons_next_keeps ihp ihq ((k2.trans k3).dropF hd) (nb_this (by omega)) (jmpIn_jmp0 _ _) h
      exact ⟨k2.trans (k3.trans k4), n4⟩
    | next laz th =>
      simp only [run, bind_apply, pure_apply, Option.bind_some] at h
      exact cons_next_keeps ihp ihq hd hg.1 hg.2 h
    | pick z o =>
      simp only [run, bind_apply, pure_apply, Option.bind_some] at h
      obtain ⟨⟨o', g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k1, _⟩ := keeps_emit hd (blobIn_fin (f := Termin.bom Option.none) trivial) h1
      have d1 := k1.dropF hd
      obtain ⟨⟨nex2, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k3, n3⟩ := ihq (CGoal.next _ _) _ _ _ d1 ⟨nb_none _, jmpIn_jmp0 _ _⟩ h3
      obtain ⟨⟨nex2', g3'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := past_some hp
      obtain ⟨⟨nex1, g4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k4, n4⟩ := ihp (CGoal.next _ _) _ _ _ (k3.dropF d1) ⟨nb_none _, n3.2⟩ h4
      obtain ⟨k5, n5⟩ := keeps_copy (k4.dropF (k3.dropF d1)) n4 (n3.1.mono k4.le) h
      exact ⟨k1.trans (k3.trans (k4.trans k5)), n5⟩
  | n2 => intro goal g0 g1 nex _ _ h; simp only [run] at h; cases h
  | n6 => intro goal g0 g1 nex _ _ h; simp only [run] at h; cases h
  | n10 a v q ihv ihq =>
    intro goal g g' nex hd hg h
    simp only [run] at h
    obtain ⟨nex0, g2, h2, h⟩ := bind_some h
    obtain ⟨k2, n2⟩ := keeps_simpleNext hd hg h2
    have d2 := k2.dropF hd
    obtain ⟨⟨don, rec, o⟩, g3, h3, h⟩ := bind_some h
    obtain ⟨k3, nd, nr⟩ := keeps_into d2 n2 h3
    have d3 := k3.dropF d2
    simp only at h
    obtain ⟨nexR, g3', hpr, h⟩ := bind_some h
    obtain ⟨rfl, rfl⟩ := past_some hpr
    obtain ⟨nexDon, g4, h4, h⟩ := bind_some h
    obtain ⟨k4, n4⟩ := ihv (CGoal.next _ _) _ _ _ d3 ⟨nd, jmpIn_jmp0 _ _⟩ h4
    obtain ⟨nexDon', g4', hpd, h⟩ := bind_some h
    obtain ⟨rfl, rfl⟩ := past_some hpd
    obtain ⟨nexRec, g5, h5, h⟩ := bind_some h
    obtain ⟨k5, n5⟩ := ihq (CGoal.next _ _) _ _ _ (k4.dropF d3) ⟨nr.mono k4.le, n4.2⟩ h5
    obtain ⟨k6, n6⟩ := keeps_copy (k5.dropF (k4.dropF d3)) n5 (n4.1.mono k5.le) h
    exact ⟨k2.trans (k3.trans (k4.trans (k5.trans k6))), n6⟩
  | n11s => intro goal g0 g1 nex _ _ h; simp only [run] at h; cases h
  | n11d => intro goal g0 g1 nex _ _ h; simp only [run] at h; cases h
  | n12 => intro goal g0 g1 nex _ _ h; simp only [run] at h; cases h
  | mean => intro goal g0 g1 nex _ _ h; simp only [run] at h; cases h

/-- **Fact (i5) of every run of `run`** from a state that does not drop, for
a goal whose registers are below `re`. -/
theorem run_below {nm : Nomm} {goal : CGoal S} {g0 g1 : Gen Map} {nex : Next S} (hd : g0.drop = false)
    (hg : GoalIn g0.re goal) (h : run nm goal g0 = some (nex, g1)) : BelowIn g0.bo g1 :=
  (run_keeps nm goal g0 g1 nex hd hg h).1.bel _ (belowIn_start g0)

end Comp
end SkaModel
end Formalization
