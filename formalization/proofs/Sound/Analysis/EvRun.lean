import proofs.Sound.Analysis.EvReads
import proofs.Model.Ska.FuelSame

/-!
# The run of the door `+ev` against `+mink`

`goF_ok`: where the evaluator runs the formula `f` on the value `s` and returns the value `v`, take any noun `y` that
reaches the call, with pins that cover what was read.  Then `+mink` on the noun that `s` denotes returns the noun that
`v` denotes, at the fuels from `m` on and at no fuel below, with one `m` for every such `y`; or one of the parts of `y`
that the run took for a cell is an atom, and `+mink` has no product at any fuel.

The memo of the run holds products of this kind (`EvMemOK`).
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock Compiler

variable {lib : Lib}

/-! ## The fuel of a product -/

/-- `+mink` on `f` returns the product `z`, from the fuel `m` on and at no fuel below. -/
def Runs (lib : Lib) (m : Nat) (n f z : Noun) : Prop :=
  ∀ gul t k, minkF lib gul k t n f = if m ≤ k then some (Tone.zero z) else none

/-- `+mink` has no product on `f`. -/
def NoRun (lib : Lib) (n f : Noun) : Prop := ∀ gul t k z, minkF lib gul k t n f ≠ some (Tone.zero z)

/-- What `+mink` does with `f` on the noun `n`, against the value `v` of the evaluator in the state `st`. -/
def Out (lib : Lib) (y : Noun) (st : EvSt FinMap) (v : EvVal) (m : Nat) (n f : Noun) : Prop :=
  (ShyY y st ∧ ∃ z, v.denote y = some z ∧ Runs lib m n f z) ∨ (¬ ShyY y st ∧ NoRun lib n f)

theorem tbind_if {m k : Nat} {z : Noun} {K : Noun → Option Tone} :
    tbind (if m ≤ k then some (Tone.zero z) else none) K = if m ≤ k then K z else none := by
  split <;> rfl

theorem ite_max {m1 m2 k : Nat} {X : Option Tone} :
    (if m1 ≤ k then (if m2 ≤ k then X else none) else none) = if max m1 m2 ≤ k then X else none := by
  by_cases h1 : m1 ≤ k <;> by_cases h2 : m2 ≤ k <;> simp [h1, h2, Nat.max_le]

theorem ite_ways {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : (if c then a else b) = r) :
    (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  split at h
  · exact Or.inl ⟨by assumption, h⟩
  · exact Or.inr ⟨by assumption, h⟩

theorem tbind_zero {x : Option Tone} {K : Noun → Option Tone} {z : Noun} (h : tbind x K = some (Tone.zero z)) :
    ∃ p, x = some (Tone.zero p) ∧ K p = some (Tone.zero z) := by
  cases x with
  | none => cases h
  | some r => cases r with
    | zero p => exact ⟨p, rfl, h⟩
    | one _ => cases h
    | two _ => cases h

/-- A formula whose step at each fuel is a run of the product `z`. -/
theorem Runs.step {m : Nat} {n f z : Noun}
    (h : ∀ gul t k, minkF lib gul (k + 1) t n f = if m ≤ k then some (Tone.zero z) else none) : Runs lib (m + 1) n f z := by
  intro gul t k
  cases k with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ k => rw [h]; simp only [Nat.add_le_add_iff_right]

theorem NoRun.step {n f : Noun} (h : ∀ gul t k z, minkF lib gul (k + 1) t n f ≠ some (Tone.zero z)) : NoRun lib n f := by
  intro gul t k z
  cases k with
  | zero => intro e; cases e
  | succ k => exact h gul t k z

/-! ## The invariant of the memo, and of a run -/

/-- Each entry of the memo is the product of its formula on its value, where the parts taken for cells are cells. -/
def EvMemOK (lib : Lib) (D : EvDoor) (bus : Sock) (W : Cape) (st : EvSt FinMap) : Prop :=
  ∀ s f u, Treap.get st.mem (s, f) = some u → ∃ m, ∀ y n, D.At bus W y → ShyY y st → s.denote y = some n →
    ∃ z, u.denote y = some z ∧ Runs lib m n f z

theorem EvMemOK.ext {D : EvDoor} {bus : Sock} {W : Cape} {st st' : EvSt FinMap} (h : EvMemOK lib D bus W st) (hx : Ext st st')
    (hm : st'.mem = st.mem) : EvMemOK lib D bus W st' := fun s f u e =>
  have ⟨m, H⟩ := h s f u (hm ▸ e)
  ⟨m, fun y n hy hs hn => H y n hy (hx.shyY hs) hn⟩

/-- **A right run** of `f` on `s`, from `st` to the value `v` and the state `st'`. -/
structure RunOK (lib : Lib) (D : EvDoor) (s : EvVal) (f : Noun) (st : EvSt FinMap) (v : EvVal) (st' : EvSt FinMap) :
    Prop where
  noAx0 : v.NoAx0
  ok : StOK D st'
  ext : Ext st st'
  run : ∀ bus W, Cov W D.src st'.rid → EvMemOK lib D bus W st → EvMemOK lib D bus W st' ∧
    ∃ m, ∀ y n, D.At bus W y → ShyY y st → s.denote y = some n → Out lib y st' v m n f

/-- Every run of `run` is right. -/
def EvGoOK (lib : Lib) (D : EvDoor) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) : Prop :=
  ∀ s f st v st', run s f st = some (EvRan.ran v st') → s.NoAx0 → StOK D st → RunOK lib D s f st v st'

/-- The state may differ in what the invariants do not read. -/
theorem RunOK.start {D : EvDoor} {s : EvVal} {f : Noun} {st0 st st' : EvSt FinMap} {v : EvVal} (h : RunOK lib D s f st v st')
    (h1 : st.rid = st0.rid) (h2 : st.shy = st0.shy) (h3 : st.mem = st0.mem) : RunOK lib D s f st0 v st' :=
  have hx : Ext st0 st := Ext.of_eq h1 h2
  have hx' : Ext st st0 := Ext.of_eq h1.symm h2.symm
  ⟨h.noAx0, h.ok, hx.trans h.ext, fun bus W hc hm =>
    have ⟨a, m, b⟩ := h.run bus W hc (hm.ext hx h3)
    ⟨a, m, fun y n hy hs hn => b y n hy (hx'.shyY hs) hn⟩⟩

/-- A run of one step. -/
theorem runOK_one {D : EvDoor} {s : EvVal} {f : Noun} {st : EvSt FinMap} {v : EvVal} {st' : EvSt FinMap} (hv : v.NoAx0)
    (ht : Takes D st st')
    (h : ∀ y n, ShyY y st → s.denote y = some n →
      (ShyY y st' ∧ ∃ z, v.denote y = some z ∧ ∀ gul t k, minkF lib gul (k + 1) t n f = some (Tone.zero z)) ∨
      (¬ ShyY y st' ∧ ∀ gul t k z, minkF lib gul (k + 1) t n f ≠ some (Tone.zero z))) :
    RunOK lib D s f st v st' := by
  refine ⟨hv, ht.ok, ht.ext, fun bus W _ hm => ⟨hm.ext ht.ext ht.mem, 1, fun y n _ hs hn => ?_⟩⟩
  rcases h y n hs hn with ⟨a, z, b, c⟩ | ⟨a, c⟩
  · exact Or.inl ⟨a, z, b, Runs.step (m := 0) fun gul t k => by rw [c]; simp⟩
  · exact Or.inr ⟨a, NoRun.step c⟩

/-- **One run and then one step** (`%3`, `%4`, a static hint): `J` is the step. -/
theorem runOK_then {D : EvDoor} {s : EvVal} {f b : Noun} {st xst st' : EvSt FinMap} {x v : EvVal} {J : Noun → Trace → Option Tone}
    (h1 : RunOK lib D s b st x xst) (hv : v.NoAx0) (hok : StOK D st') (hx : Ext xst st')
    (hshy : st'.shy = xst.shy) (hmem : st'.mem = xst.mem)
    (hf : ∀ gul t k n, minkF lib gul (k + 1) t n f = tbind (minkF lib gul k t n b) fun p => J p t)
    (hJ : ∀ bus W y p, Cov W D.src st'.rid → D.At bus W y → x.denote y = some p →
      ∃ z, v.denote y = some z ∧ ∀ t, J p t = some (Tone.zero z)) :
    RunOK lib D s f st v st' := by
  refine ⟨hv, hok, h1.ext.trans hx, fun bus W hc hm => ?_⟩
  obtain ⟨M1, m1, H1⟩ := h1.run bus W (hx.cov hc) hm
  refine ⟨M1.ext hx hmem, m1 + 1, fun y n hy hs hn => ?_⟩
  rcases H1 y n hy hs hn with ⟨s1, p, d1, r1⟩ | ⟨s1, r1⟩
  · obtain ⟨z, d2, e⟩ := hJ bus W y p hc hy d1
    refine Or.inl ⟨fun i hi => s1 i (hshy ▸ hi), z, d2, Runs.step fun gul t k => ?_⟩
    rw [hf, r1, tbind_if, e]
  · refine Or.inr ⟨fun h => s1 (hx.shyY h), NoRun.step fun gul t k z e => ?_⟩
    rw [hf] at e
    obtain ⟨p, e, _⟩ := tbind_zero e
    exact r1 _ _ _ _ e

/-- **Two runs on the same subject and then one step** (a cell, `%5`, `%10`): `J` is the step. -/
theorem runOK_two {D : EvDoor} {s : EvVal} {f b c : Noun} {st xst yst st' : EvSt FinMap} {x u v : EvVal}
    {J : Noun → Noun → Trace → Option Tone}
    (h1 : RunOK lib D s b st x xst) (h2 : RunOK lib D s c xst u yst) (hv : v.NoAx0) (hok : StOK D st') (hx : Ext yst st')
    (hmem : st'.mem = yst.mem)
    (hf : (∀ gul t k n, minkF lib gul (k + 1) t n f = tbind (minkF lib gul k t n b) fun p =>
        tbind (minkF lib gul k t n c) fun q => J p q t) ∨
      (∀ gul t k n, minkF lib gul (k + 1) t n f = tbind (minkF lib gul k t n c) fun q =>
        tbind (minkF lib gul k t n b) fun p => J p q t))
    (hJ : ∀ bus W y p q, Cov W D.src st'.rid → D.At bus W y → ShyY y yst → x.denote y = some p → u.denote y = some q →
      (ShyY y st' ∧ ∃ z, v.denote y = some z ∧ ∀ t, J p q t = some (Tone.zero z)) ∨
      (¬ ShyY y st' ∧ ∀ t z, J p q t ≠ some (Tone.zero z))) :
    RunOK lib D s f st v st' := by
  refine ⟨hv, hok, h1.ext.trans (h2.ext.trans hx), fun bus W hc hm => ?_⟩
  obtain ⟨M1, m1, H1⟩ := h1.run bus W (h2.ext.cov (hx.cov hc)) hm
  obtain ⟨M2, m2, H2⟩ := h2.run bus W (hx.cov hc) M1
  refine ⟨M2.ext hx hmem, max m1 m2 + 1, fun y n hy hs hn => ?_⟩
  -- a product of the whole is one of both parts
  have no : ∀ gul t k z, minkF lib gul (k + 1) t n f = some (Tone.zero z) → ∃ p q,
      minkF lib gul k t n b = some (Tone.zero p) ∧ minkF lib gul k t n c = some (Tone.zero q) ∧
      J p q t = some (Tone.zero z) := by
    intro gul t k z e
    rcases hf with hf | hf
    · rw [hf] at e
      obtain ⟨p, e1, e⟩ := tbind_zero e
      obtain ⟨q, e2, e⟩ := tbind_zero e
      exact ⟨p, q, e1, e2, e⟩
    · rw [hf] at e
      obtain ⟨q, e1, e⟩ := tbind_zero e
      obtain ⟨p, e2, e⟩ := tbind_zero e
      exact ⟨p, q, e2, e1, e⟩
  rcases H1 y n hy hs hn with ⟨s1, p, d1, r1⟩ | ⟨s1, r1⟩
  · rcases H2 y n hy s1 hn with ⟨s2, q, d2, r2⟩ | ⟨s2, r2⟩
    · rcases hJ bus W y p q hc hy s2 d1 d2 with ⟨s3, z, d3, e⟩ | ⟨s3, e⟩
      · refine Or.inl ⟨s3, z, d3, Runs.step fun gul t k => ?_⟩
        rcases hf with hf | hf
        · rw [hf, r1, tbind_if, r2, tbind_if, e, ite_max]
        · rw [hf, r2, tbind_if, r1, tbind_if, e, ite_max, Nat.max_comm]
      · refine Or.inr ⟨s3, NoRun.step fun gul t k z h => ?_⟩
        obtain ⟨p', q', e1, e2, h⟩ := no gul t k z h
        rw [r1] at e1; rw [r2] at e2
        split at e1 <;> cases e1
        split at e2 <;> cases e2
        exact e _ _ h
    · refine Or.inr ⟨fun h => s2 (hx.shyY h), NoRun.step fun gul t k z h => ?_⟩
      obtain ⟨_, _, _, e2, _⟩ := no gul t k z h
      exact r2 _ _ _ _ e2
  · refine Or.inr ⟨fun h => s1 (h2.ext.shyY (hx.shyY h)), NoRun.step fun gul t k z h => ?_⟩
    obtain ⟨_, _, e1, _, _⟩ := no gul t k z h
    exact r1 _ _ _ _ e1

/-- **One run, and behind it another on a subject that its product gives** (`%7`, `%8`, `%6`, `%9`): on a product `p`, the
step goes on with the run of `g p` on `w p` (`J`), or crashes. -/
theorem runOK_bind {D : EvDoor} {s : EvVal} {f b g : Noun} {st xst zst st' : EvSt FinMap} {x w v : EvVal}
    {J : Noun → Noun → (Noun → Noun → Option Tone) → Trace → Option Tone}
    (h1 : RunOK lib D s b st x xst) (hx : Ext xst zst) (hmem : zst.mem = xst.mem) (h2 : RunOK lib D w g zst v st')
    (hf : ∀ gul t k n, minkF lib gul (k + 1) t n f = tbind (minkF lib gul k t n b) fun p =>
      J n p (minkF lib gul k t) t)
    (hJ : ∀ bus W y n p, Cov W D.src zst.rid → D.At bus W y → ShyY y xst → s.denote y = some n → x.denote y = some p →
      (ShyY y zst ∧ ∃ n', w.denote y = some n' ∧ ∀ F t, J n p F t = F n' g) ∨
      (¬ ShyY y zst ∧ ∀ F t z, J n p F t ≠ some (Tone.zero z))) :
    RunOK lib D s f st v st' := by
  refine ⟨h2.noAx0, h2.ok, h1.ext.trans (hx.trans h2.ext), fun bus W hc hm => ?_⟩
  obtain ⟨M1, m1, H1⟩ := h1.run bus W (hx.cov (h2.ext.cov hc)) hm
  obtain ⟨M2, m2, H2⟩ := h2.run bus W hc (M1.ext hx hmem)
  refine ⟨M2, max m1 m2 + 1, fun y n hy hs hn => ?_⟩
  rcases H1 y n hy hs hn with ⟨s1, p, d1, r1⟩ | ⟨s1, r1⟩
  · rcases hJ bus W y n p (h2.ext.cov hc) hy s1 hn d1 with ⟨s2, n', d2, e⟩ | ⟨s2, e⟩
    · rcases H2 y n' hy s2 d2 with ⟨s3, z, d3, r2⟩ | ⟨s3, r2⟩
      · refine Or.inl ⟨s3, z, d3, Runs.step fun gul t k => ?_⟩
        rw [hf, r1, tbind_if, e, r2, ite_max]
      · refine Or.inr ⟨s3, NoRun.step fun gul t k z h => ?_⟩
        rw [hf, r1, tbind_if, e] at h
        split at h
        · exact r2 _ _ _ _ h
        · cases h
    · refine Or.inr ⟨fun h => s2 (h2.ext.shyY h), NoRun.step fun gul t k z h => ?_⟩
      rw [hf, r1, tbind_if] at h
      split at h
      · exact e _ _ _ h
      · cases h
  · refine Or.inr ⟨fun h => s1 (hx.shyY (h2.ext.shyY h)), NoRun.step fun gul t k z e => ?_⟩
    rw [hf] at e
    obtain ⟨p, e, _⟩ := tbind_zero e
    exact r1 _ _ _ _ e

/-! ## The opcodes -/

section
variable {D : EvDoor}

/-- **`%2`.** -/
theorem go2_ok {s x u v : EvVal} {b c z : Noun} {st xst yst zst st' : EvSt FinMap} (h1 : RunOK lib D s b st x xst)
    (h2 : RunOK lib D s c xst u yst) (hr : Reads D yst zst u (· = z)) (h3 : RunOK lib D x z zst v st') :
    RunOK lib D s (C (A 2) (C b c)) st v st' := by
  refine ⟨h3.noAx0, h3.ok, h1.ext.trans (h2.ext.trans (hr.ext.trans h3.ext)), fun bus W hc hm => ?_⟩
  have c3 := h3.ext.cov hc
  have c2 := hr.ext.cov c3
  obtain ⟨M1, m1, H1⟩ := h1.run bus W (h2.ext.cov c2) hm
  obtain ⟨M2, m2, H2⟩ := h2.run bus W c2 M1
  obtain ⟨M3, m3, H3⟩ := h3.run bus W hc (M2.ext hr.ext hr.mem)
  refine ⟨M3, max m1 (max m2 m3) + 1, fun y n hy hs hn => ?_⟩
  have hf : ∀ gul t k, minkF lib gul (k + 1) t n (C (A 2) (C b c)) = tbind (minkF lib gul k t n b) fun p =>
      tbind (minkF lib gul k t n c) fun q => minkF lib gul k t p q := fun _ _ _ => rfl
  rcases H1 y n hy hs hn with ⟨s1, p, d1, r1⟩ | ⟨s1, r1⟩
  · rcases H2 y n hy s1 hn with ⟨s2, q, d2, r2⟩ | ⟨s2, r2⟩
    · obtain rfl := hr.val bus W y q c3 hy d2
      rcases H3 y p hy (fun i hi => s2 i (hr.shy ▸ hi)) d1 with ⟨s3, w, d3, r3⟩ | ⟨s3, r3⟩
      · refine Or.inl ⟨s3, w, d3, Runs.step fun gul t k => ?_⟩
        rw [hf, r1, tbind_if, r2, tbind_if, r3, ite_max, ite_max, Nat.max_assoc]
      · refine Or.inr ⟨s3, NoRun.step fun gul t k z h => ?_⟩
        rw [hf, r1, tbind_if, r2, tbind_if, ite_max] at h
        split at h
        · exact r3 _ _ _ _ h
        · cases h
    · refine Or.inr ⟨fun h => s2 (hr.ext.shyY (h3.ext.shyY h)), NoRun.step fun gul t k z h => ?_⟩
      rw [hf] at h
      obtain ⟨_, _, h⟩ := tbind_zero h
      obtain ⟨_, h, _⟩ := tbind_zero h
      exact r2 _ _ _ _ h
  · refine Or.inr ⟨fun h => s1 (h2.ext.shyY (hr.ext.shyY (h3.ext.shyY h))), NoRun.step fun gul t k z h => ?_⟩
    rw [hf] at h
    obtain ⟨_, h, _⟩ := tbind_zero h
    exact r1 _ _ _ _ h

/-- **A dynamic hint**: the clue `d` runs, then the hinted formula. -/
theorem go11_ok {s x v : EvVal} {tag : Nat} {d c : Noun} {st xst st' : EvSt FinMap} (h1 : RunOK lib D s d st x xst)
    (h2 : RunOK lib D s c xst v st') : RunOK lib D s (C (A 11) (C (C (A tag) d) c)) st v st' := by
  refine ⟨h2.noAx0, h2.ok, h1.ext.trans h2.ext, fun bus W hc hm => ?_⟩
  obtain ⟨M1, m1, H1⟩ := h1.run bus W (h2.ext.cov hc) hm
  obtain ⟨M2, m2, H2⟩ := h2.run bus W hc M1
  refine ⟨M2, max m1 m2 + 1, fun y n hy hs hn => ?_⟩
  have hf : ∀ gul t k, minkF lib gul (k + 1) t n (C (A 11) (C (C (A tag) d) c)) = tbind (minkF lib gul k t n d) fun p =>
      tbind (minkF lib gul k (if stopTag tag then (tag, p) :: t else t) n c) fun q => some (Tone.zero q) := fun _ _ _ => rfl
  rcases H1 y n hy hs hn with ⟨s1, p, d1, r1⟩ | ⟨s1, r1⟩
  · rcases H2 y n hy s1 hn with ⟨s2, q, d2, r2⟩ | ⟨s2, r2⟩
    · refine Or.inl ⟨s2, q, d2, Runs.step fun gul t k => ?_⟩
      rw [hf, r1, tbind_if, r2, tbind_if, ite_max]
    · refine Or.inr ⟨s2, NoRun.step fun gul t k z h => ?_⟩
      rw [hf] at h
      obtain ⟨_, _, h⟩ := tbind_zero h
      obtain ⟨_, h, _⟩ := tbind_zero h
      exact r2 _ _ _ _ h
  · refine Or.inr ⟨fun h => s1 (h2.ext.shyY h), NoRun.step fun gul t k z h => ?_⟩
    rw [hf] at h
    obtain ⟨_, h, _⟩ := tbind_zero h
    exact r1 _ _ _ _ h

/-- The end state of a run may differ in what the invariants do not read. -/
theorem RunOK.finish {s v : EvVal} {f : Noun} {st st0 st' : EvSt FinMap} (h : RunOK lib D s f st v st0)
    (h1 : st'.rid = st0.rid) (h2 : st'.shy = st0.shy) (h3 : st'.mem = st0.mem) : RunOK lib D s f st v st' :=
  have hx : Ext st0 st' := Ext.of_eq h1 h2
  ⟨h.noAx0, h.ok.congr h1 h2 h3, h.ext.trans hx, fun bus W hc hm =>
    have ⟨a, m, b⟩ := h.run bus W (hx.cov hc) hm
    ⟨a.ext hx h3, m, fun y n hy hs hn => by
      rcases b y n hy hs hn with ⟨s1, r⟩ | ⟨s1, r⟩
      · exact Or.inl ⟨fun i hi => s1 i (h2 ▸ hi), r⟩
      · exact Or.inr ⟨fun h => s1 (hx.shyY h), r⟩⟩⟩

/-- **A hit of the memo** is a run. -/
theorem runOK_hit {s u : EvVal} {c : Noun} {st : EvSt FinMap} (hst : StOK D st) (h : Treap.get st.mem (s, c) = some u) :
    RunOK lib D s c st u st :=
  ⟨hst.mem _ _ h, hst, Ext.refl _, fun _ _ _ hm =>
    have ⟨m, H⟩ := hm _ _ _ h
    ⟨hm, m, fun y n hy hs hn => Or.inl ⟨hs, H y n hy hs hn⟩⟩⟩

/-- **The product of a run goes to the memo.** -/
theorem runOK_put {s u : EvVal} {c : Noun} {st st' : EvSt FinMap} (h : RunOK lib D s c st u st') :
    RunOK lib D s c st u { st' with mem := Treap.put st'.mem (s, c) u } := by
  refine ⟨h.noAx0, ⟨h.ok.norm, h.ok.rid, h.ok.shy, fun k v e => ?_⟩, ⟨h.ext.rid, h.ext.shy⟩, fun bus W hc hm => ?_⟩
  · simp only [Treap.get_put] at e
    split at e
    · cases e; exact h.noAx0
    · exact h.ok.mem _ _ e
  · obtain ⟨M, m, H⟩ := h.run bus W hc hm
    refine ⟨fun s' f' u' e => ?_, m, H⟩
    simp only [Treap.get_put] at e
    split at e
    · rename_i hk
      cases hk; cases e
      refine ⟨m, fun y n hy hs hn => ?_⟩
      have hs : ShyY y st' := hs
      rcases H y n hy (h.ext.shyY hs) hn with ⟨_, r⟩ | ⟨s1, _⟩
      · exact r
      · exact absurd hs s1
    · exact M s' f' u' e

/-- **The `%11` case with a clue.** -/
theorem hint_ok {run : EvSt FinMap → EvR FinMap EvVal} {tag : Nat} {s x v : EvVal} {d c : Noun} {st xst st' : EvSt FinMap}
    (h1 : RunOK lib D s d st x xst) (hrun : ∀ v st', run xst = some (EvRan.ran v st') → RunOK lib D s c xst v st')
    (h : D.hint tag s c run x xst = some (EvRan.ran v st')) : RunOK lib D s (C (A 11) (C (C (A tag) d) c)) st v st' := by
  refine go11_ok h1 ?_
  unfold EvDoor.hint at h
  split at h
  · split at h
    · rename_i u hu
      cases h
      exact runOK_hit h1.ok hu
    · rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨y, yst, hy, h⟩
      · cases e
      cases h
      exact runOK_put (hrun _ _ hy)
  · rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨y, yst, hy, h⟩
    · cases e
    have hR := hrun _ _ hy
    split at h
    · cases h; exact hR
    · obtain ⟨cor, -, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      rcases ite_ways h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h; exact hR
      · split at h
        · cases h
        · obtain ⟨clue, -, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          exact hR.finish rfl rfl rfl

end

theorem Reads.takes {D : EvDoor} {st st' : EvSt FinMap} {v : EvVal} {T : Noun → Prop} (h : Reads D st st' v T) {y : Noun}
    (hy : ShyY y st) : ShyY y st' := fun i hi => hy i (h.shy ▸ hi)

theorem Ext.fel (st : EvSt FinMap) (n : Nat) : Ext st { st with fel := n } := Ext.of_eq rfl rfl

/-- **Every run of `+go:ev` is right.** -/
theorem goF_ok (lib : Lib) (D : EvDoor) : ∀ g, EvGoOK lib D (D.goF g) := by
  intro g
  induction g with
  | zero => intro s f st v st' h; cases h
  | succ g ih =>
  intro s f st0 v st' h hs hst0
  rw [EvDoor.goF.eq_def] at h
  dsimp only at h
  split at h
  · cases h
  have hst : StOK D { st0 with fel := st0.fel - 1 } := hst0.congr rfl rfl rfl
  refine RunOK.start (st := { st0 with fel := st0.fel - 1 }) ?_ rfl rfl rfl
  generalize ({ st0 with fel := st0.fel - 1 } : EvSt FinMap) = st at h hst
  split at h
  -- an atom
  · cases h
  -- a cell of formulas
  · rename_i p q t
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨u, yst, hu, h⟩
    · cases e
    cases h
    have h1 := ih _ _ _ _ _ hx hs hst
    have h2 := ih _ _ _ _ _ hu hs h1.ok
    refine runOK_two (J := fun p q _ => some (Tone.zero (C p q))) h1 h2 (evCons_noAx0 h1.noAx0 h2.noAx0) h2.ok (Ext.refl _) rfl
      (Or.inl fun _ _ _ _ => rfl) fun bus W y p q _ _ sy d1 d2 => Or.inl ⟨sy, _, evCons_denote d1 d2, fun _ => rfl⟩
  -- 0
  · rename_i b
    simp only [Option.some.injEq] at h
    obtain ⟨t1, H⟩ := slot_ok hs hst h
    refine runOK_one (EvDoor.slot_noAx0 D hs h) t1 fun y n sy hn => ?_
    have hf : ∀ gul t k, minkF lib gul (k + 1) t n (C (A 0) (A b)) = match slot? b n with
      | none => some (Tone.two t) | some p => some (Tone.zero p) := fun _ _ _ => rfl
    rcases H y n sy hn with ⟨s1, z, d, e⟩ | ⟨s1, e⟩
    · exact Or.inl ⟨s1, z, d, fun _ _ _ => by rw [hf, e]⟩
    · exact Or.inr ⟨s1, fun _ _ _ _ => by rw [hf, e]; simp⟩
  -- 1
  · rename_i c
    cases h
    exact runOK_one trivial (Takes.refl hst) fun y n sy hn => Or.inl ⟨sy, c, rfl, fun _ _ _ => rfl⟩
  -- 2
  · rename_i b c
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨u, yst, hu, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨z, zst, hz, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    have h2 := ih _ _ _ _ _ hu hs h1.ok
    have hr := real_ok D u yst true z zst h2.noAx0 h2.ok hz
    have h3 : RunOK lib D x z zst v st' := by
      split at h
      · split at h
        · exact (ih _ _ _ _ _ h h1.noAx0 (hr.ok.congr rfl rfl rfl)).start rfl rfl rfl
        · exact ih _ _ _ _ _ h h1.noAx0 hr.ok
      · exact ih _ _ _ _ _ h h1.noAx0 hr.ok
    exact go2_ok h1 h2 hr h3
  -- 3
  · rename_i b
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨z, zst, hz, h⟩
    · cases e
    cases h
    have h1 := ih _ _ _ _ _ hx hs hst
    have hr := cell_ok h1.noAx0 h1.ok hz
    refine runOK_then (J := fun p _ => some (Tone.zero (wut p))) h1 trivial hr.ok hr.ext hr.shy hr.mem (fun _ _ _ _ => rfl)
      fun bus W y p hc hy d => ⟨_, rfl, fun _ => ?_⟩
    have := hr.val bus W y p hc hy d
    subst this
    cases p <;> rfl
  -- 4
  · rename_i b
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨z, zst, hz, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    have hr := real_ok D x xst false z zst h1.noAx0 h1.ok hz
    split at h
    · cases h
    · cases h
      refine runOK_then (J := fun p t => match p with
        | Noun.cell _ _ => some (Tone.two t) | Noun.atom a => some (Tone.zero (A (a + 1)))) h1 trivial hr.ok hr.ext hr.shy
        hr.mem (fun _ _ _ _ => rfl) fun bus W y p hc hy d => ⟨_, rfl, fun _ => ?_⟩
      rw [hr.val bus W y p hc hy d]
  -- 5
  · rename_i b c
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨u, yst, hu, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    have h2 := ih _ _ _ _ _ hu hs h1.ok
    split at h
    · rename_i hxu; subst hxu
      cases h
      refine runOK_two (J := fun p q _ => some (Tone.zero (eqCode p q))) h1 h2 trivial h2.ok (Ext.refl _) rfl
        (Or.inl fun _ _ _ _ => rfl) fun bus W y p q _ _ sy d1 d2 => Or.inl ⟨sy, _, rfl, fun _ => ?_⟩
      rw [d1] at d2; cases d2
      simp [eqCode]
    obtain ⟨sx, hsx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨su, hsu, h⟩ := Option.bind_eq_some_iff.1 h
    rcases ite_ways h with ⟨hne, h⟩ | ⟨_, h⟩
    · cases h
      refine runOK_two (J := fun p q _ => some (Tone.zero (eqCode p q))) h1 h2 trivial h2.ok (Ext.refl _) rfl
        (Or.inl fun _ _ _ _ => rfl) fun bus W y p q _ hy sy d1 d2 => Or.inl ⟨sy, _, rfl, fun _ => ?_⟩
      split at hne
      · rename_i a b
        have e1 := shape_ok h1.noAx0 hsx hy d1
        have e2 := shape_ok h2.noAx0 hsu hy d2
        have : p ≠ q := fun e => by subst e; rw [e1] at e2; subst e2; simp at hne
        simp [eqCode, this]
      · cases hne
    · rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨p, pst, hp, h⟩
      · cases e
      rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨q, qst, hq, h⟩
      · cases e
      cases h
      have r1 := real_ok D x yst false p pst h1.noAx0 h2.ok hp
      have r2 := real_ok D u pst false q _ h2.noAx0 r1.ok hq
      refine runOK_two (J := fun p q _ => some (Tone.zero (eqCode p q))) h1 h2 trivial r2.ok (r1.ext.trans r2.ext)
        (r2.mem.trans r1.mem) (Or.inl fun _ _ _ _ => rfl) fun bus W y p' q' hc hy sy d1 d2 =>
          Or.inl ⟨r2.takes (r1.takes sy), _, rfl, fun _ => ?_⟩
      rw [r1.val bus W y p' (r2.ext.cov hc) hy d1, r2.val bus W y q' hc hy d2]
      simp only [eqCode]; split <;> rfl
  -- 6
  · rename_i b c d
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨z, zst, hz, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    have hr := flag_ok h1.noAx0 h1.ok hz
    split at h
    · refine runOK_bind (w := s) (g := c) (J := fun n p F t => match p with
        | Noun.atom 0 => F n c | Noun.atom 1 => F n d | _ => some (Tone.two t)) h1 hr.ext hr.mem
        (ih _ _ _ _ _ h hs hr.ok) (fun _ _ _ _ => rfl) fun bus W y n p hc hy sy dn dp =>
          Or.inl ⟨hr.takes sy, n, dn, fun F t => ?_⟩
      rw [hr.val bus W y p hc hy dp]; rfl
    · refine runOK_bind (w := s) (g := d) (J := fun n p F t => match p with
        | Noun.atom 0 => F n c | Noun.atom 1 => F n d | _ => some (Tone.two t)) h1 hr.ext hr.mem
        (ih _ _ _ _ _ h hs hr.ok) (fun _ _ _ _ => rfl) fun bus W y n p hc hy sy dn dp =>
          Or.inl ⟨hr.takes sy, n, dn, fun F t => ?_⟩
      rw [hr.val bus W y p hc hy dp]; rfl
    · cases h
  -- 7
  · rename_i b c
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    exact runOK_bind (J := fun _ p F _ => F p c) h1 (Ext.refl _) rfl (ih _ _ _ _ _ h h1.noAx0 h1.ok) (fun _ _ _ _ => rfl)
      fun bus W y n p _ _ sy _ dp => Or.inl ⟨sy, p, dp, fun _ _ => rfl⟩
  -- 8
  · rename_i b c
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    exact runOK_bind (J := fun n p F _ => F (C p n) c) h1 (Ext.refl _) rfl
      (ih _ _ _ _ _ h (evCons_noAx0 h1.noAx0 hs) h1.ok) (fun _ _ _ _ => rfl)
      fun bus W y n p _ _ sy dn dp => Or.inl ⟨sy, _, evCons_denote dp dn, fun _ _ => rfl⟩
  -- 9
  · rename_i b c
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    obtain ⟨n0, -, h⟩ := Option.bind_eq_some_iff.1 h
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨u, yst, hu, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨z, zst, hz, h⟩
    · cases e
    simp only [Option.some.injEq] at hu
    have h1 := ih _ _ _ _ _ hx hs hst
    obtain ⟨t2, H2⟩ := slot_ok h1.noAx0 (h1.ok.congr (st' := { xst with fel := n0 }) rfl rfl rfl) hu
    have hr := real_ok D u yst true z zst (EvDoor.slot_noAx0 D h1.noAx0 hu) t2.ok hz
    have h3 : RunOK lib D x z zst v st' := by
      split at h
      · exact (ih _ _ _ _ _ h h1.noAx0 (hr.ok.congr rfl rfl rfl)).start rfl rfl rfl
      · exact ih _ _ _ _ _ h h1.noAx0 hr.ok
    refine runOK_bind (J := fun _ p F t => match slot? b p with
      | none => some (Tone.two t) | some arm => F p arm) h1 ((Ext.fel xst n0).trans (t2.ext.trans hr.ext))
      (hr.mem.trans t2.mem) h3 (fun _ _ _ _ => rfl) fun bus W y n p hc hy sy _ dp => ?_
    rcases H2 y p sy dp with ⟨s1, a, d, e⟩ | ⟨s1, e⟩
    · refine Or.inl ⟨hr.takes s1, p, dp, fun _ _ => ?_⟩
      rw [e]; simp only [hr.val bus W y a hc hy d]
    · exact Or.inr ⟨fun h => s1 (hr.ext.shyY h), fun _ _ _ => by rw [e]; simp⟩
  -- 10
  · rename_i b c d
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨u, yst, hu, h⟩
    · cases e
    simp only [Option.some.injEq] at h
    have h1 := ih _ _ _ _ _ hx hs hst
    have h2 := ih _ _ _ _ _ hu hs h1.ok
    obtain ⟨hb, t3, H⟩ := edit_ok h2.noAx0 h2.ok h
    refine runOK_two (J := fun p q t => match edit? b p q with
      | none => some (Tone.two t) | some r => some (Tone.zero r)) h1 h2 (EvDoor.edit_noAx0 D h2.noAx0 h1.noAx0 h) t3.ok t3.ext
      t3.mem (Or.inr fun gul t k n => ?_) fun bus W y p q _ _ sy d1 d2 => ?_
    · show (if b = 0 then _ else _) = _
      rw [ite_eq_right hb]; rfl
    · rcases H y q p sy d2 d1 with ⟨s1, z, d, e⟩ | ⟨s1, e⟩
      · exact Or.inl ⟨s1, z, d, fun _ => by rw [e]⟩
      · exact Or.inr ⟨s1, fun _ _ => by rw [e]; simp⟩
  -- 11, a static hint
  · rename_i b c
    split at h
    · cases h
    have h1 := ih _ _ _ _ _ h hs hst
    exact runOK_then (J := fun p _ => some (Tone.zero p)) h1 h1.noAx0 h1.ok (Ext.refl _) rfl rfl (fun _ _ _ _ => rfl)
      fun bus W y p _ _ d => ⟨p, d, fun _ => rfl⟩
  -- 11, a dynamic hint
  · rename_i b d c
    split at h
    · cases h
    rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
    · cases e
    have h1 := ih _ _ _ _ _ hx hs hst
    exact hint_ok h1 (fun v st' e => ih _ _ _ _ _ e hs h1.ok) h
  · cases h

/-! ## The answer -/

theorem evSock_ne_void {suk : Sock} (hk : suk ≠ Sock.void) : ∀ (v : EvVal) (s : Sock), v.NoAx0 →
    evSockOf suk v = some s → s ≠ Sock.void
  | EvVal.konst n, s, _, h => by cases h; simp
  | EvVal.rest a, s, hv, h => by
    obtain ⟨q, hq⟩ := axisPath_pos a (Nat.pos_of_ne_zero hv)
    rw [evSockOf, pull_eq_sockAt (Nat.pos_of_ne_zero hv) hq] at h
    cases h
    exact sockAt_ne_void q hk
  | EvVal.pair a b, s, hv, h => by
    simp only [evSockOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, rfl⟩ := h
    have n1 := evSock_ne_void hk a s1 hv.1 h1
    have n2 := evSock_ne_void hk b s2 hv.2 h2
    cases s1 with
    | void => exact absurd rfl n1
    | mk _ _ => cases s2 with
      | void => exact absurd rfl n2
      | mk _ _ => simp [So.knit]

theorem stOK_init (D : EvDoor) (fel : Nat) (cor : Bool) : StOK D (EvSt.init fel cor : EvSt FinMap) where
  norm := trivial
  rid := fun _ h => absurd h id
  shy := fun i h => by
    obtain ⟨_, h⟩ := (Treap.has_iff _ _).1 h
    simp only [EvSt.init, Treap.get_empty] at h; cases h
  mem := fun k v h => by simp only [EvSt.init, Treap.get_empty] at h; cases h

/-- What the run of the call does, on every noun that reaches it. -/
theorem go_start {D : EvDoor} {fol : Noun} {fel : Nat} {cor : Bool} {v : EvVal} {st : EvSt FinMap}
    (h : D.go (EvVal.rest 1) fol (EvSt.init fel cor) = some (EvRan.ran v st)) (lib : Lib) :
    v.NoAx0 ∧ StOK D st ∧ ∀ bus W, Cov W D.src st.rid → ∃ m, ∀ y, D.At bus W y → Out lib y st v m y fol := by
  have R := goF_ok lib D _ _ _ _ _ _ h (show (1 : Nat) ≠ 0 by decide) (stOK_init D fel cor)
  refine ⟨R.noAx0, R.ok, fun bus W hc => ?_⟩
  obtain ⟨_, m, H⟩ := R.run bus W hc fun s f u h => by simp only [EvSt.init, Treap.get_empty] at h; cases h
  refine ⟨m, fun y hy => H y y hy (fun i hi => ?_) (by simp [EvVal.denote])⟩
  obtain ⟨_, hi⟩ := (Treap.has_iff _ _).1 hi
  simp only [EvSt.init, Treap.get_empty] at hi; cases hi

/-- **An answer of `+eval:ev` is right**, where something can be known of the call's subject. -/
theorem eval_ok {D : EvDoor} {fol : Noun} {fel : Nat} {cor : Bool} {e : EvEnd} (hk : D.suk ≠ Sock.void)
    (h : D.eval FinMap fol fel cor = some e) : EvOK ⟨D.suk, D.src⟩ fol e := by
  unfold EvDoor.eval at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
  cases r with
  | stop n => cases h; exact trivial
  | ran v rst =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    cases z with
    | stop n =>
      dsimp only at h
      split at h
      · cases h; exact trivial
      · obtain ⟨sok, hs, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        have hv := (go_start hr ⟨fun _ _ => none, fun _ => none, fun _ _ => none, fun _ => A 0⟩).1
        refine ⟨fun lib bus W _ hc y gul z hy hm => ?_, hv, hs, rfl, evSock_ne_void hk v sok hv hs⟩
        obtain ⟨m, H⟩ := (go_start hr lib).2.2 bus W hc
        obtain ⟨k, hm⟩ := hm
        rcases H y hy with ⟨_, w, d, R⟩ | ⟨_, R⟩
        · rw [R gul [] k] at hm
          split at hm
          · cases hm; exact d
          · cases hm
        · exact absurd hm (R _ _ _ _)
    | ran n zst =>
      obtain ⟨pin, hp, h⟩ := Option.map_eq_some_iff.1 h
      cases pin with
      | none => cases h; exact trivial
      | some pin =>
        cases h
        intro lib bus W _ hc
        obtain ⟨hv, hst, H⟩ := go_start hr lib
        have hR := real_ok D v rst false n zst hv hst hz
        obtain ⟨h1, h2⟩ := firm_ok hR.ok hp
        have hc' : Cov W D.src zst.rid := fun q hq => hc q (distribute_mono h1 _ q hq)
        obtain ⟨m, H⟩ := H bus W (hR.ext.cov hc')
        have key : ∀ y, D.At bus W y → Runs lib m y fol n := by
          intro y hy
          rcases H y hy with ⟨_, w, d, R⟩ | ⟨s, _⟩
          · rw [← hR.val bus W y w hc' hy d]; exact R
          · exact absurd (hR.ext.shyY (h2 bus W y hy hc)) s
        refine ⟨fun y gul hy => ⟨m, by rw [key y hy gul [] m]; simp⟩, fun gul x y j r hx hy h => ?_⟩
        rw [key x hx gul [] j] at h
        rw [key y hy gul [] j]
        split at h
        · rename_i hj; exact ⟨_, ite_eq_left hj⟩
        · cases h

end Ana
end SkaModel
end Formalization
