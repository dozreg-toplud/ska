import lemmas.Ska.MinkTrace

/-!
# (FUEL-SAME): the fuel of a computation that the compiler drops

`FuelSame lib P f`: where `+mink` returns on the formula `f` at the fuel `j` on one subject of `P`, it returns at
the fuel `j` on every subject of `P` (with any outcome).  The fuel of `minkF` is a depth, and its runs are
monotone in the fuel, so this says that the least fuel of `f` is the same on every subject of `P`.

It is the premise that the constructors of `Annot` which drop a formula `+mink` evaluates are to carry
(`inline`: the formula of the formula; `memo`: the clue; `fold`: the whole formula; `six0`, `six1`: the test):
ruled by the coordinator on 2026-12-23, in the semantic form of track FIN's report 79.24.  In the Hoon the
compiler drops a computation only behind `+safe-nomm` / `+safe-fol-fol`, which admit no `%6`, `%2`, `%12`.

Contents:
1. the definition, at the empty trace;
2. the trace does not matter: `minkF` returns at a fuel from one trace iff it does from any other
   (`minkF_ret_trace`, from `minkF_trace`), so the premise stays at `[]` (`FuelSame.trace`);
3. the step of `minkF` at the formulas of a dropped part, as equations exact in the fuel;
4. `FuelSame` across those steps.  A step whose second part is evaluated only behind a product of the first
   (`cons`, a dynamic hint, `%7`, ..) asks that the first part returns a product on the subjects of `P`
   (`RetsOn`): without it the first part may crash on one subject and not on another, and the fuel of the second
   is then spent on one of them only.

The file imports `lemmas/Ska/MinkTrace.lean` (twelve modules, none of them above the model's `NommSem.lean`), so
`NommSem.lean` can import it for the definition.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## 1. The definition -/

/-- **(FUEL-SAME).**  `+mink` on `f` returns at the same fuels on every subject of `P`. -/
def FuelSame (lib : Lib) (P : Noun → Prop) (f : Noun) : Prop :=
  ∀ gul x y j r, P x → P y → minkF lib gul j [] x f = some r → ∃ r', minkF lib gul j [] y f = some r'

/-- `f` returns a product on every subject of `P`, at every scry gate. -/
def RetsOn (lib : Lib) (P : Noun → Prop) (f : Noun) : Prop :=
  ∀ x gul, P x → ∃ v, Mink lib gul [] x f (Tone.zero v)

variable {lib : Lib} {gul : Noun}

/-! ## 2. The trace does not matter -/

/-- "Returns at the fuel `n`" does not depend on the trace. -/
theorem minkF_ret_trace {n : Nat} {t : Trace} {s f : Noun} {r : Tone} (t' : Trace)
    (h : minkF lib gul n t s f = some r) : ∃ r', minkF lib gul n t' s f = some r' := by
  rw [minkF_trace] at h ⊢
  cases h0 : minkF lib gul n [] s f with
  | none => rw [h0] at h; cases h
  | some r0 => exact ⟨_, rfl⟩

/-- A product does not depend on the trace. -/
theorem minkF_zero_trace {n : Nat} {t : Trace} {s f v : Noun} (t' : Trace)
    (h : minkF lib gul n t s f = some (Tone.zero v)) : minkF lib gul n t' s f = some (Tone.zero v) := by
  rw [minkF_trace] at h ⊢
  cases h0 : minkF lib gul n [] s f with
  | none => rw [h0] at h; cases h
  | some r0 =>
    rw [h0] at h
    cases r0 with
    | zero p => simpa [Tone.app] using h
    | one p => simp [Tone.app] at h
    | two tr => simp [Tone.app] at h

/-- (FUEL-SAME) at any two traces: the premise at `[]` is the whole of it. -/
theorem FuelSame.trace {P : Noun → Prop} {f : Noun} (h : FuelSame lib P f) {gul : Noun} {t : Trace}
    {x y : Noun} {j : Nat} {r : Tone} (t' : Trace) (px : P x) (py : P y)
    (hx : minkF lib gul j t x f = some r) : ∃ r', minkF lib gul j t' y f = some r' := by
  obtain ⟨r0, h0⟩ := minkF_ret_trace [] hx
  obtain ⟨r1, h1⟩ := h gul x y j r0 px py h0
  exact minkF_ret_trace t' h1

/-- A smaller set of subjects. -/
theorem FuelSame.mono {P Q : Noun → Prop} {f : Noun} (h : FuelSame lib P f) (hQ : ∀ x, Q x → P x) :
    FuelSame lib Q f :=
  fun gul x y j r px py hx => h gul x y j r (hQ x px) (hQ y py) hx

theorem RetsOn.mono {P Q : Noun → Prop} {f : Noun} (h : RetsOn lib P f) (hQ : ∀ x, Q x → P x) :
    RetsOn lib Q f :=
  fun x gul px => h x gul (hQ x px)

/-- A formula on which `+mink` ends at the fuel 1 on every subject: (FUEL-SAME) on every set of subjects. -/
theorem fuelSame_of_one {f : Noun} (h : ∀ gul y, ∃ r, minkF lib gul 1 [] y f = some r) (P : Noun → Prop) :
    FuelSame lib P f := by
  intro gul x y j r _ _ hx
  cases j with
  | zero => simp [minkF] at hx
  | succ j =>
    obtain ⟨r1, h1⟩ := h gul y
    exact ⟨r1, minkF_le lib gul (Nat.succ_le_succ (Nat.zero_le j)) [] y f r1 h1⟩

/-- One subject: nothing is asked (so `Annot.n8l` needs no premise). -/
theorem FuelSame.one {P : Noun → Prop} {f d : Noun} (hd : ∀ x, P x → x = d) : FuelSame lib P f := by
  intro gul x y j r px py hx
  rw [hd y py, ← hd x px]
  exact ⟨r, hx⟩

/-- With a product on `x` in hand, what `f` returned on `x` at the fuel `j` is that product. -/
theorem RetsOn.zero {P : Noun → Prop} {f : Noun} (hz : RetsOn lib P f) {x : Noun} {j : Nat} {t : Trace}
    {r : Tone} (px : P x) (h : minkF lib gul j t x f = some r) :
    ∃ v, minkF lib gul j t x f = some (Tone.zero v) ∧ r = Tone.zero v := by
  obtain ⟨v, n, hv⟩ := hz x gul px
  obtain ⟨r0, h0⟩ := minkF_ret_trace [] h
  cases minkF_det lib gul h0 hv
  have := minkF_zero_trace t h0
  rw [h] at this
  exact ⟨v, by rw [h, this], Option.some.inj this⟩

/-! ## 3. The step of `minkF`, exact in the fuel -/

theorem minkF_at_cons (n : Nat) (t : Trace) (s a1 a2 b : Noun) :
    minkF lib gul (n + 1) t s (C (C a1 a2) b)
      = tbind (minkF lib gul n t s (C a1 a2)) fun ph =>
          tbind (minkF lib gul n t s b) fun pt => some (Tone.zero (C ph pt)) := rfl

theorem minkF_at_slot (n : Nat) (t : Trace) (s : Noun) (axis : Nat) :
    minkF lib gul (n + 1) t s (slot axis)
      = match slot? axis s with
        | none => some (Tone.two t)
        | some p => some (Tone.zero p) := rfl

theorem minkF_at_quote (n : Nat) (t : Trace) (s k : Noun) :
    minkF lib gul (n + 1) t s (quote k) = some (Tone.zero k) := rfl

/-- A static hint. -/
theorem minkF_at_hintS (n : Nat) (t : Trace) (s f : Noun) (tag : Nat) :
    minkF lib gul (n + 1) t s (n3 (A 11) (A tag) f)
      = tbind (minkF lib gul n t s f) fun p => some (Tone.zero p) := rfl

/-- A dynamic hint whose tag is an atom: the body runs from the trace with the frame, if the tag leaves one. -/
theorem minkF_at_hintD (n : Nat) (t : Trace) (s h f : Noun) (tag : Nat) :
    minkF lib gul (n + 1) t s (n3 (A 11) (C (A tag) h) f)
      = tbind (minkF lib gul n t s h) fun c =>
          tbind (minkF lib gul n (if stopTag tag then (tag, c) :: t else t) s f) fun p =>
            some (Tone.zero p) := rfl

/-- A dynamic hint whose tag is a cell. -/
theorem minkF_at_hintC (n : Nat) (t : Trace) (s x y h f : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 11) (C (C x y) h) f)
      = tbind (minkF lib gul n t s h) fun _ =>
          tbind (minkF lib gul n t s f) fun p => some (Tone.zero p) := rfl

/-- `%mean`: the body runs under the frame of the trap. -/
theorem minkF_at_mean (n : Nat) (t : Trace) (s h f : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 11) (C (A Tag.mean) h) f)
      = tbind (minkF lib gul n t s h) fun c =>
          tbind (minkF lib gul n ((Tag.mean, c) :: t) s f) fun p => some (Tone.zero p) := rfl

/-- `%memo` leaves no frame. -/
theorem minkF_at_memo (n : Nat) (t : Trace) (s h f : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 11) (C (A Tag.memo) h) f)
      = tbind (minkF lib gul n t s h) fun _ =>
          tbind (minkF lib gul n t s f) fun p => some (Tone.zero p) := rfl

theorem minkF_at_two (n : Nat) (t : Trace) (s b c : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 2) b c)
      = tbind (minkF lib gul n t s b) fun s' =>
          tbind (minkF lib gul n t s c) fun f' => minkF lib gul n t s' f' := rfl

/-- The call of a quoted formula on the subject itself, `[2 [0 1] 1 f]` (the nomm of a `%memo` hint is that
of this call): it costs two levels over `f`. -/
theorem minkF_at_callSelf (n : Nat) (t : Trace) (s f : Noun) :
    minkF lib gul (n + 2) t s (n3 (A 2) (slot 1) (quote f)) = minkF lib gul (n + 1) t s f := by
  rw [minkF_at_two, minkF_at_slot, minkF_at_quote, slot?_one]
  rfl

theorem minkF_at_callSelf_one (t : Trace) (s f : Noun) :
    minkF lib gul 1 t s (n3 (A 2) (slot 1) (quote f)) = none := by
  rw [minkF_at_two]
  rfl

theorem minkF_at_three (n : Nat) (t : Trace) (s b : Noun) :
    minkF lib gul (n + 1) t s (n2 (A 3) b)
      = tbind (minkF lib gul n t s b) fun p => some (Tone.zero (wut p)) := rfl

theorem minkF_at_four (n : Nat) (t : Trace) (s b : Noun) :
    minkF lib gul (n + 1) t s (n2 (A 4) b)
      = tbind (minkF lib gul n t s b) fun p =>
          match p with
          | Noun.cell _ _ => some (Tone.two t)
          | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl

theorem minkF_at_five (n : Nat) (t : Trace) (s b c : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 5) b c)
      = tbind (minkF lib gul n t s b) fun x =>
          tbind (minkF lib gul n t s c) fun y => some (Tone.zero (eqCode x y)) := rfl

theorem minkF_at_six (n : Nat) (t : Trace) (s b c d : Noun) :
    minkF lib gul (n + 1) t s (n4 (A 6) b c d)
      = tbind (minkF lib gul n t s b) fun x =>
          match x with
          | Noun.atom 0 => minkF lib gul n t s c
          | Noun.atom 1 => minkF lib gul n t s d
          | _ => some (Tone.two t) := rfl

theorem minkF_at_seven (n : Nat) (t : Trace) (s b c : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 7) b c)
      = tbind (minkF lib gul n t s b) fun s' => minkF lib gul n t s' c := rfl

theorem minkF_at_eight (n : Nat) (t : Trace) (s b c : Noun) :
    minkF lib gul (n + 1) t s (n3 (A 8) b c)
      = tbind (minkF lib gul n t s b) fun h => minkF lib gul n t (C h s) c := rfl

theorem minkF_at_nine (n : Nat) (t : Trace) (s c : Noun) (axis : Nat) :
    minkF lib gul (n + 1) t s (n3 (A 9) (A axis) c)
      = tbind (minkF lib gul n t s c) fun core =>
          match slot? axis core with
          | none => some (Tone.two t)
          | some arm => minkF lib gul n t core arm := rfl

/-- The call `[2 [0 1] 0 a]` of the arm at the axis `a` of the subject (the second part of the nomm of
`[9 a c]`): one level over the arm. -/
theorem minkF_at_callSlot (n : Nat) (t : Trace) (s : Noun) (axis : Nat) :
    minkF lib gul (n + 2) t s (n3 (A 2) (slot 1) (slot axis))
      = match slot? axis s with
        | none => some (Tone.two t)
        | some arm => minkF lib gul (n + 1) t s arm := by
  rw [minkF_at_two, minkF_at_slot, minkF_at_slot, slot?_one]
  cases slot? axis s <;> rfl

theorem minkF_at_callSlot_one (t : Trace) (s : Noun) (axis : Nat) :
    minkF lib gul 1 t s (n3 (A 2) (slot 1) (slot axis)) = none := by
  rw [minkF_at_two]
  rfl

theorem minkF_at_ten (n : Nat) (t : Trace) (s v tg : Noun) (axis : Nat) :
    minkF lib gul (n + 1) t s (n3 (A 10) (n2 (A axis) v) tg)
      = if axis = 0 then some (Tone.two t) else
        tbind (minkF lib gul n t s tg) fun t' =>
          tbind (minkF lib gul n t s v) fun x =>
            match edit? axis x t' with
            | none => some (Tone.two t)
            | some r => some (Tone.zero r) := rfl

/-! ## 4. (FUEL-SAME) across the steps -/

private theorem tb_ret {x : Option Tone} {k : Noun → Option Tone} {r : Tone} (h : tbind x k = some r) :
    ∃ rx, x = some rx := by
  cases x with
  | none => cases h
  | some rx => exact ⟨rx, rfl⟩

private theorem tb_mk {x : Option Tone} {k : Noun → Option Tone} {rx : Tone} (hx : x = some rx)
    (hk : ∀ p, rx = Tone.zero p → ∃ r, k p = some r) : ∃ r, tbind x k = some r := by
  subst hx
  cases rx with
  | zero p => exact hk p rfl
  | one p => exact ⟨_, rfl⟩
  | two tr => exact ⟨_, rfl⟩

variable {P : Noun → Prop}

theorem FuelSame.slot (axis : Nat) : FuelSame lib P (slot axis) := by
  intro gul x y j r _ _ hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_slot]
    cases slot? axis y <;> exact ⟨_, rfl⟩

theorem FuelSame.quote (k : Noun) : FuelSame lib P (quote k) := by
  intro gul x y j r _ _ hx
  cases j with
  | zero => cases hx
  | succ j => exact ⟨_, rfl⟩

theorem FuelSame.cons {a1 a2 b : Noun} (hz : RetsOn lib P (C a1 a2)) (h1 : FuelSame lib P (C a1 a2))
    (h2 : FuelSame lib P b) : FuelSame lib P (C (C a1 a2) b) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_cons] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨rb, hb⟩ := tb_ret (show tbind (minkF lib gul j [] x b) _ = some r from hx)
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    obtain ⟨rb', hb'⟩ := h2 gul x y j _ px py hb
    exact tb_mk ha' fun _ _ => tb_mk hb' fun _ _ => ⟨_, rfl⟩

theorem FuelSame.hintS {f : Noun} (tag : Nat) (h : FuelSame lib P f) :
    FuelSame lib P (n3 (A 11) (A tag) f) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_hintS] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨ra', ha'⟩ := h gul x y j _ px py ha
    exact tb_mk ha' fun _ _ => ⟨_, rfl⟩

/-- A dynamic hint with an atom for its tag (`%mean` among them): the clue returns a product on `P`. -/
theorem FuelSame.hintD {h f : Noun} (tag : Nat) (hz : RetsOn lib P h) (h1 : FuelSame lib P h)
    (h2 : FuelSame lib P f) : FuelSame lib P (n3 (A 11) (C (A tag) h) f) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_hintD] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨rb, hb⟩ := tb_ret (show tbind (minkF lib gul j _ x f) _ = some r from hx)
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    refine tb_mk ha' fun c _ => ?_
    obtain ⟨rb', hb'⟩ := h2.trace (if stopTag tag then (tag, c) :: [] else []) px py hb
    exact tb_mk hb' fun _ _ => ⟨_, rfl⟩

/-- A dynamic hint whose tag is a cell. -/
theorem FuelSame.hintC {h f : Noun} (a b : Noun) (hz : RetsOn lib P h) (h1 : FuelSame lib P h)
    (h2 : FuelSame lib P f) : FuelSame lib P (n3 (A 11) (C (C a b) h) f) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_hintC] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨rb, hb⟩ := tb_ret (show tbind (minkF lib gul j [] x f) _ = some r from hx)
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    obtain ⟨rb', hb'⟩ := h2 gul x y j _ px py hb
    exact tb_mk ha' fun _ _ => tb_mk hb' fun _ _ => ⟨_, rfl⟩

/-- `%mean`. -/
theorem FuelSame.mean {h f : Noun} (hz : RetsOn lib P h) (h1 : FuelSame lib P h) (h2 : FuelSame lib P f) :
    FuelSame lib P (n3 (A 11) (C (A Tag.mean) h) f) :=
  FuelSame.hintD Tag.mean hz h1 h2

/-- The call `[2 [0 1] 1 f]` and `f` itself: two levels apart, on every subject. -/
theorem FuelSame.callSelf {f : Noun} (h : FuelSame lib P f) :
    FuelSame lib P (n3 (A 2) (Nock.slot 1) (Nock.quote f)) := by
  intro gul x y j r px py hx
  match j, hx with
  | 0, hx => cases hx
  | 1, hx => rw [minkF_at_callSelf_one] at hx; cases hx
  | j + 2, hx =>
    rw [minkF_at_callSelf] at hx ⊢
    exact h gul x y _ _ px py hx

theorem FuelSame.of_callSelf {f : Noun} (h : FuelSame lib P (n3 (A 2) (Nock.slot 1) (Nock.quote f))) :
    FuelSame lib P f := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    have := h gul x y (j + 2) r px py (by rw [minkF_at_callSelf]; exact hx)
    rw [minkF_at_callSelf] at this
    exact this

/-- `%memo`, from the call that its nomm stands for (`Annot.memo`). -/
theorem FuelSame.memo {h f : Noun} (hz : RetsOn lib P h) (h1 : FuelSame lib P h)
    (h2 : FuelSame lib P (n3 (A 2) (Nock.slot 1) (Nock.quote f))) :
    FuelSame lib P (n3 (A 11) (C (A Tag.memo) h) f) :=
  FuelSame.hintD Tag.memo hz h1 h2.of_callSelf

theorem FuelSame.three {b : Noun} (h : FuelSame lib P b) : FuelSame lib P (n2 (A 3) b) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_three] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨ra', ha'⟩ := h gul x y j _ px py ha
    exact tb_mk ha' fun _ _ => ⟨_, rfl⟩

theorem FuelSame.four {b : Noun} (h : FuelSame lib P b) : FuelSame lib P (n2 (A 4) b) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_four] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨ra', ha'⟩ := h gul x y j _ px py ha
    refine tb_mk ha' fun p _ => ?_
    cases p <;> exact ⟨_, rfl⟩

theorem FuelSame.five {b c : Noun} (hz : RetsOn lib P b) (h1 : FuelSame lib P b) (h2 : FuelSame lib P c) :
    FuelSame lib P (n3 (A 5) b c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_five] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨rb, hb⟩ := tb_ret (show tbind (minkF lib gul j [] x c) _ = some r from hx)
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    obtain ⟨rb', hb'⟩ := h2 gul x y j _ px py hb
    exact tb_mk ha' fun _ _ => tb_mk hb' fun _ _ => ⟨_, rfl⟩

/-- A `%6` whose test returns `0` on every subject of `P` (`Annot.six0`). -/
theorem FuelSame.six0 {b c : Noun} (d : Noun) (h0 : ∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 0)))
    (h1 : FuelSame lib P b) (h2 : FuelSame lib P c) : FuelSame lib P (n4 (A 6) b c d) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_six] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨n, hn⟩ := h0 x gul px
    cases minkF_det lib gul ha hn
    rw [ha] at hx
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    obtain ⟨n', hn'⟩ := h0 y gul py
    cases minkF_det lib gul ha' hn'
    rw [ha']
    exact h2 gul x y j _ px py hx

/-- A `%6` whose test returns `1` on every subject of `P` (`Annot.six1`). -/
theorem FuelSame.six1 {b d : Noun} (c : Noun) (h0 : ∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 1)))
    (h1 : FuelSame lib P b) (h2 : FuelSame lib P d) : FuelSame lib P (n4 (A 6) b c d) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_six] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨n, hn⟩ := h0 x gul px
    cases minkF_det lib gul ha hn
    rw [ha] at hx
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    obtain ⟨n', hn'⟩ := h0 y gul py
    cases minkF_det lib gul ha' hn'
    rw [ha']
    exact h2 gul x y j _ px py hx

/-- `%10`: the target is run first. -/
theorem FuelSame.ten {v tg : Noun} (axis : Nat) (hz : RetsOn lib P tg) (h1 : FuelSame lib P tg)
    (h2 : FuelSame lib P v) : FuelSame lib P (n3 (A 10) (n2 (A axis) v) tg) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_ten] at hx ⊢
    by_cases hax : axis = 0
    · rw [if_pos hax]; exact ⟨_, rfl⟩
    · rw [if_neg hax] at hx ⊢
      obtain ⟨ra, ha⟩ := tb_ret hx
      obtain ⟨u, hu, -⟩ := hz.zero px ha
      rw [hu] at hx
      obtain ⟨rb, hb⟩ := tb_ret (show tbind (minkF lib gul j [] x v) _ = some r from hx)
      obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
      obtain ⟨rb', hb'⟩ := h2 gul x y j _ px py hb
      refine tb_mk ha' fun _ _ => tb_mk hb' fun q _ => ?_
      split <;> exact ⟨_, rfl⟩

/-- `%7`: the second part on the products of the first. -/
theorem FuelSame.seven {b c : Noun} (hz : RetsOn lib P b) (h1 : FuelSame lib P b)
    (h2 : FuelSame lib (fun z => ∃ x gul, P x ∧ Mink lib gul [] x b (Tone.zero z)) c) :
    FuelSame lib P (n3 (A 7) b c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_seven] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    refine tb_mk ha' fun p hp => ?_
    subst hp
    exact h2 gul v p j r ⟨x, gul, px, j, hv⟩ ⟨y, gul, py, j, ha'⟩ hx

/-- `%8`: the second part on the pushed subjects. -/
theorem FuelSame.eight {b c : Noun} (hz : RetsOn lib P b) (h1 : FuelSame lib P b)
    (h2 : FuelSame lib (fun z => ∃ x y gul, P x ∧ Mink lib gul [] x b (Tone.zero y) ∧ z = C y x) c) :
    FuelSame lib P (n3 (A 8) b c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_eight] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    refine tb_mk ha' fun p hp => ?_
    subst hp
    exact h2 gul (C v x) (C p y) j r ⟨x, v, gul, px, ⟨j, hv⟩, rfl⟩ ⟨y, p, gul, py, ⟨j, ha'⟩, rfl⟩ hx

/-- A call `[2 b c]` whose formula part returns the formula `g` on every subject of `P` (`Annot.inline`): the
callee on the products of the subject part. -/
theorem FuelSame.twoConst {b c g : Noun} (hz : RetsOn lib P b) (h1 : FuelSame lib P b)
    (hc : ∀ x gul, P x → Mink lib gul [] x c (Tone.zero g)) (h2 : FuelSame lib P c)
    (h3 : FuelSame lib (fun z => ∃ x gul, P x ∧ Mink lib gul [] x b (Tone.zero z)) g) :
    FuelSame lib P (n3 (A 2) b c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_two] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨rc, hcx⟩ := tb_ret (show tbind (minkF lib gul j [] x c) _ = some r from hx)
    obtain ⟨n, hn⟩ := hc x gul px
    cases minkF_det lib gul hcx hn
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    refine tb_mk ha' fun p hp => ?_
    subst hp
    obtain ⟨rc', hcy⟩ := h2 gul x y j _ px py hcx
    obtain ⟨n', hn'⟩ := hc y gul py
    cases minkF_det lib gul hcy hn'
    have hx' : minkF lib gul j [] v g = some r := by
      have := hx
      rw [hcx] at this
      exact this
    obtain ⟨r', hr'⟩ := h3 gul v p j r ⟨x, gul, px, j, hv⟩ ⟨y, gul, py, j, ha'⟩ hx'
    exact ⟨r', by rw [hcy]; exact hr'⟩

/-- `[9 a c]`, from the call `[2 [0 1] 0 a]` on the products of `c` (`Annot.n9`). -/
theorem FuelSame.nine {c : Noun} (axis : Nat) (hz : RetsOn lib P c) (h1 : FuelSame lib P c)
    (h2 : FuelSame lib (fun z => ∃ x gul, P x ∧ Mink lib gul [] x c (Tone.zero z))
      (n3 (A 2) (Nock.slot 1) (Nock.slot axis))) :
    FuelSame lib P (n3 (A 9) (A axis) c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_nine] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    refine tb_mk ha' fun p hp => ?_
    subst hp
    cases j with
    | zero => cases ha
    | succ j =>
      have hx' : minkF lib gul (j + 2) [] v (n3 (A 2) (Nock.slot 1) (Nock.slot axis)) = some r := by
        rw [minkF_at_callSlot]
        exact hx
      obtain ⟨r', hr'⟩ := h2 gul v p (j + 2) r ⟨x, gul, px, j + 1, hv⟩ ⟨y, gul, py, j + 1, ha'⟩ hx'
      rw [minkF_at_callSlot] at hr'
      exact ⟨r', hr'⟩

/-! ## 5. A product of the whole is a product of each part -/

theorem RetsOn.cons_left {a1 a2 b : Noun} (h : RetsOn lib P (C (C a1 a2) b)) : RetsOn lib P (C a1 a2) := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := h x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_cons] at hn
    rcases tbind_eq_some hn with ⟨p, hp, -⟩ | ⟨-, hne⟩
    · exact ⟨p, n, hp⟩
    · exact absurd rfl (hne v)

theorem RetsOn.cons_right {a1 a2 b : Noun} (h : RetsOn lib P (C (C a1 a2) b)) : RetsOn lib P b := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := h x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_cons] at hn
    rcases tbind_eq_some hn with ⟨p, -, hk⟩ | ⟨-, hne⟩
    · rcases tbind_eq_some hk with ⟨q, hq, -⟩ | ⟨-, hne⟩
      · exact ⟨q, n, hq⟩
      · exact absurd rfl (hne v)
    · exact absurd rfl (hne v)

theorem RetsOn.hintS_body {f : Noun} {tag : Nat} (h : RetsOn lib P (n3 (A 11) (A tag) f)) : RetsOn lib P f := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := h x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_hintS] at hn
    rcases tbind_eq_some hn with ⟨p, hp, -⟩ | ⟨-, hne⟩
    · exact ⟨p, n, hp⟩
    · exact absurd rfl (hne v)

theorem RetsOn.hintD_clue {h f : Noun} {tag : Nat} (hr : RetsOn lib P (n3 (A 11) (C (A tag) h) f)) :
    RetsOn lib P h := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := hr x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_hintD] at hn
    rcases tbind_eq_some hn with ⟨p, hp, -⟩ | ⟨-, hne⟩
    · exact ⟨p, n, hp⟩
    · exact absurd rfl (hne v)

theorem RetsOn.hintD_body {h f : Noun} {tag : Nat} (hr : RetsOn lib P (n3 (A 11) (C (A tag) h) f)) :
    RetsOn lib P f := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := hr x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_hintD] at hn
    rcases tbind_eq_some hn with ⟨p, -, hk⟩ | ⟨-, hne⟩
    · rcases tbind_eq_some hk with ⟨q, hq, -⟩ | ⟨-, hne⟩
      · exact ⟨q, n, minkF_zero_trace [] hq⟩
      · exact absurd rfl (hne v)
    · exact absurd rfl (hne v)

theorem RetsOn.hintC_clue {a b h f : Noun} (hr : RetsOn lib P (n3 (A 11) (C (C a b) h) f)) :
    RetsOn lib P h := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := hr x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_hintC] at hn
    rcases tbind_eq_some hn with ⟨p, hp, -⟩ | ⟨-, hne⟩
    · exact ⟨p, n, hp⟩
    · exact absurd rfl (hne v)

theorem RetsOn.hintC_body {a b h f : Noun} (hr : RetsOn lib P (n3 (A 11) (C (C a b) h) f)) :
    RetsOn lib P f := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := hr x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_hintC] at hn
    rcases tbind_eq_some hn with ⟨p, -, hk⟩ | ⟨-, hne⟩
    · rcases tbind_eq_some hk with ⟨q, hq, -⟩ | ⟨-, hne⟩
      · exact ⟨q, n, hq⟩
      · exact absurd rfl (hne v)
    · exact absurd rfl (hne v)

/-- The branch that a `%6` takes on every subject of `P` returns where the `%6` does. -/
theorem RetsOn.six0_branch {b c d : Noun} (h : RetsOn lib P (n4 (A 6) b c d))
    (hb : ∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 0))) : RetsOn lib P c := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := h x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_six] at hn
    rcases tbind_eq_some hn with ⟨p, hp, hk⟩ | ⟨-, hne⟩
    · obtain ⟨m, hm⟩ := hb x gul px
      cases minkF_det lib gul hp hm
      exact ⟨v, n, hk⟩
    · exact absurd rfl (hne v)

theorem RetsOn.six1_branch {b c d : Noun} (h : RetsOn lib P (n4 (A 6) b c d))
    (hb : ∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 1))) : RetsOn lib P d := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := h x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_six] at hn
    rcases tbind_eq_some hn with ⟨p, hp, hk⟩ | ⟨-, hne⟩
    · obtain ⟨m, hm⟩ := hb x gul px
      cases minkF_det lib gul hp hm
      exact ⟨v, n, hk⟩
    · exact absurd rfl (hne v)

/-- Where `[11 [%memo h] f]` returns, the call `[2 [0 1] 1 f]` returns. -/
theorem RetsOn.memo_call {h f : Noun} (hr : RetsOn lib P (n3 (A 11) (C (A Tag.memo) h) f)) :
    RetsOn lib P (n3 (A 2) (Nock.slot 1) (Nock.quote f)) := by
  intro x gul px
  obtain ⟨v, n, hn⟩ := hr x gul px
  cases n with
  | zero => cases hn
  | succ n =>
    rw [minkF_at_memo] at hn
    rcases tbind_eq_some hn with ⟨p, -, hk⟩ | ⟨-, hne⟩
    · rcases tbind_eq_some hk with ⟨q, hq, -⟩ | ⟨-, hne⟩
      · cases n with
        | zero => cases hq
        | succ n => exact ⟨q, n + 2, by rw [minkF_at_callSelf]; exact hq⟩
      · exact absurd rfl (hne v)
    · exact absurd rfl (hne v)

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.FuelSame.trace
#print axioms Formalization.SkaModel.FuelSame.cons
#print axioms Formalization.SkaModel.FuelSame.hintD
#print axioms Formalization.SkaModel.FuelSame.memo
#print axioms Formalization.SkaModel.FuelSame.six0
#print axioms Formalization.SkaModel.FuelSame.seven
#print axioms Formalization.SkaModel.FuelSame.twoConst
#print axioms Formalization.SkaModel.FuelSame.nine
