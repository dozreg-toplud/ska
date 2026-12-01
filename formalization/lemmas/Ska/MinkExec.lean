import lemmas.Ska.Mink
import lemmas.Exec
import lemmas.MinkAttr

/-!
# `+mink` without fuel, crashes kept: `minkR`

`minkR lib gul t s f` is what `+mink` returns on `[s f]` from the trace `t`:
`some r` when `Mink lib gul t s f r` (some fuel is enough), `none` when no
fuel is.  The executor `nock` cannot tell a crash from a loop (both are
`none`); here a crash is `some (Tone.two _)`, so a proof can show that `+mink`
returns on a formula that crashes.

* `minkR_eq_some`: `minkR` is `Mink`.
* `minkR_unfold`: `minkR` is a fixed point of `minkStep`, one level of
  `+mink`.  The fuel is hidden in `minkStep_lift`: what `minkStep` computes
  from `minkR`, it computes from `minkF` with enough fuel (`Lift`).
* The rules `minkR_cell`, `minkR_op0` ... `minkR_op11c` (simp set
  `mink_exec`; use it with `nock_exec` for the `slot?` and `edit?`
  simprocs) run `minkR` on a formula that is partly symbolic, as `nock_exec`
  runs `nock`.  A crash is `okOr t none` or `bindOr t none _`, `[%2 t]`.
* `minkR_of_nock`: a product of `nock` is a `%0` of `minkR`, from any trace
  and with any scry gate; `nock_of_minkR`: with no scry gate, the converse.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- `+mink` without fuel: `some r` when it returns `r` from the trace `t`,
`none` when it never returns. -/
noncomputable def minkR (lib : Lib) (gul : Noun) (t : Trace) (s f : Noun) : Option Tone :=
  open Classical in
  if h : ∃ r, Mink lib gul t s f r then some (Classical.choose h) else none

theorem minkR_eq_some {lib : Lib} {gul : Noun} {t : Trace} {s f : Noun} {r : Tone} :
    minkR lib gul t s f = some r ↔ Mink lib gul t s f r := by
  unfold minkR
  constructor
  · intro h
    split at h
    · rename_i hm
      cases h
      exact Classical.choose_spec hm
    · cases h
  · intro h
    have hm : ∃ r, Mink lib gul t s f r := ⟨r, h⟩
    rw [dif_pos hm]
    exact congrArg some (Mink.det (Classical.choose_spec hm) h)

/-- What `minkR` returns, `minkF` returns with all fuel from some point on. -/
theorem minkR_fuel {lib : Lib} {gul : Noun} {t : Trace} {s f : Noun} {r : Tone}
    (h : minkR lib gul t s f = some r) : ∃ n, ∀ m, n ≤ m → minkF lib gul m t s f = some r := by
  obtain ⟨n, hn⟩ := minkR_eq_some.mp h
  exact ⟨n, fun m hm => minkF_le lib gul hm t s f r hn⟩

/-! ## `minkR` is a fixed point of `minkStep` -/

/-- `X m` returns what `x` returns, for all `m` from some point on. -/
def Lift {α : Type} (x : Option α) (X : Nat → Option α) : Prop :=
  ∀ r, x = some r → ∃ n, ∀ m, n ≤ m → X m = some r

theorem Lift.const {α : Type} (x : Option α) : Lift x (fun _ => x) :=
  fun _ h => ⟨0, fun _ _ => h⟩

theorem Lift.tbind {x : Option Tone} {X : Nat → Option Tone} {k : Noun → Option Tone}
    {K : Nat → Noun → Option Tone} (hx : Lift x X) (hk : ∀ p, Lift (k p) (fun m => K m p)) :
    Lift (SkaModel.tbind x k) (fun m => SkaModel.tbind (X m) (K m)) := by
  intro r h
  rcases tbind_eq_some h with ⟨p, h1, h2⟩ | ⟨h1, hnz⟩
  · obtain ⟨n1, e1⟩ := hx _ h1
    obtain ⟨n2, e2⟩ := hk p r h2
    refine ⟨max n1 n2, fun m hm => ?_⟩
    show SkaModel.tbind (X m) (K m) = some r
    rw [e1 m (Nat.le_trans (Nat.le_max_left _ _) hm), tbind_zero]
    exact e2 m (Nat.le_trans (Nat.le_max_right _ _) hm)
  · obtain ⟨n1, e1⟩ := hx _ h1
    refine ⟨n1, fun m hm => ?_⟩
    show SkaModel.tbind (X m) (K m) = some r
    rw [e1 m hm]
    cases r with
    | zero p => exact absurd rfl (hnz p)
    | one p => rfl
    | two tr => rfl

/-- `minkStep` keeps `Lift`: a step that returns from the calls of `go`
returns from those of `G m` for all large `m`. -/
theorem minkStep_lift (lib : Lib) (gul : Noun) {go : Trace → Noun → Noun → Option Tone}
    {G : Nat → Trace → Noun → Noun → Option Tone}
    (h : ∀ t s f, Lift (go t s f) (fun m => G m t s f)) (trace : Trace) (s f : Noun) :
    Lift (minkStep lib gul go trace s f) (fun m => minkStep lib gul (G m) trace s f) := by
  unfold minkStep
  split
  all_goals first
    | exact Lift.const _
    | skip
  · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => h _ _ _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => Lift.const _
  · refine Lift.tbind (h _ _ _) fun t => ?_
    split
    · exact h _ _ _
    · exact h _ _ _
    · exact Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => h _ _ _
  · exact Lift.tbind (h _ _ _) fun _ => h _ _ _
  · refine Lift.tbind (h _ _ _) fun core => ?_
    split
    · exact Lift.const _
    · exact h _ _ _
  · split
    · exact Lift.const _
    · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => Lift.const _
  · exact Lift.tbind (h _ _ _) fun _ => Lift.tbind (h _ _ _) fun _ => Lift.const _

/-- **`minkR` is a fixed point of `minkStep`.** -/
theorem minkR_unfold (lib : Lib) (gul : Noun) (t : Trace) (s f : Noun) :
    minkR lib gul t s f = minkStep lib gul (minkR lib gul) t s f := by
  cases hR : minkStep lib gul (minkR lib gul) t s f with
  | some r =>
    obtain ⟨n, hn⟩ := minkStep_lift lib gul (G := minkF lib gul)
      (fun _ _ _ _ h => minkR_fuel h) t s f r hR
    exact minkR_eq_some.mpr ⟨n + 1, hn n (Nat.le_refl n)⟩
  | none =>
    cases hL : minkR lib gul t s f with
    | none => rfl
    | some r =>
      obtain ⟨n, hn⟩ := minkR_eq_some.mp hL
      cases n with
      | zero => simp [minkF] at hn
      | succ n =>
        have := minkStep_mono lib gul (go := minkF lib gul n) (go' := minkR lib gul)
          (fun _ _ _ _ h => minkR_eq_some.mpr ⟨n, h⟩) t s f r hn
        rw [hR] at this
        cases this

/-! ## The rules, one per opcode -/

/-- A noun as a tone: `[%0 p]`, or the crash `[%2 t]`. -/
def okOr (t : Trace) : Option Noun → Option Tone
  | none => some (Tone.two t)
  | some p => some (Tone.zero p)

/-- Go on with a noun, or crash with `[%2 t]`. -/
def bindOr (t : Trace) (o : Option Noun) (k : Noun → Option Tone) : Option Tone :=
  match o with
  | none => some (Tone.two t)
  | some x => k x

@[simp, mink_exec] theorem okOr_none (t : Trace) : okOr t none = some (Tone.two t) := rfl
@[simp, mink_exec] theorem okOr_some (t : Trace) (p : Noun) : okOr t (some p) = some (Tone.zero p) :=
  rfl
@[simp, mink_exec] theorem bindOr_none (t : Trace) (k : Noun → Option Tone) :
    bindOr t none k = some (Tone.two t) := rfl
@[simp, mink_exec] theorem bindOr_some (t : Trace) (x : Noun) (k : Noun → Option Tone) :
    bindOr t (some x) k = k x := rfl

@[simp, mink_exec] theorem tbind_ret (x : Option Tone) : tbind x (fun p => some (Tone.zero p)) = x := by
  match x with
  | none => rfl
  | some (Tone.zero _) => rfl
  | some (Tone.one _) => rfl
  | some (Tone.two _) => rfl

attribute [mink_exec] tbind_none tbind_zero tbind_one tbind_two

/-- A tone that is one of two by a test (a mold's: its sample, or a crash). -/
@[simp, mink_exec] theorem tbind_ite (c : Prop) [Decidable c] (x y : Tone) (k : Noun → Option Tone) :
    tbind (some (if c then x else y)) k = if c then tbind (some x) k else tbind (some y) k := by
  split <;> rfl

section rules
variable (lib : Lib) (gul : Noun) (t : Trace) (s : Noun)

@[mink_exec] theorem minkR_cell (b c d : Noun) :
    minkR lib gul t s (C (C b c) d) =
      tbind (minkR lib gul t s (C b c)) fun l =>
        tbind (minkR lib gul t s d) fun r => some (Tone.zero (C l r)) :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op0 (axis : Nat) :
    minkR lib gul t s (C (A 0) (A axis)) = okOr t (slot? axis s) := by
  rw [minkR_unfold]
  show (match slot? axis s with
    | none => some (Tone.two t)
    | some p => some (Tone.zero p)) = _
  cases slot? axis s <;> rfl

@[mink_exec] theorem minkR_op1 (k : Noun) : minkR lib gul t s (C (A 1) k) = some (Tone.zero k) :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op2 (b c : Noun) :
    minkR lib gul t s (C (A 2) (C b c)) =
      tbind (minkR lib gul t s b) fun s' => tbind (minkR lib gul t s c) fun f' => minkR lib gul t s' f' :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op3 (b : Noun) :
    minkR lib gul t s (C (A 3) b) = tbind (minkR lib gul t s b) fun p => some (Tone.zero (wut p)) :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op4 (b : Noun) :
    minkR lib gul t s (C (A 4) b) = tbind (minkR lib gul t s b) fun p => okOr t (lus p) := by
  rw [minkR_unfold]
  show tbind _ _ = _
  congr 1
  funext p
  cases p <;> rfl

@[mink_exec] theorem minkR_op5 (b c : Noun) :
    minkR lib gul t s (C (A 5) (C b c)) =
      tbind (minkR lib gul t s b) fun x => tbind (minkR lib gul t s c) fun y => some (Tone.zero (eqCode x y)) :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op6 (b c d : Noun) :
    minkR lib gul t s (C (A 6) (C b (C c d))) =
      tbind (minkR lib gul t s b) fun x => bindOr t (pick x c d) fun nx => minkR lib gul t s nx := by
  rw [minkR_unfold]
  show tbind _ _ = _
  congr 1
  funext x
  rcases x with ((_ | _ | _) | _) <;> rfl

@[mink_exec] theorem minkR_op7 (b c : Noun) :
    minkR lib gul t s (C (A 7) (C b c)) = tbind (minkR lib gul t s b) fun s' => minkR lib gul t s' c :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op8 (b c : Noun) :
    minkR lib gul t s (C (A 8) (C b c)) = tbind (minkR lib gul t s b) fun h => minkR lib gul t (C h s) c :=
  minkR_unfold ..

@[mink_exec] theorem minkR_op9 (axis : Nat) (c : Noun) :
    minkR lib gul t s (C (A 9) (C (A axis) c)) =
      tbind (minkR lib gul t s c) fun core => bindOr t (slot? axis core) fun arm => minkR lib gul t core arm := by
  rw [minkR_unfold]
  show tbind _ _ = _
  congr 1

@[mink_exec] theorem minkR_op10 (axis : Nat) (v tgt : Noun) :
    minkR lib gul t s (C (A 10) (C (C (A axis) v) tgt)) =
      if axis = 0 then some (Tone.two t) else
      tbind (minkR lib gul t s tgt) fun tg =>
        tbind (minkR lib gul t s v) fun x => okOr t (edit? axis x tg) := by
  rw [minkR_unfold]
  show (if axis = 0 then _ else _) = _
  split
  · rfl
  · show tbind _ _ = _
    congr 1

/-- A static hint. -/
@[mink_exec] theorem minkR_op11 (tag : Nat) (nx : Noun) :
    minkR lib gul t s (C (A 11) (C (A tag) nx)) = minkR lib gul t s nx := by
  rw [minkR_unfold]
  exact tbind_ret _

/-- A dynamic hint whose tag is an atom: the tags of `stopTag` push a frame. -/
@[mink_exec] theorem minkR_op11d (tag : Nat) (clue nx : Noun) :
    minkR lib gul t s (C (A 11) (C (C (A tag) clue) nx)) =
      tbind (minkR lib gul t s clue) fun c =>
        minkR lib gul (if stopTag tag then (tag, c) :: t else t) s nx := by
  rw [minkR_unfold]
  show tbind _ _ = _
  congr 1
  funext c
  exact tbind_ret _

/-- A dynamic hint whose tag is a cell. -/
@[mink_exec] theorem minkR_op11c (x y clue nx : Noun) :
    minkR lib gul t s (C (A 11) (C (C (C x y) clue) nx)) =
      tbind (minkR lib gul t s clue) fun _ => minkR lib gul t s nx := by
  rw [minkR_unfold]
  show tbind _ _ = _
  congr 1
  funext c
  exact tbind_ret _

theorem minkR_ite (c : Prop) [Decidable c] (f g : Noun) :
    minkR lib gul t s (if c then f else g) = if c then minkR lib gul t s f else minkR lib gul t s g := by
  split <;> rfl

attribute [mink_exec] minkR_ite

end rules

/-! ## `nock` and `minkR` -/

/-- **A product of `nock` is a `%0` of `minkR`**, from any trace and with
any scry gate. -/
theorem minkR_of_nock (lib : Lib) (gul : Noun) (t : Trace) {s f p : Noun} (h : nock s f = some p) :
    minkR lib gul t s f = some (Tone.zero p) := by
  obtain ⟨n, hn⟩ := mink_of_evalH lib gul (Eval.toEvalH (nock_eq_some_iff.mp h))
  exact minkR_eq_some.mpr ⟨n, hn t⟩

/-- **With no scry gate, a `%0` of `minkR` is a product of `nock`.** -/
theorem nock_of_minkR {lib : Lib} {t : Trace} {s f p : Noun}
    (h : minkR lib (A 0) t s f = some (Tone.zero p)) : nock s f = some p := by
  obtain ⟨n, hn⟩ := minkR_eq_some.mp h
  exact nock_eq_some_iff.mpr (eval_of_minkF_nil lib n t s f p hn)

end SkaModel
end Formalization
