import proofs.Sound.Analysis.Prov
import proofs.Sound.Analysis.CapeFacts

/-!
# Provenance along paths: what `+pi` does to the invariant

`ProvO` is the provenance invariant `ProvR` of `Prov.lean` for a part that
may be absent (`Option Noun`), so that it can be taken apart into head and
tail even where the product is an atom.  This file proves that the operations
of `fol-loop` on sock-annotated nouns keep it:

* paths: `sockAt` and `springAt` of an axis are `+pull:so` and `+slot:pi`
  (`pull_eq_sockAt`, `springAt_slot`), with `+peg` read as the concatenation
  of paths (`peg_eq_pegPath`);
* `provO_slot`: Nock 0, `+pull:so` with `+slot:pi`;
* `provO_knit`: a cons, `+knit:so` with `+cons:pi`, including the
  normalization `cons:pi ~ ~ = ~`;
* `provO_doubleInt_left`, `provO_doubleInt_right`: the join of the two
  branches of a Nock 6.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Paths -/

/-- The part of a part that may be absent, at a path. -/
def slotO (o : Option Noun) (π : List Bool) : Option Noun := o.bind (slotAtPath · π)

theorem slotO_nil (o : Option Noun) : slotO o [] = o := by
  cases o <;> simp [slotO, slotAtPath]

theorem slotAtPath_app : ∀ (n : Noun) (π ρ : List Bool),
    slotAtPath n (π ++ ρ) = slotO (slotAtPath n π) ρ
  | n, [], ρ => by simp [slotAtPath, slotO]
  | Noun.atom _, _ :: _, ρ => by simp [slotAtPath, slotO]
  | Noun.cell h _, false :: π, ρ => by simp only [List.cons_append, slotAtPath]; exact slotAtPath_app h π ρ
  | Noun.cell _ t, true :: π, ρ => by simp only [List.cons_append, slotAtPath]; exact slotAtPath_app t π ρ

theorem slotO_app (o : Option Noun) (π ρ : List Bool) : slotO o (π ++ ρ) = slotO (slotO o π) ρ := by
  cases o with
  | none => rfl
  | some n => exact slotAtPath_app n π ρ

theorem slotO_cons (o : Option Noun) (b : Bool) (π : List Bool) :
    slotO o (b :: π) = slotO (slotO o [b]) π := slotO_app o [b] π

theorem sockAt_app : ∀ (S : Sock) (π ρ : List Bool), sockAt S (π ++ ρ) = sockAt (sockAt S π) ρ
  | _, [], _ => rfl
  | S, false :: π, ρ => sockAt_app (So.hed S) π ρ
  | S, true :: π, ρ => sockAt_app (So.tel S) π ρ

theorem springAt_app : ∀ (σ : Noun) (π ρ : List Bool), springAt σ (π ++ ρ) = springAt (springAt σ π) ρ
  | _, [], _ => rfl
  | σ, false :: π, ρ => springAt_app (Pi.hed σ) π ρ
  | σ, true :: π, ρ => springAt_app (Pi.tel σ) π ρ

theorem springAt_zero : ∀ π, springAt (A 0) π = A 0
  | [] => rfl
  | false :: π => springAt_zero π
  | true :: π => springAt_zero π

theorem sockAt_void : ∀ π, sockAt Sock.void π = Sock.void
  | [] => rfl
  | false :: π => sockAt_void π
  | true :: π => sockAt_void π

theorem sockAt_dunno : ∀ π, sockAt Sock.dunno π = Sock.dunno
  | [] => rfl
  | false :: π => sockAt_dunno π
  | true :: π => sockAt_dunno π

theorem sockAt_ne_void : ∀ {S : Sock} (π : List Bool), S ≠ Sock.void → sockAt S π ≠ Sock.void
  | _, [], h => h
  | _, false :: π, h => sockAt_ne_void π (hed_ne_void h)
  | _, true :: π, h => sockAt_ne_void π (tel_ne_void h)

theorem sockAt_blank : ∀ {S : Sock} (π : List Bool), S.Blank → (sockAt S π).Blank
  | _, [], h => h
  | _, false :: π, h => sockAt_blank π (hed_blank h)
  | _, true :: π, h => sockAt_blank π (tel_blank h)

/-- What a sock says of a part that may be absent carries to the parts of
that part. -/
theorem fitsOpt_sockAt : ∀ {S : Sock} {o : Option Noun} (π : List Bool), FitsOpt S o →
    FitsOpt (sockAt S π) (slotO o π)
  | _, o, [], h => by rw [slotO_nil]; exact h
  | S, none, b :: π, h => by
      simp only [FitsOpt] at h
      have := sockAt_blank (b :: π) h
      simpa [slotO, FitsOpt] using this
  | S, some (Noun.atom k), b :: π, h => by
      have hb : (sockAt S [b]).Blank := by
        cases S with
        | void => exact absurd h id
        | mk c d =>
          obtain ⟨h1, h2⟩ := hed_tel_blank_of_atom (c := c) (d := d) (k := k) h
          cases b
          · exact h1
          · exact h2
      have := sockAt_blank π hb
      rw [← sockAt_app] at this
      simpa [slotO, slotAtPath, FitsOpt] using this
  | S, some (Noun.cell x y), false :: π, h => by
      have := fitsOpt_sockAt (S := So.hed S) (o := some x) π (hed_fits h)
      simpa [slotO, slotAtPath, sockAt] using this
  | S, some (Noun.cell x y), true :: π, h => by
      have := fitsOpt_sockAt (S := So.tel S) (o := some y) π (tel_fits h)
      simpa [slotO, slotAtPath, sockAt] using this

/-! ## Axes as paths -/

theorem axisPath_pos : ∀ a, 1 ≤ a → ∃ q, axisPath a = some q := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro h
  by_cases h1 : a = 1
  · subst h1; exact ⟨[], rfl⟩
  · obtain ⟨q, hq⟩ := ih (a / 2) (by omega) (by omega)
    exact ⟨q ++ [decide (a % 2 = 1)], by rw [axisPath_step a (by omega), hq]; rfl⟩

/-- The axis at the path `π` under the axis `p`: `+peg` one step at a time. -/
def pegPath : Nat → List Bool → Nat
  | p, [] => p
  | p, false :: π => pegPath (p * 2) π
  | p, true :: π => pegPath (p * 2 + 1) π

theorem pegPath_app : ∀ (p : Nat) (π : List Bool) (b : Bool),
    pegPath p (π ++ [b]) = (if b then pegPath p π * 2 + 1 else pegPath p π * 2)
  | p, [], false => rfl
  | p, [], true => rfl
  | p, false :: π, b => pegPath_app (p * 2) π b
  | p, true :: π, b => pegPath_app (p * 2 + 1) π b

theorem pegPath_pegPath : ∀ (p : Nat) (r s : List Bool), pegPath (pegPath p r) s = pegPath p (r ++ s)
  | _, [], _ => rfl
  | p, false :: r, s => pegPath_pegPath (p * 2) r s
  | p, true :: r, s => pegPath_pegPath (p * 2 + 1) r s

theorem pegPath_ne_zero :∀ (p : Nat) (π : List Bool), p ≠ 0 → pegPath p π ≠ 0
  | _, [], h => h
  | p, false :: π, _ => pegPath_ne_zero (p * 2) π (by omega)
  | p, true :: π, _ => pegPath_ne_zero (p * 2 + 1) π (by omega)

theorem axisPath_pegPath : ∀ (p : Nat) (π : List Bool) (q : List Bool), 1 ≤ p → axisPath p = some q →
    axisPath (pegPath p π) = some (q ++ π)
  | _, [], q, _, h => by simpa [pegPath] using h
  | p, false :: π, q, h1, h => by
      have h2 : axisPath (p * 2) = some (q ++ [false]) := by
        rw [axisPath_step (p * 2) (by omega)]
        have e1 : p * 2 / 2 = p := by omega
        have e2 : decide (p * 2 % 2 = 1) = false := decide_eq_false (by omega)
        rw [e1, e2, h]; rfl
      have := axisPath_pegPath (p * 2) π (q ++ [false]) (by omega) h2
      rw [List.append_assoc] at this
      exact this
  | p, true :: π, q, h1, h => by
      have h2 : axisPath (p * 2 + 1) = some (q ++ [true]) := by
        rw [axisPath_step (p * 2 + 1) (by omega)]
        have e1 : (p * 2 + 1) / 2 = p := by omega
        have e2 : decide ((p * 2 + 1) % 2 = 1) = true := decide_eq_true (by omega)
        rw [e1, e2, h]; rfl
      have := axisPath_pegPath (p * 2 + 1) π (q ++ [true]) (by omega) h2
      rw [List.append_assoc] at this
      exact this

/-- `+peg` is the concatenation of paths. -/
theorem peg_eq_pegPath : ∀ (b : Nat) (p : Nat) (q : List Bool), 1 ≤ b → axisPath b = some q →
    peg p b = pegPath p q := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro p q hb hq
  by_cases h1 : b = 1
  · subst h1; simp only [axisPath_one, Option.some.injEq] at hq; subst hq; simp [peg, pegPath]
  · have h2 : 2 ≤ b := by omega
    rw [axisPath_step b h2] at hq
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    have ihb := ih (b / 2) (by omega) p q' (by omega) hq'
    rw [pegPath_app, ← ihb]
    match b, h2 with
    | 2, _ => simp [peg]
    | 3, _ => simp [peg]
    | b + 4, _ =>
      rw [peg]
      by_cases hm : (b + 4) % 2 = 1
      · simp only [hm, decide_true, ite_true]; omega
      · simp only [hm, decide_false, ite_false, Bool.false_eq_true]; omega

theorem springAt_atom : ∀ (p : Nat) (π : List Bool), p ≠ 0 → springAt (A p) π = A (pegPath p π)
  | _, [], _ => rfl
  | p, false :: π, h => by
      show springAt (Pi.hed (A p)) π = _
      have : Pi.hed (A p) = A (p * 2) := by
        unfold Pi.hed
        split
        · rename_i hh; cases hh; exact absurd rfl h
        · rename_i hh; cases hh; simp [peg]
        · rename_i hh; cases hh
      rw [this]; exact springAt_atom (p * 2) π (by omega)
  | p, true :: π, h => by
      show springAt (Pi.tel (A p)) π = _
      have : Pi.tel (A p) = A (p * 2 + 1) := by
        unfold Pi.tel
        split
        · rename_i hh; cases hh; exact absurd rfl h
        · rename_i hh; cases hh; simp [peg]
        · rename_i hh; cases hh
      rw [this]; exact springAt_atom (p * 2 + 1) π (by omega)

/-! ## `+pull:so` and `+slot:pi` along the path of an axis -/

theorem pullLoop_eq_sockAt : ∀ (a : Nat) (c : Cape) (d : Noun) (q : List Bool), 1 ≤ a →
    axisPath a = some q → So.pullLoop c d a = sockAt (Sock.mk c d) q := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro c d q h1 hq
  rw [So.pullLoop.eq_def]
  split
  · have : a = 1 := by omega
    subst this
    simp only [axisPath_one, Option.some.injEq] at hq
    subst hq; rfl
  · rename_i hax
    have h2 : 2 ≤ a := by omega
    rw [axisPath_cap a h2] at hq
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    have ih' := ih (mas a) (mas_lt a h2)
    have hm := mas_pos a h2
    by_cases hcn : c = Cape.no
    · subst hcn
      simp only [ite_true]
      rcases cap_cases a h2 with hc | hc <;> simp [hc, sockAt, So.hed, So.tel, sockAt_dunno]
    · simp only [hcn, ite_false]
      cases d with
      | atom k =>
        simp only
        rcases cap_cases a h2 with hc | hc <;> cases c <;>
          simp_all [sockAt, So.hed, So.tel, sockAt_dunno]
      | cell dh dt =>
        cases c with
        | no => exact absurd rfl hcn
        | yes =>
          simp only
          rcases cap_cases a h2 with hc | hc
          · simp only [hc, ite_true, decide_false, Bool.false_eq_true]
            exact ih' _ _ _ hm hq'
          · simp only [hc, decide_true]
            rw [ite_eq_right (by omega)]
            exact ih' _ _ _ hm hq'
        | cell ch ct =>
          simp only
          rcases cap_cases a h2 with hc | hc
          · simp only [hc, ite_true, decide_false, Bool.false_eq_true]
            exact ih' _ _ _ hm hq'
          · simp only [hc, decide_true]
            rw [ite_eq_right (by omega)]
            exact ih' _ _ _ hm hq'

/-- **`+pull:so` is the sock at the path of the axis.** -/
theorem pull_eq_sockAt {S : Sock} {a : Nat} {q : List Bool} (ha : 1 ≤ a) (hq : axisPath a = some q) :
    So.pull S a = some (sockAt S q) := by
  unfold So.pull
  rw [ite_eq_right (by omega)]
  cases S with
  | void => simp [sockAt_void]
  | mk c d => simp only [Option.some.injEq]; exact pullLoop_eq_sockAt a c d q ha hq

theorem Pi.slot_atom {p b : Nat} (hp : p ≠ 0) (hb : b ≠ 1) : Pi.slot (A p) b = A (peg p b) := by
  rw [Pi.slot.eq_def, ite_eq_right hb]
  cases p with
  | zero => exact absurd rfl hp
  | succ k => rfl

/-- **`+slot:pi` is the provenance at the path of the axis.** -/
theorem springAt_slot : ∀ (b : Nat) (σ : Noun) (q π : List Bool), 1 ≤ b → axisPath b = some q →
    springAt (Pi.slot σ b) π = springAt σ (q ++ π) := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro σ q π h1 hq
  by_cases hb1 : b = 1
  · subst hb1
    simp only [axisPath_one, Option.some.injEq] at hq
    subst hq
    rw [Pi.slot.eq_def]; simp
  have h2 : 2 ≤ b := by omega
  have hq0 := hq
  rw [axisPath_cap b h2] at hq
  obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
  cases σ with
  | atom p =>
    by_cases hp : p = 0
    · subst hp; rw [Pi.slot.eq_def, ite_eq_right hb1]; simp [springAt_zero]
    · rw [Pi.slot_atom hp hb1, peg_eq_pegPath b p _ h1 hq0,
        springAt_atom _ _ (pegPath_ne_zero _ _ hp), springAt_atom _ _ hp, pegPath_pegPath]
  | cell h t =>
    rw [Pi.slot.eq_def, ite_eq_right hb1]
    simp only
    rw [dite_eq_right (by omega)]
    have hm := mas_pos b h2
    rcases cap_cases b h2 with hc | hc
    · simp only [hc, ite_true, decide_false, Bool.false_eq_true, List.cons_append]
      exact ih (mas b) (mas_lt b h2) h q' π hm hq'
    · simp only [hc, decide_true, List.cons_append]
      rw [ite_eq_right (by omega)]
      exact ih (mas b) (mas_lt b h2) t q' π hm hq'

/-! ## Parts that the function made, and `[| |]` along paths -/

theorem made_zero (π : List Bool) : Made (A 0) π := fun a e => by
  rw [springAt_zero] at e; cases e; rfl

theorem Made.of_app {σ : Noun} {π ρ : List Bool} (h : Made (springAt σ π) ρ) : Made σ (π ++ ρ) :=
  fun a e => h a (by rw [← springAt_app]; exact e)

theorem Made.app {σ : Noun} {π ρ : List Bool} (h : Made σ (π ++ ρ)) : Made (springAt σ π) ρ :=
  fun a e => h a (by rw [springAt_app]; exact e)

theorem Made.congr {σ σ' : Noun} {π : List Bool} (he : springAt σ' π = springAt σ π) (h : Made σ' π) :
    Made σ π := fun a e => h a (by rw [he]; exact e)

/-- A `[| |]` in a part of a sock is one of the sock. -/
theorem dark_sockAt : ∀ {S : Sock} (π : List Bool) {ρ : List Bool},
    capeAt (sockAt S π).capeD ρ = Cape.dark → capeAt S.capeD (π ++ ρ) = Cape.dark
  | _, [], _, h => h
  | _, false :: π, _, h => dark_hed (dark_sockAt (S := So.hed _) π h)
  | _, true :: π, _, h => dark_tel (dark_sockAt (S := So.tel _) π h)

theorem isCellO_slotO_cons {o : Option Noun} {b : Bool} {ρ : List Bool} (h : IsCellO (slotO o (b :: ρ))) :
    IsCellO o := by
  cases o with
  | none => exact absurd h id
  | some n =>
    cases n with
    | atom _ => exact absurd h id
    | cell _ _ => exact trivial

theorem isCellO_slotO {o : Option Noun} : ∀ {π : List Bool}, IsCellO (slotO o π) → π ≠ [] → IsCellO o
  | [], _, h => absurd rfl h
  | _ :: _, h, _ => isCellO_slotO_cons h

/-! ## The invariant for a part that may be absent -/

/-- The `exact` half of the invariant: a part whose provenance is an axis is
the part of the subject there. -/
def ExactAt (y σ : Noun) (o : Option Noun) : Prop :=
  ∀ π a, springAt σ π = A a → a ≠ 0 → slotO o π = slot? a y

/-- **The provenance invariant** `ProvR`, for a part that may be absent. -/
structure ProvO (y : Noun) (S : Sock) (σ : Noun) (o : Option Noun) : Prop where
  nonvoid : S ≠ Sock.void
  exact : ExactAt y σ o
  const : ∀ π, springAt σ π = A 0 → FitsOpt (sockAt S π) (slotO o π)
  dark : ∀ π, Made σ π → capeAt S.capeD π = Cape.dark → IsCellO (slotO o π)

theorem provO_iff {y : Noun} {S : Sock} {σ p : Noun} : ProvO y S σ (some p) ↔ ProvR y S σ p :=
  ⟨fun h => ⟨h.nonvoid, h.exact, h.const, h.dark⟩, fun h => ⟨h.nonvoid, h.exact, h.const, h.dark⟩⟩

theorem fitsOpt_dunno (o : Option Noun) : FitsOpt Sock.dunno o := by
  cases o with
  | none => exact dunno_blank
  | some n => exact fits_dunno n

theorem fitsOpt_blank {S : Sock} (h : S.Blank) (o : Option Noun) : FitsOpt S o := by
  cases o with
  | none => exact h
  | some n => exact Sock.Blank.fits h n

theorem exactAt_zero (y : Noun) (o : Option Noun) : ExactAt y (A 0) o := by
  intro π a e ha
  rw [springAt_zero] at e
  cases e; exact absurd rfl ha

theorem ExactAt.part {y σ : Noun} {o : Option Noun} (h : ExactAt y σ o) (π : List Bool) :
    ExactAt y (springAt σ π) (slotO o π) := fun ρ a e ha => by
  rw [← slotO_app]; exact h (π ++ ρ) a (by rw [springAt_app]; exact e) ha

theorem ProvO.part {y : Noun} {S : Sock} {σ : Noun} {o : Option Noun} (h : ProvO y S σ o)
    (π : List Bool) : ProvO y (sockAt S π) (springAt σ π) (slotO o π) where
  nonvoid := sockAt_ne_void π h.nonvoid
  exact := h.exact.part π
  const := fun ρ e => by
    rw [← slotO_app, ← sockAt_app]; exact h.const (π ++ ρ) (by rw [springAt_app]; exact e)
  dark := fun ρ hm hd => by
    rw [← slotO_app]; exact h.dark (π ++ ρ) hm.of_app (dark_sockAt π hd)

theorem ProvO.congr {y : Noun} {S : Sock} {σ σ' : Noun} {o : Option Noun}
    (he : ∀ π, springAt σ' π = springAt σ π) (h : ProvO y S σ o) : ProvO y S σ' o where
  nonvoid := h.nonvoid
  exact := fun π a e ha => h.exact π a (by rw [← he]; exact e) ha
  const := fun π e => h.const π (by rw [← he]; exact e)
  dark := fun π hm hd => h.dark π (hm.congr (he π)) hd

/-- A part without provenance that the sock knows nothing of. -/
theorem provO_dunno (y : Noun) (o : Option Noun) : ProvO y Sock.dunno (A 0) o where
  nonvoid := by simp [Sock.dunno]
  exact := exactAt_zero y o
  const := fun π _ => by rw [sockAt_dunno]; exact fitsOpt_dunno _
  dark := fun π _ hd => absurd hd (capeAt_no_ne_dark π)

/-- What a sock without provenance says in the strict reading: the invariant, for a part that is there. -/
theorem provO_zero_iff {y : Noun} {S : Sock} {n : Noun} : ProvO y S (A 0) (some n) ↔ FitsStrict S n := by
  rw [fitsStrict_iff_paths]
  constructor
  · intro h
    exact ⟨by simpa [FitsOpt, sockAt, slotO_nil] using h.const [] rfl, fun π hd => h.dark π (made_zero π) hd⟩
  · intro h
    exact ⟨fun e => by subst e; exact h.1, exactAt_zero _ _, fun π _ => fitsOpt_sockAt π h.1,
      fun π _ hd => h.2 π hd⟩

/-- A part without provenance whose sock knows a cell (`+cell:so`) is there, and is a cell. -/
theorem provO_zero_cell {y : Noun} {S : Sock} {o : Option Noun} (h : ProvO y S (A 0) o)
    (hc : So.cell S = true) : IsCellO o := by
  have hf := h.const [] rfl
  rw [slotO_nil] at hf
  cases S with
  | void => exact absurd rfl h.nonvoid
  | mk c d =>
    cases c with
    | no => simp [So.cell] at hc
    | yes =>
      cases d with
      | atom _ => simp [So.cell] at hc
      | cell dh dt =>
        cases o with
        | none => obtain ⟨_, _, e, hn⟩ := hf; cases e; simp [Cape.isNo] at hn
        | some n => have e : n = C dh dt := hf; subst e; exact trivial
    | cell ch ct =>
      by_cases hn : (Cape.cell ch ct).isNo = true
      · obtain ⟨π0, e0⟩ := isNo_dark ch ct hn
        have hd := h.dark π0 (made_zero π0) e0
        cases π0 with
        | nil => rw [slotO_nil] at hd; exact hd
        | cons _ _ => exact isCellO_slotO_cons hd
      · cases o with
        | none => obtain ⟨_, _, e, hn'⟩ := hf; cases e; exact absurd hn' hn
        | some n =>
          simp only [FitsOpt, sockAt, Fits, FitsCape] at hf
          rcases hf with hno | ⟨_, _, nh, nt, _, rfl, _, _⟩
          · exact absurd hno hn
          · exact trivial

/-! ## Nock 0 -/

/-- **Nock 0 keeps the invariant**: the part at an axis, with `+pull:so` and
`+slot:pi`. -/
theorem provO_slot {y : Noun} {S : Sock} {σ : Noun} {o : Option Noun} {b : Nat} {q : List Bool}
    (h : ProvO y S σ o) (hb : 1 ≤ b) (hq : axisPath b = some q) :
    ProvO y (sockAt S q) (Pi.slot σ b) (slotO o q) :=
  (h.part q).congr fun π => by rw [springAt_slot b σ q π hb hq, springAt_app]

/-! ## Cons -/

theorem springAt_cons_cons (x z : Noun) (b : Bool) (π : List Bool) :
    springAt (Pi.cons x z) (b :: π) = springAt (if b then z else x) π := by
  unfold Pi.cons
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    cases b <;> simp [springAt, springAt_zero, Pi.hed, Pi.tel]
  · cases b <;> rfl

theorem cons_ne_atom {x z : Noun} {a : Nat} (h : Pi.cons x z = A a) : a = 0 ∧ x = A 0 ∧ z = A 0 := by
  unfold Pi.cons at h
  split at h
  · rename_i hh; cases h; exact ⟨rfl, hh⟩
  · cases h

theorem knit_ne_void {Sl Sr : Sock} (hl : Sl ≠ Sock.void) (hr : Sr ≠ Sock.void) :
    So.knit Sl Sr ≠ Sock.void := by
  cases Sl with
  | void => exact absurd rfl hl
  | mk l d1 =>
    cases Sr with
    | void => exact absurd rfl hr
    | mk r d2 => simp [So.knit]

theorem knitFold_ne_void {Sl Sr : Sock} (hl : Sl ≠ Sock.void) (hr : Sr ≠ Sock.void) :
    So.knitFold Sl Sr ≠ Sock.void := by
  rcases knitFold_eq Sl Sr with e | ⟨e, _⟩
  · rw [e]; exact knit_ne_void hl hr
  · rw [e]; simp [Sock.dunno]

/-- The part of a cons at a path that is not empty: the part of the head or of the tail. -/
theorem sockAt_knit {Sl Sr : Sock} (hl : Sl ≠ Sock.void) (hr : Sr ≠ Sock.void) (b : Bool) (π : List Bool) :
    sockAt (So.knit Sl Sr) (b :: π) = sockAt (if b then Sr else Sl) π := by
  cases b
  · show sockAt (So.hed _) π = _; rw [hed_knit hl hr]; rfl
  · show sockAt (So.tel _) π = _; rw [tel_knit hl hr]; rfl

/-- A `[| |]` under the root of a cons is one of the head or of the tail. -/
theorem dark_knit {Sl Sr : Sock} {b : Bool} {ρ : List Bool}
    (h : capeAt (So.knit Sl Sr).capeD (b :: ρ) = Cape.dark) :
    capeAt (if b then Sr else Sl).capeD ρ = Cape.dark := by
  cases Sl with
  | void => exact absurd h (capeAt_no_ne_dark _)
  | mk l d1 =>
    cases Sr with
    | void => exact absurd h (capeAt_no_ne_dark _)
    | mk r d2 => cases b <;> exact h

/-- The folding cons has no `[| |]` at its root. -/
theorem knitFold_ne_dark (Sl Sr : Sock) : (So.knitFold Sl Sr).capeD ≠ Cape.dark := by
  rcases knitFold_eq Sl Sr with e | ⟨e, _⟩
  · cases Sl with
    | void => simp [So.knitFold, Sock.capeD]
    | mk l d1 =>
      cases Sr with
      | void => simp [So.knitFold, Sock.capeD]
      | mk r d2 =>
        simp only [So.knitFold]
        split
        · simp [Sock.dunno, Sock.capeD]
        · rename_i hc
          intro hd
          simp only [Sock.capeD] at hd
          rw [con_ne_no hc] at hd
          injection hd with e1 e2
          subst e1; subst e2
          exact hc (by simp [Ca.con])
  · rw [e]; simp [Sock.dunno, Sock.capeD]

theorem dark_knitFold {Sl Sr : Sock} {b : Bool} {ρ : List Bool}
    (h : capeAt (So.knitFold Sl Sr).capeD (b :: ρ) = Cape.dark) :
    capeAt (if b then Sr else Sl).capeD ρ = Cape.dark := by
  rcases knitFold_eq Sl Sr with e | ⟨e, _⟩
  · rw [e] at h; exact dark_knit h
  · rw [e] at h; exact absurd h (capeAt_no_ne_dark _)

theorem fitsOpt_knitFold_part {Sl Sr : Sock} (hl : Sl ≠ Sock.void) (hr : Sr ≠ Sock.void) (b : Bool)
    (π : List Bool) (o : Option Noun) (h : FitsOpt (sockAt (if b then Sr else Sl) π) o) :
    FitsOpt (sockAt (So.knitFold Sl Sr) (b :: π)) o := by
  rcases knitFold_eq Sl Sr with e | ⟨e, _⟩
  · rw [e, sockAt_knit hl hr]; exact h
  · rw [e, sockAt_dunno]; exact fitsOpt_dunno o

/-- **A cons keeps the invariant**: `+knit:so` with `+cons:pi`, on a part that is a cell (`ho`: the cons
ran, or the edit went through the part) and whose head and tail satisfy it, including the normalization
`cons:pi ~ ~ = ~`.  The cape of the cons is a cell, also `[| |]`: that is true because the part is a cell. -/
theorem provO_knit {y : Noun} {Sl Sr : Sock} {σl σr : Noun} {o : Option Noun}
    (hl : ProvO y Sl σl (slotO o [false])) (hr : ProvO y Sr σr (slotO o [true]))
    (ho : IsCellO o := by exact trivial) :
    ProvO y (So.knit Sl Sr) (Pi.cons σl σr) o where
  nonvoid := knit_ne_void hl.nonvoid hr.nonvoid
  exact := by
    intro π a e ha
    cases π with
    | nil => exact absurd (cons_ne_atom e).1 ha
    | cons b ρ =>
      rw [springAt_cons_cons] at e
      rw [slotO_cons]
      cases b
      · exact hl.exact ρ a e ha
      · exact hr.exact ρ a e ha
  const := by
    intro π e
    cases π with
    | nil =>
      obtain ⟨_, h1, h2⟩ := cons_ne_atom e
      have fl := hl.const [] (by rw [h1]; rfl)
      have fr := hr.const [] (by rw [h2]; rfl)
      cases o with
      | none => exact absurd ho id
      | some n =>
        cases n with
        | atom k => exact absurd ho id
        | cell x z =>
          rw [slotO_nil] at fl fr
          exact knit_fits (by simpa [slotO, slotAtPath, sockAt, FitsOpt] using fl)
            (by simpa [slotO, slotAtPath, sockAt, FitsOpt] using fr)
    | cons b ρ =>
      rw [springAt_cons_cons] at e
      rw [slotO_cons, sockAt_knit hl.nonvoid hr.nonvoid]
      cases b
      · exact hl.const ρ e
      · exact hr.const ρ e
  dark := by
    intro π hm hd
    cases π with
    | nil => rw [slotO_nil]; exact ho
    | cons b ρ =>
      have hm' : Made (if b then σr else σl) ρ := fun a e => hm a (by rw [springAt_cons_cons]; exact e)
      have hd' := dark_knit hd
      rw [slotO_cons]
      cases b
      · exact hl.dark ρ hm' hd'
      · exact hr.dark ρ hm' hd'

/-- **The folding cons keeps the invariant**, on any part, maybe absent or an atom: `+knit-fold:so` with
`+cons:pi`.  It claims no cell at its root. -/
theorem provO_knitFold {y : Noun} {Sl Sr : Sock} {σl σr : Noun} {o : Option Noun}
    (hl : ProvO y Sl σl (slotO o [false])) (hr : ProvO y Sr σr (slotO o [true])) :
    ProvO y (So.knitFold Sl Sr) (Pi.cons σl σr) o where
  nonvoid := knitFold_ne_void hl.nonvoid hr.nonvoid
  exact := by
    intro π a e ha
    cases π with
    | nil => exact absurd (cons_ne_atom e).1 ha
    | cons b ρ =>
      rw [springAt_cons_cons] at e
      rw [slotO_cons]
      cases b
      · exact hl.exact ρ a e ha
      · exact hr.exact ρ a e ha
  const := by
    intro π e
    cases π with
    | nil =>
      obtain ⟨_, h1, h2⟩ := cons_ne_atom e
      have fl := hl.const [] (by rw [h1]; rfl)
      have fr := hr.const [] (by rw [h2]; rfl)
      cases o with
      | none => exact knitFold_blank fl fr
      | some n =>
        cases n with
        | atom k => exact Sock.Blank.fits (knitFold_blank fl fr) _
        | cell x z =>
          rw [slotO_nil] at fl fr
          exact knitFold_fits (by simpa [slotO, slotAtPath, sockAt, FitsOpt] using fl)
            (by simpa [slotO, slotAtPath, sockAt, FitsOpt] using fr)
    | cons b ρ =>
      rw [springAt_cons_cons] at e
      rw [slotO_cons]
      apply fitsOpt_knitFold_part hl.nonvoid hr.nonvoid
      cases b
      · exact hl.const ρ e
      · exact hr.const ρ e
  dark := by
    intro π hm hd
    cases π with
    | nil => rw [capeAt_nil] at hd; exact absurd hd (knitFold_ne_dark _ _)
    | cons b ρ =>
      have hm' : Made (if b then σr else σl) ρ := fun a e => hm a (by rw [springAt_cons_cons]; exact e)
      have hd' := dark_knitFold hd
      rw [slotO_cons]
      cases b
      · exact hl.dark ρ hm' hd'
      · exact hr.dark ρ hm' hd'

/-- The sock `[[| |] 0 0]` without provenance, on a part that is a cell. -/
theorem provO_darkCell {y : Noun} {o : Option Noun} (ho : IsCellO o) : ProvO y Sock.darkCell (A 0) o where
  nonvoid := by simp [Sock.darkCell]
  exact := exactAt_zero y o
  const := fun π _ => fitsOpt_blank (sockAt_blank π darkCell_blank) _
  dark := fun π _ hd => by
    cases π with
    | nil => rw [slotO_nil]; exact ho
    | cons b ρ => cases b <;> exact absurd hd (capeAt_no_ne_dark ρ)

/-- **The cons of a join keeps the invariant.**  When the join is sure of the cell (neither side has
provenance) the part is a cell (`ho`), and the cons may claim it; else the cons folds. -/
theorem provO_joinKnit {y : Noun} {sure : Bool} {Sl Sr : Sock} {σl σr : Noun} {o : Option Noun}
    (hl : ProvO y Sl σl (slotO o [false])) (hr : ProvO y Sr σr (slotO o [true]))
    (ho : sure = true → IsCellO o) :
    ProvO y (joinKnit sure Sl Sr) (Pi.cons σl σr) o := by
  unfold joinKnit
  split
  · rename_i hs; exact provO_knit hl hr (ho hs)
  · exact provO_knitFold hl hr

/-! ## `+double-int` -/

theorem provO_doubleInt_left' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    ∀ (y : Noun) (o : Option Noun), ProvO y a.sock a.src o →
      ProvO y (doubleInt a b).sock (doubleInt a b).src o := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk y o hp
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact hp
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  cases sa with
  | void => exact absurd rfl hp.nonvoid
  | mk ca da =>
  cases sb with
  | void => rw [doubleInt_void_right rfl (by simp) hab]; exact hp
  | mk cb db =>
    -- when the join is sure of the cell this side has no provenance, and its sock knows a cell: a cell
    have hcell : So.cell (Sock.mk ca da) = true → sureB ra rb = true → IsCellO o := fun hc hs => by
      simp only [sureB, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hp' := hp
      simp only at hp'
      rw [hs.1] at hp'
      exact provO_zero_cell hp' hc
    apply doubleInt_cases_cell (fun r => ProvO y r.sock r.src o) hab (provO_dunno y o)
      (fun hc _ hs => provO_darkCell (hcell hc hs))
    intro hno hc _
    simp only [not_or] at hno
    have h1 : Sock.msr (So.hed (Sock.mk ca da)) + Sock.msr (So.hed (Sock.mk cb db)) < k := by
      have := msr_hed_lt hno.1 da; have := msr_hed_lt hno.2 db; simp only at hk; omega
    have h2 : Sock.msr (So.tel (Sock.mk ca da)) + Sock.msr (So.tel (Sock.mk cb db)) < k := by
      have := msr_tel_lt hno.1 da; have := msr_tel_lt hno.2 db; simp only at hk; omega
    exact provO_joinKnit (ih _ _ h1 y _ (hp.part [false])) (ih _ _ h2 y _ (hp.part [true])) (hcell hc)

theorem provO_doubleInt_right' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    ∀ (y : Noun) (o : Option Noun), ProvO y b.sock b.src o →
      ProvO y (doubleInt a b).sock (doubleInt a b).src o := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk y o hp
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact hp
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  cases sb with
  | void => exact absurd rfl hp.nonvoid
  | mk cb db =>
  cases sa with
  | void => rw [doubleInt_void_left rfl hab]; exact hp
  | mk ca da =>
    -- when the join is sure of the cell this side has no provenance, and its sock knows a cell: a cell
    have hcell : So.cell (Sock.mk cb db) = true → sureB ra rb = true → IsCellO o := fun hc hs => by
      simp only [sureB, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hp' := hp
      simp only at hp'
      rw [hs.2] at hp'
      exact provO_zero_cell hp' hc
    apply doubleInt_cases_cell (fun r => ProvO y r.sock r.src o) hab (provO_dunno y o)
      (fun _ hc hs => provO_darkCell (hcell hc hs))
    intro hno _ hc
    simp only [not_or] at hno
    have h1 : Sock.msr (So.hed (Sock.mk ca da)) + Sock.msr (So.hed (Sock.mk cb db)) < k := by
      have := msr_hed_lt hno.1 da; have := msr_hed_lt hno.2 db; simp only at hk; omega
    have h2 : Sock.msr (So.tel (Sock.mk ca da)) + Sock.msr (So.tel (Sock.mk cb db)) < k := by
      have := msr_tel_lt hno.1 da; have := msr_tel_lt hno.2 db; simp only at hk; omega
    exact provO_joinKnit (ih _ _ h1 y _ (hp.part [false])) (ih _ _ h2 y _ (hp.part [true])) (hcell hc)

/-- **`+double-int` keeps the invariant of its first side.** -/
theorem provO_doubleInt_left {y : Noun} {o : Option Noun} (a b : Anno) (h : ProvO y a.sock a.src o) :
    ProvO y (doubleInt a b).sock (doubleInt a b).src o :=
  provO_doubleInt_left' _ a b (Nat.lt_succ_self _) y o h

/-- **`+double-int` keeps the invariant of its second side.** -/
theorem provO_doubleInt_right {y : Noun} {o : Option Noun} (a b : Anno) (h : ProvO y b.sock b.src o) :
    ProvO y (doubleInt a b).sock (doubleInt a b).src o :=
  provO_doubleInt_right' _ a b (Nat.lt_succ_self _) y o h

/-! ## Nock 10: `+darn:so` with `+edit:pi` -/

/-- `+edit:pi` without its accumulator. -/
def editAt (rec : Noun) (ax : Nat) (don : Noun) : Noun :=
  if ax = 1 then don else
  if _hax : ax < 2 then A 0 else
  if cap ax = 2 then Pi.cons (editAt (Pi.hed rec) (mas ax) don) (Pi.tel rec)
  else Pi.cons (Pi.hed rec) (editAt (Pi.tel rec) (mas ax) don)
termination_by ax
decreasing_by all_goals exact mas_lt ax (by omega)

theorem editUp_eq (don : Noun) (k : Nat) (p : Noun) (tack : List (Nat × Noun)) :
    Pi.editUp don ((k, p) :: tack) =
      if k = 2 then Pi.editUp (Pi.cons don p) tack else Pi.editUp (Pi.cons p don) tack := by
  by_cases hk : k = 2
  · subst hk; simp [Pi.editUp]
  · rw [ite_eq_right hk]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 3, _ => rfl

theorem editDown_eq : ∀ (ax : Nat) (rec don : Noun) (tack : List (Nat × Noun)), 1 ≤ ax →
    Pi.editDown rec ax don tack = Pi.editUp (editAt rec ax don) tack := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro rec don tack h1
  rw [Pi.editDown.eq_def, editAt.eq_def]
  split
  · rfl
  · split
    · omega
    · rename_i h1 h2
      have hlt := mas_lt ax (by omega)
      have hm := mas_pos ax (by omega)
      split
      · rw [ih _ hlt _ _ _ hm, editUp_eq]; simp
      · rw [ih _ hlt _ _ _ hm, editUp_eq]; simp

/-- An edit of a part without provenance by a part without provenance has none. -/
theorem editAt_zero : ∀ (ax : Nat), editAt (A 0) ax (A 0) = A 0 := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  rw [editAt.eq_def]
  split
  · rfl
  · split
    · rfl
    · have hlt := mas_lt ax (by omega)
      split
      · rw [show Pi.hed (A 0) = A 0 from rfl, ih _ hlt]; rfl
      · rw [show Pi.tel (A 0) = A 0 from rfl, ih _ hlt]; rfl

theorem exactAt_cons {y x z : Noun} {o : Option Noun} (hl : ExactAt y x (slotO o [false]))
    (hr : ExactAt y z (slotO o [true])) : ExactAt y (Pi.cons x z) o := by
  intro π a e ha
  cases π with
  | nil => exact absurd (cons_ne_atom e).1 ha
  | cons b ρ =>
    rw [springAt_cons_cons] at e
    rw [slotO_cons]
    cases b
    · exact hl ρ a e ha
    · exact hr ρ a e ha

theorem slotO_some_cell_false (x z : Noun) : slotO (some (C x z)) [false] = some x := by
  simp [slotO, slotAtPath]

theorem slotO_some_cell_true (x z : Noun) : slotO (some (C x z)) [true] = some z := by
  simp [slotO, slotAtPath]

theorem exactAt_editAt : ∀ (ax : Nat) (y rec don n v n'' : Noun), ExactAt y rec (some n) →
    ExactAt y don (some v) → edit? ax v n = some n'' → ExactAt y (editAt rec ax don) (some n'') := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro y rec don n v n'' hr hd he
  rw [editAt.eq_def]
  split
  · rename_i h1; subst h1
    simp only [edit?_one, Option.some.injEq] at he
    subst he; exact hd
  · split
    · exact exactAt_zero _ _
    · rename_i h1 h2
      have h2' : 2 ≤ ax := by omega
      have hlt := mas_lt ax h2'
      rw [edit?_cap h2'] at he
      cases n with
      | atom _ => simp at he
      | cell nh nt =>
        simp only at he
        split
        · rename_i hc
          rw [ite_eq_left hc] at he
          obtain ⟨h', he', rfl⟩ := Option.map_eq_some_iff.mp he
          apply exactAt_cons
          · rw [slotO_some_cell_false]
            exact ih _ hlt y _ don nh v h' (by have := hr.part [false]; rwa [slotO_some_cell_false] at this) hd he'
          · rw [slotO_some_cell_true]
            have := hr.part [true]; rwa [slotO_some_cell_true] at this
        · rename_i hc
          rw [ite_eq_right hc] at he
          obtain ⟨t', he', rfl⟩ := Option.map_eq_some_iff.mp he
          apply exactAt_cons
          · rw [slotO_some_cell_false]
            have := hr.part [false]; rwa [slotO_some_cell_false] at this
          · rw [slotO_some_cell_true]
            exact ih _ hlt y _ don nt v t' (by have := hr.part [true]; rwa [slotO_some_cell_true] at this) hd he'

/-- The siblings left on the way down, as socks, provenances and nouns. -/
inductive CtxProv (y : Noun) : List (Nat × Sock) → List (Nat × Noun) → List (Nat × Noun) → Prop where
  | nil : CtxProv y [] [] []
  | cons {k : Nat} {s : Sock} {p x : Noun} {acc tack ctx} : ProvO y s p (some x) →
      CtxProv y acc tack ctx → CtxProv y ((k, s) :: acc) ((k, p) :: tack) ((k, x) :: ctx)

theorem provO_up : ∀ {y : Noun} {acc : List (Nat × Sock)} {tack ctx : List (Nat × Noun)} {two : Sock}
    {don v : Noun}, CtxProv y acc tack ctx → ProvO y two don (some v) →
    ProvO y (So.darnUp two acc) (Pi.editUp don tack) (some (plug v ctx))
  | _, [], [], [], _, _, _, CtxProv.nil, h => h
  | y, (k, s) :: acc, (_, p) :: tack, (_, x) :: ctx, two, don, v, CtxProv.cons hs hrest, h => by
    rw [darnUp_eq, editUp_eq]
    simp only [plug]
    split
    · exact provO_up hrest (provO_knit (by rw [slotO_some_cell_false]; exact h)
        (by rw [slotO_some_cell_true]; exact hs))
    · exact provO_up hrest (provO_knit (by rw [slotO_some_cell_false]; exact hs)
        (by rw [slotO_some_cell_true]; exact h))

theorem provO_darnDown : ∀ (ax : Nat) (y : Noun) (one two : Sock) (rec don : Noun)
    (acc : List (Nat × Sock)) (tack ctx : List (Nat × Noun)) (n v n'' : Noun) (s : Sock),
    ProvO y one rec (some n) → ProvO y two don (some v) → edit? ax v n = some n'' →
    CtxProv y acc tack ctx → So.darnDown one ax two acc = some s →
    ProvO y s (Pi.editDown rec ax don tack) (some (plug n'' ctx)) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro y one two rec don acc tack ctx n v n'' s h1 h2 he hc hd
  rw [So.darnDown.eq_def] at hd
  split at hd
  · rename_i hstop
    simp only [Option.some.injEq] at hd
    subst hd
    subst hstop
    rw [editDown_eq _ _ _ _ (Nat.le_refl 1)]
    apply provO_up hc
    simp only [edit?_one, Option.some.injEq] at he
    subst he
    rw [editAt.eq_def]; simpa using h2
  · rename_i hstop
    split at hd
    · simp at hd
    · rename_i h0
      have h2' : 2 ≤ ax := by omega
      have hlt := mas_lt ax h2'
      rw [edit?_cap h2'] at he
      rw [Pi.editDown.eq_def, ite_eq_right (by omega), dite_eq_right (by omega)]
      cases n with
      | atom _ => simp at he
      | cell nh nt =>
        simp only at he
        split at hd
        · rename_i hcap
          rw [ite_eq_left hcap] at he
          rw [ite_eq_left hcap]
          obtain ⟨h', he', rfl⟩ := Option.map_eq_some_iff.mp he
          have := ih _ hlt y _ _ (Pi.hed rec) don _ ((2, Pi.tel rec) :: tack) ((2, nt) :: ctx) nh v h' s
            (by have := h1.part [false]; rwa [slotO_some_cell_false] at this) h2 he'
            (CtxProv.cons (by have := h1.part [true]; rwa [slotO_some_cell_true] at this) hc) hd
          simpa [plug] using this
        · rename_i hcap
          rw [ite_eq_right hcap] at he
          rw [ite_eq_right hcap]
          obtain ⟨t', he', rfl⟩ := Option.map_eq_some_iff.mp he
          have := ih _ hlt y _ _ (Pi.tel rec) don _ ((3, Pi.hed rec) :: tack) ((3, nh) :: ctx) nt v t' s
            (by have := h1.part [true]; rwa [slotO_some_cell_true] at this) h2 he'
            (CtxProv.cons (by have := h1.part [false]; rwa [slotO_some_cell_false] at this) hc) hd
          simpa [plug] using this

/-- **Nock 10 keeps the invariant**: `+darn:so` with `+edit:pi`. -/
theorem provO_darn {y : Noun} {one two s : Sock} {rec don : Noun} {ax : Nat} {n v n'' : Noun}
    (h1 : ProvO y one rec (some n)) (h2 : ProvO y two don (some v)) (he : edit? ax v n = some n'')
    (hd : So.darn one ax two = some s) : ProvO y s (Pi.edit rec ax don) (some n'') := by
  unfold So.darn at hd
  unfold Pi.edit
  split at hd
  · rename_i hax
    subst hax
    simp only [edit?_one, Option.some.injEq] at he hd
    subst he; subst hd
    simpa using h2
  · rename_i hax
    rw [ite_eq_right hax]
    have hax1 : 1 ≤ ax := by
      rcases Nat.lt_or_ge ax 1 with h | h
      · have : ax = 0 := by omega
        subst this; simp [edit?, axisPath_zero] at he
      · exact h
    split at hd
    · rename_i hv
      rcases hv with rfl | rfl
      · exact absurd rfl h1.nonvoid
      · exact absurd rfl h2.nonvoid
    · rename_i hv
      have := provO_darnDown ax y one two rec don [] [] [] n v n'' s h1 h2 he CtxProv.nil hd
      split
      · -- neither has provenance: the edited provenance is none too
        rename_i hz
        obtain ⟨rfl, rfl⟩ := hz
        rw [editDown_eq _ _ _ _ hax1, editAt_zero] at this
        simpa [plug, Pi.editUp] using this
      · simpa [plug] using this

/-! ## `+compose:pi`: the product of a direct call -/

/-- `T` knows no more than `S` at every position: every part, maybe absent,
that fits `T` there fits `S` there. -/
def PosLe (T S : Sock) : Prop := ∀ ρ o, FitsOpt (sockAt T ρ) o → FitsOpt (sockAt S ρ) o

/-- A weaker sock that has no `[| |]` of its own keeps the invariant. -/
theorem ProvO.mono_sock {y : Noun} {T S : Sock} {σ : Noun} {o : Option Noun} (h : ProvO y T σ o)
    (hne : S ≠ Sock.void) (hle : PosLe T S)
    (hdk : ∀ π, capeAt S.capeD π = Cape.dark → capeAt T.capeD π = Cape.dark) : ProvO y S σ o where
  nonvoid := hne
  exact := h.exact
  const := fun π e => hle π _ (h.const π e)
  dark := fun π hm hd => h.dark π hm (hdk π hd)

/-- A sock that may stand for a cell: it knows nothing, or it knows a cell. -/
def Cellish : Sock → Prop
  | Sock.mk Cape.no _ => True
  | Sock.mk Cape.yes (Noun.cell _ _) => True
  | Sock.mk (Cape.cell _ _) (Noun.cell _ _) => True
  | _ => False

/-- What a sock that may stand for a cell says of a part follows from what
its head and tail say. -/
theorem fitsOpt_of_parts {s : Sock} {o : Option Noun} (hs : Cellish s)
    (hh : FitsOpt (So.hed s) (slotO o [false])) (ht : FitsOpt (So.tel s) (slotO o [true])) :
    FitsOpt s o := by
  match s, hs with
  | Sock.mk Cape.no d, _ => exact fitsOpt_blank ⟨Cape.no, d, rfl, rfl⟩ o
  | Sock.mk Cape.yes (Noun.cell d1 d2), _ =>
    cases o with
    | none => exact absurd hh (by simp [slotO, FitsOpt, So.hed, Sock.Blank, Cape.isNo])
    | some n =>
      cases n with
      | atom k => exact absurd hh (by simp [slotO, slotAtPath, FitsOpt, So.hed, Sock.Blank, Cape.isNo])
      | cell a b =>
        simp only [slotO, slotAtPath, Option.bind_some, FitsOpt, So.hed, So.tel, Fits, FitsCape] at hh ht
        simp only [FitsOpt, Fits, FitsCape]
        rw [hh, ht]
  | Sock.mk (Cape.cell ch ct) (Noun.cell d1 d2), _ =>
    cases o with
    | none =>
      simp only [slotO, FitsOpt, So.hed, So.tel, Option.bind_none] at hh ht
      obtain ⟨_, _, e1, h1⟩ := hh
      obtain ⟨_, _, e2, h2⟩ := ht
      cases e1; cases e2
      exact ⟨_, _, rfl, by simp [Cape.isNo, h1, h2]⟩
    | some n =>
      cases n with
      | atom k =>
        simp only [slotO, slotAtPath, Option.bind_some, FitsOpt, So.hed, So.tel] at hh ht
        obtain ⟨_, _, e1, h1⟩ := hh
        obtain ⟨_, _, e2, h2⟩ := ht
        cases e1; cases e2
        exact Or.inl (by simp [h1, h2])
      | cell a b =>
        simp only [slotO, slotAtPath, Option.bind_some, FitsOpt, So.hed, So.tel, Fits] at hh ht
        exact Or.inr ⟨d1, d2, a, b, rfl, rfl, hh, ht⟩

/-- A `[| |]` under the root of a sock that may stand for a cell is one of its head. -/
theorem dark_hed_inv {S : Sock} {ρ : List Bool} (hs : Cellish S)
    (h : capeAt S.capeD (false :: ρ) = Cape.dark) : capeAt (So.hed S).capeD ρ = Cape.dark := by
  match S, hs with
  | Sock.mk Cape.no d, _ => exact absurd h (capeAt_no_ne_dark _)
  | Sock.mk Cape.yes (Noun.cell d1 d2), _ => exact absurd h (capeAt_yes_ne_dark _)
  | Sock.mk (Cape.cell ch ct) (Noun.cell d1 d2), _ => exact h

theorem dark_tel_inv {S : Sock} {ρ : List Bool} (hs : Cellish S)
    (h : capeAt S.capeD (true :: ρ) = Cape.dark) : capeAt (So.tel S).capeD ρ = Cape.dark := by
  match S, hs with
  | Sock.mk Cape.no d, _ => exact absurd h (capeAt_no_ne_dark _)
  | Sock.mk Cape.yes (Noun.cell d1 d2), _ => exact absurd h (capeAt_yes_ne_dark _)
  | Sock.mk (Cape.cell ch ct) (Noun.cell d1 d2), _ => exact h

/-- A cons of provenances over a sock that may stand for a cell; where the sock is `[| |]` the part is a
cell (`hd0`). -/
theorem provO_cons_cellish {y : Noun} {S : Sock} {x z : Noun} {o : Option Noun} (hs : Cellish S)
    (hne : S ≠ Sock.void) (hd0 : S.capeD = Cape.dark → IsCellO o)
    (hl : ProvO y (So.hed S) x (slotO o [false]))
    (hr : ProvO y (So.tel S) z (slotO o [true])) : ProvO y S (Pi.cons x z) o where
  dark := by
    intro π hm hd
    cases π with
    | nil => rw [capeAt_nil] at hd; rw [slotO_nil]; exact hd0 hd
    | cons b ρ =>
      have hm' : Made (if b then z else x) ρ := fun a e => hm a (by rw [springAt_cons_cons]; exact e)
      rw [slotO_cons]
      cases b
      · exact hl.dark ρ hm' (dark_hed_inv hs hd)
      · exact hr.dark ρ hm' (dark_tel_inv hs hd)
  nonvoid := hne
  exact := exactAt_cons hl.exact hr.exact
  const := by
    intro π e
    cases π with
    | nil =>
      obtain ⟨_, h1, h2⟩ := cons_ne_atom e
      have fl := hl.const [] (by rw [h1]; rfl)
      have fr := hr.const [] (by rw [h2]; rfl)
      rw [slotO_nil] at fl fr ⊢
      exact fitsOpt_of_parts hs fl fr
    | cons b ρ =>
      rw [springAt_cons_cons] at e
      rw [slotO_cons]
      cases b
      · exact hl.const ρ e
      · exact hr.const ρ e

theorem composeLoop_zero : ∀ m, Pi.composeLoop (A 0) m = A 0
  | Noun.atom 0 => rfl
  | Noun.atom (b + 1) => by
      show Pi.slot (A 0) (b + 1) = A 0
      rw [Pi.slot.eq_def]; split <;> simp
  | Noun.cell h t => by
      show Pi.cons (Pi.composeLoop (A 0) h) (Pi.composeLoop (A 0) t) = A 0
      rw [composeLoop_zero h, composeLoop_zero t]; simp [Pi.cons]

theorem compose_eq (m σ : Noun) : Pi.compose m σ = Pi.composeLoop σ m := by
  unfold Pi.compose
  split
  · rename_i h; subst h; rw [composeLoop_zero]
  · rfl

/-- **The product of a direct call keeps the invariant**, through
`+compose:pi`: the call's subject `y'` satisfies the invariant on the
subject `x` with the sock `S` and the provenance `σ`; the callee's product
`p` satisfies it on `y'` with the sock `P` and the provenance `m`; the
callee's product sock knows, at each part that comes from an axis of its
subject, no more than `S` there (`hstat`); and it may stand for a cell where
`m` is a cell (`hshape`); and at such a part it has no `[| |]` that `S` does not have there (`hdk`). -/
theorem provO_compose {x y' p : Noun} {S P : Sock} {σ m : Noun}
    (hy : ProvO x S σ (some y')) (hp : ProvO y' P m (some p))
    (hstat : ∀ π b, springAt m π = A b → b ≠ 0 →
      ∃ q, axisPath b = some q ∧ PosLe (sockAt S q) (sockAt P π))
    (hshape : ∀ π, isCellN (springAt m π) = true → Cellish (sockAt P π))
    (hdk : ∀ π b, springAt m π = A b → b ≠ 0 → ∀ q, axisPath b = some q →
      ∀ ρ, capeAt (sockAt P π).capeD ρ = Cape.dark → capeAt (sockAt S q).capeD ρ = Cape.dark) :
    ProvO x P (Pi.compose m σ) (some p) := by
  rw [compose_eq]
  suffices H : ∀ m' π, springAt m π = m' →
      ProvO x (sockAt P π) (Pi.composeLoop σ m') (slotO (some p) π) by
    have := H m [] rfl
    rw [slotO_nil] at this
    exact this
  intro m'
  induction m' with
  | atom b =>
    intro π e
    by_cases hb : b = 0
    · subst hb
      refine ⟨sockAt_ne_void π hp.nonvoid, exactAt_zero _ _, fun ρ e' => ?_, fun ρ _ hd => ?_⟩
      · rw [← slotO_app, ← sockAt_app]
        exact hp.const (π ++ ρ) (by rw [springAt_app, e]; exact springAt_zero ρ)
      · rw [← slotO_app]
        exact hp.dark (π ++ ρ) (Made.of_app (by rw [e]; exact made_zero ρ)) (dark_sockAt π hd)
    · obtain ⟨q, hq, hle⟩ := hstat π b e hb
      have hx := hp.exact π b e hb
      rw [show Pi.composeLoop σ (A b) = Pi.slot σ b by
        cases b with
        | zero => exact absurd rfl hb
        | succ k => rfl]
      have hs := provO_slot hy (by omega) hq
      have : slotO (some p) π = slotO (some y') q := by
        rw [hx]; simp [slot?, hq, slotO]
      rw [this]
      exact hs.mono_sock (sockAt_ne_void π hp.nonvoid) hle (hdk π b e hb q hq)
  | cell h t ih1 ih2 =>
    intro π e
    have hc := hshape π (by rw [e]; rfl)
    apply provO_cons_cellish hc (sockAt_ne_void π hp.nonvoid)
    · -- a `[| |]` of the callee's product over a cell of provenances: the callee's own claim
      intro hd
      refine hp.dark π (fun a e' => by rw [e] at e'; cases e') ?_
      have := dark_sockAt (S := P) π (ρ := []) (by rw [capeAt_nil]; exact hd)
      simpa using this
    · have := ih1 (π ++ [false]) (by rw [springAt_app, e]; rfl)
      rw [sockAt_app, slotO_app] at this
      exact this
    · have := ih2 (π ++ [true]) (by rw [springAt_app, e]; rfl)
      rw [sockAt_app, slotO_app] at this
      exact this

/-! ## `+patch-prod` in the strict reading -/

/-- Where the patched product sock is `[| |]` the product is a cell: at a part without provenance by the
function's own claim (`ProvO.dark`), at an axis of the subject by what the new subject sock says of the
subject (`hy`), and at a cell of provenances never, since the patch conses with the folding cons. -/
theorem patchProd_dark {new : Sock} {y : Noun}
    (hy : ∀ π, capeAt new.capeD π = Cape.dark → IsCellO (slotAtPath y π)) :
    ∀ (σ : Noun) (S : Sock) (o : Option Noun), ProvO y S σ o →
      ∀ π, capeAt (patchProd S σ new).sock.capeD π = Cape.dark → IsCellO (slotO o π) := by
  intro σ
  induction σ with
  | atom a =>
    intro S o h π hd
    by_cases ha : a = 0
    · subst ha
      rw [patchProd_zero] at hd
      exact h.dark π (made_zero π) hd
    · rw [patchProd_atom new ha h.nonvoid] at hd
      obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
      rw [pull_eq_sockAt (S := new) (by omega) hq] at hd
      have he := h.exact [] a rfl ha
      rw [slotO_nil] at he
      have := hy (q ++ π) (dark_sockAt q hd)
      rw [slotAtPath_app] at this
      rw [he]
      simpa [slot?, hq] using this
  | cell h t ih1 ih2 =>
    intro S o hp π hd
    rw [patchProd_cell new hp.nonvoid] at hd
    cases π with
    | nil => rw [capeAt_nil] at hd; exact absurd hd (knitFold_ne_dark _ _)
    | cons b ρ =>
      have hd' := dark_knitFold hd
      rw [slotO_cons]
      cases b
      · exact ih1 _ _ (hp.part [false]) ρ hd'
      · exact ih2 _ _ (hp.part [true]) ρ hd'

/-- **`+patch-prod` is sound in the strict reading.**  A product that satisfies the provenance invariant for
a subject `y` fits strictly what `+patch-prod` makes of its sock for any subject sock `new` that `y` fits
strictly.  This is what `+know` needs of a callee's product. -/
theorem patchProd_fitsStrict {new : Sock} {y : Noun} (hy : FitsStrict new y) (σ : Noun) (S : Sock) (p : Noun)
    (hR : ProvR y S σ p) : FitsStrict (patchProd S σ new).sock p := by
  rw [fitsStrict_iff_paths]
  exact ⟨patchProd_sound hy.fits σ S p hR,
    fun π hd => patchProd_dark (fitsStrict_iff_paths.mp hy).2 σ S (some p) (provO_iff.mpr hR) π hd⟩

/-! ## `+distribute` and the paths of the subject it records -/

/-- **`+distribute` records the subject's paths under a use.**  If the use
`c` of a noun covers the path `π ++ r`, and the part at `π` comes from the
axis `a` of the subject, then the use of the subject covers the path of `a`
followed by `r`. -/
theorem distribute_has : ∀ (s : Noun) (c : Cape) (π r : List Bool) (a : Nat) (q : List Bool),
    c.Has (π ++ r) → springAt s π = A a → a ≠ 0 → axisPath a = some q →
    (distribute c s).Has (q ++ r) := by
  intro s
  induction s with
  | atom a' =>
    intro c π r a q hc e ha hq
    by_cases ha' : a' = 0
    · subst ha'; rw [springAt_zero] at e; cases e; exact absurd rfl ha
    · rw [springAt_atom a' π ha'] at e
      cases e
      obtain ⟨q', hq'⟩ := axisPath_pos a' (by omega)
      rw [axisPath_pegPath a' π q' (by omega) hq'] at hq
      cases hq
      have hcn : c ≠ Cape.no := by intro h; subst h; exact hc
      unfold distribute
      cases a' with
      | zero => exact absurd rfl ha'
      | succ k =>
        simp only [hcn, ite_false, Ca.pat, Nat.add_one_ne_zero, Option.getD_some]
        rw [patLoop_has (k + 1) c q' (by omega) hq']
        exact ⟨π ++ r, by simp, hc⟩
  | cell sh st ih1 ih2 =>
    intro c π r a q hc e ha hq
    cases π with
    | nil => cases e
    | cons b π' =>
      have hcn : c ≠ Cape.no := by intro h; subst h; exact hc
      unfold distribute
      simp only [hcn, ite_false]
      cases c with
      | no => exact absurd rfl hcn
      | yes =>
        simp only
        rw [uni_has]
        cases b
        · exact Or.inl (ih1 Cape.yes π' r a q trivial e ha hq)
        · exact Or.inr (ih2 Cape.yes π' r a q trivial e ha hq)
      | cell cp cq =>
        simp only
        rw [uni_has]
        cases b
        · exact Or.inl (ih1 cp π' r a q hc e ha hq)
        · exact Or.inr (ih2 cq π' r a q hc e ha hq)

end SkaModel
end Formalization
