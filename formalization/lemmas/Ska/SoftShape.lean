import lemmas.Ska.SofModel

/-! # The shape of the soft class, as a function (track K28)

`softShape dn n` is the DECIDABLE part of the class `Compiler.SoftChainOk2 .. dn msup n`
(`Compiler/CompRunSoftChain2.lean`): what the class asks of the nomm alone, clause by clause, with
no environment and no pill noun.  It is used twice: `Ska/SccLoopHintCheck.lean` evaluates it on the
dumped nomms of the corpus (the 20 soft one-bell compiles of the class), and
`Compiler.softChainOk2_of_shape` (`Compiler/CompSccOfSoftCall.lean`) takes it as the static premise
of the recursion that builds the class.  A new clause of the class is a new line here.

* `softForm kp`: the shape (track K30: `kp` admits the kept `%11` with a cell tag); `softShape` is
  `softForm false`, K28's function.  The flag `dn` is the class's at `kp = false`: `true` where the
  nomm runs under `%done` only (the soft tail call `[%2 [%0 1] [%1 f] [~ b ~]]` is allowed),
  `false` under any goal.  At `kp = true` it says where the soft call may stand (beneath a kept
  hint it runs under `%next`, and the class asks there that the callee is not pure).
* `softShape_sf`: a nomm of the shape has no `%10` at axis `0` and, at `dn = false`, no callee on
  its product path, so `+sound-far` returns on it on any code table (`sfClosed_softShape`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- No `%6` where the goal of the whole reaches (the `q` of a `%7` and of a hint): what the shape
asks beneath a KEPT `%11` cell-tag hint, whose formula runs under `%next` (track K37: the clause of
`%6` is the one under `%done`). -/
def tailNoSix : Nomm → Bool
  | Nomm.n7 _ q => tailNoSix q
  | Nomm.n11s _ q _ => tailNoSix q
  | Nomm.n11d _ _ q _ => tailNoSix q
  | Nomm.n6 _ _ _ => false
  | _ => true

/-- **The shape of the soft class** (`SoftChainOk2`, clause by clause).  `kp` (track K30) admits
the clause of a KEPT `%11` with a cell tag (`hint-dynamic`: `%spot`, ..): the formula `q` and the
clue `h` then run under `%next` goals.  The flag `dn` says that the soft call may stand here: it is
`true` at the top, goes to the `q` of a `%7` and of a hint (a kept one too), and is `false` in
every part, subject and clue.  At `kp = false` it is the class's own flag (`%done` only).
Track K37: `%6 p q r` is of the shape where the flag is `true` AND the goal is `%done` (the class's
clause: the branches under the goal of the whole, at the flag, the test at `false`); the goal is
`%done` at a flag `true` unless a kept hint stands above, so the kept clause asks `tailNoSix q`. -/
def softForm (kp : Bool) : Bool → Nomm → Bool
  | dn, Nomm.n2 (Nomm.n0 1) (Nomm.n1 _) (some (_, Option.none)) => dn
  | dn, Nomm.n7 p q => softForm kp dn q && softForm kp false p
  | dn, Nomm.n11s tag q _ => !hintStatic tag && softForm kp dn q
  | dn, Nomm.n11d tag h q _ => (!hintDynamic tag && safeNomm h && softForm kp dn q) ||
      (kp && hintDynamic tag && softForm kp dn q && softForm kp false h && tailNoSix q)
  | dn, Nomm.n6 p q r => dn && softForm kp false p && softForm kp dn q && softForm kp dn r
  | _, Nomm.cons p q => softForm kp false p && softForm kp false q
  | _, Nomm.n10 a v q => a != 0 && softForm kp false v && softForm kp false q
  | _, Nomm.n0 _ => true
  | _, Nomm.n1 _ => true
  | _, _ => false

/-- The shape with no kept hint (track K28's function: the instance at `kp = false`, where the
flag is the class's `dn`). -/
abbrev softShape : Bool → Nomm → Bool := softForm false

/-- **The only `%2` of the shape is the soft tail call**, and only where the flag allows it. -/
theorem softShape_n2 {kp dn : Bool} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (h : softForm kp dn (Nomm.n2 p q info) = true) :
    dn = true ∧ p = Nomm.n0 1 ∧ ∃ f b, q = Nomm.n1 f ∧ info = some (b, Option.none) := by
  unfold softForm at h
  split at h <;> simp_all

/-- A nomm of the shape has no `%10` at axis `0` on its product path, and at the flag `false` no
callee there (with kept hints or without). -/
theorem softShape_sf (kp : Bool) : ∀ (dn : Bool) (n : Nomm), softForm kp dn n = true →
    SfNoAx0 n ∧ (dn = false → sfBells n = [])
  | dn, Nomm.n7 p q, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact softShape_sf kp dn q h.1
  | dn, Nomm.n11s tag q _, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact softShape_sf kp dn q h.2
  | dn, Nomm.n11d tag hh q _, h => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with h | h
    · exact softShape_sf kp dn q h.2
    · exact softShape_sf kp dn q h.1.1.2
  | dn, Nomm.n6 p q r, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact ⟨⟨(softShape_sf kp dn q h.1.2).1, (softShape_sf kp dn r h.2).1⟩,
      fun e => by have h1 := h.1.1.1; rw [e] at h1; cases h1⟩
  | dn, Nomm.cons p q, h => by
    simp only [softForm, Bool.and_eq_true] at h
    obtain ⟨hp1, hp2⟩ := softShape_sf kp false p h.1
    obtain ⟨hq1, hq2⟩ := softShape_sf kp false q h.2
    exact ⟨⟨hp1, hq1⟩, fun _ => by simp only [sfBells, hp2 rfl, hq2 rfl, List.append_nil]⟩
  | dn, Nomm.n10 a v q, h => by
    simp only [softForm, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hv1, hv2⟩ := softShape_sf kp false v h.1.2
    obtain ⟨hq1, hq2⟩ := softShape_sf kp false q h.2
    exact ⟨⟨Nat.pos_of_ne_zero h.1.1, hv1, hq1⟩, fun _ => by simp only [sfBells, hv2 rfl, hq2 rfl, List.append_nil]⟩
  | _, Nomm.n0 _, _ => ⟨trivial, fun _ => rfl⟩
  | _, Nomm.n1 _, _ => ⟨trivial, fun _ => rfl⟩
  | dn, Nomm.n2 p q info, h => ⟨trivial, fun e => by have h1 := (softShape_n2 h).1; rw [e] at h1; cases h1⟩
  | _, Nomm.n3 _, h => by simp [softForm] at h
  | _, Nomm.n4 _, h => by simp [softForm] at h
  | _, Nomm.n5 _ _, h => by simp [softForm] at h
  | _, Nomm.n12 _ _, h => by simp [softForm] at h
  | _, Nomm.mean _ _ _ _ _, h => by simp [softForm] at h

/-- **`+sound-far` is closed on a nomm of the shape at `dn = false`**, at every depth and on every
code table: nothing is looked up. -/
theorem sfClosed_softShape (cod : Bell → Option Nomm) {n : Nomm} (h : softShape false n = true) :
    ∀ d, SfClosed cod d n
  | 0 => (softShape_sf false false n h).1
  | d + 1 => ⟨(softShape_sf false false n h).1, fun b hb => by rw [(softShape_sf false false n h).2 rfl] at hb; cases hb⟩

end Comp
end SkaModel
end Formalization
