import lemmas.Ska.SofModel

/-! # The shape of the soft class, as a function (track K28)

`softShape dn n` is the DECIDABLE part of the class `Compiler.SoftChainOk2 .. dn msup n`
(`Compiler/CompRunSoftChain2.lean`): what the class asks of the nomm alone, clause by clause, with
no environment and no pill noun.  It is used twice: `Ska/SccLoopHintCheck.lean` evaluates it on the
dumped nomms of the corpus (the 20 soft one-bell compiles of the class), and
`Compiler.softChainOk2_of_shape` (`Compiler/CompSccOfSoftCall.lean`) takes it as the static premise
of the recursion that builds the class.  A new clause of the class is a new line here.

* `softForm kp`: the shape (track K30: `kp` admits the kept `%11` with a cell tag); `softShape` is
  `softForm false`, K28's function.  The flag `dn` is the class's: `true` where the nomm runs under
  `%done` or `%pick` only (`%6` is allowed there, K37; K41: `%3`, `%4`, `%5` at either flag), `false` under any goal.  Track K38: the direct call
  `[%2 [%0 1] [%1 f] [~ b ~]]`, soft or not, is of the shape at either flag.
* `softShape_sf`: a nomm of the shape has no `%10` at axis `0` on its product path; with code
  entries for the callees there `+sound-far` returns on it (`sfClosed_softShape`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- **The shape of the soft class** (`SoftChainOk2`, clause by clause).  `kp` (track K30) admits
the clause of a KEPT `%11` with a cell tag (`hint-dynamic`: `%spot`, ..): the formula `q` and the
clue `h` then run under `%next` goals.  The flag `dn` is the class's own flag: `true` where the nomm
runs under `%done` only, `false` under any goal.  It is `true` at the top, goes to the `q` of a `%7`
and of a hint that is not kept, and is `false` in every part, subject and clue and beneath a kept
hint.  Track K37: `%6 p q r` is of the shape where the goal is `%done` (the flag is `true`; the
branches at the flag, the test at `false`).
Track K38: THE DIRECT CALL `[%2 [%0 1] [%1 f] [~ b ~]]` IS OF THE SHAPE AT EITHER FLAG (it was at the
flag `true` only, so no call stood in a part): the class has had the call under every goal since
K27 (the soft call under `%next`: `+kerf`, `+soft-new` of kind `%call`) and K34 (the call with
`sof` `|` at a soft map), with the callee's code entry.  So the flag now says only where `%6` may
stand, and the kept clause takes `q` at the flag `false` (it took the flag of the whole and asked
`tailNoSix q`, "no `%6` where the goal reaches", which is the same set of nomms now that the call
does not read the flag; `tailNoSix` is gone).
Track K38, second step: THE FLAG `true` SAYS "NOT UNDER `%next`" (`%done` or `%pick`; it said `%done`
only).  The test of a `%6` runs under `%pick`, so it is at the flag `true` (it was at `false`), and
`%5 p q` is of the shape at the flag `true` (its head is `+re` and `+emit` there; under `%next` it
is `+collapse-lazy-atom`, not linked at a soft map), its parts at `false`.  So `?:  =(a b)` and a
`%6` as the test of a `%6` are of the shape.
Tracks K40, K41: `%4`, `%3` and `%5` ARE OF THE SHAPE AT EITHER FLAG (under `%next` their head is
`+collapse-lazy-atom`, linked at every soft map: `Compiler.comp_claS`), their parts at `false`.  So
the flag is read by `%6` alone.
Track K43: `%6 p q r` IS OF THE SHAPE AT THE FLAG `false` TOO, where `kp` holds (the case under
`%next` is linked at every soft map, `Compiler.linkS_sixNext`; it asks `+sound` on the two branches,
which `kp` stands for: the class gets it where it gets it under a kept hint).  The three parts are
at the flag of the whole: at `true` as before (the test under `%pick`), at `false` all three (the
fork branch runs the test under a `%next` goal).  `softForm kp false n → softForm kp true n`
(`softForm_mono`), so the flag `false` is the stronger one at every node.
Track K43, second step: THE CLUE OF A DROPPED CELL-TAG HINT MAY BE ANY NOMM OF THE SHAPE at the flag
`false` (it had to be `safe-nomm`, which `+run` does not run at all): a clue that is not `safe-nomm`
runs under `[%next bunt then]` after `+past`, then `+copy` (`Compiler.linkM_n11d_nd`).
Track K44: `%mean` WITH A CONSTANT (`k` is `[~ n]`) IS OF THE SHAPE at either flag, where `kp` holds
(the case asks `+sound` on the trap and on the formula, which `kp` stands for), its two parts at the
flag `false` (both run under `%next` goals: `Compiler.comp_run_mean_no` at the soft map).  What the
nomm alone cannot say, "the trap's bell is pure and has a code entry" (`meanKonst .. = some n`,
`CodePure`), stays in the class as the predicate `M` of `HintAll` (`Compiler.softChain_form`, `hM`).
Track K46: `%mean` WITH A COMPUTED TRAP IS OF THE SHAPE TOO (the line no longer reads `k`): the case
is linked at the soft map at either answer of `+sound` on the trap (`Compiler.cmArgOk_S`).  What the
nomm cannot say, "the trap's bell has a need and `+callee-need` steps" (`Compiler.SoftMeanOk`), stays
in the class as the predicate `M` of `HintAll`.
Track K47: THE INDIRECT CALL `[%2 p q ~]` IS OF THE SHAPE at either flag, its two parts at the flag
`false` (both run under `%next` goals; the case is linked at every soft map, `Compiler.linkM_ind`
with `+kerf` as the step `kerfS`).  It has no callee, so `+sound-far` looks nothing up at it.
Track K50: THE DIRECT CALL AT ANY `p`, `q` IS OF THE SHAPE where it has no memo key, its two parts
at the flag `false` (today's `[%2 [%0 1] [%1 f] [~ b ~]]` is the instance: `%0` and `%1` are of
the shape), and THE CALL WITH AN ATOM MEMO KEY at `[%0 1]`, `[%1 f]` (the only form `+scan` makes
a key at; linked at every soft map by `Compiler.comp_run_n2_softPart`, track K49).  OUTSIDE by
these two lines: a memo key at other `p`, `q`, and a CELL key (persistent memoization: `b-ned` is
`this` and `+callee-need` is not asked, so `sure.cache` is read at a callee that was never
compiled; not executed, and no corpus nomm has one).  What the nomm cannot say (the callee of a
call that is not `[%2 [%0 1] [%1 f]]` is not pure) is in `Compiler.SoftCallStat`.
Track K51: `[%12 p q]` IS OF THE SHAPE at either flag, its two parts at the flag `false` (the
indirect call's text with the `%spy` block: `Compiler.linkM_ind` at the flag `spy`; executed at a
non-empty soft map by K50, inputs `s1` to `s4`).
Track K51, second step: A KEPT `%11` WITH AN ATOM TAG (`hint-static`: `%bout`, `%xray`) IS OF THE
SHAPE where `kp` holds (the case asks `+sound` on the formula, which `kp` stands for, as at the
kept cell tag), its formula at the flag `false` (it runs under a `%next` goal:
`Compiler.crxts_n11s_kept`).  Executed first at a non-empty soft map (track X11's `h1` to `h3`,
this track's `t1` to `t7`: in a test, in an argument of the soft call, last under `%done`, around
the soft call).
Track K52: EVERY `%2` IS OF THE SHAPE WHERE ITS TWO PARTS ARE, at the flag `false`: one line for the
indirect call, the keyless direct call and the direct call at ANY memo key, a CELL too, at any `p`,
`q` (it was three lines: the key had to be an atom and stand at `[%0 1]`, `[%1 f]`).  The record of
a call at a cell key is `Compiler.softCallOk_of_stepK` (no `+callee-need`; `sure.cache` read as it
is), the walk reads nothing of the form of `p`, `q` at a key (`Compiler.comp_run_n2_softPart`, K49),
and the dropped call is linked at any `p`, `q` (`Compiler.comp_run_n2_softDrop`).  Executed at a
cell key by track X11 (`f1`, `f2`: a hand-written `~>(%memo.[1 2] ..)`).  So with `kp` the function
is `false` only at a `%10` at axis `0` (outside a `safe-nomm` clue): the last line `| _, _ => false`
is gone, every constructor has its line. -/
def softForm (kp : Bool) : Bool → Nomm → Bool
  | _, Nomm.n2 p q _ => softForm kp false p && softForm kp false q
  | _, Nomm.n12 p q => softForm kp false p && softForm kp false q
  | dn, Nomm.n7 p q => softForm kp dn q && softForm kp false p
  | dn, Nomm.n11s tag q _ => (!hintStatic tag && softForm kp dn q) || (kp && hintStatic tag && softForm kp false q)
  | dn, Nomm.n11d tag h q _ => (!hintDynamic tag && (safeNomm h || softForm kp false h) && softForm kp dn q) ||
      (kp && hintDynamic tag && softForm kp false q && softForm kp false h)
  | dn, Nomm.n6 p q r => (dn || kp) && softForm kp dn p && softForm kp dn q && softForm kp dn r
  | _, Nomm.n5 p q => softForm kp false p && softForm kp false q
  | _, Nomm.n3 p => softForm kp false p
  | _, Nomm.n4 p => softForm kp false p
  | _, Nomm.cons p q => softForm kp false p && softForm kp false q
  | _, Nomm.n10 a v q => a != 0 && softForm kp false v && softForm kp false q
  | _, Nomm.mean p _ q _ _ => kp && softForm kp false p && softForm kp false q
  | _, Nomm.n0 _ => true
  | _, Nomm.n1 _ => true

/-- The shape with no kept hint (track K28's function: the instance at `kp = false`, where the
flag is the class's `dn`). -/
abbrev softShape : Bool → Nomm → Bool := softForm false

/-- **A `%2` of the shape** has both parts of the shape at the flag `false`, whatever its `info`
(the indirect call, K47; the keyless direct call at any `p`, `q`, K50; the call at any memo key,
track K52: the statement was a disjunction of the three forms, the keyed one at an atom key and at
`[%0 1]`, `[%1 f]` only). -/
theorem softShape_n2 {kp dn : Bool} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (h : softForm kp dn (Nomm.n2 p q info) = true) :
    softForm kp false p = true ∧ softForm kp false q = true := by
  simpa only [softForm, Bool.and_eq_true] using h

/-- A nomm of the shape has no `%10` at axis `0` on its product path (with kept hints or without).
Track K38: the second conjunct ("at the flag `false` no callee there", `sfBells n = []`) is FALSE
since the call is of the shape at either flag, and is gone; what stands in its place is
`Compiler.softChain_bells`: every callee on the product path is a direct call of the nomm, so it
has what the per-call fact gives (its code entry). -/
theorem softShape_sf (kp : Bool) : ∀ (dn : Bool) (n : Nomm), softForm kp dn n = true → SfNoAx0 n
  | dn, Nomm.n7 p q, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact softShape_sf kp dn q h.1
  | dn, Nomm.n11s tag q _, h => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with h | h
    · exact softShape_sf kp dn q h.2
    · exact softShape_sf kp false q h.2
  | dn, Nomm.n11d tag hh q _, h => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with h | h
    · exact softShape_sf kp dn q h.2
    · exact softShape_sf kp false q h.1.2
  | dn, Nomm.n6 p q r, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact ⟨softShape_sf kp dn q h.1.2, softShape_sf kp dn r h.2⟩
  | dn, Nomm.cons p q, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact ⟨softShape_sf kp false p h.1, softShape_sf kp false q h.2⟩
  | dn, Nomm.n10 a v q, h => by
    simp only [softForm, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨Nat.pos_of_ne_zero h.1.1, softShape_sf kp false v h.1.2, softShape_sf kp false q h.2⟩
  | _, Nomm.n0 _, _ => trivial
  | _, Nomm.n1 _, _ => trivial
  | dn, Nomm.n2 p q info, h => trivial
  | _, Nomm.n3 _, _ => trivial
  | _, Nomm.n4 _, _ => trivial
  | _, Nomm.n5 _ _, _ => trivial
  | _, Nomm.n12 _ _, _ => trivial
  | _, Nomm.mean p _ q _ k, h => by
    simp only [softForm, Bool.and_eq_true] at h
    exact softShape_sf kp false q h.2

/-- **The shape at the flag `false` is the shape at the flag `true`** (track K43: the flag says
where `%6` may stand without `kp`; every other clause passes it on or does not read it). -/
theorem softForm_mono (kp : Bool) : ∀ (n : Nomm), softForm kp false n = true → softForm kp true n = true
  | Nomm.n7 p q, h => by
    simp only [softForm, Bool.and_eq_true] at h ⊢
    exact ⟨softForm_mono kp q h.1, h.2⟩
  | Nomm.n11s tag q _, h => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl ⟨h.1, softForm_mono kp q h.2⟩
    · exact Or.inr h
  | Nomm.n11d tag hh q _, h => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl ⟨h.1, softForm_mono kp q h.2⟩
    · exact Or.inr h
  | Nomm.n6 p q r, h => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨⟨Or.inl trivial, softForm_mono kp p h.1.1.2⟩, softForm_mono kp q h.1.2⟩, softForm_mono kp r h.2⟩
  | Nomm.cons _ _, h => by simpa only [softForm] using h
  | Nomm.n10 _ _ _, h => by simpa only [softForm] using h
  | Nomm.n0 _, _ => rfl
  | Nomm.n1 _, _ => rfl
  | Nomm.n2 p q info, h => by
    simpa only [softForm] using h
  | Nomm.n3 _, h => by simpa only [softForm] using h
  | Nomm.n4 _, h => by simpa only [softForm] using h
  | Nomm.n5 _ _, h => by simpa only [softForm] using h
  | Nomm.n12 _ _, h => by simpa only [softForm] using h
  | Nomm.mean _ _ _ _ _, h => by simpa only [softForm] using h

/-- **`+sound-far` is closed on a nomm of the shape whose callees on the product path have closed
code entries**, at every depth.  Track K38: until then the statement had no hypothesis on the
callees and was at the flag `false` of `softShape`, where the shape had no call; a nomm of the shape
may now hold a call in a part, so its callees are asked (`Compiler.softChain_bells` gives their code
entries from the per-call fact, `Compiler.sfClosed_of_table` closes them on a table). -/
theorem sfClosed_softShape (cod : Bell → Option Nomm) {kp dn : Bool} {n : Nomm} (h : softForm kp dn n = true)
    (hb : ∀ b ∈ sfBells n, ∃ m, cod b = some m ∧ ∀ d, SfClosed cod d m) : ∀ d, SfClosed cod d n
  | 0 => softShape_sf kp dn n h
  | d + 1 => ⟨softShape_sf kp dn n h, fun b mem => by
      obtain ⟨m, hm, hc⟩ := hb b mem
      exact ⟨m, hm, hc d⟩⟩

end Comp
end SkaModel
end Formalization

#check @Formalization.SkaModel.Comp.softShape_n2
#check @Formalization.SkaModel.Comp.softForm_mono
#print axioms Formalization.SkaModel.Comp.softShape_n2
#print axioms Formalization.SkaModel.Comp.softForm_mono
