import lemmas.RunS.RunSeven
import lemmas.RunS.RunRef
import lemmas.RunS.RunZero
import lemmas.RunS.RunTwo
import lemmas.RunS.RunCallN
import lemmas.RunS.RunTop
import lemmas.RunS.RunMonoCall
import lemmas.RunS.RunBornTail
import lemmas.RunS.RunMedeLaw
import lemmas.RunS.RunHint
import lemmas.RunS.RunHintStat
import lemmas.RunS.RunHintDyn
import lemmas.RunS.RunHintDrop
import lemmas.RunS.RunMeanMono
import lemmas.RunS.RunMeanDefer
import lemmas.RunS.RunMeanSoft
import lemmas.RunS.RunCons
import lemmas.RunS.RunSplit
import lemmas.RunS.RunConsN
import lemmas.RunS.RunSplitSoft
import lemmas.RunS.RunIntoSoft
import lemmas.RunS.RunConsLaw
import lemmas.RunS.RunTenLaw
import lemmas.RunS.RunSpy
import lemmas.RunS.RunLoob
import lemmas.RunS.RunInc
import lemmas.RunS.RunForl
import lemmas.RunS.RunOpsNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The closure of (RUN) over the proved cases of `$` (track RN1, round of 2026-12-16)

`Cls env snd code mono sf sup nm`: every case of `$` that the run of `nm`, compiled under `sup`, goes through is
a proved case, in the mode `mono` and for the analysis `env`.  ONE CONSTRUCTOR PER PROVED CASE: the class grows by a
constructor when a case is proved, and `closes` grows by one line.  A constructor may carry a side condition, in
the Hoon's terms, that says which part of a case it is.

As it stands (2026-12-16): `[%0 ax]`, `[%1 k]`, `[%6 p q r]`, `[%7 p q]` (the tail is compiled under the head,
Hoon line 4251), the indirect call `[%2 p q ~]` (`info` is `~`: the callee is not known at compile time), and
the direct call `[%2 p q ~ b ~]` that is not soft and has no memo key, at `mono` `|` (`ClsG.direct`), and the
direct call `[%2 p q ~ b ~ k]` that is not soft and has a memo key, at `mono` `|` (`ClsG.memo` for a key that
is an atom, `ClsG.memoCell` for a key that is a cell), and every direct call `[%2 p q ~ b key]` at `mono` `&`
(`ClsG.mono`, every key, the dropped call included; track RN1, Opus, 2026-12-16), and the soft direct call
`[%2 p q ~ b ~]` with no memo key at `mono` `|` (`ClsG.soft`, toward every goal: next, pick, done; Opus 5.5,
2026-12-16) or with a memo key that is an atom (`ClsG.memoSoft`), which set the second index `sf` of `Cls` to
true.  The soft call with a memo key that is a cell never occurs (`EnvOK.sofThis`), so `ClsG.memoCell` has no side
condition and `Cls` covers every `%2` in both modes.

`[%mean p b q body k]` (SPEC-CASES 6.9; Fable, 2026-12-16) is covered in every form: at `mono` `&` with no
constant (`ClsG.meanMono`), with a constant in both modes (`ClsG.meanKonst`), and deferred at `mono` `|` with a
sound trap (`ClsG.meanSound`) or with a soft call of kind `%mean` (`ClsG.meanSoft`, at `sf` true); `Cls.mean_any`
puts the three forms of `mono` `|` together.  `ClsG.meanSoft` carries two static facts of the bell as premises,
a normal sock ((CAPE-NORM), which with `CodeOK` gives (TRAP-CELL): `trap_cell`, `RunTrapFit.lean`) and a sock
that is not `%void`.  (`Cls` has the argument `code` from the time when (TRAP-CELL) itself was the premise.)

The cons `[p q]` (`ClsG.cons`) and the edit `[%10 [a v] q]` (`ClsG.ten`) are covered in both modes and toward
every goal (Fable, 2026-12-17; SPEC-CASES section 7).  With them the forms of Nock that `Cls` covers in both
modes are: the cons, `%0`, `%1`, `%2` (every form of `info`), `%6`, `%7`, `%10`, `%11` (every form) and
`[%mean ...]`, and since the tenth Fable run (2026-12-17, SPEC-CASES section 8) `%12` (`ClsG.twelve`; at
every scry gate since 2026-12-23, `law_twelve` of `RunSpy.lean`).  Since the fifteenth Fable run (2026-12-17, SPEC-CASES 8.15) `%3`
(`ClsG.three`), `%4` (`ClsG.four`) and `%5` (`ClsG.five`) are covered in both modes: toward `%next` they go through
`+collapse-lazy-atom` (Hoon line 6012), whose law is `collapse_lawS` of `RunCollapseLaw.lean`; the laws are
`law_three`, `law_four`, `law_five` of `RunOpsNext.lean`.  (`PostN` was restated for them on 2026-12-17: findings
F-K, F-L, F-M of SPEC-CASES 8.9 to 8.12.)  With them `Cls` has a constructor for every form of `Nomm`:
`clsForms nm` is true for every nomm (`clsForms_all`), every nomm is in `Cls` at `mono` `&` (`Cls.all_H`), and
the law holds at `mono` `&` for every nomm (`law_all_H`).  At `mono` `|` a nomm is in `Cls` when it has
`ClsSide`, which asks only the side conditions of the direct calls and of the deferred `%mean`.

* `closesE`: `Cls env snd code false sf sup nm → LawA .. nm`, `mono` `|`, in a class `Ents E` of needs given entry by
  entry that has (PIECE), FROM the law of `[%1 k]` in that class.  The other cases ask nothing of the class but
  what `law_sixS` asks.  At `sf` true (a soft call may occur) it asks besides `BornIn env.need E` (the class holds
  the entry a soft call is born with) and `SureRead env code` (both in `RunS/RunBornTail.lean`).
* `closes0`: the instance at the class of the needs with no entry at a soft label, where `[%1 k]` is `law_one`,
  at `sf` false only: that class does not hold the entry of a soft call.
* `closesPA`: the instance at the class of the round, `PieceE env.need`, at every `sf`, from (SURE-READ).  The
  law of `[%1 k]` in that class is `law_oneP` of `RunMedeLaw.lean` (M4, proved 2026-12-16, Fable 5.2).
* `closes_HA`: the twin at `mono` `&`, in every class given entry by entry, with no premise on the class.
  Since the direct call at `mono` `&` (2026-12-16, Opus) it takes `EnvOK` as `closes0` does.

The premises beside the class: `CodeOK libT code`, on the table (`[%7 p q]` and the direct call need it), and
`EnvOK env snd code`, the promises of the analysis that builds `env` (the direct call needs it: at `mono` `|`
its fields `nolax`, `sof`, `sound`, `sure`, `pure`; at `mono` `&` only `nolax` and `pure`).

The tops for a nomm of the class: `cls_lawRUNS0` (`mono` `|`, soft calls open), `cls_lawRUNS_H` (`mono` `&`),
`cls_lawRUN`, `cls_lawRUN_H` (the shape of `lawRUNA`, no soft call open at the end).  Each takes, beside
`Fits code nm subj`, the premise (SUP) `SupOK code sup subj`: when `sup` is `[~ p0]`, the subject is a product of
`p0` on a subject that fits it (Hoon line 4251 sets `sup` so, and nothing else sets it).  At `sup` `~`, which is
how a function's body is compiled, it holds with no proof obligation.  (SUP) is what lets `+sound-far` look at
the head of a `%7` in place of a subject part `[%0 1]` (`made`, Hoon line 4020).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

section blurGen

variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-- **The nomms whose every case of `$` is proved**, for the analysis `env`, in the mode `mono`, compiled under
`sup`.  One constructor per proved case.  The second index `sf` says whether the soft direct call (`ClsG.soft`,
since 2026-12-16, Opus) may occur: its proof runs the subject part toward a need with an entry at a soft label,
so it closes only in a class of needs that holds that entry (`closesE` with `BornIn`), not in the class of the
needs with no entry at a soft label (`closes0`, at `sf` false). -/
inductive ClsG (gul : Noun) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) :
    Bool → Bool → Option Nomm → Nomm → Prop where
  | zero {m sf : Bool} {sup : Option Nomm} (ax : Nat) : ClsG gul env snd code m sf sup (Nomm.n0 ax)
  | one {m sf : Bool} {sup : Option Nomm} (k : Noun) : ClsG gul env snd code m sf sup (Nomm.n1 k)
  | six {m sf : Bool} {sup : Option Nomm} {p q r : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup r → ClsG gul env snd code m sf sup (Nomm.n6 p q r)
  /-- the cons (Hoon lines 3900 to 3929; since 2026-12-17, Fable): toward a goal with a need it calls `+split`,
  whose law with entries at soft labels is `split_runS` -/
  | cons {m sf : Bool} {sup : Option Nomm} {p q : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.cons p q)
  /-- the edit `[%10 [a v] q]` (Hoon lines 4254 to 4266; since 2026-12-17, Fable): `+simple-next`, then `+into`,
  whose law with entries at soft labels is `into_runS`; `v` is the new part, `q` the edited noun -/
  | ten {m sf : Bool} {sup : Option Nomm} {v q : Nomm} (a : Nat) :
      ClsG gul env snd code m sf sup v → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.n10 a v q)
  /-- `[%12 p q]` (Hoon lines 4345 to 4357; since 2026-12-17, Fable, tenth run): `+simple-next`, `+kerf`, the
  block of the scry, `q` (the path), `+past`, `p` (the reference), `+copy`.  At every scry gate: with the gate 0
  the nomm crashes after its two parts (SPEC-CASES 8.4, finding F-J); under a gate the block calls the gate on
  the cell of the reference and the path, as `+mink` does (`spy_hop_run` of `RunSpy.lean`) -/
  | twelve {m sf : Bool} {sup : Option Nomm} {p q : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.n12 p q)
  /-- `[%3 p]` (Hoon lines 4108 to 4133; since 2026-12-17, Fable, fifteenth run): toward a goal with a need,
  `+collapse-lazy-atom`, `+forl` and the block of `%clq`; the law of `+collapse-lazy-atom` is `collapse_lawS` -/
  | three {m sf : Bool} {sup : Option Nomm} {p : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup (Nomm.n3 p)
  /-- `[%4 p]` (Hoon lines 4135 to 4159; since 2026-12-17, Fable, fifteenth run): toward a goal with a need,
  `+collapse-lazy-atom` and the block of `%inc` -/
  | four {m sf : Bool} {sup : Option Nomm} {p : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup (Nomm.n4 p)
  /-- `[%5 p q]` (Hoon lines 4162 to 4194; since 2026-12-17, Fable, fifteenth run): the two registers; toward a
  goal with a need, `+collapse-lazy-atom`, then `+forl` and the block of `%eqq`, or the block of `%equ` when the
  need asks nothing; `q`, `+past`, `p`, `+copy` -/
  | five {m sf : Bool} {sup : Option Nomm} {p q : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.n5 p q)
  /-- the tail of a `%7` is compiled under its head (Hoon line 4251) -/
  | seven {m sf : Bool} {sup : Option Nomm} {p q : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf (some p) q → ClsG gul env snd code m sf sup (Nomm.n7 p q)
  /-- the indirect call: `info` is `~` (Hoon line 3962) -/
  | two {m sf : Bool} {sup : Option Nomm} {p q : Nomm} :
      ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.n2 p q none)
  /-- the direct call that is not soft, at `mono` `|` and without a memo key: `sof` of Hoon line 4019 is false
  for the callee's need.  Dropped when the callee is pure and the product is not used (line 3983), a tail call
  toward `%done` (line 4035), a call op otherwise.  The nomm that `+sound-far` looked at is `made p sup` (line
  4020): the subject part, or the head of the enclosing `%7` when the subject part is `[%0 1]`. -/
  | direct {sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {bNed : NeedOrd} :
      ClsG gul env snd code false sf sup p → ClsG gul env snd code false sf sup q → env.need b = some bNed →
      env.sof (made p sup) p q b bNed = false →
      ClsG gul env snd code false sf sup (Nomm.n2 p q (some (b, none)))
  /-- the direct call that IS soft, at `mono` `|` and without a memo key: `sof` of Hoon line 4019 is true.
  `+soft-new` at the block of the call (kind 0, or kind 1 for the tail call toward `%done`), `+soft-bond`, and
  the subject part toward the callee's need as one entry at the main label (Hoon lines 4035 to 4106). -/
  | soft {sup : Option Nomm} {p q : Nomm} {b : Bell} {bNed : NeedOrd} :
      ClsG gul env snd code false true sup p → ClsG gul env snd code false true sup q → env.need b = some bNed →
      env.sof (made p sup) p q b bNed = true →
      ClsG gul env snd code false true sup (Nomm.n2 p q (some (b, none)))
  /-- the soft direct call with a memo key that is an atom, at `mono` `|`: `sof` of Hoon line 4019 is true for
  the callee's need.  The block of the call is `+key-block` of `%cam` with `+soft-new` (kind 0, the key in the
  record), never a tail call; `+soft-bond`, then as `ClsG.soft`. -/
  | memoSoft {sup : Option Nomm} {p q : Nomm} {b : Bell} {bNed : NeedOrd} (a : Nat) :
      ClsG gul env snd code false true sup p → ClsG gul env snd code false true sup q → env.need b = some bNed →
      env.sof (made p sup) p q b bNed = true →
      ClsG gul env snd code false true sup (Nomm.n2 p q (some (b, some (Noun.atom a))))
  /-- the direct call with a memo key that is an atom, at `mono` `|`, when `sof` is false: the op is `%cam` on
  the registers of the callee's need (Hoon lines 3956 to 3960: only a cell key takes the subject whole), and the
  call is never a tail call.  Dropped as any other when the callee is pure and the product is not used. -/
  | memo {sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {bNed : NeedOrd} (a : Nat) :
      ClsG gul env snd code false sf sup p → ClsG gul env snd code false sf sup q → env.need b = some bNed →
      env.sof (made p sup) p q b bNed = false →
      ClsG gul env snd code false sf sup (Nomm.n2 p q (some (b, some (Noun.atom a))))
  /-- the direct call with a memo key that is a cell (persistent memoization), at `mono` `|`: the op is `%csm`
  on one register that holds the subject whole (Hoon lines 4003 to 4006), and it calls the subject version of the
  callee.  The callee's need is not read.  No side condition (Opus 5.5, 2026-12-16): `sof` is false of the need
  `this` (`EnvOK.sofThis`, Hoon lines 4003 and 8002), so the soft call with a cell key never occurs, and with this
  constructor `Cls` covers every `%2` at `mono` `|`. -/
  | memoCell {sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} (kh kt : Noun) :
      ClsG gul env snd code false sf sup p → ClsG gul env snd code false sf sup q →
      ClsG gul env snd code false sf sup (Nomm.n2 p q (some (b, some (Noun.cell kh kt))))
  /-- the direct call at `mono` `&`, every memo key (Hoon lines 3983 to 4106 at `mono` `&`): dropped when the
  callee is pure and the product is not used, the tail blocks toward `%done` with no key, the blocks `opt` and
  `pes` that merge otherwise.  No side condition: `mono` `&` does not look at `sof`, and a callee with no need in
  `env` is never called. -/
  | mono {sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {key : Option Noun} :
      ClsG gul env snd code true sf sup p → ClsG gul env snd code true sf sup q → ClsG gul env snd code true sf sup (Nomm.n2 p q (some (b, key)))
  /-- **(HINT-PLAIN)**, since 2026-12-16 (Fable): a hint with an atom tag outside `$hint-static` is compiled as
  the hinted formula (Hoon line 4274), in both modes. -/
  | hintPlain {m sf : Bool} {sup : Option Nomm} {tag : Nat} {q : Nomm} (body : Noun) :
      hintStatic tag = false → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.n11s tag q body)
  /-- **(HINT-SAFE)**, since 2026-12-16 (Fable): a hint with a cell `[tag h]`, `tag` outside `$hint-dynamic` and
  `h` accepted by `+safe-nomm`, is compiled as the hinted formula (Hoon line 4283), in both modes: `h` is not
  compiled, so nothing is asked of it. -/
  | hintSafe {m sf : Bool} {sup : Option Nomm} {tag : Nat} {h q : Nomm} (body : Noun) :
      hintDynamic tag = false → safeNomm h = true → ClsG gul env snd code m sf sup q →
      ClsG gul env snd code m sf sup (Nomm.n11d tag h q body)
  /-- **(HINT-STAT)**, since 2026-12-16 (Fable): a hint with an atom tag in `$hint-static` (`%bout`, `%xray`):
  the blocks `prol` and `epil` around the code of the hinted formula (Hoon lines 4275 to 4281), in both modes.
  With `ClsG.hintPlain`, every hint with an atom tag over a nomm of the class is in the class. -/
  | hintStat {m sf : Bool} {sup : Option Nomm} {tag : Nat} {q : Nomm} (body : Noun) :
      hintStatic tag = true → ClsG gul env snd code m sf sup q → ClsG gul env snd code m sf sup (Nomm.n11s tag q body)
  /-- `[%11 [tag h] q]` with `tag` in `$hint-dynamic`: a dynamic hint that keeps a frame (form 5 of SPEC-CASES
  6.0, Hoon lines 4290 to 4302).  The hint formula `h` is in the class as the hinted formula is. -/
  | hintDyn {m sf : Bool} {sup : Option Nomm} {tag : Nat} {h q : Nomm} (body : Noun) :
      hintDynamic tag = true → ClsG gul env snd code m sf sup h → ClsG gul env snd code m sf sup q →
        ClsG gul env snd code m sf sup (Nomm.n11d tag h q body)
  /-- `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `h` not accepted by `+safe-nomm`: the hint
  formula runs and its product is dropped (form 3 of SPEC-CASES 6.0, Hoon lines 4284 to 4288).  With
  `ClsG.hintSafe` and `ClsG.hintDyn`, every hint with a cell over nomms of the class is in the class
  (`Cls.hintCell`). -/
  | hintDrop {m sf : Bool} {sup : Option Nomm} {tag : Nat} {h q : Nomm} (body : Noun) :
      hintDynamic tag = false → safeNomm h = false → ClsG gul env snd code m sf sup h → ClsG gul env snd code m sf sup q →
        ClsG gul env snd code m sf sup (Nomm.n11d tag h q body)
  /-- `[%mean p b q body k]` at `mono` `&` when `+mean-konst` gives no constant (sub-form 1 of SPEC-CASES 6.9,
  Hoon line 4310): compiled as the dynamic hint `[%11 [%mean p] q]`. -/
  | meanMono {sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} :
      meanKonst env b = none → ClsG gul env snd code true sf sup p → ClsG gul env snd code true sf sup q →
        ClsG gul env snd code true sf sup (Nomm.mean p b q body k)
  /-- `[%mean p b q body k]` when `+mean-konst` gives a constant `n` (sub-form 2 of SPEC-CASES 6.9, Hoon lines
  4303 to 4343 at `konst` `[~ n]`), in both modes: the trap formula runs toward an empty need, the ops are
  `%hcp n` and `%hce n`.  Since 2026-12-16 (Fable). -/
  | meanKonst {m sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}
      (n : Noun) : meanKonst env b = some n → ClsG gul env snd code m sf sup p → ClsG gul env snd code m sf sup q →
        ClsG gul env snd code m sf sup (Nomm.mean p b q body k)
  /-- the deferred `[%mean p b q body k]` at `mono` `|` whose trap is sound (sub-form 3 of SPEC-CASES 6.9, Hoon
  lines 4303 to 4343 at `konst` `~`, when `+sound` of `p` and the need of the arm holds): no soft call; the trap
  formula runs toward the need of the arm, the ops are `%hmp` and `%hme` on its registers.  Since 2026-12-16
  (Fable).  The class has the argument `snd` since then: `+sound` is asked of the trap formula itself. -/
  | meanSound {sf : Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}
      (bNed : NeedOrd) : meanKonst env b = none → env.need b = some bNed → snd p bNed = true →
        ClsG gul env snd code false sf sup p → ClsG gul env snd code false sf sup q → ClsG gul env snd code false sf sup (Nomm.mean p b q body k)
  /-- the deferred `[%mean p b q body k]` at `mono` `|` whose trap is not sound (sub-form 3 of SPEC-CASES 6.9,
  Hoon lines 4329 to 4336, when `+sound` of `p` and the need of the arm is false): a soft call of kind `%mean`,
  (BORN-MEAN).  The parts of the trap are fetched softly; the push never crashes.  At `sf` true: the trap formula
  runs toward a need with an entry at a soft label.  It carries two STATIC FACTS OF THE BELL, which are premises
  and not parts of the case: its sock is normal (no `[| |]` in the cape: with `CodeOK` it gives (TRAP-CELL),
  where the sock of the bell knows a cell the trap is no atom, `trap_cell`; the bell is made from the sock of
  the product of `p`, Hoon lines 2699 to 2708) and its sock is not `%void` (Hoon lines 1939 and 2700).  Since
  2026-12-16 (Fable); the premise `TrapCell code p b` of that day could not hold and left in run eighteen of
  track FIN. -/
  | meanSoft {sup : Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}
      (bNed : NeedOrd) : meanKonst env b = none → env.need b = some bNed → snd p bNed = false →
        Drv.sockNorm b.less = true → b.less ≠ Sock.void →
        ClsG gul env snd code false true sup p → ClsG gul env snd code false true sup q →
        ClsG gul env snd code false true sup (Nomm.mean p b q body k)

/-- **`Cls` at a scry gate** (`ClsG`), the gate last and `A 0` when it is not given: the form that the
consumers read.  Every constructor holds at every gate. -/
@[reducible] def Cls (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (m sf : Bool)
    (sup : Option Nomm) (nm : Nomm) (gul : Noun := A 0) : Prop :=
  ClsG gul env snd code m sf sup nm

/-- **Every hint with an atom tag is in `Cls`** when the hinted formula is, in both modes: with an effect
(`ClsG.hintStat`) or without one (`ClsG.hintPlain`). -/
theorem Cls.hintAtom {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {m sf : Bool}
    {sup : Option Nomm} (tag : Nat) {q : Nomm} (body : Noun)
    (hq : Cls (gul := gul) env snd code m sf sup q) : Cls (gul := gul) env snd code m sf sup (Nomm.n11s tag q body) := by
  cases h : hintStatic tag
  · exact ClsG.hintPlain body h hq
  · exact ClsG.hintStat body h hq

/-- **Every hint with a cell `[tag h]` over nomms of the class is in the class**: with a frame
(`ClsG.hintDyn`), without one and with a hint formula that `+safe-nomm` accepts (`ClsG.hintSafe`), or without one
and with a hint formula that runs and is dropped (`ClsG.hintDrop`).  With `Cls.hintAtom`: `[%11 p q]` is closed. -/
theorem Cls.hintCell {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {m sf : Bool}
    {sup : Option Nomm} (tag : Nat) {h q : Nomm} (body : Noun)
    (hh : Cls (gul := gul) env snd code m sf sup h) (hq : Cls (gul := gul) env snd code m sf sup q) : Cls (gul := gul) env snd code m sf sup (Nomm.n11d tag h q body) := by
  cases hd : hintDynamic tag
  · cases hs : safeNomm h
    · exact ClsG.hintDrop body hd hs hh hq
    · exact ClsG.hintSafe body hd hs hq
  · exact ClsG.hintDyn body hd hh hq

/-- **Every `%2` at `mono` `|` is in `Cls`** (Opus 5.5, 2026-12-16), at the index `sf` true (a soft call may
occur), from its parts: the indirect call, and every direct call whose callee has a need in `env` or whose memo key
is a cell, by the value of `sof` and the shape of the key.  (A direct call whose callee has no need in `env` and no
cell key reads `env.need` of nothing: the model fails unless the call is dropped.) -/
theorem Cls.two_any {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {sup : Option Nomm}
    {p q : Nomm} (hp : Cls (gul := gul) env snd code false true sup p)
    (hq : Cls (gul := gul) env snd code false true sup q) (info : Option (Bell × Option Noun))
    (hn : ∀ b key, info = some (b, key) → (∃ kh kt, key = some (Noun.cell kh kt)) ∨ ∃ n, env.need b = some n) :
    Cls (gul := gul) env snd code false true sup (Nomm.n2 p q info) := by
  rcases info with _ | ⟨b, key⟩
  · exact ClsG.two hp hq
  · rcases key with _ | k
    · obtain ⟨kh, kt, hk⟩ | ⟨n, hb⟩ := hn b none rfl
      · cases hk
      · cases hs : env.sof (made p sup) p q b n
        · exact ClsG.direct hp hq hb hs
        · exact ClsG.soft hp hq hb hs
    · cases k with
      | cell kh kt => exact ClsG.memoCell kh kt hp hq
      | atom a =>
        obtain ⟨kh, kt, hk⟩ | ⟨n, hb⟩ := hn b (some (Noun.atom a)) rfl
        · cases hk
        · cases hs : env.sof (made p sup) p q b n
          · exact ClsG.memo a hp hq hb hs
          · exact ClsG.memoSoft a hp hq hb hs

/-- **Every `[%mean p b q body k]` at `mono` `|` is in `Cls`** (Fable, 2026-12-16), at the index `sf` true,
from its parts: with a constant (`ClsG.meanKonst`), deferred with a sound trap (`ClsG.meanSound`), deferred with a
soft call (`ClsG.meanSoft`).  The deferred form asks that the arm has a need in `env` (the model fails
otherwise), and, when the trap is not sound, the two facts of the bell that `ClsG.meanSoft` carries. -/
theorem Cls.mean_any {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {sup : Option Nomm} {p q : Nomm} (hp : Cls (gul := gul) env snd code false true sup p)
    (hq : Cls (gul := gul) env snd code false true sup q) (b : Bell) (body : Noun) (k : Option Noun)
    (hn : Comp.meanKonst env b = none → ∃ n, env.need b = some n ∧
      (snd p n = false → Drv.sockNorm b.less = true ∧ b.less ≠ Sock.void)) :
    Cls (gul := gul) env snd code false true sup (Nomm.mean p b q body k) := by
  cases hk : Comp.meanKonst env b with
  | some n => exact ClsG.meanKonst n hk hp hq
  | none =>
    obtain ⟨n, hb, hT⟩ := hn hk
    cases hs : snd p n
    · exact ClsG.meanSoft n hk hb hs (hT hs).1 (hT hs).2 hp hq
    · exact ClsG.meanSound n hk hb hs hp hq

/-! ## Which nomms are in the class

`clsForms nm` says that `Cls` has a constructor for every form in `nm`.  Since `ClsG.five` (2026-12-17) it is
true for every nomm (`clsForms_all`); it is kept because `Cls.of_forms_H` and `forms_law_H` are stated with it.

* `Cls.of_forms_H`: at `mono` `&` every nomm with `clsForms` is in `Cls`, with no side condition; `Cls.all_H`:
  so every nomm is.
* `Cls.of_side`: at `mono` `|` every nomm with `ClsSide` is in `Cls` (at `sf` true).  `ClsSide` is `clsForms`
  with the two side conditions of `Cls.two_any` and `Cls.mean_any` at every direct call and every deferred
  `%mean` of the nomm: the callee has a need in `env` (the model fails otherwise), and for a `%mean` whose trap is
  not sound the two facts of the bell, (CAPE-NORM) and (BELL-SOCK).
-/

/-- The forms of Nock that `Cls` has a constructor for: every form (`clsForms_all`). -/
def clsForms : Nomm → Bool
  | Nomm.cons p q => clsForms p && clsForms q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 p q _ => clsForms p && clsForms q
  | Nomm.n3 p => clsForms p
  | Nomm.n4 p => clsForms p
  | Nomm.n5 p q => clsForms p && clsForms q
  | Nomm.n6 p q r => clsForms p && clsForms q && clsForms r
  | Nomm.n7 p q => clsForms p && clsForms q
  | Nomm.n10 _ v q => clsForms v && clsForms q
  | Nomm.n11s _ q _ => clsForms q
  | Nomm.n11d _ h q _ => clsForms h && clsForms q
  | Nomm.n12 p q => clsForms p && clsForms q
  | Nomm.mean p _ q _ _ => clsForms p && clsForms q

/-- **At `mono` `&` every nomm with `clsForms` is in `Cls`**, compiled under any `sup`. -/
theorem Cls.of_forms_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} :
    ∀ (nm : Nomm), clsForms nm = true → ∀ (sf : Bool) (sup : Option Nomm),
      Cls (gul := gul) env snd code true sf sup nm
  | Nomm.cons p q, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.cons (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.n0 ax, _, _, _ => ClsG.zero ax
  | Nomm.n1 k, _, _, _ => ClsG.one k
  | Nomm.n2 p q Option.none, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.two (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.n2 p q (some (b, key)), h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.mono (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.n3 p, h, sf, sup => by
    simp only [clsForms] at h
    exact ClsG.three (Cls.of_forms_H p h sf sup)
  | Nomm.n4 p, h, sf, sup => by
    simp only [clsForms] at h
    exact ClsG.four (Cls.of_forms_H p h sf sup)
  | Nomm.n5 p q, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.five (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.n6 p q r, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.six (Cls.of_forms_H p h.1.1 sf sup) (Cls.of_forms_H q h.1.2 sf sup) (Cls.of_forms_H r h.2 sf sup)
  | Nomm.n7 p q, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.seven (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf (some p))
  | Nomm.n10 a v q, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.ten a (Cls.of_forms_H v h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.n11s tag q body, h, sf, sup => by
    simp only [clsForms] at h
    exact Cls.hintAtom (gul := gul) tag body (Cls.of_forms_H q h sf sup)
  | Nomm.n11d tag hh q body, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact Cls.hintCell (gul := gul) tag body (Cls.of_forms_H hh h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.n12 p q, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    exact ClsG.twelve (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
  | Nomm.mean p b q body k, h, sf, sup => by
    simp only [clsForms, Bool.and_eq_true] at h
    cases hk : Comp.meanKonst env b with
    | none => exact ClsG.meanMono hk (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)
    | some n => exact ClsG.meanKonst n hk (Cls.of_forms_H p h.1 sf sup) (Cls.of_forms_H q h.2 sf sup)

/-- The nomms of `Cls` at `mono` `|`: the callee of every direct call
without a cell key has a need in `env`, and every `%mean` without a constant has a need of its arm in `env` and,
when its trap is not sound, a bell sock that is normal and not `%void`. -/
def ClsSide (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Nomm → Prop
  | Nomm.cons p q => ClsSide env snd code p ∧ ClsSide env snd code q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => ClsSide env snd code p ∧ ClsSide env snd code q ∧
      ∀ b key, info = some (b, key) → (∃ kh kt, key = some (Noun.cell kh kt)) ∨ ∃ n, env.need b = some n
  | Nomm.n3 p => ClsSide env snd code p
  | Nomm.n4 p => ClsSide env snd code p
  | Nomm.n5 p q => ClsSide env snd code p ∧ ClsSide env snd code q
  | Nomm.n6 p q r => ClsSide env snd code p ∧ ClsSide env snd code q ∧ ClsSide env snd code r
  | Nomm.n7 p q => ClsSide env snd code p ∧ ClsSide env snd code q
  | Nomm.n10 _ v q => ClsSide env snd code v ∧ ClsSide env snd code q
  | Nomm.n11s _ q _ => ClsSide env snd code q
  | Nomm.n11d _ h q _ => ClsSide env snd code h ∧ ClsSide env snd code q
  | Nomm.n12 p q => ClsSide env snd code p ∧ ClsSide env snd code q
  | Nomm.mean p b q _ k => ClsSide env snd code p ∧ ClsSide env snd code q ∧
      (Comp.meanKonst env b = none → ∃ n, env.need b = some n ∧
        (snd p n = false → Drv.sockNorm b.less = true ∧ b.less ≠ Sock.void))

/-- **At `mono` `|` every nomm with `ClsSide` is in `Cls`**, at `sf` true, compiled under any `sup`. -/
theorem Cls.of_side {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} :
    ∀ (nm : Nomm), ClsSide env snd code nm → ∀ (sup : Option Nomm),
      Cls (gul := gul) env snd code false true sup nm
  | Nomm.cons p q, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.cons (Cls.of_side p h.1 sup) (Cls.of_side q h.2 sup)
  | Nomm.n0 ax, _, _ => ClsG.zero ax
  | Nomm.n1 k, _, _ => ClsG.one k
  | Nomm.n2 p q info, h, sup => by
    simp only [ClsSide] at h
    exact Cls.two_any (gul := gul) (Cls.of_side p h.1 sup) (Cls.of_side q h.2.1 sup) info h.2.2
  | Nomm.n3 p, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.three (Cls.of_side p h sup)
  | Nomm.n4 p, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.four (Cls.of_side p h sup)
  | Nomm.n5 p q, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.five (Cls.of_side p h.1 sup) (Cls.of_side q h.2 sup)
  | Nomm.n6 p q r, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.six (Cls.of_side p h.1 sup) (Cls.of_side q h.2.1 sup) (Cls.of_side r h.2.2 sup)
  | Nomm.n7 p q, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.seven (Cls.of_side p h.1 sup) (Cls.of_side q h.2 (some p))
  | Nomm.n10 a v q, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.ten a (Cls.of_side v h.1 sup) (Cls.of_side q h.2 sup)
  | Nomm.n11s tag q body, h, sup => by
    simp only [ClsSide] at h
    exact Cls.hintAtom (gul := gul) tag body (Cls.of_side q h sup)
  | Nomm.n11d tag hh q body, h, sup => by
    simp only [ClsSide] at h
    exact Cls.hintCell (gul := gul) tag body (Cls.of_side hh h.1 sup) (Cls.of_side q h.2 sup)
  | Nomm.n12 p q, h, sup => by
    simp only [ClsSide] at h
    exact ClsG.twelve (Cls.of_side p h.1 sup) (Cls.of_side q h.2 sup)
  | Nomm.mean p b q body k, h, sup => by
    simp only [ClsSide] at h
    exact Cls.mean_any (gul := gul) (Cls.of_side p h.1 sup) (Cls.of_side q h.2.1 sup) b body k h.2.2

/-- **The closure, `mono` `|`, in a class of needs with (PIECE), from the law of `[%1 k]` in that class**: every
nomm of the class has `LawA`.  When the soft direct call may occur (`sf`), the class holds the born entry
(`BornIn`) and the analysis has (SURE-READ). -/
theorem closesE (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hPc : ∀ s q, E s q → PieceQ s q)
    (hone : ∀ sup k, LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k))
    {m sf : Bool} (hS : sf = true → BornIn env.need E ∧ SureRead (gul := gul) env code)
    {sup : Option Nomm} {nm : Nomm} (h : Cls (gul := gul) env snd code m sf sup nm) :
    m = false → LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm := by
  induction h with
  | zero ax => exact fun _ => law_zero (gul := gul) env snd code _ ax hE
  | one k => exact fun _ => hone _ k
  | six _ _ _ ihp ihq ihr =>
    exact fun hm => law_sixS (gul := gul) env snd code _ _ _ _ hE hPc (ihp hS hm) (ihq hS hm) (ihr hS hm)
  | cons _ _ ihp ihq => exact fun hm => law_cons (gul := gul) env snd code _ _ _ hE hPc (ihp hS hm) (ihq hS hm)
  | ten a _ _ ihv ihq => exact fun hm => law_ten (gul := gul) env snd code _ a _ _ hE hPc (ihv hS hm) (ihq hS hm)
  | twelve _ _ ihp ihq => exact fun hm => law_twelve (gul := gul) env snd code _ _ _ hE (ihp hS hm) (ihq hS hm)
  | three _ ihp => exact fun hm => law_three (gul := gul) env snd code _ _ hE (ihp hS hm)
  | four _ ihp => exact fun hm => law_four (gul := gul) env snd code _ _ hE (ihp hS hm)
  | five _ _ ihp ihq => exact fun hm => law_five (gul := gul) env snd code _ _ _ hE (ihp hS hm) (ihq hS hm)
  | seven _ _ ihp ihq => exact fun hm => law_seven (gul := gul) env snd code _ _ _ hc (ihp hS hm) (ihq hS hm)
  | two _ _ ihp ihq => exact fun hm => law_two_none (gul := gul) env snd code _ _ _ hE (ihp hS hm) (ihq hS hm)
  | direct _ _ hbn hsof ihp ihq =>
    exact fun hm => law_two_direct (gul := gul) env snd code hc hen _ _ _ _ hbn hsof hE (ihp hS hm) (ihq hS hm)
  | soft _ _ hbn hsof ihp ihq =>
    exact fun hm => law_two_soft (gul := gul) env snd code hc hen (hS rfl).2 _ _ _ _ hbn hsof hE (hS rfl).1 (ihp hS hm)
      (ihq hS hm)
  | memoSoft a _ _ hbn hsof ihp ihq =>
    exact fun hm => law_two_cam_soft (gul := gul) env snd code hc hen (hS rfl).2 _ _ _ _ a hbn hsof hE (hS rfl).1 (ihp hS hm)
      (ihq hS hm)
  | memo a _ _ hbn hsof ihp ihq =>
    exact fun hm => law_two_cam (gul := gul) env snd code hc hen _ _ _ _ a hbn hsof hE (ihp hS hm) (ihq hS hm)
  | memoCell kh kt _ _ ihp ihq =>
    exact fun hm => law_two_csm (gul := gul) env snd code hc hen _ _ _ _ kh kt (hen.sofThis _ _ _ _) hE (ihp hS hm)
      (ihq hS hm)
  | mono _ _ _ _ => exact fun hm => by cases hm
  | hintPlain body ht _ ihq => exact fun hm => law_hintPlain (gul := gul) env snd code _ _ _ body ht (ihq hS hm)
  | hintSafe body ht hs _ ihq => exact fun hm => law_hintSafe (gul := gul) env snd code _ _ _ _ body ht hs (ihq hS hm)
  | hintStat body ht _ ihq => exact fun hm => law_hintStat (gul := gul) env snd code hen _ _ _ body hE ht (ihq hS hm)
  | hintDyn body ht _ _ ihh ihq =>
    exact fun hm => law_hintDyn (gul := gul) env snd code hen _ _ _ _ body hE ht (ihh hS hm) (ihq hS hm)
  | hintDrop body ht hs _ _ ihh ihq =>
    exact fun hm => law_hintDrop (gul := gul) env snd code _ _ _ _ body hE ht hs (ihh hS hm) (ihq hS hm)
  | meanMono _ _ _ _ _ => exact fun hm => by cases hm
  | meanKonst n hk _ _ ihp ihq =>
    exact fun hm => law_meanKonst (gul := gul) env snd code hen hc _ _ _ _ _ _ n hE hk (ihp hS hm) (ihq hS hm)
  | meanSound bNed hk hbn hs _ _ ihp ihq =>
    exact fun hm => law_meanDefer_sound (gul := gul) env snd code hen hc _ _ _ _ _ _ bNed hE hk hbn hs (ihp hS hm) (ihq hS hm)
  | meanSoft bNed hk hbn hs htc hvoid _ _ ihp ihq =>
    exact fun hm => law_meanDefer_soft (gul := gul) env snd code hen _ _ _ _ _ _ bNed hE (hS rfl).1 hk hbn hs hc htc hvoid
      (ihp hS hm) (ihq hS hm)

/-- **The closure, `mono` `|`, in the class of the needs with no entry at a soft label**, with no premise on
the class, for the nomms with no soft direct call (`sf` false). -/
theorem closes0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {sup : Option Nomm} {nm : Nomm}
    (h : Cls (gul := gul) env snd code false false sup nm) : LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm :=
  closesE (gul := gul) env snd code hc hen EntClass.noSoft
    (fun s q (h : HoonMap.get s.sofp q.o = none) p hp => by rw [h] at hp; cases hp)
    (fun sup k => law_one (gul := gul) env snd code sup k) (fun h => absurd h Bool.false_ne_true) h rfl

/-- **The closure, `mono` `|`, in the class of the round** (`PieceE env.need`, the needs whose entries have
(PIECE) and their record against `env`), at every `sf`: the soft direct call included.  The law of `[%1 k]` in
the class is `law_oneP` (M4: `+mede` toward an entry at a soft label); `BornIn` holds of the class
(`BornIn.piece`).  Beside `CodeOK` and `EnvOK` it takes (SURE-READ), and nothing on the class. -/
theorem closesPA (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {sf : Bool} {sup : Option Nomm} {nm : Nomm} (h : Cls (gul := gul) env snd code false sf sup nm) :
    LawA ans gul (Ents (PieceE env.need)) (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm :=
  closesE (gul := gul) env snd code hc hen (EntClass.piece env.need) (fun _ _ hq => hq.1.1)
    (fun sup k => law_oneP (gul := gul) env snd code sup k)
    (fun _ => ⟨BornIn.piece env.need, hsr⟩) h rfl

/-- **The closure, `mono` `&`**, from a state with no soft call open, in every class of needs given entry by
entry. -/
theorem closes_HA (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {E : GenSf TM → Req → Prop} (hE : EntClass E) {m sf : Bool}
    {sup : Option Nomm} {nm : Nomm} (h : Cls (gul := gul) env snd code m sf sup nm) :
    m = true → LawA ans gul (Ents E) SoftNone (runH env snd sup nm) env code sup nm := by
  induction h with
  | zero ax => exact fun _ => law_zero_H (gul := gul) env snd code _ ax hE
  | one k => exact fun _ => law_one_H (gul := gul) env snd code _ k hE
  | six _ _ _ ihp ihq ihr => exact fun hm => law_six_H (gul := gul) env snd code _ _ _ _ hE (ihp hm) (ihq hm) (ihr hm)
  | cons _ _ ihp ihq => exact fun hm => law_cons_H (gul := gul) env snd code _ _ _ hE (ihp hm) (ihq hm)
  | ten a _ _ ihv ihq => exact fun hm => law_ten_H (gul := gul) env snd code _ a _ _ hE (ihv hm) (ihq hm)
  | twelve _ _ ihp ihq => exact fun hm => law_twelve_H (gul := gul) env snd code _ _ _ hE (ihp hm) (ihq hm)
  | three _ ihp => exact fun hm => law_three_H (gul := gul) env snd code _ _ hE (ihp hm)
  | four _ ihp => exact fun hm => law_four_H (gul := gul) env snd code _ _ hE (ihp hm)
  | five _ _ ihp ihq => exact fun hm => law_five_H (gul := gul) env snd code _ _ _ hE (ihp hm) (ihq hm)
  | seven _ _ ihp ihq => exact fun hm => law_seven_H (gul := gul) env snd code _ _ _ hc (ihp hm) (ihq hm)
  | two _ _ ihp ihq => exact fun hm => law_two_none_H (gul := gul) env snd code _ _ _ hE (ihp hm) (ihq hm)
  | direct _ _ _ _ _ _ => exact fun hm => by cases hm
  | soft _ _ _ _ _ _ => exact fun hm => by cases hm
  | memoSoft _ _ _ _ _ _ _ => exact fun hm => by cases hm
  | memo _ _ _ _ _ _ _ => exact fun hm => by cases hm
  | memoCell _ _ _ _ _ _ => exact fun hm => by cases hm
  | mono _ _ ihp ihq => exact fun hm => law_two_mono_H (gul := gul) env snd code hc hen _ _ _ _ _ hE (ihp hm) (ihq hm)
  | hintPlain body ht _ ihq => exact fun hm => law_hintPlain_H (gul := gul) env snd code _ _ _ body ht (ihq hm)
  | hintSafe body ht hs _ ihq => exact fun hm => law_hintSafe_H (gul := gul) env snd code _ _ _ _ body ht hs (ihq hm)
  | hintStat body ht _ ihq => exact fun hm => law_hintStat_H (gul := gul) env snd code hen _ _ _ body hE ht (ihq hm)
  | hintDyn body ht _ _ ihh ihq =>
    exact fun hm => law_hintDyn_H (gul := gul) env snd code hen _ _ _ _ body hE ht (ihh hm) (ihq hm)
  | hintDrop body ht hs _ _ ihh ihq =>
    exact fun hm => law_hintDrop_H (gul := gul) env snd code _ _ _ _ body hE ht hs (ihh hm) (ihq hm)
  | meanMono hk _ _ ihp ihq =>
    exact fun hm => law_meanMono_H (gul := gul) env snd code hen _ _ _ _ _ _ hE hk (ihp hm) (ihq hm)
  | meanKonst n hk _ _ ihp ihq =>
    exact fun hm => law_meanKonst_H (gul := gul) env snd code hen hc _ _ _ _ _ _ n hE hk (ihp hm) (ihq hm)
  | meanSound _ _ _ _ _ _ _ _ => exact fun hm => by cases hm
  | meanSoft _ _ _ _ _ _ _ _ _ _ => exact fun hm => by cases hm

/-- **The law at `mono` `&` for every nomm with `clsForms`**, in every class of needs given entry
by entry, from a state with no soft call open. -/
theorem forms_law_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (sup : Option Nomm) {nm : Nomm} (h : clsForms nm = true) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup nm) env code sup nm := by
  exact closes_HA (gul := gul) env snd code hc hen hE (Cls.of_forms_H nm h false sup) rfl

/-- **`Cls` has a constructor for every form**: `clsForms nm` is true for every nomm. -/
theorem clsForms_all : ∀ nm : Nomm, clsForms nm = true
  | Nomm.cons p q => by simp [clsForms, clsForms_all p, clsForms_all q]
  | Nomm.n0 _ => rfl
  | Nomm.n1 _ => rfl
  | Nomm.n2 p q _ => by simp [clsForms, clsForms_all p, clsForms_all q]
  | Nomm.n3 p => by simp [clsForms, clsForms_all p]
  | Nomm.n4 p => by simp [clsForms, clsForms_all p]
  | Nomm.n5 p q => by simp [clsForms, clsForms_all p, clsForms_all q]
  | Nomm.n6 p q r => by simp [clsForms, clsForms_all p, clsForms_all q, clsForms_all r]
  | Nomm.n7 p q => by simp [clsForms, clsForms_all p, clsForms_all q]
  | Nomm.n10 _ v q => by simp [clsForms, clsForms_all v, clsForms_all q]
  | Nomm.n11s _ q _ => by simp [clsForms, clsForms_all q]
  | Nomm.n11d _ h q _ => by simp [clsForms, clsForms_all h, clsForms_all q]
  | Nomm.n12 p q => by simp [clsForms, clsForms_all p, clsForms_all q]
  | Nomm.mean p _ q _ _ => by simp [clsForms, clsForms_all p, clsForms_all q]

/-- **At `mono` `&` every nomm is in `Cls`**, compiled under any `sup`. -/
theorem Cls.all_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (nm : Nomm) (sf : Bool) (sup : Option Nomm) : Cls (gul := gul) env snd code true sf sup nm :=
  Cls.of_forms_H nm (clsForms_all nm) sf sup

/-- **The law at `mono` `&` for every nomm** (the coverage theorem), in every class of needs given entry by
entry, from a state with no soft call open: `LawA` has `PostN`, the run equation and the class of the need handed
back, toward every goal. -/
theorem law_all_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (sup : Option Nomm) (nm : Nomm) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup nm) env code sup nm := by
  exact forms_law_H (gul := gul) env snd code hc hen hE sup (clsForms_all nm)

/-- **The law at `mono` `|` for every nomm with `ClsSide`**, in the class of the round, whatever soft calls are
open, from (SURE-READ). -/
theorem side_lawP (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    (sup : Option Nomm) {nm : Nomm} (h : ClsSide env snd code nm) :
    LawA ans gul (Ents (PieceE env.need)) (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm := by
  exact closesPA (gul := gul) env snd code hc hen hsr (Cls.of_side nm h sup)

/-- The class is inhabited as meant.  The formula `[%7 [%0 3] [%6 [%0 2] [%1 0] [%0 3]]]` takes the tail of the
subject, tests the head of that, and hands back 0 or the tail of it: every case of it is a proved case. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3)))) env code sup
      (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3))) :=
  closes0 (gul := gul) env snd code hc hen (by repeat constructor)

/-- The same at `mono` `&`, in the class of the round. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) :
    LawA ans gul (Ents (PieceE env.need)) SoftNone
      (runH env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3)))) env code sup
      (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3))) :=
  closes_HA (gul := gul) env snd code hc hen (EntClass.piece env.need) (m := true) (sf := false) (by repeat constructor) rfl

/-- With the cons and the edit.  The formula `[%10 [2 [%0 3]] [[%0 2] [%0 1]]]` makes the cell of the head of
the subject and the subject, and puts the tail of the subject in the place of its head. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd sup (Nomm.n10 2 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)))) env code sup
      (Nomm.n10 2 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2) (Nomm.n0 1))) :=
  closes0 (gul := gul) env snd code hc hen (by repeat constructor)

example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) :
    LawA ans gul (Ents (PieceE env.need)) SoftNone
      (runH env snd sup (Nomm.n10 2 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)))) env code sup
      (Nomm.n10 2 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2) (Nomm.n0 1))) :=
  closes_HA (gul := gul) env snd code hc hen (EntClass.piece env.need) (m := true) (sf := false) (by repeat constructor) rfl

/-- With the indirect call.  The formula `[%7 [%0 3] [%2 [%0 3] [%0 2]]]` takes the tail of the subject, a pair
of a formula and a subject, and runs the formula on the subject: the callee is not known at compile time. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) none))) env code sup
      (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) none)) :=
  closes0 (gul := gul) env snd code hc hen (by repeat constructor)

example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) :
    LawA ans gul (Ents (PieceE env.need)) SoftNone
      (runH env snd sup (Nomm.n6 (Nomm.n0 2) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 6) none) (Nomm.n1 (A 0)))) env code sup
      (Nomm.n6 (Nomm.n0 2) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 6) none) (Nomm.n1 (A 0))) :=
  closes_HA (gul := gul) env snd code hc hen (EntClass.piece env.need) (m := true) (sf := false) (by repeat constructor) rfl

/-- With a direct call.  The formula `[%7 [%0 3] [%2 [%0 3] [%1 fol] ~ b ~]]` takes the tail of the subject and
calls the bell `b` on the tail of that.  It is in the class at `mono` `|` when `sof` is false of the callee's
need: the subject part is `[%0 3]`, not `[%0 1]`, so the nomm that `+sound-far` looks at is the subject part. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (b : Bell) (fol : Noun) (bNed : NeedOrd)
    (hbn : env.need b = some bNed)
    (hsof : env.sof (Nomm.n0 3) (Nomm.n0 3) (Nomm.n1 fol) b bNed = false) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 3) (Nomm.n1 fol) (some (b, none))))) env code sup
      (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 3) (Nomm.n1 fol) (some (b, none)))) :=
  closes0 (gul := gul) env snd code hc hen (ClsG.seven (ClsG.zero 3) (ClsG.direct (ClsG.zero 3) (ClsG.one fol) hbn hsof))

/-- With a direct call on the whole subject under a `%7`.  The formula `[%7 [%0 3] [%2 [%0 1] [%1 fol] ~ b ~]]`
takes the tail of the subject and calls the bell `b` on it.  The subject part of the call is `[%0 1]`, so the
nomm that `+sound-far` looks at is the head `[%0 3]` of the `%7` (`made`, Hoon line 4020), and `sof` is asked
about that nomm. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (b : Bell) (fol : Noun) (bNed : NeedOrd)
    (hbn : env.need b = some bNed)
    (hsof : env.sof (Nomm.n0 3) (Nomm.n0 1) (Nomm.n1 fol) b bNed = false) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, none))))) env code sup
      (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, none)))) :=
  closes0 (gul := gul) env snd code hc hen (ClsG.seven (ClsG.zero 3) (ClsG.direct (ClsG.zero 1) (ClsG.one fol) hbn hsof))

/-- With a memo key that is an atom.  The formula `[%2 [%0 1] [%1 fol] ~ b ~ 7]` calls the bell `b` on the
subject with the key 7. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (b : Bell) (fol : Noun) (bNed : NeedOrd)
    (hbn : env.need b = some bNed)
    (hsof : env.sof (Nomm.n0 1) (Nomm.n0 1) (Nomm.n1 fol) b bNed = false) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd none (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, some (A 7))))) env code none
      (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, some (A 7)))) :=
  closes0 (gul := gul) env snd code hc hen (ClsG.memo 7 (ClsG.zero 1) (ClsG.one fol) hbn hsof)

/-- With a memo key that is a cell: persistent memoization.  The formula `[%2 [%0 1] [%1 fol] ~ b ~ [7 8]]`
calls the subject version of the bell `b` on the subject whole.  Nothing is asked of the callee's need. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (b : Bell) (fol : Noun) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need)
      (runLCS2 env snd none (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, some (Noun.cell (A 7) (A 8)))))) env
      code none (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, some (Noun.cell (A 7) (A 8))))) :=
  closes0 (gul := gul) env snd code hc hen (ClsG.memoCell (A 7) (A 8) (ClsG.zero 1) (ClsG.one fol))

/-- With a direct call at `mono` `&`, every key, no side condition.  The formula
`[%7 [%0 3] [%2 [%0 1] [%1 fol] ~ b key]]` takes the tail of the subject and calls the bell `b` on it. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (b : Bell) (fol : Noun) (key : Option Noun) :
    LawA ans gul (Ents (PieceE env.need)) SoftNone
      (runH env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, key))))) env code sup
      (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 fol) (some (b, key)))) :=
  closes_HA (gul := gul) env snd code hc hen (EntClass.piece env.need) (m := true) (sf := false)
    (ClsG.seven (ClsG.zero 3) (ClsG.mono (ClsG.zero 1) (ClsG.one fol))) rfl

/-! ## The tops for a nomm of the class -/

/-- **`lawRUNSA` at every nomm of `Cls`, `mono` `|`, toward every goal whose need has no entry at a soft label**,
whatever soft calls are open before and after. -/
theorem cls_lawRUNS0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hcl : Cls (gul := gul) env snd code false false sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hG : ∀ laz ∈ goalNeeds goal, NoSoftEnt s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds :=
  law_lawRUNS (gul := gul) env snd code sup nm (closes0 env snd code hc hen hcl) s0 s1 goal region nex h hok hg
    (fun laz hl => Ents.noSoft_iff.2 (hG laz hl)) hpre w subj rs fuel f hw hA hD hLA hO ⟨hF, hSup⟩ hrd hs

/-- **`lawRUNSA` at every nomm of `Cls`, `mono` `|`, the soft direct call included (every `sf`), toward every goal
whose need is in the class of the round** (`Ents (PieceE env.need)`: (PIECE) entry by entry, the record of the
call against `env`), whatever soft calls are open before and after (Fable 5.2, 2026-12-16).  The top over
`closesPA`, as `cls_lawRUNS0` is over `closes0`: the compiled code equals the plain interpreter, up to the content
of mean frames.  Beside the premises of `cls_lawRUNS0` it takes (SURE-READ). -/
theorem cls_lawRUNSP (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hG : ∀ laz ∈ goalNeeds goal, Ents (PieceE env.need) s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds :=
  law_lawRUNS (gul := gul) env snd code sup nm (closesPA env snd code hc hen hsr hcl) s0 s1 goal region nex h hok hg hG hpre w
    subj rs fuel f hw hA hD hLA hO ⟨hF, hSup⟩ hrd hs

/-- **The body of a function, `mono` `|`, soft calls included**: `cls_lawRUNSP` as `+run` is entered for a
function body (Hoon lines 3439, 3531, 3551): toward `%done`, under `sup` `~`, with no rider.  Nothing is asked
of a need, of (SUP) or of the riders.  The soft calls that the body opens are open in `s1`: the left side is the
reading `RunS` of the open code, which `+soft-emit` closes at the finish of the function. -/
theorem cls_lawRUNSP_doneA (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds :=
  cls_lawRUNSP (gul := gul) env snd code none nm hc hen hsr hcl s0 s1 CGoalL.done region nex h hok trivial
    (fun _ hl => by cases hl) hpre w subj [] fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr)
    (fun _ hl => by cases hl) hO hF (fun _ e => by cases e) (fun _ hx => by cases hx) hs

/-- **`lawRUNSA` at every nomm of `Cls`, `mono` `&`, toward every goal**, from a state with no soft call open. -/
theorem cls_lawRUNS_H (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {sf : Bool} (hcl : Cls (gul := gul) env snd code true sf sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds :=
  law_lawRUNS_H (gul := gul) EntClass.noSoft env snd code sup nm (closes_HA env snd code hc hen EntClass.noSoft hcl rfl) s0 s1 goal
    region nex h hp0 hok hg hpre w subj rs fuel f hw hA hD hO ⟨hF, hSup⟩ hrd hs

/-- **`lawRUNA` at every nomm of `Cls`, `mono` `|`**: the shape of `lawRUNA` of `LawRun.lean` (the world and the
state as `World.ok` has them, no soft call open at the end), with the premises that `lawRUNA` does not have. -/
theorem cls_lawRUN (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hcl : Cls (gul := gul) env snd code false false sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN (gul := gul) EntClass.noSoft env snd code sup nm (closes0 env snd code hc hen hcl) s0 s1 goal region nex h hok hg
    hpre hsf w subj rs fuel f hw hA hD hO ⟨hF, hSup⟩ hrd hs

/-- **`lawRUNA` at every nomm of `Cls`, `mono` `|`, the soft direct call included**: the shape of `lawRUNA`
over `closesPA` (Fable 5.2, 2026-12-16).  It asks `softFree s1`, no soft call open at the end, so it speaks of
the runs in which every soft call that was born is closed again; a run that leaves one open is `cls_lawRUNSP`. -/
theorem cls_lawRUNP (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN (gul := gul) (EntClass.piece env.need) env snd code sup nm (closesPA env snd code hc hen hsr hcl) s0 s1 goal region
    nex h hok hg hpre hsf w subj rs fuel f hw hA hD hO ⟨hF, hSup⟩ hrd hs

/-- **`lawRUNA` at every nomm of `Cls`, `mono` `&`.** -/
theorem cls_lawRUN_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {sf : Bool} (hcl : Cls (gul := gul) env snd code true sf sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN_H (gul := gul) EntClass.noSoft env snd code sup nm (closes_HA env snd code hc hen EntClass.noSoft hcl rfl) s0 s1 goal
    region nex h hok hg hpre hsf w subj rs fuel f hw hA hD hO ⟨hF, hSup⟩ hrd hs

/-! ## The tops at the compiler's first state (since 2026-12-17, Fable)

Since (ONCE) is a field of `GoalN`, a top that takes `GoalW s0 goal` asks, toward a goal `%next`, that nothing
of `s0` writes a register of the goal's need.  In a state with no block and no soft call open that holds of
every need (`Once.of_empty`, `RunLawA.lean`).  But in a state with no block no goal `%next` and no goal `%pick`
can be posed at all, since each names a block (`GoalW.first`): the goal there is `%done`, as `+run` is entered
for a function body (Hoon lines 3439, 3531, 3551).  So the corollary of a top at the first state is the top
toward `%done`, under `sup` `~`, with no rider, and it asks nothing of a goal: `cls_lawRUNSP_doneA` above and the
five below. -/

/-- **In a state with no block the only goal that `GoalW` admits is `%done`.** -/
theorem GoalW.first {s : GenSf TM} {goal : CGoalL LS} (hb : ∀ o, HoonMap.get s.g.blocks o = none)
    (hg : GoalW s goal) : goal = CGoalL.done := by
  cases goal with
  | done => rfl
  | pick z o =>
    obtain ⟨_, _, ⟨b, h1, _⟩, _⟩ := (hg : GoalOK s (CGoalL.pick z o))
    rw [get_unpM, hb] at h1; cases h1
  | next laz th =>
    obtain ⟨b, h1, _⟩ := (hg : GoalN s laz th).th_blk
    rw [get_unpM, hb] at h1; cases h1

/-- **(ONCE) at the compiler's first state**: with no block and no soft call open, nothing writes a register
of any need. -/
theorem once_first {s : GenSf TM} (hb : ∀ o, HoonMap.get s.g.blocks o = none)
    (hs : ∀ o, HoonMap.get s.soft o = none) (laz : Lazy LS) : Once s laz := Once.of_empty hb hs laz

/-- `cls_lawRUNS0` toward `%done`, under `sup` `~`, with no rider. -/
theorem cls_lawRUNS0_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hcl : Cls (gul := gul) env snd code false false none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds :=
  cls_lawRUNS0 (gul := gul) env snd code none nm hc hen hcl s0 s1 CGoalL.done region nex h hok trivial
    (fun _ hl => by cases hl) hpre w subj [] fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr)
    (fun _ hl => by cases hl) hO hF (fun _ e => by cases e) (fun _ hx => by cases hx) hs

/-- `cls_lawRUNS_H` toward `%done`, under `sup` `~`, with no rider. -/
theorem cls_lawRUNS_H_done (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {sf : Bool} (hcl : Cls (gul := gul) env snd code true sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds :=
  cls_lawRUNS_H (gul := gul) env snd code none nm hc hen hcl s0 s1 CGoalL.done region nex h hp0 hok trivial hpre w subj []
    fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr) hO hF (fun _ e => by cases e)
    (fun _ hx => by cases hx) hs

/-- `cls_lawRUN` toward `%done`, under `sup` `~`, with no rider. -/
theorem cls_lawRUN_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hcl : Cls (gul := gul) env snd code false false none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.ok s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holdsIn w s1 :=
  cls_lawRUN (gul := gul) env snd code none nm hc hen hcl s0 s1 CGoalL.done region nex h hok trivial hpre hsf w subj []
    fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr) hO hF (fun _ e => by cases e)
    (fun _ hx => by cases hx) hs

/-- `cls_lawRUNP` toward `%done`, under `sup` `~`, with no rider. -/
theorem cls_lawRUNP_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.ok s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holdsIn w s1 :=
  cls_lawRUNP (gul := gul) env snd code none nm hc hen hsr hcl s0 s1 CGoalL.done region nex h hok trivial hpre hsf w subj []
    fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr) hO hF (fun _ e => by cases e)
    (fun _ hx => by cases hx) hs

/-- `cls_lawRUN_H` toward `%done`, under `sup` `~`, with no rider. -/
theorem cls_lawRUN_H_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {sf : Bool} (hcl : Cls (gul := gul) env snd code true sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.ok s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holdsIn w s1 :=
  cls_lawRUN_H (gul := gul) env snd code none nm hc hen hcl s0 s1 CGoalL.done region nex h hok trivial hpre hsf w subj []
    fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr) hO hF (fun _ e => by cases e)
    (fun _ hx => by cases hx) hs

/-! ## The tops at `mono` `&` for every nomm (since 2026-12-17, Fable, sixteenth run)

`Cls.all_H` puts every nomm into `Cls` at `mono` `&`, so the four tops at `mono` `&` hold with no hypothesis on
the nomm.  They are `cls_lawRUNS_H`, `cls_lawRUN_H` and their twins toward `%done` with `Cls` discharged. -/

/-- **`lawRUNSA` at `mono` `&` for EVERY nomm, toward every goal**, from a state with no soft call open. -/
theorem all_lawRUNS_H (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds := by
  exact cls_lawRUNS_H (gul := gul) env snd code sup nm hc hen (Cls.all_H nm false sup) s0 s1 goal region nex h hp0 hok hg hpre w subj
    rs fuel f hw hA hD hO hF hSup hrd hs

/-- **`lawRUNA` at `mono` `&` for EVERY nomm.** -/
theorem all_lawRUN_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 := by
  exact cls_lawRUN_H (gul := gul) env snd code sup nm hc hen (Cls.all_H nm false sup) s0 s1 goal region nex h hok hg hpre hsf w subj
    rs fuel f hw hA hD hO hF hSup hrd hs

/-- **The body of a function at `mono` `&`, EVERY nomm** (`all_lawRUNS_H` toward `%done`, under `sup` `~`, with
no rider). -/
theorem all_lawRUNS_H_done (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds := by
  exact cls_lawRUNS_H_done (gul := gul) env snd code nm hc hen (Cls.all_H nm false none) s0 s1 region nex h hp0 hok hpre w subj fuel
    f hw hO hF hs

/-- **The body of a function at `mono` `&`, EVERY nomm, in the shape of `lawRUNA`** (`all_lawRUN_H` toward
`%done`, under `sup` `~`, with no rider). -/
theorem all_lawRUN_H_doneA (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.ok s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holdsIn w s1 := by
  exact cls_lawRUN_H_done (gul := gul) env snd code nm hc hen (Cls.all_H nm false none) s0 s1 region nex h hok hpre hsf w subj fuel
    f hw hO hF hs

end blurGen

/-! ## The roots at the answers of the reference, under their names -/

/-- `closesPA` at the answers of the reference itself (`CallAns.ref`, `RunRef.lean`): the statement as it
was before the answers were a parameter, which `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read. -/
theorem closesP (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    {sf : Bool} {sup : Option Nomm} {nm : Nomm} (h : Cls (gul := gul) env snd code false sf sup nm) :
    Law (gul := gul) (Ents (PieceE env.need)) (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm :=
  LawA.ref (gul := gul) (closesPA env snd code hc hen hsr h)

/-- `closes_HA` at the answers of the reference itself (`CallAns.ref`, `RunRef.lean`): the statement as it
was before the answers were a parameter, which `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read. -/
theorem closes_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {E : GenSf TM → Req → Prop} (hE : EntClass E) {m sf : Bool}
    {sup : Option Nomm} {nm : Nomm} (h : Cls (gul := gul) env snd code m sf sup nm) :
    m = true → Law (gul := gul) (Ents E) SoftNone (runH env snd sup nm) env code sup nm :=
  fun hm => LawA.ref (gul := gul) (closes_HA env snd code hc hen hE h hm)

/-- `cls_lawRUNSP_doneA` at the answers of the reference itself (`CallAns.ref`, `RunRef.lean`): the statement as it
was before the answers were a parameter, which `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read. -/
theorem cls_lawRUNSP_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAt (gul := gul) w.O code env.need fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommF libT gul code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUNS (gul := gul) w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds :=
  by
  obtain ⟨f', he⟩ := cls_lawRUNSP_doneA (gul := gul) (ans := CallAns.ref code gul) env snd code nm hc hen hsr hcl s0 s1
    region nex h hok hpre w subj fuel f hw (OracleAtA.ofRef hO) hF (by rw [nommA_ref]; exact hs)
  refine ⟨f', ?_⟩
  unfold eqRUNSA at he
  rw [nommA_ref] at he
  exact he

/-- `all_lawRUN_H_doneA` at the answers of the reference itself (`CallAns.ref`, `RunRef.lean`): the statement as it
was before the answers were a parameter, which `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read. -/
theorem all_lawRUN_H_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.ok s0 [] = true)
    (hO : OracleAt (gul := gul) w.O code env.need fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommF libT gul code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUN (gul := gul) w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holdsIn w s1 :=
  by
  obtain ⟨f', he⟩ := all_lawRUN_H_doneA (gul := gul) (ans := CallAns.ref code gul) env snd code nm hc hen s0 s1
    region nex h hok hpre hsf w subj fuel f hw (OracleAtA.ofRef hO) hF (by rw [nommA_ref]; exact hs)
  refine ⟨f', ?_⟩
  unfold eqRUNA at he
  rw [nommA_ref] at he
  exact he

end Formalization.SkaModel.RunSpec
