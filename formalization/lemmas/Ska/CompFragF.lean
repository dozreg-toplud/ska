import lemmas.Ska.CompSevenB

/-!
# The fragment closed under `[7 p q]`: `FragI`

README Gaps 12.21.  `FragE` (`CompBondCall.lean`) with `[7 p q]` where `p`,
`q` or both call, in every `Annot` form, and the other parents of `FragE`
taking the new nomms as parts.

## The raw blocks

`tools/hoon/calldump3.hoon` (whole-subject version, subject unknown, before
`+optimize`), checked against `finishLUC` by the `#guard`s below.  The nomm
is the one the analysis gives (`%nomm` in the dump).

`[8 [2 [0 3] [0 2]] [4 [0 2]]]` (`%e8a`, the nomm `[7 [[2 [0 3] [0 2]] [0 1]]
[4 [0 2]]]`, subject `[[4 0 1] 5]`, product `7`): `0: v0 -> cel, hed -> v5,
tal -> v4, hop 4`; `4: nok v4 v5 -> v3, hop 3`; `3: mov v3 v2, hop 1`; `1: inc
v2 v1, don v1` (the body `[4 [0 2]]` asks only the head of the pushed pair,
so `[0 1]` asks nothing).  `[8 [0 3] [2 [0 2] [0 6]]]` (`%e8b`, `[7 [[0 3]
[0 1]] [2 [0 2] [0 6]]]`, product `6`): `0: v0 -> cel, hed -> v4, tal -> v3,
hop 3`; `3: nok v3 v4 -> v2`; `2: mov v2 v1`; `1: don v1`.

`[9 2 [0 1]]` (`%e9a`, `[7 [0 1] [2 [0 1] [0 2]]]`, subject `[[4 0 3] 5]`,
product `6`): `0: v0 -> v5, cel, hed -> v4, hop 4`; `4: mov v5 v3, hop 3`;
`3: nok v3 v4 -> v2`; `2`; `1`.  `[9 2 [2 [0 3] [0 2]]]` (`%e9b`, both parts
call, subject `[[1 [4 0 3] 5] 7]`, product `6`): `0: v0 -> cel, hed -> va,
tal -> v9, hop 6`; `6: nok v9 va -> v6, hop 5` (the core's call); `5: mov v6
v5, cel v5, hed v5 v8, mov v8 v4, hop 4`; `4: mov v5 v3, hop 3`; `3: nok v3
v4 -> v2` (the arm's call); `2`; `1`.

`[7 [7 [0 1] [2 [0 3] [0 2]]] [4 [0 1]]]` (`%s7n`, product `7`) has the
blocks of `[7 [2 [0 3] [0 2]] [4 [0 1]]]`.  `[[0 1] [7 [0 1] [2 [0 3] [0
2]]]]` (`%s7t`, a `[7 p q]` that calls as the tail of a cons, product
`[[[4 0 1] 5] 6]`): `0: v0 -> cel, hed -> v6, tal -> v5, hop 5`; `5: nok v5
v6 -> v4`; `4: mov v4 v3`; `3: mov v0 v2` (the head's bond, behind the
tail's call); `2: con v2 v3 -> v1`; `1: don v1`.

`[7 [0 3] [[2 [0 3] [0 2]] [0 1]]]` (`%s7f`, subject `[0 [[4 0 1] 5]]`,
product `[6 [4 0 1] 5]`): `q`'s result has the bond of `+past` behind its
head's call; `0: v0 -> cel, tal -> v8, mov v8 v9, cel v9, hed -> v6, tal ->
v5, hop 5` (`[0 3]` then the head call's parts); `5: nok v5 v6 -> v4`; `4: mov
v4 v2`; `3: v0 -> ve, cel, tal -> vf, mov vf v3, hop 2` (the bond block,
filled by `[0 3]`'s front ops from the subject); `2: con v2 v3 -> v1`; `1`.
`[7 [2 [0 3] [0 2]] [[2 [0 3] [0 2]] [0 1]]]` (`%s7g`, subject `[[1 [[4 0 1]
5]] 0]`): `9: nok vc vd -> v7` (`p`'s call); `8: v7 -> v8, cel, hed -> v6,
tal -> v5` (`q`'s head call's parts); `5: nok v5 v6 -> v4`; `4: mov v4 v2`;
`3: mov v7 v3` (the bond block, `p`'s `+kern` from its product); `2: con`;
`1`.

The gate call `[8 [9 2 [0 2]] [9 2 [10 [6 [0 7]] [0 2]]]]` (`%gat`, subject
`[[[0 1] 5 0] 7]`, product `[[0 1] 7 0]`, the nomm `[7 [[7 [0 2] [2 [0 1] [0
2]]] [0 1]] [7 [10 [6 [0 7]] [0 2]] [2 [0 1] [0 2]]]]`): `0: v0 -> vk, cel,
hed -> vj, cel, hed -> vi, hop b` (the first gate and its battery); `b: mov vj
vh`; `a: nok vh vi -> v9` (the first call); `9: v9 -> cel, hed -> v4, tal ->
cel, hed -> va, tal -> v8` (the battery and the context of its product, kept
for the edit); `8: v0 -> cel, tal -> v7` (the new sample `[0 7]`); `5: con v7
v8 -> v6, con v4 v6 -> v5` (the edited core); `4: mov v5 v3`; `3: nok v3 v4
-> v2` (the arm's call); `2`; `1`.

An inlined `[2 [0 1] [1 [2 [0 3] [0 2]]]]` (`%inl`) is compiled as a direct
call of the bell `[[%.n 0] [2 [0 3] [0 2]]]` (out of scope), not as `[7 p q]`.

## The fragment

`FragI t nm`: `t = true` when `nm` meets `EntNew` (it may be the tail of a
cons behind a head under the bond goal).  `[7 p q]` asks `NoEntF q` (`q`'s
run returns a need without entries) and is in the fragment when `p` is
(`sevenPU`, `sevenPF`, `EntNew` when `p` has it), when `p` is `[0 axe]` or
`[1 k]` and `q` is (`sevenJ`, `EntNew` from `q`'s), or when `p` is any
call-free nomm of `FragU` and `q` is in the fragment (`sevenU`, no `EntNew`).
When `q`'s result may have entries, `p` must run under them (`LOKC`,
`CompSevenL.lean`): `[0 axe]` with `1 ≤ axe` and any `q` of the fragment
(`sevenL0`), the indirect call with call-free parts and any `q` of the
fragment (`sevenLI`) or call-free `q` (`sevenLIU`).  A `[7 p q]` is the head of
a cons whose tail calls (`consS7`, `CompSevenB.lean`) when `p` is `[0 axe]` or
an indirect call with call-free parts (`HeadP`) and `q` a head of `FragB` or
such a call (`HeadQ`).

* `FragI`, `fragI_hinted`, `fragI_not_pure`, `bareLitQ_fragI`, `FragUF`,
  `fragUE_fragUF`.
* `uokc_entNew_of_fragI`, `uokc_of_fragUF`, `finishLUC_contractUF`.
* Examples with both halves: `seven_exampleA` (`[7 [2 [0 3] [0 2]] [4 [0
  1]]]`), `seven_exampleB` (`[7 [[0 1] [0 1]] [2 [0 3] [0 2]]]`),
  `eight_exampleA` (`%e8a`), `eight_exampleB` (`%e8b`), `nine_exampleA`
  (`%e9a`), `nine_exampleB` (`%e9b`), `seven_exampleN` (`%s7n`),
  `seven_exampleT` (`%s7t`), `sevenL_exampleF` (`%s7f`), `sevenL_exampleG`
  (`%s7g`), `consS7_exampleC` (`%s7c`), `consS7_exampleH` (`%h7c`),
  `gate_example` (`%gat`, the gate call `[8 [9 2 [0 2]] [9 2 [10 [6 [0 7]]
  [0 2]]]]`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-! ## The raw blocks -/

-- `%e8a`
#guard monoOutC envR (Nomm.n7 (Nomm.cons (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 1))
    (Nomm.n4 (Nomm.n0 2))) 6 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 6, Pole.cel 6, Pole.hed 6 8, Pole.mov 8 5, Pole.tal 6 7, Pole.mov 7 4] (hp 4)),
    (1, bk [Pole.inc 2 1] (Termin.don 1)),
    (2, none),
    (3, bk [Pole.mov 3 2] (hp 1)),
    (4, bk [Pole.nok 4 5 3] (hp 3)),
    (5, none)])

-- `%e8b`
#guard monoOutC envR (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 2) (Nomm.n0 6) Option.none)) 5 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 5, Pole.cel 5, Pole.hed 5 7, Pole.mov 7 4, Pole.tal 5 6, Pole.mov 6 3] (hp 3)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.mov 2 1] (hp 1)),
    (3, bk [Pole.nok 3 4 2] (hp 2)),
    (4, none)])

-- `%e9a`
#guard monoOutC envR (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 2) Option.none)) 6 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 5, Pole.cel 5, Pole.hed 5 7, Pole.mov 7 4] (hp 4)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.mov 2 1] (hp 1)),
    (3, bk [Pole.nok 3 4 2] (hp 2)),
    (4, bk [Pole.mov 5 3] (hp 3)),
    (5, none)])

-- `%e9b`
#guard monoOutC envR (Nomm.n7 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none)
    (Nomm.n2 (Nomm.n0 1) (Nomm.n0 2) Option.none)) 8 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 11, Pole.cel 11, Pole.hed 11 13, Pole.mov 13 10, Pole.tal 11 12,
      Pole.mov 12 9] (hp 6)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.mov 2 1] (hp 1)),
    (3, bk [Pole.nok 3 4 2] (hp 2)),
    (4, bk [Pole.mov 5 3] (hp 3)),
    (5, bk [Pole.mov 6 5, Pole.cel 5, Pole.hed 5 8, Pole.mov 8 4] (hp 4)),
    (6, bk [Pole.nok 9 10 6] (hp 5)),
    (7, none)])

-- `%s7n`
#guard monoOutC envR (Nomm.n7 (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none))
    (Nomm.n4 (Nomm.n0 1))) 5 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 6, Pole.cel 6, Pole.hed 6 8, Pole.mov 8 5, Pole.tal 6 7, Pole.mov 7 4] (hp 3)),
    (1, bk [Pole.inc 2 1] (Termin.don 1)),
    (2, bk [Pole.mov 3 2] (hp 1)),
    (3, bk [Pole.nok 4 5 3] (hp 2)),
    (4, none)])

-- `%s7t`
#guard monoOutC envR (Nomm.cons (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none))) 7 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 7, Pole.cel 7, Pole.hed 7 9, Pole.mov 9 6, Pole.tal 7 8, Pole.mov 8 5] (hp 5)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.con 2 3 1] (hp 1)),
    (3, bk [Pole.mov 0 2] (hp 2)),
    (4, bk [Pole.mov 4 3] (hp 3)),
    (5, bk [Pole.nok 5 6 4] (hp 4)),
    (6, none)])

-- `%s7f`
#guard monoOutC envR (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 1))) 7 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 7, Pole.cel 7, Pole.tal 7 8, Pole.mov 8 9, Pole.cel 9, Pole.hed 9 11,
      Pole.mov 11 6, Pole.tal 9 10, Pole.mov 10 5] (hp 5)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.con 2 3 1] (hp 1)),
    (3, bk [Pole.mov 0 14, Pole.cel 14, Pole.tal 14 15, Pole.mov 15 3] (hp 2)),
    (4, bk [Pole.mov 4 2] (hp 3)),
    (5, bk [Pole.nok 5 6 4] (hp 4)),
    (6, none)])

-- `%s7g`
#guard monoOutC envR (Nomm.n7 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none)
    (Nomm.cons (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 1))) 11 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 14, Pole.cel 14, Pole.hed 14 16, Pole.mov 16 13, Pole.tal 14 15,
      Pole.mov 15 12] (hp 9)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.con 2 3 1] (hp 1)),
    (3, bk [Pole.mov 7 3] (hp 2)),
    (4, bk [Pole.mov 4 2] (hp 3)),
    (5, bk [Pole.nok 5 6 4] (hp 4)),
    (6, none),
    (7, none),
    (8, bk [Pole.mov 7 8, Pole.cel 8, Pole.hed 8 10, Pole.mov 10 6, Pole.tal 8 9, Pole.mov 9 5] (hp 5)),
    (9, bk [Pole.nok 12 13 7] (hp 8)),
    (10, none)])

-- `%gat`
#guard monoOutC envR (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 2) Option.none)) (Nomm.n0 1))
    (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 2) Option.none))) 13 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 20, Pole.cel 20, Pole.hed 20 22, Pole.mov 22 19, Pole.cel 19,
      Pole.hed 19 24, Pole.mov 24 18] (hp 11)),
    (1, bk [] (Termin.don 1)),
    (2, bk [Pole.mov 2 1] (hp 1)),
    (3, bk [Pole.nok 3 4 2] (hp 2)),
    (4, bk [Pole.mov 5 3] (hp 3)),
    (5, bk [Pole.con 7 8 6, Pole.con 4 6 5] (hp 4)),
    (6, none),
    (7, none),
    (8, bk [Pole.mov 0 26, Pole.cel 26, Pole.tal 26 27, Pole.mov 27 7] (hp 5)),
    (9, bk [Pole.mov 9 11, Pole.cel 11, Pole.hed 11 16, Pole.mov 16 4, Pole.tal 11 12, Pole.mov 12 13, Pole.cel 13,
      Pole.hed 13 15, Pole.mov 15 10, Pole.tal 13 14, Pole.mov 14 8] (hp 8)),
    (10, bk [Pole.nok 17 18 9] (hp 9)),
    (11, bk [Pole.mov 19 17] (hp 10)),
    (12, none)])

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The fragment -/

/-- **The nomms that call, closed under `[7 p q]`**; `t = true` when the
nomm meets `EntNew`. -/
inductive FragI : Bool → Nomm → Prop
  | e {nm : Nomm} : FragE (S := S) nm → FragI true nm
  | weak {nm : Nomm} : FragI true nm → FragI false nm
  | indS {t : Bool} {p q : Nomm} : FragI t p → FragU (S := S) q → bareLitQ q = false →
      FragI true (Nomm.n2 p q Option.none)
  | indF {t : Bool} {p q : Nomm} : FragU (S := S) p → FragI t q → FragI true (Nomm.n2 p q Option.none)
  | indSF {t t' : Bool} {p q : Nomm} : FragI t p → FragI t' q → FragI true (Nomm.n2 p q Option.none)
  | consH {t : Bool} {p d : Nomm} : FragI t p → FragU (S := S) d → FragI true (Nomm.cons p d)
  | consT {p d : Nomm} : FragB (S := S) p → FragI true d → FragI true (Nomm.cons p d)
  | consI {b c d : Nomm} : FragU (S := S) b → FragU (S := S) c → bareLitQ c = false → FragI true d →
      FragI true (Nomm.cons (Nomm.n2 b c Option.none) d)
  | sevenPU {t : Bool} {p q : Nomm} : FragI t p → FragU (S := S) q → NoEntF q → FragI t (Nomm.n7 p q)
  | sevenPF {t t' : Bool} {p q : Nomm} : FragI t p → FragI t' q → NoEntF q → FragI t (Nomm.n7 p q)
  | sevenJ {p q : Nomm} : JNewQ p → FragI true q → NoEntF q → FragI true (Nomm.n7 p q)
  | sevenU {t : Bool} {p q : Nomm} : FragU (S := S) p → FragI t q → NoEntF q → FragI false (Nomm.n7 p q)
  | sevenL0 {t : Bool} {axe : Nat} {q : Nomm} : 1 ≤ axe → FragI t q → FragI t (Nomm.n7 (Nomm.n0 axe) q)
  | sevenLI {t : Bool} {b c q : Nomm} : FragU (S := S) b → FragU (S := S) c → bareLitQ c = false → FragI t q →
      FragI t (Nomm.n7 (Nomm.n2 b c Option.none) q)
  | sevenLIU {b c q : Nomm} : FragU (S := S) b → FragU (S := S) c → bareLitQ c = false → FragU (S := S) q →
      FragI false (Nomm.n7 (Nomm.n2 b c Option.none) q)
  | consS7 {p q d : Nomm} : HeadP (S := S) p → HeadQ (S := S) q →
      ((Nomm.n7 p q).pure = true → FragU (S := S) (Nomm.n7 p q)) → FragI true d → FragI true (Nomm.cons (Nomm.n7 p q) d)

/-! ## The joint induction -/

/-! ## Examples -/

end Comp
end SkaModel
end Formalization
