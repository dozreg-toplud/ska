import lemmas.Ska.SccLoopHintRegCheck
import checks.Ska.SccLoopHintCallData

/-! # The three forms of `%2` at a NON-EMPTY soft map, in the REGISTERED corpus (track X11, TEST ONLY)

Tracks K47, K48, K49 (2026-12-05) executed the soft `+run` on built inputs at the three forms of
`%2` that the class was about to take (the memo-keyed call, the indirect call, a direct call whose
`p` is not `[%0 1]`), at a non-empty soft map, in SCRATCH runs only; the committed sets held none
of them (K47 A.1).  Here they are the set `call` of `tools/hoon/regcorpus.py` (`CALL_CASES`: K47's
`z1`..`z5`, `z8`, `z9` as `p1`..`p5`, `p8`, `p9`; K48's `y1`, `y2`, `y6`, `y4b`, `y5b`, `y3`, `y3b`,
`y3c`, `y10`, `y11` as `q1`, `q2`, `q6`, `q4b`, `q5b`, `q3`, `q3b`, `q3c`, `q10`, `q11`; K49's `w1`,
`w3` as `t1`, `t3`; and track X11's aim 2, the cases nobody had executed at a non-empty soft map:
`s1`..`s4` a `%12`, `h1`..`h3` a kept atom hint, `e1` a raw edit at axis 0), run by `sccreal.py OUT --hint --one --reg call`, dump
`tools/hoon/regcallhintdump.txt`, data `SccLoopHintCallData.lean` (MANIFEST row `hintcalldata`).
`p2` is the regression test of the model's repair (K47's FINDING: the keyed call of `callLS` ran
the plain `+kerf`; K48 made it `kerfS`).

The guards of `SccLoopHintRegCheck.lean` (`oneConjG`, the run from `%done` with the soft map;
`finOkG`, the straight of `finishLFCS2` over the treaps) are asked at every record with the dump's
rings, by the same functions (imported, not copied), and the records where each form occurs at a
non-empty soft map are PINNED (so that the guards cannot go vacuous), by `walk` (track K47's scratch
`walk.inc`, with K49's mark of the position of the goal of the whole). -/

namespace Formalization.SkaModel.SccLoop.HintCallCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.HintRegCheck (tabOf sndOf ringsOf envR finOkG oneConjG ringFlagOk ringed)

/-- The `%2` nodes of the three forms in the model's order of compiling (`runLCS2`: the
continuation first), each `(form, soft map certainly non-empty when the case starts, the call itself
makes a soft entry)`; form `0` the indirect call, `1` a memo key, `2` a direct call with no key that
is not `[%2 [%0 1] [%1 f]]` (track X11 added: `3` a `%12`, `4` a `%11` with an atom tag that `+run`
keeps, `hintStatic`, `5` a `%10` at axis 0), plus `10` when the node stands in the position of the goal of the whole
(`%done`).  The second component is a lower bound: a soft entry was made before (a direct call with
`sof` that is not dropped, a `%mean` whose trap is not sound); the soft map only grows in a run. -/
partial def walk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Bool → Bool → Nomm → List (Nat × Bool × Bool) × Bool
  | sup, tail, soft, Nomm.n2 p q info =>
    let (frm, own) : Option Nat × Bool := match info with
      | Option.none => (some 0, false)
      | some (_, some _) => (some 1, false)
      | some (b, Option.none) =>
        let sof := match env.need b with
          | some bn => env.sof (made p sup) p q b bn && (tail || !env.pure b)
          | Option.none => false
        ((match p, q with | Nomm.n0 1, Nomm.n1 _ => Option.none | _, _ => some 2), sof)
    let s0 := soft || own
    let (l1, s1) := walk env snd sup false s0 q
    let (l2, s2) := walk env snd sup false s1 p
    ((match frm with | some f => [((if tail then f + 10 else f), soft, own)] | Option.none => []) ++ l1 ++ l2, s2)
  | sup, tail, soft, Nomm.n7 p q =>
    let (l1, s1) := walk env snd (some p) tail soft q
    let (l2, s2) := walk env snd sup false s1 p
    (l1 ++ l2, s2)
  | sup, tail, soft, Nomm.n6 p q r =>
    let (l1, s1) := walk env snd sup tail soft r
    let (l2, s2) := walk env snd sup tail s1 q
    let (l3, s3) := walk env snd sup false s2 p
    (l1 ++ l2 ++ l3, s3)
  | sup, _, soft, Nomm.cons p q =>
    let (l1, s1) := walk env snd sup false soft q
    let (l2, s2) := walk env snd sup false s1 p
    (l1 ++ l2, s2)
  | sup, _, soft, Nomm.n5 p q =>
    let (l1, s1) := walk env snd sup false soft q
    let (l2, s2) := walk env snd sup false s1 p
    (l1 ++ l2, s2)
  | sup, tail, soft, Nomm.n12 p q =>
    let (l1, s1) := walk env snd sup false soft q
    let (l2, s2) := walk env snd sup false s1 p
    ([((if tail then 13 else 3), soft, false)] ++ l1 ++ l2, s2)
  | sup, tail, soft, Nomm.n10 a v q =>
    let (l1, s1) := walk env snd sup false soft v
    let (l2, s2) := walk env snd sup false s1 q
    ((if a = 0 then [((if tail then 15 else 5), soft, false)] else []) ++ l1 ++ l2, s2)
  | sup, _, soft, Nomm.n3 p => walk env snd sup false soft p
  | sup, _, soft, Nomm.n4 p => walk env snd sup false soft p
  | sup, tail, soft, Nomm.n11s tag q _ =>
    let (l1, s1) := walk env snd sup (tail && !hintStatic tag) soft q
    ((if hintStatic tag then [((if tail then 14 else 4), soft, false)] else []) ++ l1, s1)
  | sup, tail, soft, Nomm.n11d tag h q _ =>
    let (l1, s1) := walk env snd sup (tail && !hintDynamic tag) soft q
    let (l2, s2) := walk env snd sup false s1 h
    (l1 ++ l2, s2)
  | sup, _, soft, Nomm.mean p b q _ k =>
    let (l1, s1) := walk env snd sup false soft q
    let bn := match meanKonst env b k with | some _ => some NeedOrd.none | Option.none => env.need b
    let own := match bn with | some n => !snd p n | Option.none => false
    let (l2, s2) := walk env snd sup false (s1 || own) p
    (l1 ++ l2, s2)
  | _, _, soft, _ => ([], soft)

def tab : List (Noun × Nomm × Bool) := tabOf HintCallData.codes
def snd : Nomm → NeedOrd → Bool := sndOf tab
def regs : List RegRec := HintCallData.regs
def envG (g : RegRec) : DoneRec → Dec → CallEnv := envR tab (some (ringsOf g))

/-- the forms of the record's nomm (`walk` from `%done`); `[]` when the record does not decode -/
def forms (g : RegRec) : List (Nat × Bool × Bool) :=
  match decode g.d with
  | Option.none => []
  | some d => (walk (envG g g.d d) snd Option.none true false d.nm).1

/-- the memo calls the compiler emitted in the record's blocks: the `%cam` and `%csm` ops of the
dump's `zblocks` (a dropped keyed call leaves none) -/
def memoOps (r : DoneRec) : Nat :=
  r.zblocks.foldl (fun n s => n + ((s.splitOn "[7168355 ").length - 1) + ((s.splitOn "[7172963 ").length - 1)) 0

/-- the records where a form `f` (`f % 10`, any position) occurs at a non-empty soft map with the
call's own `sof` `o` (`none`: either), and the dump's soft map is not empty: `(index, case)` -/
def formAt (f : Nat) (pos : Option Bool) (o : Option Bool) : List (Nat × String) :=
  (regs.zipIdx.filter fun (g, _) => !g.d.soft.isEmpty && (forms g).any fun (x, s, own) =>
      x % 10 == f && s && (pos.all fun t => (x ≥ 10) == t) && (o.all fun t => own == t)).map
    fun (g, i) => (i, g.d.cs)

/-! ## The guards (331 `%done` compiles: the 27 cases and the sweep `k0`..`k74`; 132 with a soft
entry, 55 ringed) -/

#guard regs.length = 331
#guard tab.length = HintCallData.codes.length
#guard regs.all ringFlagOk
#guard (regs.filter fun g => !(softBells g.d).isEmpty).length = 132
#guard (regs.filter ringed).length = 55
#guard regs.all fun g => oneConjG (envG g) snd g.d == [true, true, true, true, true, true, true, true]
#guard regs.all fun g => finOkG (envG g) snd g.d == 0

/-! ## Pinned: where each form occurs at a NON-EMPTY soft map (`walk`'s lower bound, and the dump's
soft map not empty)

A memo-keyed `%2`: 31 records (21 not in the position of the goal of the whole, among them `p2`,
the repair's regression test, at record 6; 10 as THE LAST CALL under `%done`, K49's `t1`, `t3` at
87 88 93 94 and their sweep copies).  An indirect `%2`: 6 (`p3`, `p4`).  A direct `%2` with `p` not
`[%0 1]`: soft itself (`sof` `&`) at 4 (`p9`), not soft (`sof` `|`) at 8 (`q10`, `q11`).  No indirect
or direct form of these stands in the position of the goal of the whole at a non-empty soft map. -/

#guard formAt 1 (some false) Option.none = [(1, "p1"), (6, "p2"), (34, "q1"), (39, "q2"), (44, "q6"),
  (49, "q4b"), (55, "q5b"), (129, "k0"), (140, "k4"), (153, "k8"), (166, "k12"), (185, "k18"), (196, "k23"),
  (212, "k28"), (214, "k29"), (230, "k37"), (238, "k41"), (261, "k50"), (263, "k51"), (285, "k61"), (323, "k73")]
#guard formAt 1 (some true) Option.none = [(87, "t1"), (88, "t1"), (93, "t3"), (94, "t3"), (137, "k2"),
  (233, "k38"), (250, "k46"), (251, "k46"), (311, "k68"), (312, "k68")]
#guard formAt 0 Option.none Option.none = [(10, "p3"), (14, "p4"), (172, "k15"), (298, "k64"), (302, "k65"),
  (304, "k67")]
#guard formAt 2 Option.none (some true) = [(28, "p9"), (161, "k10"), (235, "k40"), (253, "k47")]
#guard formAt 2 Option.none (some false) = [(75, "q10"), (79, "q11"), (131, "k1"), (173, "k16"), (224, "k33"),
  (226, "k35"), (321, "k72"), (327, "k74")]
#guard formAt 0 (some true) Option.none = []
#guard formAt 2 (some true) Option.none = []

/-! ## The cases nobody had executed (track X11 aim 2), pinned the same way

* (a) a `%12` (`.^`) at a non-empty soft map: 9 records, the test (`s2`) and two arguments of the
  soft call (`s3`, `s4`); `s1` (the scry in the argument `k.s` whole) makes no soft entry (records
  96 and its sweep copies hold the `%12` at an empty soft map).
* (b) a `%11` with an atom tag that `+run` keeps (`hintStatic`: `%bout`, `%xray`) at a non-empty soft
  map: 6 records, the test (`h1`) and an argument (`h2`); `h3` puts the soft call BENEATH a kept
  `%bout` that stands in the position of the goal of the whole (the soft entry is made inside it).
* (d) a `%10` at axis 0 reaches `+run` NOWHERE: `+fol-loop` (line 2671, `?:  =(0 a.fol)  [[0+0 dunno
  |] gen]`) makes the raw `[10 [0 [1 5]] [0 1]]` of `e1` a `[%0 0]`.
* (e) a memo-keyed call that `+run` DROPS (a pure callee, the product unused): NOT in the set, the
  guards fail there by the check's environment (`regcorpus.py` `CALL_FAIL_CASES`, track X11's
  report, FINDING 1). -/

#guard formAt 3 Option.none Option.none = [(100, "s2"), (104, "s3"), (108, "s4"), (157, "k9"), (242, "k44"),
  (267, "k52"), (269, "k54"), (275, "k58"), (314, "k69")]
#guard formAt 4 Option.none Option.none = [(112, "h1"), (116, "h2"), (170, "k13"), (191, "k20"), (202, "k25"),
  (206, "k26")]
#guard (regs.zipIdx.filter fun (g, _) => !g.d.soft.isEmpty && (forms g).any fun (x, _, _) => x == 14).map
  (fun (g, i) => (i, g.d.cs)) = [(120, "h3"), (274, "k57"), (280, "k60")]
#guard regs.all fun g => (forms g).all fun (x, _, _) => x % 10 != 5
#guard (regs.filter fun g => g.d.cs == "e1").length = 4

end Formalization.SkaModel.SccLoop.HintCallCheck
