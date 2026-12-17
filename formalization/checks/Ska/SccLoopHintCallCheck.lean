import lemmas.Ska.SccLoopHintRegCheck
import checks.Ska.SccLoopHintCallData
import checks.Ska.SccLoopHintMutualData

/-! # The three forms of `%2` at a NON-EMPTY soft map, in the REGISTERED corpus (track X11, TEST ONLY)

Tracks K47, K48, K49 (2026-12-05) executed the soft `+run` on built inputs at the three forms of
`%2` that the class was about to take (the memo-keyed call, the indirect call, a direct call whose
`p` is not `[%0 1]`), at a non-empty soft map, in SCRATCH runs only; the committed sets held none
of them (K47 A.1).  Here they are the set `call` of `tools/hoon/regcorpus.py` (`CALL_CASES`: K47's
`z1`..`z5`, `z8`, `z9` as `p1`..`p5`, `p8`, `p9`; K48's `y1`, `y2`, `y6`, `y4b`, `y5b`, `y3`, `y3b`,
`y3c`, `y10`, `y11` as `q1`, `q2`, `q6`, `q4b`, `q5b`, `q3`, `q3b`, `q3c`, `q10`, `q11`; K49's `w1`,
`w3` as `t1`, `t3`; and track X11's aim 2, the cases nobody had executed at a non-empty soft map:
`s1`..`s4` a `%12`, `h1`..`h3` a kept atom hint, `e1` a raw edit at axis 0, `d3`, `d1` a dropped
memo-keyed call, `f1`, `f2` a CELL memo key; and track K50's scratch `v5`, `v6` (a dropped keyed
call) as `dr5`, `dr6`, `s1`..`s4` (a `%12`) as `sc1`..`sc4`), run by `sccreal.py OUT --hint --one --reg call`, dump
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
      | some (_, some _, _) => (some 1, false)
      | some (b, Option.none, a) =>
        let sof := match env.need b with
          | some bn => env.sof a p q b bn && (tail || !env.pure b)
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

/-- the memo keys of the nomm that are CELLS (`~>  %memo.[a b]`; `~+` gives an atom) -/
def keyCells : Nomm → Nat
  | Nomm.n2 p q info => (match info with | some (_, some (Noun.cell _ _), _) => 1 | _ => 0) + keyCells p + keyCells q
  | Nomm.cons p q => keyCells p + keyCells q
  | Nomm.n3 p => keyCells p
  | Nomm.n4 p => keyCells p
  | Nomm.n5 p q => keyCells p + keyCells q
  | Nomm.n6 p q r => keyCells p + keyCells q + keyCells r
  | Nomm.n7 p q => keyCells p + keyCells q
  | Nomm.n10 _ v q => keyCells v + keyCells q
  | Nomm.n11s _ q _ => keyCells q
  | Nomm.n11d _ h q _ => keyCells h + keyCells q
  | Nomm.n12 p q => keyCells p + keyCells q
  | Nomm.mean p _ q _ _ => keyCells p + keyCells q
  | _ => 0

/-- a memo-keyed call of the record was DROPPED by `+run` (line 3966): fewer `%cam`/`%csm` ops in
the compiler's blocks than memo-keyed `%2` nodes in the nomm -/
def dropped (g : RegRec) : Bool := memoOps g.d < ((forms g).filter fun (x, _, _) => x % 10 == 1).length

/-- the records where a form `f` (`f % 10`, any position) occurs at a non-empty soft map with the
call's own `sof` `o` (`none`: either), and the dump's soft map is not empty: `(index, case)` -/
def formAt (f : Nat) (pos : Option Bool) (o : Option Bool) : List (Nat × String) :=
  (regs.zipIdx.filter fun (g, _) => !g.d.soft.isEmpty && (forms g).any fun (x, s, own) =>
      x % 10 == f && s && (pos.all fun t => (x ≥ 10) == t) && (o.all fun t => own == t)).map
    fun (g, i) => (i, g.d.cs)

/-! ## The guards (425 `%done` compiles: the 37 cases and the sweep `k0`..`k97`; 181 with a soft
entry, 73 ringed) -/

#guard regs.length = 425
#guard tab.length = HintCallData.codes.length
#guard regs.all ringFlagOk
#guard (regs.filter fun g => !(softBells g.d).isEmpty).length = 173  -- track RL (2026-12-17): 181 before the cape check (`+cell-sound` in the soft test of `%2`)
#guard (regs.filter ringed).length = 73
#guard regs.all fun g => oneConjG (envG g) snd g.d == [true, true, true, true, true, true, true, true]
#guard regs.all fun g => finOkG (envG g) snd g.d == 0

/-! ## Pinned: where each form occurs at a NON-EMPTY soft map (`walk`'s lower bound, and the dump's
soft map not empty)

A memo-keyed `%2`: 45 records (35 not in the position of the goal of the whole, among them `p2`,
the repair's regression test, at record 6; 10 as THE LAST CALL under `%done`, K49's `t1`, `t3` at
87 88 93 94 and their sweep copies).  An indirect `%2`: 6 (`p3`, `p4`).  A direct `%2` with `p` not
`[%0 1]`: soft itself (`sof` `&`) at 4 (`p9`), not soft (`sof` `|`) at 8 (`q10`, `q11`).  No indirect
or direct form of these stands in the position of the goal of the whole at a non-empty soft map. -/

#guard formAt 1 (some false) Option.none = [(1, "p1"), (6, "p2"), (34, "q1"), (39, "q2"), (44, "q6"),
  (49, "q4b"), (55, "q5b"), (129, "d1"), (138, "dr6"), (139, "dr6"), (159, "f1"), (163, "f2"), (168, "k0"),
  (180, "k5"), (197, "k11"), (210, "k15"), (211, "k15"), (213, "k16"), (219, "k17"), (224, "k19"), (240, "k25"),
  (251, "k28"), (257, "k32"), (274, "k38"), (276, "k39"), (286, "k44"), (288, "k45"), (302, "k52"), (314, "k57"),
  (339, "k67"), (341, "k68"), (366, "k80"), (375, "k83"), (379, "k84"), (417, "k96")]
#guard formAt 1 (some true) Option.none = [(87, "t1"), (88, "t1"), (93, "t3"), (94, "t3"), (176, "k2"),
  (305, "k53"), (326, "k62"), (327, "k62"), (401, "k90"), (402, "k90")]
#guard formAt 0 Option.none Option.none = [(10, "p3"), (14, "p4"), (226, "k21"), (388, "k86"), (392, "k87"),
  (394, "k89")]
#guard formAt 2 Option.none (some true) = [(28, "p9"), (205, "k13"), (311, "k56"), (329, "k63")]
#guard formAt 2 Option.none (some false) = [(75, "q10"), (79, "q11"), (170, "k1"), (228, "k23"), (295, "k47"),
  (298, "k50"), (415, "k95"), (421, "k97")]
#guard formAt 0 (some true) Option.none = []
#guard formAt 2 (some true) Option.none = []

/-! ## The cases nobody had executed (track X11 aim 2, with track K50's scratch inputs), pinned

* (a) a `%12` (`.^`) at a non-empty soft map: 25 records: X11's `s2` (the test), `s3`, `s4` (arguments
  of the soft call) and K50's `sc1`..`sc4` (the test, an argument, the last node under `%done`, a
  cons); `s1` (the scry in the argument `k.s` whole) makes no soft entry.
* (b) a `%11` with an atom tag that `+run` keeps (`hintStatic`: `%bout`, `%xray`) at a non-empty soft
  map: 6 records, the test (`h1`) and an argument (`h2`); `h3` puts the soft call BENEATH a kept
  `%bout` that stands in the position of the goal of the whole (the soft entry is made inside it).
* (d) a `%10` at axis 0 reaches `+run` NOWHERE: `+fol-loop` (line 2671, `?:  =(0 a.fol)  [[0+0 dunno
  |] gen]`) makes the raw `[10 [0 [1 5]] [0 1]]` of `e1` a `[%0 0]`.
* (e) a memo-keyed call that `+run` DROPS before it reads the key (line 3966: a pure callee, the
  product unused; the compiler emits no `%cam`/`%csm`, `dropped`): at an EMPTY soft map `d3`, K50's
  `v5` (`dr5`) and sweep copies; at a NON-EMPTY soft map `d1`, K50's `v6` (`dr6`) and sweep copies.
  Green since `envR` reads `cod` from the code table (track X11; it was `[false]`, `2` here).
* (f) a memo key that is a CELL (`~>  %memo.[1 2]`; `~+` gives an atom, hoon.hoon line 8575
  `[%sggr [%memo %rock %$ p.gen] q.gen]`): `f1` (an argument of the soft call), `f2` (the test), at a
  non-empty soft map, compiled to one `%csm` each (line 4017/4018, the whole subject, line 3985). -/

#guard formAt 3 Option.none Option.none = [(100, "s2"), (104, "s3"), (108, "s4"), (141, "sc1"), (145, "sc2"),
  (151, "sc3"), (152, "sc3"), (156, "sc4"), (157, "sc4"), (201, "k12"), (227, "k22"), (248, "k27"), (249, "k27"),
  (291, "k46"), (292, "k46"), (297, "k49"), (307, "k55"), (318, "k60"), (337, "k66"), (345, "k69"), (347, "k71"),
  (352, "k74"), (356, "k77"), (404, "k91"), (409, "k93")]
#guard formAt 4 Option.none Option.none = [(112, "h1"), (116, "h2"), (223, "k18"), (252, "k29"), (264, "k35"),
  (268, "k36")]
#guard (regs.zipIdx.filter fun (g, _) => !g.d.soft.isEmpty && (forms g).any fun (x, _, _) => x == 14).map
  (fun (g, i) => (i, g.d.cs)) = [(120, "h3"), (355, "k76"), (361, "k79")]
#guard regs.all fun g => (forms g).all fun (x, _, _) => x % 10 != 5
#guard (regs.filter fun g => g.d.cs == "e1").length = 4
#guard (regs.zipIdx.filter fun (g, _) => dropped g && g.d.soft.isEmpty).map (fun (g, i) => (i, g.d.cs)) =
  [(128, "d3"), (134, "dr5"), (177, "k3"), (190, "k7")]
#guard (regs.zipIdx.filter fun (g, _) => dropped g && !g.d.soft.isEmpty &&
    (forms g).any fun (x, s, _) => x % 10 == 1 && s).map (fun (g, i) => (i, g.d.cs)) =
  [(129, "d1"), (138, "dr6"), (139, "dr6"), (210, "k15"), (211, "k15"), (213, "k16"), (251, "k28"), (288, "k45")]
#guard (regs.zipIdx.filter fun (g, _) => !g.d.soft.isEmpty && match decode g.d with
    | some d => keyCells d.nm > 0 && memoOps g.d > 0 && (forms g).any fun (x, s, _) => x % 10 == 1 && s
    | Option.none => false).map (fun (g, i) => (i, g.d.cs)) =
  [(159, "f1"), (163, "f2"), (224, "k19"), (286, "k44"), (375, "k83"), (379, "k84")]

/-! ## The set `mutual` (track X11 aim 4): two members that call each other, poked member by member

`regcorpus.py` `MUTUAL_CASES`: a core `c` (`=>  +`, so its bells do not depend on the case) of two
arms `ev`, `od` that call each other (the two-bell SCC of `tools/hoon/hitscc.hoon`), poked through
`ev` (`mu1`) and through `od` (`mu2`); `mu3`, `mu4` the same with a cell argument that `ev` takes
apart and `od` passes the atom `5` for.  Dump `tools/hoon/regmutualhintdump.txt`, data
`SccLoopHintMutualData.lean` (MANIFEST `hintmutualdata`).  The registered driver empties the caches
before each case, so the second member's poke compiles the SCC again (a miss); the HIT is
`hitscc.hoon`'s and makes no `%done` record. -/

def tabU : List (Noun × Nomm × Bool) := tabOf HintMutualData.codes
def sndU : Nomm → NeedOrd → Bool := sndOf tabU
def regsU : List RegRec := HintMutualData.regs
def envU (g : RegRec) : DoneRec → Dec → CallEnv := envR tabU (some (ringsOf g))

/-- the records of a member of a multi-bell SCC: `(index, case, bell mug)` -/
def multiU : List (Nat × String × Nat) :=
  (regsU.zipIdx.filter fun (g, _) => g.d.mem.length ≥ 2).map fun (g, i) => (i, g.d.cs, g.d.b)

/-! 59 `%done` compiles (the 4 cases and the sweep `k0`..`k11`), no soft entry (`mu3`, `mu4` make
none), no ring.  The two members of each core (bells 2124530805 and 1993201241 of `mu1`/`mu2`'s
core, 2116618082 and 1644499529 of `mu3`/`mu4`'s) are compiled as members of their two-bell SCC by
EACH case, whichever member it pokes, and again by the sweep: 26 member records. -/

#guard regsU.length = 59
#guard tabU.length = HintMutualData.codes.length
#guard regsU.all ringFlagOk
#guard (regsU.filter fun g => !(softBells g.d).isEmpty).length = 0
#guard regsU.all fun g => oneConjG (envU g) sndU g.d == [true, true, true, true, true, true, true, true]
#guard regsU.all fun g => finOkG (envU g) sndU g.d == 0
#guard multiU.length = 26
#guard (multiU.filter fun (_, c, _) => c.startsWith "mu").map (fun (i, c, b) => (i, c, b)) =
  [(1, "mu1", 2124530805), (2, "mu1", 1993201241), (5, "mu2", 2124530805), (6, "mu2", 1993201241),
   (9, "mu3", 2116618082), (10, "mu3", 1644499529), (13, "mu4", 2116618082), (14, "mu4", 1644499529)]
#guard multiU.all fun (_, _, b) => b == 2124530805 || b == 1993201241 || b == 2116618082 || b == 1644499529

end Formalization.SkaModel.SccLoop.HintCallCheck
