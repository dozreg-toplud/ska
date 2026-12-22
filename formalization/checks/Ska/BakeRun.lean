import lemmas.Ska.CompDirect
import lemmas.Ska.BakeNeed

/-! # Running a straight against `+mink` on subjects of its bell (track B1, 2026-12-07, TEST ONLY)

The harness of `checks/Glue/BakeTabCheck.lean` and `checks/Ska/BakeDoneCheck.lean`: the two halves of
`BellContract` (`Ska/Contract.lean`) read as one comparison.  A subject of the bell is the sock's data
with every unknown part replaced by a fill (`fillC`: it fits the sock); the straight is entered with
`split s.need` of it (`execEntry`, the interpreter model) and compared with `minkF` on the bell's
formula.  A direct call of a bell `b` is answered by `minkF` on `b.fol` at the subject rebuilt from
`b`'s sock and the argument values (`unsplit`, checked to `split` back to them), an indirect call by
`minkF`: the oracle `+mink` is, so `OracleFwd` / `OracleBwd` hold of it where it answers.  Where it
cannot rebuild a subject or `minkF` runs out of fuel, the run is marked (code `5`) and not counted.

Codes per run: `0` both answer and agree (a product: the same noun; a crash: both crash), `1` `+mink`
answers and the code does not, `2` the code answers and `+mink` does not (fuel), `3` both answer and
DISAGREE, `4` neither, `5` a call the oracle could not answer, `6` `split` fails (the contract asks
nothing). -/

namespace Formalization.SkaModel.BakeRun

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- The sock's data with every unknown part replaced by `f`: a noun that fits the sock. -/
def fillC : Cape → Noun → Noun → Noun
  | Cape.yes, d, _ => d
  | Cape.no, _, f => f
  | Cape.cell h t, Noun.cell dh dt, f => C (fillC h dh f) (fillC t dt f)
  | Cape.cell _ _, Noun.atom _, f => f

/-- The same, with the cells the straight's need asks for built in the unknown parts (so that its
`split` answers). -/
def fillN : NeedOrd → Cape → Noun → Noun → Noun
  | _, Cape.yes, d, _ => d
  | NeedOrd.pair p q, Cape.no, _, f | NeedOrd.both p q, Cape.no, _, f =>
    C (fillN p Cape.no (A 0) f) (fillN q Cape.no (A 0) f)
  | _, Cape.no, _, f => f
  | NeedOrd.pair p q, Cape.cell h t, Noun.cell dh dt, f | NeedOrd.both p q, Cape.cell h t, Noun.cell dh dt, f =>
    C (fillN p h dh f) (fillN q t dt f)
  | _, Cape.cell h t, Noun.cell dh dt, f => C (fillC h dh f) (fillC t dt f)
  | _, Cape.cell _ _, Noun.atom _, f => f

/-- A subject from a base noun and argument values, the inverse of `split` (with the rest of the
values). -/
def unsplit : NeedOrd → Noun → List Noun → Option (Noun × List Noun)
  | NeedOrd.none, base, vs => some (base, vs)
  | NeedOrd.this, _, v :: vs => some (v, vs)
  | NeedOrd.this, _, [] => none
  | NeedOrd.pair p q, base, vs =>
    let (bh, bt) := match base with | Noun.cell h t => (h, t) | Noun.atom _ => (A 0, A 0)
    (unsplit p bh vs).bind fun (h, vs1) => (unsplit q bt vs1).map fun (t, vs2) => (C h t, vs2)
  | NeedOrd.both p q, _, v :: vs => some (v, vs.drop (countArgs p + countArgs q))
  | NeedOrd.both _ _, _, [] => none

/-- The fills of the unknown parts. -/
def fills : List Noun := [A 0, A 1, C (A 0) (A 0), C (A 2) (C (A 3) (A 4)), A 1717658988]

def fuel : Nat := 300

/-- `+mink` as the oracle, the callees' needs from `need`; the state turns `true` at a call it
cannot answer. -/
def oracleM (need : Bell → Option NeedOrd) : Oracle Bool :=
  ⟨fun st b m vals t gul =>
    let subj : Option Noun := if m then (match vals with | [v] => some v | _ => none) else
      (need b).bind fun nd => match b.less with
        | Sock.mk c d => (unsplit nd (fillC c d (A 0)) vals).bind fun (x, rest) =>
            if rest.isEmpty && split nd x == some vals then some x else none
        | Sock.void => none
    match subj.bind fun x => minkF libRow gul fuel t x b.fol with
    | some r => some (r, st)
    | none => some (Tone.zero (A 0), true),
   fun st u f gul => match minkF libRow gul fuel [] u f with
    | some r => some (r, st)
    | none => some (Tone.zero (A 0), true)⟩

def toneEq : Tone → Tone → Bool
  | Tone.zero p, Tone.zero q => p == q
  | Tone.one p, Tone.one q => p == q
  | Tone.two _, Tone.two _ => true
  | _, _ => false

/-- One run (the codes of the header). -/
def runOne {Map : Type → Type} [HoonMap Map] (need : Bell → Option NeedOrd) (fol : Noun)
    (s : Straight Map) (x : Noun) : Nat :=
  match split s.need x with
  | none => 6
  | some args =>
    match execEntry libRow (oracleM need) false s args [] (A 0), minkF libRow (A 0) fuel [] x fol with
    | some (_, true), _ => 5
    | some (t, false), some r => if toneEq t r then 0 else 3
    | none, some _ => 1
    | some _, none => 2
    | none, none => 4

/-- The runs of a straight at the fills of its sock: 5 subjects by `fillC`, 5 by `fillN`. -/
def runAll {Map : Type → Type} [HoonMap Map] (need : Bell → Option NeedOrd) (fol : Noun) (cape : Cape)
    (data : Noun) (s : Straight Map) : List Nat :=
  fills.map (fun f => runOne need fol s (fillC cape data f)) ++
    fills.map fun f => runOne need fol s (fillN s.need cape data f)

/-- The formula of a nomm (a call as its `%2`, a hint as its `%11`). -/
def folOf : Nomm → Noun
  | Nomm.cons p q => C (folOf p) (folOf q)
  | Nomm.n0 a => C (A 0) (A a)
  | Nomm.n1 k => C (A 1) k
  | Nomm.n2 p q _ => C (A 2) (C (folOf p) (folOf q))
  | Nomm.n3 p => C (A 3) (folOf p)
  | Nomm.n4 p => C (A 4) (folOf p)
  | Nomm.n5 p q => C (A 5) (C (folOf p) (folOf q))
  | Nomm.n6 c a b => C (A 6) (C (folOf c) (C (folOf a) (folOf b)))
  | Nomm.n7 p q => C (A 7) (C (folOf p) (folOf q))
  | Nomm.n10 a v q => C (A 10) (C (C (A a) (folOf v)) (folOf q))
  | Nomm.n11s t q _ => C (A 11) (C (A t) (folOf q))
  | Nomm.n11d t h q _ => C (A 11) (C (C (A t) (folOf h)) (folOf q))
  | Nomm.n12 p q => C (A 12) (C (folOf p) (folOf q))
  | Nomm.mean p _ q _ _ => C (A 7) (C (folOf p) (folOf q))

/-- What a nomm has that the n-ary parts of `FN15` (`FragXN`, `PlainCallsN`) do not admit: a direct
call (or a `%mean`), a `%6`, a hint, a `%12`. -/
def hasDir : Nomm → Bool
  | Nomm.n2 p q i => i.isSome || hasDir p || hasDir q
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n12 p q | Nomm.n10 _ p q | Nomm.n11d _ p q _ =>
    hasDir p || hasDir q
  | Nomm.n3 p | Nomm.n4 p | Nomm.n11s _ p _ => hasDir p
  | Nomm.n6 c a b => hasDir c || hasDir a || hasDir b
  | Nomm.mean _ _ _ _ _ => true
  | _ => false

/-- `Comp.PlainN` as a test (no `%6`, no direct call, no hint). -/
def plainNB : Nomm → Bool
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n3 p => plainNB p
  | Nomm.n4 p => plainNB p
  | Nomm.n5 p q => plainNB p && plainNB q
  | Nomm.cons p q => plainNB p && plainNB q
  | Nomm.n7 p q => plainNB p && plainNB q
  | Nomm.n10 _ v q => plainNB v && plainNB q
  | Nomm.n2 p q Option.none => plainNB p && plainNB q
  | _ => false

/-- A tally of codes `0 ..< 7`. -/
def tally (l : List Nat) : List Nat := (List.range 7).map fun c => (l.filter (· == c)).length

end Formalization.SkaModel.BakeRun
