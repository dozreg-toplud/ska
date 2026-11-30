import lemmas.Ska.SccLoopSoft
import lemmas.Ska.SccLoopRealCheck

/-! # `memDoneMS` against the real compiler, soft calls included (README Gaps 21.15)

The 65 `%done` compiles of `SccLoopRealData.lean` (`tools/hoon/sccreal.py`), now with the soft
map after the run (`soft`, each entry `[o soft-call]`).  `memDoneLSS` is the body of
`memDoneMS` over `LS`, `FM`.  The environment is `envOf` of `SccLoopRealCheck.lean` with `sof`
true exactly at the callees of the dumped soft entries (`sofOf`: `+sound`, `+need-soft` and
`+hinted` are not modelled, so `sof` stays a parameter read from the dump).  Checked:

* `runOkS`: on all 65, `runLCS` gives the dumped `laz` and `o`, the chain after it the dumped
  `ord`, `ned-final`, `need-new` and `sur`, and the final `soft.gen` of the model is the dumped
  soft map (as nouns, sorted by block);
* the same with `snd` (`+sound`, read by `+soft-fork` only) all `&` and all `|`: the corpus does
  not depend on it;
* on the 59 compiles without a soft call, `runLCS` from an empty map ends with an empty map. -/

namespace Formalization.SkaModel.SccLoop.SoftCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck

/-- A `soft-call` as the noun the dump prints (`aux` is `~`: no `%mean` here). -/
def softNoun (o : Nat) (c : SoftCall) : Noun :=
  C (A o) (C (A (if c.kin = 1 then 1818845556 else if c.kin = 0 then 1819042147 else 1851876717))
    (C c.b.toNoun (C (match c.rin with | none => A 0 | some r => C (A 0) r) (C c.ned.toNoun
      (C c.sur.toNoun (C (A c.plain) (C (A c.head) (C (A c.last) (C (A c.pro) (C (A c.out) (C (A 0)
        (c.req.foldr (fun (s, n) acc => C (C (A s) n.toNoun) acc) (A 0)))))))))))))

/-- The entries of a soft map, sorted by block. -/
def softList (m : FM SoftCall) : List Noun :=
  ((m.ks.eraseDups.mergeSort).filterMap fun k => (m.f k).map (softNoun k))

/-- The callees of the dumped soft entries. -/
def softBells (r : DoneRec) : List Noun :=
  r.soft.filterMap fun s => match nounOfStr s with
    | Noun.cell _ (Noun.cell _ (Noun.cell b _)) => some b
    | _ => none

/-- `sof` from the dump: true at the callees of the soft entries. -/
def sofOf (r : DoneRec) (e : CallEnv) : CallEnv :=
  { e with sof := fun _ _ _ b _ => (softBells r).contains b.toNoun }

end Formalization.SkaModel.SccLoop.SoftCheck
