import lemmas.Glue.SoftContractFallsData
import lemmas.Glue.SoftContractPessCheck
import lemmas.Glue.SoftContractFall

/-!
# F1 and F2 of the raw leaf of `softPess`, EXECUTED on the two live falls (track S7)

`Glue/SoftContractFall.lean` reduces the raw leaf of `softPess` at a subject that fails a try of
`+coerce-soft` to F1 (`FallRun`: the run is the oracle's answer to the bell by subject on
`rebuild c.need b.less x`) and F2 (`RebuildMink`: `+mink` computes on the rebuilt subject what it
computes on the subject, fuel for fuel).  Here both are `#guard`ed on the compiler's own pessimized
compiles of `u4-8` (`0x5a2.ae96`, 11 raw blocks) and `u5-41` (`0x4409.0a57`) of
`Glue/SoftContractFallsData.lean` (track S6), the RAW straights (`finT` at the pessimized need, checked
block for block against the compiler in `Glue/SoftContractFallsCheck.lean`), at the subjects `mkSub fill`
of the bell's sock along the pessimized need for the leaves `0`, `1`, `7`:

* the subject fits the sock, the plain need does not split it (a try fails), the pessimized need does;
* F1: the run on its split is exactly the oracle's answer to the bell by subject on THE REBUILT subject
  (a mark under the oracle that answers only that call, nothing under the empty oracle);
* F2: `+mink` on the rebuilt subject and on the subject agree at every fuel `0 .. 12` (it ends at `11`
  resp. `5`, `Glue/SoftContractFallsCheck.lean`).

At `u4-8` `rebuild` is not the identity on the subjects with the leaves `1` and `7` (`fallSame` is false
there: a `%none` leaf of the pessimized need takes the sock's data), and the run calls the bell on the
REBUILT subject: F1 tests the model of `+soft-cons`, not only the shape.  At `u5-41` it is the identity.
The lib is `libRow` (no jets), the trace `[]`, `gul = 0`.  About 2 s. -/

namespace Formalization
namespace SkaModel
namespace SccLoop.PessCheck

open Nock Comp RealData RealCheck

/-- The fall subject `mkSub fill` of the compile `p`, its rebuild and the raw pessimized and plain
straights, if all decode. -/
def fallParts (p : PessData.PessRec) (fill : Noun) :
    Option (Bell × Noun × Noun × Straight (Compiler.TreapMap Hoon.mugF) × Straight (Compiler.TreapMap Hoon.mugF) × Bool) :=
  match decode p.d, bellOf (nounOfStr p.c.bell), ordOf (nounOfStr p.c.np) with
  | some d, some b, some np =>
    match finT p.d d (some (b, np)), finT p.d d none with
    | some c, some c0 =>
      let x := mkSub fill d.cape d.data np
      some (b, x, Glue.rebuild c.need b.less x, c, c0, fitsB d.cape d.data x)
    | _, _ => none
  | _, _, _ => none

/-- F1 and F2 at the fall subject `mkSub fill` of `p`, with `+mink` compared up to `fuel`. -/
def fallModel (p : PessData.PessRec) (fill : Noun) (fuel : Nat) : Bool :=
  match fallParts p fill with
  | some (b, x, y, c, c0, fit) =>
    let O1 : Oracle Unit := ⟨fun st b' m vals _ _ =>
      if b' == b && m && vals == [y] then some (Tone.zero (A 4242), st) else none, fun _ _ _ _ => none⟩
    let O0 : Oracle Unit := ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none⟩
    fit && (SkaModel.split c0.need x).isNone &&
      (match SkaModel.split c.need x with
       | some args =>
         (execEntry libRow O1 () c args [] (A 0)).map Prod.fst == some (Tone.zero (A 4242)) &&
           (execEntry libRow O0 () c args [] (A 0)).isNone
       | none => false) &&
      (List.range (fuel + 1)).all fun n => minkF libRow (A 0) n [] y b.fol == minkF libRow (A 0) n [] x b.fol
  | none => false

/-- Is the rebuilt subject the subject itself? -/
def fallSame (p : PessData.PessRec) (fill : Noun) : Option Bool :=
  (fallParts p fill).map fun (_, x, y, _) => x == y

#guard PessFalls.falls.map (·.d.cs) = ["u4-8", "u5-41"]
#guard PessFalls.falls.all fun p => [A 0, A 1, A 7].all fun f => fallModel p f 12
#guard PessFalls.falls.map (fun p => [A 0, A 1, A 7].map (fallSame p)) =
  [[some true, some false, some false], [some true, some true, some true]]

end SccLoop.PessCheck
end SkaModel
end Formalization
