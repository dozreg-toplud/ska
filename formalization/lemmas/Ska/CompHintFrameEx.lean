import lemmas.Ska.CompHintFrame
import lemmas.Ska.CompHintKeepEx
import lemmas.Ska.CompHintFrameCheck

/-!
# The dumped kept dynamic `stopTag` hints at the top (README Gaps 24.15)

* `d01` `[11 [%spot [1 [1 2] 3]] [0 3]]`, `d02` `[11 [%spot [0 2]] [4 [0 3]]]`,
  `d08` `[11 [%hunk [0 2]] [4 [0 3]]]`, `d23` `[11 [%spot [0 6]] [0 3]]`,
  `m01` `[11 [%mean [1 [1 %leaf 120]]] [4 [0 3]]]`: their nomm and formula
  `#guard`ed equal to the dump's, and their contracts at the top, traces
  included (`contract_d01` and the rest), for any `snd` with `+sound` of
  `%this` true on the formula (`sndH` has it, `#guard`).
* `outReasonFrame`: the table of the 39 at the top with these in
  (`#guard`: 10 in).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

theorem spot_dynamic : hintDynamic tagSpot = true := by decide
theorem spot_stop : stopTag tagSpot = true := by decide
theorem mean_dynamic : hintDynamic Tag.mean = true := by decide

def exK01 : Noun := C (C (A 1) (A 2)) (A 3)
def exD01 : Nomm := Nomm.n11d tagSpot (Nomm.n1 exK01) (Nomm.n0 3) (slot 3)
def exD01F : Noun := n3 (A 11) (C (A tagSpot) (quote exK01)) (slot 3)
def exD02 : Nomm := Nomm.n11d tagSpot (Nomm.n0 2) (Nomm.n4 (Nomm.n0 3)) (n2 (A 4) (slot 3))
def exD02F : Noun := n3 (A 11) (C (A tagSpot) (slot 2)) (n2 (A 4) (slot 3))
def exD08 : Nomm := Nomm.n11d Tag.hunk (Nomm.n0 2) (Nomm.n4 (Nomm.n0 3)) (n2 (A 4) (slot 3))
def exD08F : Noun := n3 (A 11) (C (A Tag.hunk) (slot 2)) (n2 (A 4) (slot 3))
def exD23 : Nomm := Nomm.n11d tagSpot (Nomm.n0 6) (Nomm.n0 3) (slot 3)
def exD23F : Noun := n3 (A 11) (C (A tagSpot) (slot 6)) (slot 3)
def exKM1 : Noun := C (A 1) (C (A 1717658988) (A 120))
def exM01 : Nomm := Nomm.n11d Tag.mean (Nomm.n1 exKM1) (Nomm.n4 (Nomm.n0 3)) (n2 (A 4) (slot 3))
def exM01F : Noun := n3 (A 11) (C (A Tag.mean) (quote exKM1)) (n2 (A 4) (slot 3))

#guard dumped "d01" == some (exD01.toNoun, exD01F)
#guard dumped "d02" == some (exD02.toNoun, exD02F)
#guard dumped "d08" == some (exD08.toNoun, exD08F)
#guard dumped "d23" == some (exD23.toNoun, exD23F)
#guard dumped "m01" == some (exM01.toNoun, exM01F)
#guard [exD01, exD02, exD08, exD23, exM01].all fun nm => (finishLUCH (S := LS) (Map := FM) envH sndH nm).isSome
#guard sndH (Nomm.n0 3) NeedOrd.this && sndH (Nomm.n4 (Nomm.n0 3)) NeedOrd.this

section
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

end

/-! ## The table of the 39 at the top -/

/-- A clue the frame case takes (`clueLOKS_n0`, `clueLOKS_n1`). -/
def clueIn : Nomm → Bool
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | _ => false

/-- A formula the frame case takes: the members of `CallTreeHU` whose
`NoBondH` is proved (`[0 a]`, `[4 p]`, `[7 p q]` over them). -/
def frameFormIn : Nomm → Bool
  | Nomm.n0 _ => true
  | Nomm.n4 p => frameFormIn p
  | Nomm.n7 p q => frameFormIn p && frameFormIn q
  | _ => false

/-- `outReasonTop` with the kept dynamic `stopTag` hint at the top. -/
def outReasonFrame (nm : Nomm) : Option String :=
  match nm with
  | Nomm.n11d tag h q _ =>
      if hintDynamic tag && stopTag tag then
        (if clueIn h && frameFormIn q && (outReason q).isNone then Option.none
         else some "kept dynamic stopTag tag, clue or formula out")
      else outReasonTop nm
  | _ => outReasonTop nm

def reasonsFrame : List (String × Option String) :=
  HintData.all.map fun (n, j) => (n, ((parts j).bind fun (nmN, _, _, _) => nommOf 300 nmN).bind outReasonFrame)

#guard (reasonsFrame.filter fun r => r.2.isNone).map Prod.fst ==
  ["s01", "s02", "s03", "s06", "d01", "d02", "d06", "d08", "d23", "m01"]

end Comp
end SkaModel
end Formalization
