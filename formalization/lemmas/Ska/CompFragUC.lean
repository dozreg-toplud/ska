import lemmas.Ska.CompConsGH
import lemmas.Ska.CompCallParent
import lemmas.Ska.CompConsT

/-!
# The fragment with calls `FragUC` and its contract

README Gaps 12.17 (twentieth session).  The joint induction `UOKC` over a
fragment with indirect calls: `FragC` (the nomms that call, so are hinted)
is the indirect call `[2 p q]` with parts in `FragU` and the cons whose head
is in `FragC` and whose tail is in `FragU`; `FragUC` is `FragU` or `FragC`.

* `fragC_hinted`: a nomm of `FragC` is hinted for every code table.
* `uokc_of_fragC`, `uokc_of_fragUC`: every `Annot` of a nomm of the fragment
  meets `UOKC` (the wrappers `Annot.memo`, `Annot.six0`, `Annot.six1` by
  `UOKC.wrap`).
* `finishLUC_contractUC`: the whole-subject code of a nomm of `FragUC` with
  at most 255 `%6` meets `BellContract … true`.
* `FragB`, `FragC.consT`, `uokc_consTA` (README Gaps 12.19): the cons whose
  tail is an indirect call and whose head is `[0 axe]` or `[4 p]` (`BondOK`);
  examples `consT_example1` (`[[0 1] [2 [0 3] [0 2]]]`) and `consT_example4`
  (`[[4 [0 3]] [2 [0 3] [0 2]]]`).  Since README Gaps 12.20 the tail of
  `FragC.consT` is any nomm of `FragC`: `uokc_entNew_of_fragC` proves `EntNew`
  beside `UOKC` (`entNew_indirect`, `entNew_consH`, `entNew_consT`), example
  `consT_example5` (`[[0 1] [[2 [0 3] [0 2]] [0 1]]]`).
* `uokc_example2`: `[[[2 [0 3] [0 2]] [0 1]] [0 1]]`, a call two conses deep;
  `finishLUC` equals its raw blocks (`tools/hoon/cc2dump.hoon`, subject
  `[[4 0 1] 5]`, product `[[6 [4 0 1] 5] [4 0 1] 5]`): the outer tail's need
  is parked behind the inner cons (`0w3 mov v0 v3`), the inner tail's behind
  the call (`0w5 mov v0 v5`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The heads of a cons whose tail calls** (README Gaps 12.19): `[0 axe]`
with `1 ≤ axe` and `[4 p]` with `p` in `FragX`, which meet `BondOK`. -/
inductive FragB : Nomm → Prop
  | n0 {axe : Nat} : 1 ≤ axe → FragB (Nomm.n0 axe)
  | n4 {p : Nomm} : FragX (S := S) p → FragB (Nomm.n4 p)

/-- **The nomms that call**: the indirect call with call-free parts (its
formula not the literal of a `%bare` formula), the cons whose head calls
and whose tail is call-free, and the cons whose tail calls and whose head is
in `FragB` (README Gaps 12.19, 12.20). -/
inductive FragC : Nomm → Prop
  | ind {p q : Nomm} : FragU (S := S) p → FragU (S := S) q → bareLitQ q = false →
      FragC (Nomm.n2 p q Option.none)
  | consH {p d : Nomm} : FragC p → FragU (S := S) d → FragC (Nomm.cons p d)
  | consT {p d : Nomm} : FragB (S := S) p → FragC d → FragC (Nomm.cons p d)

/-- **The fragment with calls.** -/
def FragUC (S : Type) [HoonSet S] (nm : Nomm) : Prop := FragU (S := S) nm ∨ FragC (S := S) nm

#guard monoOutC envR (Nomm.cons (Nomm.cons (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 1)) (Nomm.n0 1)) 9 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 9, Pole.cel 9, Pole.hed 9 11, Pole.mov 11 8, Pole.tal 9 10,
      Pole.mov 10 7] (hp 7)),
    (1, bk [] (Termin.don 1)), (2, bk [Pole.con 2 3 1] (hp 1)), (3, bk [Pole.mov 0 3] (hp 2)),
    (4, bk [Pole.con 4 5 2] (hp 3)), (5, bk [Pole.mov 0 5] (hp 4)), (6, bk [Pole.mov 6 4] (hp 5)),
    (7, bk [Pole.nok 7 8 6] (hp 6)), (8, none)])

end Comp
end SkaModel
end Formalization
