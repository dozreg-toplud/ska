import lemmas.Glue.LeftModel

/-!
# The top at the final data `finT` (track L8, 2026-12-08)

`full17_linked` moved here from `Glue/Linked17.lean`: the field `fix` of `LinkedLeft` is gone, as
`FixOK finT` is the theorem `fixOK_finT` (`Glue/LeftModel.lean`: L1 at the table,
`finalStillT_tab`), which imports `Glue/Linked17.lean`.  The top is stated at the intended final
data `F := finT` (the data of every model fact proved at the table, tracks L1 to L8); every other
hypothesis and every other field of the record is as it was.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan SccLoop

/-- **`Ska.Full` WITH THE LINKS OF `hT` DISCHARGED** (track K60; BESIDE the top, which is
unchanged): `full17_top` at the table model `T := tabOf` and the final data `F := finT` (track L8),
its hypothesis `hT` built by `finTabOK_of_left` with `FixOK finT` the theorem `fixOK_finT`, its hypothesis `hQ : SndFrame ArP inlP` the theorem `sndFrame17` (track V1:
`+sound` of the grown table is the old one at every nomm whose calls are old bells, and the
finishers read it at parts of their nomm only).  The four other hypotheses of the top pass through
unchanged (kinds by track K56, section 1): `hD` TOTALITY (`unaryKeeps`, `leaves.naryCls`: the model's optimizer answers on
the straights the gates return; its link part is the theorem `optTotal_of_inv`; its two STATE
FACT fields `restKeys`, `leaves.naryKeys` are theorems since track D1 step B, merged 2026-12-05);
`hO` MODEL FACT on `OptTotal` inputs (outside them a
statement about two returns of the pill's `+optimize`, kind not decided, K56 1.2);
`hK` CONTRACT (`rawMono`, `rawNary`, `entryMono`, `entryNary`), MODEL FACT (`optInMono`,
`optInNary`), TOTALITY (`totalMono`, `totalNary`).  The former `hA : CalleeNeedsAlloc` (STATE FACT) is the
theorem `calleeNeedsAlloc_of hD spRestReach17 hL.rest` since 2026-12-07 (track T7b).  `hL`: the record `LinkedLeft` at `finT`, every field with its kind (no `fix` since track L8). -/
theorem full17_linked {FM : MonoClassH} {FN : NaryClass}
    (hD : DireParts ArP)
    (hO : OptRing ArP) (hK : ClassLeavesH CSet libP FM FN)
    (hL : LinkedLeft finT FM FN) : Ska.Full :=
  full17_top tabOf finT hD hO sndFrame17 hK (calleeNeedsAlloc_of hD spRestReach17 hL.rest)
    (finTabOK_of_left hD hO hK hL fixOK_finT)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.full17_linked
open Formalization SkaModel Glue in
#print axioms Glue.full17_linked
open Formalization SkaModel Glue in
#print axioms Glue.fixOK_finT
