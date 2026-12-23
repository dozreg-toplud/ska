import lemmas.Link.State.DireClosed
import lemmas.Total.StrClosedGlue

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CODE-CLOSED) (a) on the ops of the straight, with `CacheBells` (track SC, 2026-12-23)

`Total.StrClosed` (`lemmas/Total/CodeClosed.lean`) is false as it is worded (a hit of a cache returns the cached
straight; `lemmas/Total/StrClosedDefs.lean`).  With the clause `CacheBells` as an invariant of the state beside
`InvXN` it is a theorem:

* **`strClosedB`**, for a `%dire` and a `%full` poke: from a state with `InvXN` and `CacheBells`, every bell of a
  call op (either family), of a call end and of a `%hmp` op of the straight the poke returns is reached, in the call
  graph of the code table behind the poke, from the bell of the `%ir`; and the state behind has `CacheBells`.
* **`fastKeepsB`**, for a `%fast` poke: it keeps `CacheBells` (the two caches are kept or emptied, the code table
  is not written).
* **`Top.scOwed : Top.SCOwed`**: the two at the pill's instance (the hypothesis structure of
  `lemmas/Link/State/DireClosed.lean`).

With `cacheBells_empty` (the state the pill's core decodes to) the clause holds of every state the three issued
pokes lead to.

NOT COVERED: a `%jets` poke.  `pokeSF` has the case and the top does not issue it (`core/Statement.lean`: `%full`
and `%fast`; the interpreter adds `%dire`).  It would need: the `%jets` branch (`A.jetsPoke`, a parameter of the
instance) only drops entries of `mono.cache` and `nary.cache` and leaves `long.code` as it is.

The proof: the walk, the finish and `+optimize` put a bell in a call op, a call end or a `%hmp` only from the nomm
or from the bell of the function (`lemmas/Run/BellsWalk.lean`, `lemmas/Run/BellsFinish.lean`,
`lemmas/Opt/BellsPasses.lean`); the nomm of a compile is `+inlined` of the code of the bell, whose bells are
reached from the bell ((CALLS-COVER), `inlinedM_ok`); the driver and the compile step carry it
(`lemmas/Total/StrClosedGlue.lean`).  No return theorem is used (no `SoftRetX`, no `WalkPre`): the hypothesis is
that the poke returned.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **(CODE-CLOSED) (a) on the ops of the straight, for a `%dire` and a `%full` poke.** -/
theorem strClosedB (A0 : Arms M TM (JX M Regs) H (CRX M)) (lib : Lib) (env : Env Regs) (fold frozen : Bool)
    {st : CSt M TM (JX M Regs) H (CRX M)} {ov : Ovum} {b : Bell} {c : Straight TM} {new : Noun}
    {st' : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RGN st) (hC : CacheBells st)
    (hov : (∃ b m, ov = Ovum.dire b m) ∨ ∃ s f, ov = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st ov = some (Prod.ir b c new, st')) :
    StrBells (fun a => CReach st'.long.code b a) c ∧ CacheBells st' := by
  rcases hov with ⟨b0, m0, rfl⟩ | ⟨s, f, rfl⟩
  · exact direBells (stepArms_I A0 env fold frozen) hI hC hp
  · exact fullBells A0 hI hC hp

/-- **A `%fast` poke keeps `CacheBells`.** -/
theorem fastKeepsB (A0 : Arms M TM (JX M Regs) H (CRX M)) (lib : Lib) (env : Env Regs) (fold frozen : Bool)
    {st : CSt M TM (JX M Regs) H (CRX M)} {r : Bool} {q : Noun} {p : Prod TM}
    {st' : CSt M TM (JX M Regs) H (CRX M)} (_hI : InvXN (M := M) (H := H) lib RGN st) (hC : CacheBells st)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast r q) = some (p, st')) :
    CacheBells st' :=
  fastBells A0 hC hp

end Formalization.SkaModel.Total

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `DireClosed.lean`). -/
local instance libAtSC : LibAt libP := ⟨⟩

/-- **What track SC owed, as a theorem**: `strClosedB` and `fastKeepsB` at the pill's instance. -/
theorem scOwed : SCOwed :=
  ⟨fun _ _ _ _ _ _ hI hC hov hp => Total.strClosedB a0P libP (envTop softSpotP) foldP frozenP hI hC hov hp,
   fun _ _ _ _ _ hI hC hp => Total.fastKeepsB a0P libP (envTop softSpotP) foldP frozenP hI hC hp⟩

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Total.strClosedB
#print axioms Formalization.SkaModel.Total.fastKeepsB
#print axioms Formalization.SkaModel.Top.scOwed
