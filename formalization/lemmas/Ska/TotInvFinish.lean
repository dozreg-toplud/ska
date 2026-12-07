import lemmas.Compiler.PokeLinkOpt
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.NoLtiStraight
import lemmas.Ska.TotInvSoftDone

/-!
# `TotInv` of the n-ary soft straight at the finish (tracks O19, O30)

`Compiler.optTotal_of_inv` asks `StInv`, `Opt.TotInv` and `ReadsLoop` of the raw straight.  At the
n-ary soft finish on treaps (`finishLFCS2 .. TreapMap.tap ..`), `StInv` is a theorem
(`stInv_finishLFCS2_treap`, track O18), and so are three of the seven clauses of `TotInv`
(`totInv_iff`): `Acyclic` (`StInv.acyclic`), `NoLti` (`finishLFCS2_noLti`, track O3) and, since
track O30, `ParNodup` (`Raw.parNodup_finishLFCS2`, `TotInvSoftDone.lean`) from three facts of the run
that are premises here:

* `CoerceOK` (for track L2: `+coerce-lazy` makes no block parameter, grows `re`, keeps the req fact),
* `SoftReqEnd` (a run fact: after the run every need of a soft entry's `req` has distinct registers
  below `re`; `+soft-try`'s merge has them as parameters),
* `KeyFree` at the state handed to `finPes` (no parameter a key of `cond`: `+to-straight` renames
  through `unproxy`; executed at the 483, `checks/Ska/TotInvGenCheck.lean`, track O19).

`PassOK` follows from `DownPar` (`downPar_passOK`).  The other clauses are premises:

* `DefFirst`: HOLDS at every registered compile since track L1's `+soft-emit` (the head's body first:
  failures 6 -> 0 soft, 1 -> 0 mean, `checks/Ska/TotInvGenCheck.lean`); open as a theorem;
* `DownPar`, `DefOnceR`: hold on every state of the run and on the straight at the 483 registered
  compiles (`TotInvGenCheck`, `RawStRunCheck` modes `256` / `512`); open as theorems (README Gaps).

* **`totInv_finishLFCS2_treap`**: `TotInv` of the straight from those;
* **`optTotal_finishLFCS2_treap`**: `OptTotal` of the straight from those and `ReadsLoop`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {S : Type} [Comp.HoonSet S]

/-- **`TotInv` of the n-ary soft straight on treaps**: `Acyclic` (from `StInv`), `NoLti`, `ParNodup`
(from `CoerceOK`, `SoftReqEnd`, `KeyFree`) and `PassOK` (from `DownPar`) are theorems; `DefFirst`,
`DownPar`, `DefOnceR` are asked. -/
theorem totInv_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hC : Raw.CoerceOK S (TreapMap mugF)) (hR : Raw.SoftReqEnd (S := S) (Map := TreapMap mugF) env snd nm)
    (hK : ∀ g4 : Gen (TreapMap mugF), Raw.FinState (S := S) env snd TreapMap.tap nm ord less bake g4 → Raw.KeyFree g4)
    (hD : Opt.DefFirst c.blocks) (hW : Opt.DownPar c.blocks)
    (hO : Opt.DefOnceR c.blocks) : Opt.TotInv c.blocks := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  have hP := Raw.parNodup_finishLFCS2 hC hR (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) hK h
  exact Opt.totInv_iff.mpr ⟨hP, Opt.downPar_passOK hW, hI.acyclic, hW, hD, finishLFCS2_noLti h, hO⟩

/-- **`OptTotal` of the n-ary soft straight on treaps** (`optTotal_of_inv` at
`stInv_finishLFCS2_treap` and `totInv_finishLFCS2_treap`). -/
theorem optTotal_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hC : Raw.CoerceOK S (TreapMap mugF)) (hQ : Raw.SoftReqEnd (S := S) (Map := TreapMap mugF) env snd nm)
    (hK : ∀ g4 : Gen (TreapMap mugF), Raw.FinState (S := S) env snd TreapMap.tap nm ord less bake g4 → Raw.KeyFree g4)
    (hD : Opt.DefFirst c.blocks) (hW : Opt.DownPar c.blocks)
    (hO : Opt.DefOnceR c.blocks) (hR : ReadsLoop (Ana.pickR FinMap) c.nargs c.blocks) : OptTotal c := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  exact optTotal_of_inv hI (totInv_finishLFCS2_treap h hC hQ hK hD hW hO) hR

#check @totInv_finishLFCS2_treap
#check @optTotal_finishLFCS2_treap
#print axioms totInv_finishLFCS2_treap
#print axioms optTotal_finishLFCS2_treap

end Compiler
end Formalization
