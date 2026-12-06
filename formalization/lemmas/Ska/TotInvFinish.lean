import lemmas.Compiler.PokeLinkOpt
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.NoLtiStraight

/-!
# `TotInv` of the n-ary soft straight at the finish (track O19)

`Compiler.optTotal_of_inv` asks `StInv`, `Opt.TotInv` and `ReadsLoop` of the raw straight.  At the
n-ary soft finish on treaps (`finishLFCS2 .. TreapMap.tap ..`), `StInv` is a theorem
(`stInv_finishLFCS2_treap`, track O18), and so are two of the seven clauses of `TotInv`
(`totInv_iff`): `Acyclic` (`StInv.acyclic`) and `NoLti` (`finishLFCS2_noLti`, track O3); `PassOK`
follows from `DownPar` (`downPar_passOK`).  The clauses that are not theorems yet are the premises:

* `DefFirst`: FALSE at three compiles of the soft corpus (`w2`, `w3`, `m6`: track O12,
  `checks/Ska/TotInvGenCheck.lean`), the read of `+soft-cut`'s move; a question to the author;
* `ParNodup`, `DownPar`, `DefOnceR`: hold on every state of the run and on the straight at the 483
  registered compiles (`TotInvGenCheck`); open as theorems (README Gaps, track O19).

* **`totInv_finishLFCS2_treap`**: `TotInv` of the straight from those four;
* **`optTotal_finishLFCS2_treap`**: `OptTotal` of the straight from those four and `ReadsLoop`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {S : Type} [Comp.HoonSet S]

/-- **`TotInv` of the n-ary soft straight on treaps**: `Acyclic` (from `StInv`), `NoLti` and
`PassOK` (from `DownPar`) are theorems; `DefFirst`, `ParNodup`, `DownPar`, `DefOnceR` are asked. -/
theorem totInv_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hD : Opt.DefFirst c.blocks) (hP : Opt.ParNodup c.blocks) (hW : Opt.DownPar c.blocks)
    (hO : Opt.DefOnceR c.blocks) : Opt.TotInv c.blocks := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  exact Opt.totInv_iff.mpr ⟨hP, Opt.downPar_passOK hW, hI.acyclic, hW, hD, finishLFCS2_noLti h, hO⟩

/-- **`OptTotal` of the n-ary soft straight on treaps** (`optTotal_of_inv` at
`stInv_finishLFCS2_treap` and `totInv_finishLFCS2_treap`). -/
theorem optTotal_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hD : Opt.DefFirst c.blocks) (hP : Opt.ParNodup c.blocks) (hW : Opt.DownPar c.blocks)
    (hO : Opt.DefOnceR c.blocks) (hR : ReadsLoop (Ana.pickR FinMap) c.nargs c.blocks) : OptTotal c := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  exact optTotal_of_inv hI (totInv_finishLFCS2_treap h hD hP hW hO) hR

#check @totInv_finishLFCS2_treap
#check @optTotal_finishLFCS2_treap
#print axioms totInv_finishLFCS2_treap
#print axioms optTotal_finishLFCS2_treap

end Compiler
end Formalization
