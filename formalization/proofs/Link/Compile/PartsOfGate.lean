import proofs.Link.Mono.Close
import proofs.Link.Compile.RunGateT2

/-! # `CompileSccPartsLinkAtMember` from the gate of `+run` at `mono` `|`

**`compileSccPartsLinkAtMember_of_gate : RunGateStmt D fRun fCn → runFol = fRun → Gen.CalleeNeed.formula1 = fCn → (the `fits` of
the gate's context at the door of `member`) → CompileSccPartsLinkAtMember`**: the top's hypothesis
`CompileSccPartsLinkAtMember` (`proofs/Link/Compile/CompiledLinks.lean`) has one field, `t2`, and the field is
`t2_of_gate` (`proofs/Link/Compile/RunGateT2.lean`) at the state of the call.  Every antecedent of `t2_of_gate` is
proved from what `CompileSccPartsLinkAtMember` has in front of its field:

* `InvB`, "a bell with code has flags" (`FlagsOK`), `CallsCover`, `CallsIn`, `InlInv`: from `InvXN` of the state
  (as `compileSccBodyLink_of_parts_at_head` reads them);
* `FlagsIn` (binder `hfi`) and `ColeRing` (binder `hcr`): `CompileSccPartsLinkAtMember`'s own antecedents `hF`, `hR`;
* the class `hscc`: `CompileSccPartsLinkAtMember`'s own antecedent;
* `SccsOK` of `sccs.cache` after `+scc-of`: **`sccs_at_root`** below.  `CompileSccPartsLinkAtMember` does not say that the bell
  `b` of `+scc-of` has code (it dropped the antecedents of `CompileSccPartsLinkAtHead` that `nary_sides` reads it from); it says
  that the root `func` has code and that the set is the class of `func`.  The set is also the class of `b`
  (`sccArmF_miss`, or the invariant at a hit), so `func` reaches `b` by calls and `b` has code (`creach_code`).

What stays a hypothesis after this file, and nothing else, for `CompileSccPartsLinkAtMember` to be a theorem (as
`proofs/Link/Mono/RunOfGate.lean` does for `RunLinkInCompileUnary`):
* `H`: the gate of `+run` at `mono` `|` as a generated theorem (entry `'s6/comp/$/run/$'` of
  `proofs/generated/tools/linkgen/spec.txt`), at `D := fits st CTX` of its table and at the table's own formulas;
* `hfR`, `hfC`: the table's formulas are `runFol` (the gate of `+run:comp` on the pill) and `Gen.CalleeNeed.formula1` (the
  gate of `+callee-need` of the committed table `CalleeNeed`): `kernel_rfl` over the table;
* `hD`: that `fits` at the door `memDoorK ..` of `member` with the first `gen` (a `prove_fits` over the table; the
  gate's bell knows the `gen` of the door as a constant, so the fact is asked at `gen0` only, where `t2_of_gate`
  asks it).  Its text is the `hD` of `runLinkInCompileUnary_of_gate` word for word (`lsX s pend`,
  `proofs/Link/Mono/Close.lean`, is the door's `long-ska` at the state).
Neither is a hypothesis of the top: both are to be theorems of the file that rests on the generated table
(`proofs/Link/Mono/`).  Nothing else is proved here. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Pill
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- **`sccs.cache` after `+scc-of` is sound at a root with code whose class is the returned set**: the side
condition `SccsOK` of the closing induction under the antecedents of `CompileSccPartsLinkAtMember` (which names no code of `b`).
The returned set is the class of `b`; it is the class of `func` too, so `func` reaches `b` and `b` has code. -/
theorem sccs_at_root {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP RGN s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q) {func : Bell}
    (hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func)
    (hfc : ∃ e, Treap.get s.long.code func = some e) : SccsOK s.long.code q.2 := by
  have hJ := hN.inv.inv.inv
  have hscc0 : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b := by
    cases hgs : Treap.get s.cache.sccs b with
    | some sc0 =>
      have e : q = (sc0, s.cache.sccs) := by
        unfold sccArmF at hq
        simp only [hgs, Option.some.injEq] at hq
        exact hq.symm
      subst e
      exact hJ.sccs.cls b sc0 hgs
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hgs hq).1
  have hfb : CReach s.long.code func b :=
    ((hscc b).mp ((hscc0 b).mpr ⟨CReach.refl b, CReach.refl b⟩)).1
  exact (sccArmF_keeps hJ.sccs hJ.callsIn (creach_code hJ.callsIn hfb hfc) hq).1

/-- **`CompileSccPartsLinkAtMember` from the gate of `+run` at `mono` `|`** and the `fits` of the gate's context at the door of
`member` (any state, class noun, pending noun, map noun, bell noun and cache). -/
theorem compileSccPartsLinkAtMember_of_gate {D : Noun → Prop} {fRun fCn : Noun} (H : RunGateStmt D fRun fCn)
    (hfR : runFol = fRun) (hfC : Gen.CalleeNeed.formula1 = fCn)
    (hD : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN)) :
    CompileSccPartsLinkAtMember := by
  subst hfR hfC
  intro s hW hN hR hF b q hq pend func hscc hkey hfc U hU hle
  have hJ := hN.inv.inv.inv
  have hS' : SccsOK s.long.code q.2 := sccs_at_root hN hq hscc hfc
  exact ⟨fun x sc hx hsc b' mN ml run V =>
    t2_of_gate H hJ.scan.invB hJ.flags hJ.cover hJ.callsIn hS' hscc hJ.inl hF hR x (FinMap.setNoun sc) pend
      (callsNoun s.long) (mapN mN) b'.toNoun (fun c => hD s (FinMap.setNoun sc) pend (mapN mN) b'.toNoun c)
      ml run V⟩

end Formalization.Link
