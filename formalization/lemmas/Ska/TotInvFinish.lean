import lemmas.Compiler.PokeLinkOpt
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.NoLtiStraight
import lemmas.Ska.TotInvSoftReq
import lemmas.Ska.CoerceOKOf
import lemmas.Ska.TotInvDefStraight
import lemmas.Ska.TotInvFinDone
import lemmas.Ska.RawInvSoftEmit

/-!
# `TotInv` of the n-ary soft straight at the finish (tracks O19, O30)

`Compiler.optTotal_of_inv` asks `StInv`, `Opt.TotInv` and `ReadsLoop` of the raw straight.  At the
n-ary soft finish on treaps (`finishLFCS2 .. TreapMap.tap ..`), `StInv` is a theorem
(`stInv_finishLFCS2_treap`, track O18), and so are three of the seven clauses of `TotInv`
(`totInv_iff`): `Acyclic` (`StInv.acyclic`), `NoLti` (`finishLFCS2_noLti`, track O3) and, since
track O30, `ParNodup` (`Raw.parNodup_finishLFCS2`, below) from three facts of the run:

* `CoerceOK`: a theorem since track C1 (`Raw.coerceOK_holds`, `CoerceOKOf.lean`: `+coerce-lazy` makes
  no block parameter, grows `re`, keeps the req fact),
* `SoftReqEnd` (after the run every need of a soft entry's `req` has distinct registers below `re`;
  `+soft-try`'s merge has them as parameters): a theorem since track O32 (`Raw.softReqEnd_of`,
  `TotInvSoftReq.lean`),
* `KeyFree` at the state handed to `finPes` (a premise: no parameter a key of `cond`: `+to-straight`
  renames through `unproxy`; executed at the 483, `checks/Ska/TotInvGenCheck.lean`, track O19).

`PassOK` follows from `DownPar` (`downPar_passOK`).  The other clauses are premises:

* `DefFirst`: HOLDS at every registered compile since track L1's `+soft-emit` (the head's body first:
  failures 6 -> 0 soft, 1 -> 0 mean, `checks/Ska/TotInvGenCheck.lean`); open as a theorem;
* `DownPar`, `DefOnceR`: hold on every state of the run and on the straight at the 483 registered
  compiles (`TotInvGenCheck`, `RawStRunCheck` modes `256` / `512`); open as theorems (README Gaps).

* **`Raw.ab_finState`**, **`Raw.parNodup_finishLFCS2`** (moved here from `TotInvSoftDone.lean` by
  track O39, so they can use `coerceOK_holds` and `softReqEnd_of`: `CoerceOKOf` imports
  `TotInvSoftDone`): `AB` at the `FinState` and `ParNodup` of the straight;
* **`totInv_finishLFCS2_treap`**: `TotInv` of the straight from those;
* **`optTotal_finishLFCS2_treap`**: `OptTotal` of the straight from those and `ReadsLoop`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`AB` at the state handed to `finPes`**: through the run (`ab_runLCS2`), `+need-ord-alloc-regs`,
`+coerce-lazy` (`coerceOK_holds`), `+soft-done` (`ab_softDone`, its req fact from `softReqEnd_of`
and `CoerceOK.req` on the tree that `gx_runLCS2` gives), the baked immediates. -/
theorem ab_finState {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {g4 : Comp.Gen Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hF : FinState (S := S) env snd tapS nm ord less bake g4) : AB g4 := by
  have hC : CoerceOK S Map := coerceOK_holds
  have hR : SoftReqEnd (S := S) (Map := Map) env snd nm := softReqEnd_of env snd nm
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩ := hF
  have A0 : AB (GenSf.ofGen (gen0 : Comp.Gen Map)).g := fun k b hb => by
    simp only [GenSf.ofGen, gen0, HoonMap.get_empty] at hb; cases hb
  have A1 := ab_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial A0 h1
  have G1 := (gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  have A2 : AB g2 := ((abT_of (P := fun _ => True) (nrk_needOrdAllocRegs ord) fun _ _ _ _ _ => trivial).run g1.g _ g2 A1 trivial h2).1
  have r2 := ((nrk_needOrdAllocRegs ord).rb g1.g _ g2 h2).1
  have A3 : AB g3.g := ab_of_le ((hC.np nedFinal less nex.th.there nex.laz (PBR g2.re) (pbr_nil _)).run ⟨g2, g1.soft⟩ _ _ A2 trivial h3).1
    (hC.re _ _ _ _ _ _ _ h3)
  have G2 : GXL g2.re nex.laz := ⟨G1.1, fun y hy => Nat.lt_of_lt_of_le (G1.2 y hy) r2⟩
  have R1 : SoftReqLt g2 g1.soft := fun k e he p hp => ndLt_mono (hR nex g1 h1 k e he p hp) r2
  have R3 := hC.req _ _ _ _ _ _ _ h3 G2 R1
  have A3' := ab_softDone (R := g3.g.re) h4 A3 (Nat.le_refl _) fun p hp => R3 p.1 p.2 (hT _ p hp)
  exact ((abT_of (P := fun _ => True) (nrk_addOps _ _) fun _ _ _ _ _ => trivial).run g3' _ g4 A3' trivial h5).1

/-- **`ParNodup` of the n-ary soft straight** from the proxy fact at the state handed to `finPes`
(`KeyFree`, executed at the 483); `CoerceOK` and the req fact at the end of the run are theorems. -/
theorem parNodup_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hK : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → KeyFree g4)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : Opt.ParNodup c.blocks := by
  obtain ⟨g4, ned, o, hF, hp⟩ := finState_of h
  exact parNodup_finPes (ab_finState hT hF) (hK g4 hF) hp

#check @ab_finState
#check @parNodup_finishLFCS2
#print axioms parNodup_finishLFCS2

/-! ## `DefOnceR` of the straight at no pessimization (track O41) -/

/-- The proxy fact on the definitions gives `KeyFree` (parameters only). -/
theorem keyFree_of_keyDefFree {g : Comp.Gen Map} (h : KeyDefFree g.cond g.blocks) : KeyFree g :=
  keyDefFree_par h

/-- **`DefOnceR` of the straight `finPes` returns at no pessimization**: `+to-straight` keeps
`DefUniq` (`toStraightF_defUniq`) given the renaming fact, which the proxy fact on the definitions
gives (`unproxyInj_of`). -/
theorem defOnceR_finPes_none {ring : Bell → Option Noun} {ned : Need} {o : Nat} {g : Comp.Gen Map}
    {c : Straight Map} (hU : DefUniq g.blocks) (hK : KeyDefFree g.cond g.blocks)
    (h : finPes ring Option.none ned o g = some c) : Opt.DefOnceR c.blocks :=
  defOnceR_of_defUniq (toStraightF_defUniq hU (unproxyInj_of hK) h)

/-- **`DefOnceR` of the n-ary soft straight at no pessimization** from the count of `+soft-done`
(`SoftDoneCnt`, track O47: `softDoneCnt_of` from `tapS` listing the map's entries once and the
named per-entry facts `SoftCntSt` where `+soft-done` starts; track O46: `DefUniq` at the state
handed to `finPes` is `du_finState`, the baked immediates by `BakeRegs` of the `bake`,
`bakeRegs_bakeNeed` at the instance) and the proxy fact on the definitions at that state. -/
theorem defOnceR_finishLFCS2 [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {c : Straight Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hC : SoftCntSt (S := S) (Map := Map) env snd nm ord less) (hB : BakeRegs bake)
    (hK : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → KeyDefFree g4.cond g4.blocks)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake Option.none = some c) : Opt.DefOnceR c.blocks := by
  obtain ⟨g4, ned, o, hF, hp⟩ := finState_of h
  exact defOnceR_finPes_none (du_finState (softDoneCnt_of hT hN hC) hB hF) (hK g4 hF) hp

/-- **`defOnceR_finishLFCS2` at the glue's instance** (the treaps, `TreapMap.tap`): `tapS` is a
theorem there (`mem_tap`, `tap_keys_nodup`), so the soft count rests on `SoftCntSt` only. -/
theorem defOnceR_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)}
    {c : Straight (Compiler.TreapMap Hoon.mugF)}
    (hC : SoftCntSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less) (hB : BakeRegs bake)
    (hK : ∀ g4 : Comp.Gen (Compiler.TreapMap Hoon.mugF), FinState (S := S) env snd Compiler.TreapMap.tap nm ord less bake g4 →
      KeyDefFree g4.cond g4.blocks)
    (h : finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake Option.none = some c) :
    Opt.DefOnceR c.blocks :=
  defOnceR_finishLFCS2 (fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => tap_keys_nodup m)
    hC hB hK h

#check @keyFree_of_keyDefFree
#check @defOnceR_finPes_none
#check @defOnceR_finishLFCS2
#check @defOnceR_finishLFCS2_treap
#print axioms defOnceR_finishLFCS2
#print axioms defOnceR_finishLFCS2_treap

end Raw
end SkaModel

namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {S : Type} [Comp.HoonSet S]

/-- **`TotInv` of the n-ary soft straight on treaps**: `Acyclic` (from `StInv`), `NoLti`, `ParNodup`
(from `KeyFree` and the theorems `CoerceOK` and `SoftReqEnd`) and `PassOK` (from `DownPar`) are theorems;
`DefFirst`, `DownPar`, `DefOnceR` are asked. -/
theorem totInv_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hK : ∀ g4 : Gen (TreapMap mugF), Raw.FinState (S := S) env snd TreapMap.tap nm ord less bake g4 → Raw.KeyFree g4)
    (hD : Opt.DefFirst c.blocks) (hW : Opt.DownPar c.blocks)
    (hO : Opt.DefOnceR c.blocks) : Opt.TotInv c.blocks := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  have hP := Raw.parNodup_finishLFCS2 (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) hK h
  exact Opt.totInv_iff.mpr ⟨hP, Opt.downPar_passOK hW, hI.acyclic, hW, hD, finishLFCS2_noLti h, hO⟩

/-- **`OptTotal` of the n-ary soft straight on treaps** (`optTotal_of_inv` at
`stInv_finishLFCS2_treap` and `totInv_finishLFCS2_treap`). -/
theorem optTotal_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hK : ∀ g4 : Gen (TreapMap mugF), Raw.FinState (S := S) env snd TreapMap.tap nm ord less bake g4 → Raw.KeyFree g4)
    (hD : Opt.DefFirst c.blocks) (hW : Opt.DownPar c.blocks)
    (hO : Opt.DefOnceR c.blocks) (hR : ReadsLoop (Ana.pickR FinMap) c.nargs c.blocks) : OptTotal c := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  exact optTotal_of_inv hI (totInv_finishLFCS2_treap h hK hD hW hO) hR

#check @totInv_finishLFCS2_treap
#check @optTotal_finishLFCS2_treap
#print axioms totInv_finishLFCS2_treap
#print axioms optTotal_finishLFCS2_treap

end Compiler
end Formalization
