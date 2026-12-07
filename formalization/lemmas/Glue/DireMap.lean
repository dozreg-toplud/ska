import lemmas.Glue.AgreeReach
import lemmas.Glue.OptRingUse
import lemmas.Ska.TotInvFinish
import lemmas.Ska.RawStRunLCH

/-!
# `DireParts` from per-straight facts (track T2, 2026-12-07)

`Glue.DireParts ArP` (`Glue/PokeDireReach.lean`), the hypothesis `hD` of `full17_linked`, asks the
class `OptTotal` of the straights the two gates give where the pokes run them (`UnaryRun`).  Through
the links of the gates these are the straights of THREE model finishes, and here `DireParts ArP` is
ASSEMBLED from the per-straight theorems, every open fact a NAMED premise.  Nothing here is wired
into `Linked17` (report `track-T2.md`, section 7: the link premises are theorems at the top only
through `hD` itself, `gateRest8All_of_rest`).

The per-straight theorems:
* **`optTotal_finishLUCH`**: the whole-subject finish `finishLUCH env snd nm` (`+compile-unary`):
  `StInv` (`finishLUCH_stInv` at `runLUSt`), `Acyclic`, `NoLti` (`finishLUCH_noLti`) and `PassOK`
  (from `DownPar`) are theorems; the rest is `TotFacts` (`ParNodup`, `DownPar`, `DefFirst`,
  `DefOnceR`, `ReadsLoop`: executed on real straights, `checks/Ska/DireMapCheck.lean`);
* **`optTotal_unaryForm`**: the gate's own straight (`UnaryForm`, the conclusion of
  `unaryOut_of_rest`, `unaryForm_of`): the ring model `finishLUCMR env nm` at a hint-free nomm
  (`Comp.ringsU` erases its rings to `finishLUCM env.noRing nm = finishLUCH env.noRing snd nm`), a
  straight `RingSameN` to `finishLUCH env.noRing snd nm` at a hinted one; statement (R)
  (`optTotal_ring`) carries the class of the no-ring straight to it;
* **`optTotal_finForm`**: a straight of the n-ary soft finish at the final data `F` (`FinForm`, the
  right disjunct of `SccFinal.nary`), at both values of `pes`: `optTotal_finishLFCS2_treap` with
  `bakeRegs_bakeNeed`; open: `NaryFacts` (`SoftCntSt`, `DefFirst`, `DownPar`, `ReadsLoop`; `DefOnceR`
  at a pessimized need is a theorem since K1b).

The assembly **`direParts_of`**: from the two links (`UnaryLink`: the gate's straight is a
`UnaryForm` at data `UD`, `mono` is kept and every `nary` pair is old or a `FinForm`; `NaryLink`:
the same of `+compile-scc`, and its map's entry at the key is a pair of its `nary.cache`), the two
families of facts (`UnaryFacts UD`, `NaryFacts F`).  Until track T3b (2026-12-07) also `HotKeeps`
(`UnaryKeeps` at the pairs with `jets-hot` not `~`, where no gate record and no link is): since then
`DireParts.unaryKeeps` is asked at `UnaryRun ∧ hot = A 0` only, the pairs the links cover.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## The whole-subject finish -/

/-- **The open clauses of `optTotal_of_inv` at a whole-subject straight**: `StInv`, `Acyclic`,
`NoLti` and `PassOK` are theorems at `finishLUCH` (`optTotal_finishLUCH`); these five are not
(EXECUTED: `checks/Ska/DireMapCheck.lean`). -/
structure TotFacts (c : Straight (TreapMap mugF)) : Prop where
  parNodup : Opt.ParNodup c.blocks
  downPar : Opt.DownPar c.blocks
  defFirst : Opt.DefFirst c.blocks
  defOnceR : Opt.DefOnceR c.blocks
  reads : ReadsLoop (Ana.pickR FinMap) c.nargs c.blocks

/-- **`OptTotal` of the whole-subject finish** (`+compile-unary`, hints included) from `TotFacts`:
`StInv` by `finishLUCH_stInv` at `runLUSt`, `Acyclic` from it, `NoLti` by `finishLUCH_noLti`, `PassOK`
from `DownPar`. -/
theorem optTotal_finishLUCH {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {c : Straight (TreapMap mugF)} (h : Comp.finishLUCH (S := CSet) env snd nm = some c) (hF : TotFacts c) :
    OptTotal c := by
  obtain ⟨ρ, hI⟩ := Raw.finishLUCH_stInv h (Raw.runLUSt env snd nm)
  exact optTotal_of_inv hI (Opt.totInv_iff.mpr ⟨hF.parNodup, Opt.downPar_passOK hF.downPar, hI.acyclic,
    hF.downPar, hF.defFirst, Comp.finishLUCH_noLti h, hF.defOnceR⟩) hF.reads

/-- **The form of `+compile-unary`'s straight** (`unaryOut_of_rest`, `unaryForm_of`): the ring model
at a hint-free nomm, or a straight with uniform rings `RingSameN` to the no-ring hinted finish. -/
def UnaryForm (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (r : Straight (TreapMap mugF)) :
    Prop :=
  (nm.noHint = true ∧ Comp.finishLUCMR (S := CSet) env nm = some r) ∨
    ∃ s', RingSameN r s' ∧ RingUniform r ∧ RingUniform s' ∧ Comp.finishLUCH (S := CSet) env.noRing snd nm = some s'

/-- The two halves of `unaryOut_of_rest` (and of `UnaryOutR`, `UnaryOutD`) are a `UnaryForm`. -/
theorem unaryForm_of {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {r : Straight (TreapMap mugF)}
    (h1 : nm.noHint = true → Comp.finishLUCMR (S := CSet) env nm = some r)
    (h2 : nm.noHint = false → ∃ s', RingSameN r s' ∧ RingUniform r ∧ RingUniform s' ∧
      Comp.finishLUCH (S := CSet) env.noRing snd nm = some s') : UnaryForm env snd nm r := by
  cases hn : nm.noHint
  · exact Or.inr (h2 hn)
  · exact Or.inl ⟨hn, h1 hn⟩

/-- **`OptTotal` of `+compile-unary`'s straight from its form**, given `TotFacts` of the no-ring
finish `finishLUCH env.noRing snd nm`.  Hint-free: `Comp.ringsU` (the ring model erases to
`finishLUCM env.noRing nm`, which is `finishLUCH env.noRing snd nm`, `finishLUCH_eq`, both with uniform
rings); then statement (R), `optTotal_ring`, as at a hinted nomm. -/
theorem optTotal_unaryForm {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {r : Straight (TreapMap mugF)}
    (hF : ∀ s, Comp.finishLUCH (S := CSet) env.noRing snd nm = some s → TotFacts s)
    (h : UnaryForm env snd nm r) : OptTotal r := by
  rcases h with ⟨hn, h1⟩ | ⟨s', hs, hu, hu', h2⟩
  · have hRg := Comp.ringsU (S := CSet) keysCongr_treap env nm
    obtain ⟨s0, hs0, hsame⟩ := ringRel_some hRg.1 h1
    have e : Comp.finishLUCH (S := CSet) env.noRing snd nm = some s0 := by
      rw [Comp.finishLUCH_eq env.noRing snd hn]; exact hs0
    exact (optTotal_ring (ringUniform_of_ok (hRg.2.1 r h1)) (ringUniform_of_ok (hRg.2.2 s0 hs0)) hsame
      (noLti_of_opt (Comp.finishLUCH_noLti e)) (optTotal_finishLUCH e (hF s0 e))).1
  · exact (optTotal_ring hu hu' hs (noLti_of_opt (Comp.finishLUCH_noLti h2))
      (optTotal_finishLUCH h2 (hF s' h2))).1

/-! ## The n-ary soft finish -/

/-- **A straight of the n-ary soft finish at the final data `F`** (the right disjunct of
`SccFinal.nary`; `FinW` as a straight, without `realOf`), at both values of `pes`. -/
def FinForm (F : FinData) (st : PSt) (b : Bell) (s : Straight (TreapMap mugF)) : Prop :=
  ∃ (env : Comp.CallEnv) (nm : Nomm) (ord : NeedOrd) (pes : Option NeedOrd) (cape : Cape) (data : Noun),
    F st b env nm ord pes ∧ b.less = Sock.mk cape data ∧
    Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b, np)) = some s

/-- **The open facts of the n-ary soft finish at the final data** (the premises of
`optTotal_finishLFCS2_treap` that are not theorems; `BakeRegs` is `bakeRegs_bakeNeed`), at the states
of the pairs `W`: `SoftCntSt` (EXECUTED, `checks/Ska/SoftCntCheck.lean`), `DefFirst`, `DownPar`,
`ReadsLoop` (EXECUTED at `pes = ~`: `TotInvGenCheck.lean`; at both: `DireMapCheck.lean`).  `DefOnceR`
at a pessimized need is a theorem since K1b (`optTotal_finishLFCS2_treap` no longer asks it). -/
def NaryFacts (F : FinData) (W : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b0 b env nm ord (pes : Option NeedOrd) cape data (s : Straight (TreapMap mugF)), W st b0 →
    F st b env nm ord pes → b.less = Sock.mk cape data →
    Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b, np)) = some s →
    Raw.SoftCntSt (S := CSet) (Map := TreapMap mugF) env (snP st.long) nm ord cape ∧ Opt.DefFirst s.blocks ∧
      Opt.DownPar s.blocks ∧ ReadsLoop (Ana.pickR FinMap) s.nargs s.blocks

/-- **`OptTotal` of a straight of the n-ary soft finish** (`optTotal_finishLFCS2_treap`). -/
theorem optTotal_finForm {F : FinData} {W : PSt → Bell → Prop} (hN : NaryFacts F W) {st : PSt} {b0 b : Bell}
    {s : Straight (TreapMap mugF)} (hw : W st b0) (h : FinForm F st b s) : OptTotal s := by
  obtain ⟨env, nm, ord, pes, cape, data, hF, hl, hs⟩ := h
  obtain ⟨hC, hD, hW, hR⟩ := hN st b0 b env nm ord pes cape data s hw hF hl hs
  exact Compiler.optTotal_finishLFCS2_treap hs hC (Comp.bakeRegs_bakeNeed _) hD hW hR

/-! ## The assembly -/

/-- **The link of `+compile-unary` where the pokes run it with `jets-hot = ~`** (named premise): its
straight is a `UnaryForm` at data `UD` (K's record gives it at the record's environment,
`unaryOut_of_rest`; `UD` is the prover's restriction of the data the facts are asked at), `mono.cache`
is kept, and every pair of the returned `nary.cache` is an old pair or a `FinForm` (`sccRet_finW` for
the `+compile-scc-in` it runs first). -/
def UnaryLink (UD : PSt → Bell → Comp.CallEnv → (Nomm → NeedOrd → Bool) → Nomm → Prop) (F : FinData) : Prop :=
  ∀ (st : PSt) b sc r, UnaryRun ArP st b → KeyScc st b sc → PGood OptTotal st → st.hot = A 0 →
    ArP.compileUnary b sc st.long st.jets st.hot st.cache = some r →
    (∃ env snd nm, UD st b env snd nm ∧ UnaryForm env snd nm r.1.1) ∧
    (∀ b' s, Treap.get r.2.mono b' = some s → Treap.get st.cache.mono b' = some s) ∧
    ∀ b' s, Treap.get r.2.nary b' = some s → Treap.get st.cache.nary b' = some s ∨ FinForm F st b' s

/-- **The facts of the whole-subject finish at the data `UD`** (named premise; EXECUTED at the
compiler's environment on the table keys, `checks/Ska/DireMapCheck.lean`). -/
def UnaryFacts (UD : PSt → Bell → Comp.CallEnv → (Nomm → NeedOrd → Bool) → Nomm → Prop) : Prop :=
  ∀ st b env snd nm (s : Straight (TreapMap mugF)), UD st b env snd nm →
    Comp.finishLUCH (S := CSet) env.noRing snd nm = some s → TotFacts s

/-- **The link of `+compile-scc` at a key's SCC** (named premise; `SccFinal.ret` and `.nary` at the
pair, as `sccRet_finW` gives them): the entry of the returned map at the key is a pair of the returned
`nary.cache`, and every pair of it is an old pair or a `FinForm`. -/
def NaryLink (F : FinData) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, UnaryRun ArP st b → PGood6 OptTotal st → st.hot = A 0 →
    FinMap.get st.long.code b = some e →
    ArP.compileScc (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (∀ s, FinMap.get r.1 b = some s → FinMap.get r.2.nary b = some s) ∧
    ∀ b' s, FinMap.get r.2.nary b' = some s → FinMap.get st.cache.nary b' = some s ∨ FinForm F st b' s

/-- **`UnaryKeeps` where `jets-hot` is not `~`** (was a named premise of `direParts_of` until track
T3b, 2026-12-07, which asks `DireParts.unaryKeeps` at `hot = A 0` only; kept as the statement of
what a `%jets` poke would add).  EMPTY at the pairs the statement reaches (track T3): `PokeReach` admits no `%jets` poke (`Ska.Issued`), the pill starts from the bunt,
and `%full`, `%dire`, `%fast` only read `jets-hot`, so every `UnaryRun` pair has `jets-hot = ~`
(`hotKeeps_of_reach`, `hotKeeps_of_good9`).  On the real compiler, after a `%jets` poke, the straights
satisfy the eight facts (`checks/Ska/HotUnaryCheck.lean`); no gate record and no link is at
`jets-hot` not `~` (the models are: `CallEnv.need`, `ShapeX.jet`, `inlinedM`'s `hot`). -/
def HotKeeps : Prop :=
  ∀ (st : PSt) b sc r, UnaryRun ArP st b → KeyScc st b sc → PGood OptTotal st → st.hot ≠ A 0 →
    ArP.compileUnary b sc st.long st.jets st.hot st.cache = some r → OptTotal r.1.1 ∧ CacheIn OptTotal r.2

/-- **A `UnaryRun` pair has the `jets-hot` of a reached state** (T3): its state is a reached state,
or the mid state of a `%full` from one (`midSt` keeps `hot`), with `sccs.cache` changed. -/
theorem unaryRun_hot {Ar : ArmsP} {st : PSt} {b : Bell} (h : UnaryRun Ar st b) :
    ∃ st0 : PSt, PokeReach (enc flagsOf st0) ∧ st.hot = st0.hot := by
  obtain ⟨st1, q, h1, -, rfl⟩ := h
  rcases h1 with hr | ⟨st0, s, f, r, hr, -, rfl, -⟩
  · exact ⟨st1, hr, rfl⟩
  · exact ⟨st0, hr, rfl⟩

/-- **`HotKeeps` is empty where every reached state has `jets-hot = ~`** (T3): a `UnaryRun` pair with
`jets-hot` not `~` would have a reached state with it (`unaryRun_hot`). -/
theorem hotKeeps_of_reach (h : ∀ st : PSt, PokeReach (enc flagsOf st) → st.hot = A 0) : HotKeeps := by
  intro st b sc r hw _ _ hh _
  obtain ⟨st0, hr, e⟩ := unaryRun_hot hw
  exact absurd (e.trans (h st0 hr)) hh

/-- **`HotKeeps` from `PGood9` at the reached states** (T3; `PGood9` has `hot = A 0`,
`Compiler.reach_hotEmpty`).  That is a conclusion of the top's reach induction, which consumes `hD`
itself (`reach9_of`), so this does not discharge `HotKeeps` at the top: the class of
`DireParts.unaryKeeps` would have to be `UnaryRun ∧ hot = A 0` (report `track-T3.md`, section 7;
so it is since T3b, and `direParts_of` no longer asks `HotKeeps`). -/
theorem hotKeeps_of_good9 {Cls : Straight (TreapMap mugF) → Prop}
    (h : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) : HotKeeps :=
  hotKeeps_of_reach (Compiler.reach_hotEmpty Cls h)

/-- **`DireParts ArP` ASSEMBLED**: `unaryKeeps` from `UnaryLink` (`optTotal_unaryForm` at
`UnaryFacts`; the cache: `mono` kept and old `nary` pairs by `PGood.inCls`, new ones by
`optTotal_finForm` at `NaryFacts`); `leaves.naryCls` from `NaryLink` (old pairs by
`PGood6`'s `inCls`, new ones by `optTotal_finForm`).  Track T3b (2026-12-07): `DireParts.unaryKeeps`
is asked at `UnaryRun ∧ hot = A 0` only, which is where `UnaryLink` answers, so the premise
`HotKeeps` is gone (it was the rest, `jets-hot` not `~`, empty at the statement's reach). -/
theorem direParts_of {UD : PSt → Bell → Comp.CallEnv → (Nomm → NeedOrd → Bool) → Nomm → Prop} {F : FinData}
    (hUL : UnaryLink UD F) (hNL : NaryLink F) (hUF : UnaryFacts UD) (hNF : NaryFacts F (UnaryRun ArP)) :
    DireParts ArP where
  unaryKeeps := by
    intro st b sc r hw hs hg hu
    obtain ⟨⟨env, snd, nm, hd, hf⟩, hm, hn⟩ := hUL st b sc r hw.1 hs hg hw.2 hu
    refine ⟨optTotal_unaryForm (fun s h => hUF _ _ _ _ _ _ hd h) hf,
      fun b' s h => hg.inCls.1 b' s (hm b' s h), fun b' s h => ?_⟩
    rcases hn b' s h with h1 | h1
    · exact hg.inCls.2 b' s h1
    · exact optTotal_finForm hNF hw.1 h1
  leaves := ⟨fun st b e r hw hg hh he hc => by
    obtain ⟨hret, hn⟩ := hNL st b e r hw hg hh he hc
    have hcl : ∀ b' s, FinMap.get r.2.nary b' = some s → OptTotal s := fun b' s h => by
      rcases hn b' s h with h1 | h1
      · exact hg.good5.good4.good3.good2.good.inCls.2 b' s h1
      · exact optTotal_finForm hNF hw h1
    exact ⟨fun s h => hcl b s (hret s h), hcl⟩⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.TotFacts
open Formalization SkaModel Glue in
#check @Glue.optTotal_finishLUCH
open Formalization SkaModel Glue in
#check @Glue.UnaryForm
open Formalization SkaModel Glue in
#check @Glue.unaryForm_of
open Formalization SkaModel Glue in
#check @Glue.optTotal_unaryForm
open Formalization SkaModel Glue in
#check @Glue.FinForm
open Formalization SkaModel Glue in
#check @Glue.NaryFacts
open Formalization SkaModel Glue in
#check @Glue.optTotal_finForm
open Formalization SkaModel Glue in
#check @Glue.UnaryLink
open Formalization SkaModel Glue in
#check @Glue.UnaryFacts
open Formalization SkaModel Glue in
#check @Glue.NaryLink
open Formalization SkaModel Glue in
#check @Glue.HotKeeps
open Formalization SkaModel Glue in
#check @Glue.unaryRun_hot
open Formalization SkaModel Glue in
#check @Glue.hotKeeps_of_reach
open Formalization SkaModel Glue in
#check @Glue.hotKeeps_of_good9
open Formalization SkaModel Glue in
#check @Glue.direParts_of
open Formalization SkaModel Glue in
#print axioms Glue.optTotal_unaryForm
open Formalization SkaModel Glue in
#print axioms Glue.optTotal_finForm
open Formalization SkaModel Glue in
#print axioms Glue.direParts_of
