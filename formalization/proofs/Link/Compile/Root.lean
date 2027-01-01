import proofs.Link.Compile.Closing
import proofs.Total.BridgeInst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The closing induction at the root: the Nock's `+compile-scc-in` ends in the cache of the model

`closing` (`Closing.lean`) ends in a derivation `Dem`; (DEM-BRIDGE) (`bridge`, `DemBridgeProof.lean`) says that such a
derivation from the start cache ends in the cache of `demandScc` on the plan of the root.  Composed:

* **`closing_root`**: with the hypotheses of (DEM-BRIDGE) on the table of classes and the start cache, and the four
  links of the Nock's side (the hypotheses of `closing`, stated at every plan cache `U` with `DemInPlanCtx`), the Nock of
  `+compile-scc-in` of the class of the root `b`, entered at a cache that the model reads as the start cache,
  returns with a cache that the model reads as the cache of `demandScc`;
* **`closingX_run`**: the same at the instance (the table `tabX` and the classes `ordX` read off the state of the
  poke, the cache `cacheOf c`): the end cache reads as the cache of `sccRunX`, the driver inside the branch `sccArmX`
  of the poke's model.  Its hypotheses on the state are each a clause of `InvP` or a theorem
  under it.

No derivation `Dem` is left in a statement: the four links are the only hypotheses on the Nock's side.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- The link of the passes of a class above the door (the hypothesis `HBody` of `closing`), named.  The driving
cache `V` holds no sure need of a member (`class_drive`; the member steps of `Member.lean` read the member's entry
of `sure.cache` under `V` and under the view of the Nock's cache, and need it to be one).  The Nock's cache `c` at
the entry holds none either (`px_entry`): inside the class the Nock writes the members' entries (`member`, Hoon
3658) and reads them back (3649), so the entry cache must start without them.  The leaf (the link of
`+callee-compiled` inside the class, the hypothesis in the middle) says that a compile on demand leaves the members'
entries of `sure.cache` as they were (`leaf_level` proves it from the model's step, `dem_in_plan`).  `J` is what the
Nock's side needs of a cache at the entry of a class and the model does not read (at the instance: every entry
of `inl.cache` is the table's nomm, `InlJ`): given of the entry cache `c`, and supplied by the leaf's caller for the
cache `c1` of an ask (inside a class it follows from `J c` by `InlI.inlTab`). -/
def BodyLink {κ : Type} (co : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 U : Drv.Cache)
    (b : Bell) (J : κ → Prop) (NScc : κ → Bell → κ → Prop) (NLeaf : κ → Bell → NeedOrd → κ → Prop) : Prop :=
  ∀ x, AskReach T S b x → ∀ c, PX co T S c0 U x c → J c →
    (∀ a ∈ (S x).1, Drv.get (co c).sure a = Option.none) →
    ∀ (V : Drv.Cache) (fuel : Nat) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd),
      sccE T fuel (S x).1 (S x).2 V = some r → CacheLe [] V U →
      (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : κ), PX co T S c0 U x c1 → J c1 →
        needN V k = some nd →
        ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeaf c1 k nd c' ∧ ∀ a ∈ (S x).1, Drv.get (co c').sure a = Drv.get (co c1).sure a)) →
      ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
        (fun C (_ : Unit) => sccE T fuel (S x).1 (S x).2 C) () c r
        (fun c' => ∃ c'', NScc c x c'' ∧ Reads (co c'') (classEnd (viewX co S x c') r))

/-- **The closing induction at the root.** -/
theorem closing_root {κ : Type} {co : κ → Drv.Cache} {T : Drv.Tab} {S : Bell → List Bell × List Bell}
    {rk : Bell → Nat} {N n : Nat} {b : Bell} {c0 cm : Drv.Cache} {log : List Drv.Ev}
    (hS : ClsS S) (hr : AskRank T S rk) (hN : rk b ≤ N) (hw : WholeS S c0) (hd : SureDom c0)
    (hm : demandScc T n (plan T S N b) (S b).1 c0 = some (cm, log))
    {J : κ → Prop} {NScc : κ → Bell → κ → Prop} {NLeaf : κ → Bell → NeedOrd → κ → Prop}
    (HHit : ∀ x, AskReach T S b x → ∀ c, ((S x).1.all fun a => (Drv.get (co c).nary a).isSome) = true →
      NScc c x c)
    (HLeafHit : ∀ c k s, Drv.get (co c).nary k = some s → NLeaf c k s.need c)
    (HLeafMiss : ∀ k, AskReach T S b k → ∀ c c' s, Drv.get (co c).nary k = Option.none → NScc c k c' →
      Drv.get (co c').nary k = some s → NLeaf c k s.need c')
    (HBody : ∀ U, DemInPlanCtx T S rk c0 U b → CacheLe [] c0 U → BodyLink co T S c0 U b J NScc NLeaf)
    (c : κ) (hc : co c = c0) (hJ : J c) :
    ∃ c', NScc c b c' ∧ Reads (co c') cm := by
  have hm' := hm
  unfold demandScc at hm'
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hm'
  obtain ⟨⟨U, lgU⟩, E⟩ := q
  have hU : Drv.compileAll T n (plan T S N b) c0 [] = some (U, lgU) := by
    have := compileAllD_fst T n (plan T S N b) c0 []
    rw [hq] at this
    exact this.symm
  obtain ⟨hC, hle0⟩ := demInPlanCtx_plan hS hr hN hw hd hU
  have hpb : PB T S c0 U b (co c) := by
    rw [hc]
    exact ⟨hle0, hw, fun a h => h, fun a h => Or.inl (hd a h)⟩
  obtain ⟨c', hN', D, hD, hRd⟩ := closing (co := co) hC HHit HLeafHit HLeafMiss (HBody U hC hle0) (rk b + 1) b
    (Nat.lt_succ_self _) (AskReach.refl b) c hJ hpb
  rw [hc] at hD
  have hb := bridge hS hr hN hw hd hD hm
  exact ⟨c', hN', fun k => ⟨(hRd.1 k).1.trans (hb k).1, (hRd.1 k).2.trans (hb k).2⟩,
    hRd.2.trans ((dem_keep hS.partS hD b rfl hw).1.2.2.trans (hle0.2.2.symm.trans
      (congrArg (fun q : Drv.Cache × List Drv.Ev => q.1.rets) e)))⟩

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The closing induction on the driver of the poke's model**: for `func` a member of the set `scc` it is called
with, the Nock of `+compile-scc-in` of the class of `func`, entered at a cache that the model reads as the cache of
the poke, returns with a cache that the model reads as the cache of `sccRunX`. -/
theorem closingX_run {lib : Lib} {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {func : Bell} {n : Nat} {cm : Drv.Cache} {log : List Drv.Ev} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hfm : func ∈ tapKeys scc)
    (hm : sccRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c) n = some (cm, log))
    {T : Drv.Tab} {S : Bell → List Bell × List Bell} (hT : T = tabX sccFuelX L j c.sccs scc c.rest.inl)
    (hSo : S = ordX sccFuelX L j c.sccs scc)
    {κ : Type} {co : κ → Drv.Cache} {J : κ → Prop} {NScc : κ → Bell → κ → Prop}
    {NLeaf : κ → Bell → NeedOrd → κ → Prop}
    (HHit : ∀ x, AskReach T S func x → ∀ c, ((S x).1.all fun a => (Drv.get (co c).nary a).isSome) = true →
      NScc c x c)
    (HLeafHit : ∀ c k s, Drv.get (co c).nary k = some s → NLeaf c k s.need c)
    (HLeafMiss : ∀ k, AskReach T S func k → ∀ c c' s, Drv.get (co c).nary k = Option.none → NScc c k c' →
      Drv.get (co c').nary k = some s → NLeaf c k s.need c')
    (HBody : ∀ U, DemInPlanCtx T S (rkOf L.code) (cacheX sccFuelX L j scc c) U func → CacheLe [] (cacheX sccFuelX L j scc c) U →
      BodyLink co T S (cacheX sccFuelX L j scc c) U func J NScc NLeaf)
    (cN : κ) (hc : co cN = cacheX sccFuelX L j scc c) (hJ : J cN) :
    ∃ c', NScc cN func c' ∧ Reads (co c') cm := by
  subst hT hSo
  have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have ef : (ordX sccFuelX L j c.sccs scc func).1 = tapKeys scc := by
    show sccX sccFuelX L c.sccs scc func = tapKeys scc
    simp [sccX, hfm]
  unfold sccRunX at hm
  refine closing_root (c0 := cacheX sccFuelX L j scc c) (clsS_sccOrd hs _) (askRankX hI hcov hin hS hscc hinl) (rkOf_le L.code func)
    (wholeS_sccOrd hs _ _ hw) hd (n := n) (log := log) ?_ HHit HLeafHit HLeafMiss HBody cN hc hJ
  rw [show (sccOrd (tab0X L j) (sccX sccFuelX L c.sccs scc) func).fst = tapKeys scc from ef]
  exact hm

end Formalization.Link
