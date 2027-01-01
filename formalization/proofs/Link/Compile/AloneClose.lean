import proofs.Link.Compile.ClassNock
import proofs.Link.Compile.MemRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `BodyOne` at a class alone, on the pill, from the links of the callees of `member`

**`bodyOne_alone_drv`** closes the class-alone vertical (b1): `bodyOne_alone_pill` (`ClassNock.lean`: the passes
of `+compile-scc-in` at a class alone, proved on the pill's formula) with its member step `hF` PROVED
(`ifx_step_run`, `MemRun.lean`).  It is stated where the closing induction lives: the table `tabX sccFuelX L j sccs0
scc inl` and the classes `ordX ..` of the root, the depth "bells of the code table + 1", the pill's core `compileSccContext`,
and the nouns of the state bridge for `long-ska` (`[code jets calls]` = `[Frame.codeNoun L.code,
Frame.jetsNoun j pend, callsNoun L]`) and `jets-hot` (`~`).

What is left on the Nock's side is a hypothesis here:

* `hT1` (`+inlined`), `hT2` (the gate of `+run`: `RunGateText`), `hT3` (`+coerce-lazy`), `hT4` (`+soft-done`),
  `hT5` (`+to-straight`): the links of the callees at the door of `member`, with the formulas of `MemLink.lean`;
* `hleaf` (**`HLeaf`**, the theorem `hLeaf_drv` of `LeafDoor.lean`): the
  Nock of `+callee-need` at the door, at the predicate `PM` of the walk, from the leaf that `BodyOne` hands in
  (`NLeafX`: the Nock of `+callee-compiled`).

On the model's side: the invariants of the state that the root has (`InvB`, `CallsCover`, `CallsIn`, `SccsOK`,
`InlInv`).  Paid inside: no hot jet (`tabX_hot`, by definition of the table: the top has no
`%jets` poke), (SOUND-COD) at depth 3 of the member's nomm (`sndD_member` under `tabOK_tabX`, `membersX`), the
table's `calls` (`tabX_calls`), the model of `+inlined` at the cache (`inlinedX_closing`), the library and the
bunt of `bell` at `compileSccContext`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- A class alone has one member. -/
theorem alone_single {T : Drv.Tab} {l : List Bell} (h : Drv.alone T l = true) : ∃ a, l = [a] := by
  unfold Drv.alone at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- **The leaf of T2 at the door of `member`** (proved by `hLeaf_drv`): at a table with no hot jet and the class `sc` of
`x`, inside the compile of that class entered at `c` (with `PX`, `J`) and driven by `V`, from the leaf that
`BodyOne` hands in (the link of `+callee-compiled` in the growing form, with the members' entries of `sure.cache`
kept), the Nock of `+callee-need` at the door of a member `b` whose `map-local` is `mN`: the read of the need of
`k` in the growing form, at the predicate `PM` of the walk of that member.  The door holds `scc = sc`,
`long-ska = [codeN (Frame.jetsNoun j pend) callsN held]`, `jets-hot = ~`, `top = ~`.

The premises `T.hot = none` and `(S x).1 = tapKeys sc` and the jets of the state bridge in `long-ska` are there
because the text without them is FALSE (at a table with a hot jet, at a set noun that is not the class, at a
`long-ska` with no `call.cole.jets`). -/
def HLeaf (lib : Lib) (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat)
    (sccs0 : KC) (c0 U : Drv.Cache) (x : Bell) (fcc : Noun) (D : Noun → Prop)
    (sc : FinMap Bell Unit) (j : JX FinMap Total.Regs) (pend codeN callsN : Noun) : Prop :=
  (∀ a, T.hot a = Option.none) → (S x).1 = tapKeys sc →
  ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → InlJ T S sccs0 c →
    ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
    (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
    (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
      InlJ T S sccs0 c1 → needN V k = some nd →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
        (fun c' => NLeafX (StepQ T S n) lib fcc D callsN compileSccContext (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) sccs0 c1 k nd c' ∧
          ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
    ∀ (p : List Bell) (b : Bell) (y : EFin) (c1 : KX sccs0) (mN : FinMap Bell (Straight TM)), b ∈ (S x).1 →
      MlNX (S x).1 y.1 y.2.1 mN →
      ∀ (k : Bell) (g1 : GenSf TM) (cc : CacheX) (nd : NeedOrd), g1.g.drop = false →
      PM T S n sccs0 c0 U x c c1 (p ++ [b]) cc → ∀ mi : Rets,
      (Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).need k = some nd →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 (p ++ [b])) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
        (readM fun e => (Drv.envOf T (S x).1 y.1 [] (over y.2.2 e)).need k) g1 cc (nd, g1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
            (memDoorK (genSfNoun g1 (Frame.cacheNoun cc) (C (A 0) mi.toNoun)) (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held))))
              (A 0) (mapN mN) b.toNoun))) Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (genSfNoun g1 (Frame.cacheNoun c') (C (A 0) mi.toNoun)))))

/-- **`BodyOne` at a class alone, on the pill** (the class-alone vertical (b1), closed up to the links of the
callees of `member`). -/
theorem bodyOne_alone_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : KC} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm} {func : Bell}
    {c0 U : Drv.Cache} {x : Bell} {sc : FinMap Bell Unit} {fcc : Noun} {D : Noun → Prop}
    (hB : InvB lib L) (hfc : ∃ e, Treap.get L.code func = some e)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs0.sccs)
    (hscc : ∀ a, Treap.has scc a = true ↔ CReach L.code func a ∧ CReach L.code a func)
    (hinl : InlInv L j inl) (hkey : Treap.get sccs0.sccs func = some scc) (hx : CReach L.code func x)
    (hsc : Treap.get sccs0.sccs x = some sc) (hmem : x ∈ tapKeys sc)
    (hS1 : (ordX sccFuelX L j sccs0.sccs scc x).1 = tapKeys sc)
    (hal : Drv.alone (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc x).1 = true)
    (hRT : RTable (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets)
    (hrets : RetsSccIs (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
      ((Treap.tap L.code).length + 1) sccs0.sccs compileSccContext
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) sc)
    (hT1 : ∀ (b : Bell) (cc : CacheX) (r : Nomm × CacheX),
      inlinedX L ((Treap.tap L.code).length + 1) b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C (C (Frame.codeNoun L.code)
        (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hT2 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache),
      RunGateText (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets x (FinMap.setNoun sc)
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) b.toNoun
        ml run V)
    (hleaf : HLeaf lib (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
      ((Treap.tap L.code).length + 1) sccs0 c0 U x fcc D sc j pend (Frame.codeNoun L.code) (callsNoun L))
    (hT3 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS)
      (g : GenSf TM) (cN : Noun) (mi : Rets), g.g.drop = false →
      ∀ r, coerceLazyLS ned less o laz g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C clFol (C (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
          (memDoorK (genSfNoun g cN (C (A 0) mi.toNoun)) (FinMap.setNoun sc)
            (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
            b.toNoun))) clFol =
          some (Tone.zero (genSfNoun r.2 cN (C (A 0) mi.toNoun))))
    (hT4 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (g : GenSf TM) (cN : Noun) (mi : Rets), g.g.drop = false →
      ∀ g', softDone (softEmit mi) TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (memDoorK (genSfNoun g cN (C (A 0) mi.toNoun)) (FinMap.setNoun sc)
          (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) b.toNoun)
          sdFol =
          some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (C (A 0) mi.toNoun)))))
    (hT5 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (g : Gen TM) (fr : Noun) (ned : Need) (o : Nat), g.drop = false →
      ∀ s, toStraightF g.cond g.blocks ned o = some s → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C tsFol (C (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0)) (C (A 0) (A o))))
          (memDoorK (genNoun g fr) (FinMap.setNoun sc)
            (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
            b.toNoun))) tsFol =
          some (Tone.zero (Straight.toNoun s))) :
    BodyOne (coX sccs0) (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) c0 U x
      (InlJ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0)
      (NSccX (StepQ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1)) lib Gen.CompileScc.formula3
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) compileSccContext sccs0)
      (NLeafX (StepQ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1)) lib fcc D (callsNoun L) compileSccContext
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) sccs0) := by
  refine bodyOne_alone_pill (c0 := c0) (U := U) compileSccContext_layer2 csiBell_compileSccContext (tabX_calls sccFuelX L j sccs0.sccs scc inl) hsc
    hmem hS1 hal (fun _ h => h) hrets ?_
  intro c cR hPc hJc hsure V hVU hVn hVs hleafX p b q hsplit y y' c1 hfin hPc1 hI
  -- the class has one member: `p` is empty and `b` is `x`
  obtain ⟨a, ha⟩ := alone_single hal
  have hxa : x = a := by
    have : x ∈ (ordX sccFuelX L j sccs0.sccs scc x).1 := hS1 ▸ hmem
    rw [ha] at this
    exact List.mem_singleton.mp this
  have hb : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).1 := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  have hba : b = a := by
    rw [ha] at hb
    exact List.mem_singleton.mp hb
  have hbx : b = x := hba.trans hxa.symm
  have hp : p = [] := by
    rw [ha] at hsplit
    cases p with
    | nil => rfl
    | cons h t =>
      have := congrArg List.length hsplit
      simp at this
  have hbp : b ∉ p := by
    rw [hp]
    exact List.not_mem_nil
  have hsnd : ∀ nm, (tabX sccFuelX L j sccs0.sccs scc inl).inl x = some nm →
      SndD (tabX sccFuelX L j sccs0.sccs scc inl).code 3 nm := by
    intro nm hnm
    obtain ⟨e, he⟩ := creach_code hin hx hfc
    refine sndD_member (QRet.tabOK_tabX hB sccFuelX sccs0.sccs scc inl)
      (membersX hB hcov hin hS hscc hinl (b := x) (by rw [he]; rfl)) ?_ hnm
    have hx1 : x ∈ (ordX sccFuelX L j sccs0.sccs scc x).1 := hS1 ▸ hmem
    exact (sccOrd_mem _ _ x x).mpr hx1
  refine ifx_step_run hVU hVs hsplit hbp hfin hI hPc1 hJc hRT (RunSpec.Drv.tabX_hot sccFuelX L j sccs0.sccs scc inl)
    (L := L)
    (flag (Drv.alone (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc))) (jugN (kidsJ L sc)) Gen.CompileScc.formula3
    (FinMap.setNoun sc) (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
    (Frame.cacheNoun cR.1) (heldRead_long _ _ _ j.held b) rfl ?_ (fun nm hnm => hsnd nm (hbx ▸ hnm)) (hT1 b)
    (fun mN => hT2 b mN y.1 y.2.2 V)
    (fun mN hMl => hleaf (RunSpec.Drv.tabX_hot sccFuelX L j sccs0.sccs scc inl) hS1 c hPc hJc V hVU hVn hVs hleafX p b y
      c1 mN hb hMl)
    (hT3 b) (hT4 b) (hT5 b)
  intro nm hnm I hI'
  obtain ⟨J, h1, h2, -⟩ := inlinedX_closing hcov hin hS hscc hinl hkey c1.1 c1.2 (hbx ▸ hx) hnm I hI'
  exact ⟨J, h1, h2⟩

end Formalization.Link
