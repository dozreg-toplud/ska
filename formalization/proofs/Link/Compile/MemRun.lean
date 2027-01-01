import proofs.Link.Compile.MemOpen
import proofs.Link.Compile.MemStep
import proofs.Link.Compile.RunInst
import proofs.Link.Compile.NeedRead
import proofs.generated.Link.CalleeNeed.SecondFact

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The member step of the final pass at `keep` `|`, from the links of the callees

`ifx_step` (`MemStep.lean`) reduces the member step of the final pass to the walk's link `hrun`.  Here `hrun` is
PROVED at `keep` `|` (**`ifx_step_run`**), from:

* the model of `+inlined` at the Nock's cache (`hinlM`: `inlinedX_closing` at the state) and its link T1 (`hT1`);
* the gate of `+run` at the cache that `+inlined` left, T2 (`hT2`, the definition **`RunGateText`**), with its leaf `hcn` (the
  Nock of `+callee-need` at the door) at the predicate `PM` of this walk, and the tie of `sure` (proved here);
* `memDone_open` (`MemOpen.lean`) behind the walk: T3, T4, T5.

`+inlined` is entered at `b` IN FRONT of the walk (Hoon 4158), so the walk starts at the cache `setInl c1 J`.
The driver's model reads `nary.cache` and `sure.cache` only (`cacheOf`), so the view, `PX` and the chain `RX` at
`setInl c1 J` are those of `c1`, by unfolding.

`PM c c1 ent c'` is what holds of the Nock's cache `c'` in the walk: `PX`, the members' entries of `sure.cache`
are as at `c1` (the cache at which the roll gate was entered), and `InlI` from the class's entry cache `c` at the
members entered (`ent`).  `InlI.inlTab`: `InlTab` goes from the entry cache of a class to every cache with `InlI`
(the source of `InlTab` inside a class); `InlI.enter`, `InlI.step`: one more entry of `+inlined`, one more step
of the compile on demand.

The clause of `IFX` at `keep` `|` ("the keys of `ml` are in `pre`") gives that `b` has no entry in `map-local`
(`hprev`) and that the model's `member` is at `prev = none`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## T2 at the door of `member` -/

/-- **T2 at the door of `member`**: the gate of `+run` at `mono` `|`, on the walk of the member step of the class of
`x` under the tables `ml`, `run`, driven by the cache `V`.  The door is `memDoorK GEN scN lsN jhN mlN bN = [memBat GEN
compGate [scN lsN jhN mlN ~ bN] compileSccContext]`, `GEN = genSfNoun g (cacheNoun c) [~ mi]`
(`mi` is `mine.gen`, the shape the member returns its product in; `R` is the table of shapes the driver compiles with); `runFol` is the formula of the gate of
`+run:comp` on the pill, `Gen.CalleeNeed.formula1` the formula of the gate of `+callee-need`.

The nomm is the inlined body of a member whose bell is the door's (`T.inl b = some nm`, `b ∈ (S x).1`, `bN =
b.toNoun`).  Over every nomm with `SndD` the text would be false: at a `%mean` whose bell has no code the model
returns (its `konst` reads "no constant") and `+mean-konst` crashes at `(~(got by code) b)` (Hoon 4997, 5420, 2211). -/
def RunGateText (T : Drv.Tab) (S : Bell → List Bell × List Bell) (R : RTbl) (x : Bell) (scN lsN jhN mlN bN : Noun)
    (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache) : Prop :=
  ∀ (P : CacheX → Prop) (mi : Rets),
    RunLaws (CacheLe (S x).1) P (viewX (coR R) S x)
      (fun C => (Drv.envOf T (S x).1 ml [] (over run C)).withMine mi) V →
    -- the leaf `hcn` (section 2)
    (∀ (b : Bell) (g1 : GenSf TM) (c1 : CacheX) (nd : NeedOrd), g1.g.drop = false → P c1 →
      (Drv.envOf T (S x).1 ml [] (over run V)).need b = some nd →
      ArmGrow (RX (coR R) T S x) P (viewX (coR R) S x) (BX (coR R) S x)
        (readM fun e => (Drv.envOf T (S x).1 ml [] (over run e)).need b) g1 c1 (nd, g1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C b.toNoun
            (memDoorK (genSfNoun g1 (Frame.cacheNoun c1) (C (A 0) mi.toNoun)) scN lsN jhN mlN bN)))
            Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (genSfNoun g1 (Frame.cacheNoun c') (C (A 0) mi.toNoun)))))) →
    -- the tie of `sure` (section 3): behind the read of the need of `b`
    (∀ (c1 : CacheX) (b : Bell) (nd : NeedOrd), P c1 →
      (Drv.envOf T (S x).1 ml [] (over run (viewX (coR R) S x c1))).need b = some nd →
      (Drv.envOf T (S x).1 ml [] (over run V)).need b = some nd →
      calleeSureX c1 b = (Drv.envOf T (S x).1 ml [] (over run V)).sure b) →
    ∀ (nm : Nomm) (b : Bell), b ∈ (S x).1 → bN = b.toNoun → T.inl b = some nm → SndD T.code 3 nm →
      -- the tie of `rets` (`+callee-rets`): at a callee of the nomm, `rets.cache` has the entry of the driver
      (∀ k ∈ nommCallees nm, ∀ c1 : CacheX, P c1 → ∀ rt, Drv.get V.rets k = some rt →
        Treap.get c1.rest.rets k = some rt) →
      ∀ (c : CacheX), P c → ∀ rs,
      runLCS2 (S := LS) (Map := TM) ((Drv.envOf T (S x).1 ml [] (over run V)).withMine mi) (sndOf T.code) nm
        CGoalL.done [] (GenSf.ofGen gen0) = some rs →
      ArmGrow (RX (coR R) T S x) P (viewX (coR R) S x) (BX (coR R) S x)
        (fun C => runLCS2 (S := LS) (Map := TM) ((Drv.envOf T (S x).1 ml [] (over run C)).withMine mi)
          (sndOf T.code) nm CGoalL.done []) (GenSf.ofGen gen0) c rs
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C runFol (C (C (A 1) (C (Nomm.toNoun nm) (C (C (A 1701736292) (A 0)) (A 0))))
            (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (C (A 0) mi.toNoun)) scN lsN jhN mlN bN))) runFol =
            some (Tone.zero (C (nextNoun rs.1) (genSfNoun rs.2 (Frame.cacheNoun c') (C (A 0) mi.toNoun)))))

/-! ## `InlI` along a class -/

section Inl

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {X ent : List Bell}

/-- **`InlTab` inside a class**: from the entry cache of the class to every cache with `InlI`. -/
theorem InlI.inlTab {c c' : CacheX} (h : InlI T S n X ent c c') (hI : InlTab T c.rest.inl) :
    InlTab T c'.rest.inl := by
  obtain ⟨-, -, -, bs, -, f⟩ := h
  exact InlTab.char hI (inlRoots_char n bs _ _ f)

/-- A good table of shapes stays good inside a class. -/
theorem InlI.good {c c' : CacheX} (h : InlI T S n X ent c c') (hI : RGood T S (rtab c.rest.rets)) :
    RGood T S (rtab c'.rest.rets) := h.2.2.1.good hI

/-- What holds at the entry cache of a class holds at every cache with `InlI`. -/
theorem InlI.inlJ {sccs0 : KC} {c c' : KX sccs0} (h : InlI T S n X ent c.1 c'.1) (hJ : InlJ T S sccs0 c) : InlJ T S sccs0 c' :=
  ⟨h.inlTab hJ.inl, h.good hJ.good⟩

/-- **`rets.cache` inside a class has the entry of the driver's table at every member**, `mine.gen` of `member`. -/
theorem InlI.rets_mem {R : RTbl} (hR : RTable T S R) {c c' : CacheX} (h : InlI T S n X ent c c')
    (hI : RGood T S (rtab c.rest.rets)) {b : Bell} (hb : b ∈ X) : Treap.get c'.rest.rets b = Drv.get R b :=
  (hR.agree (h.good hI) (h.2.2.1.has b (Or.inl hb))).symm

/-- **And at every callee of a member** (`+callee-rets`): the keys of `rets.cache` are closed under the callees. -/
theorem InlI.rets_kid {R : RTbl} (hR : RTable T S R) {c c' : CacheX} (h : InlI T S n X ent c c')
    (hI : RGood T S (rtab c.rest.rets)) {b k : Bell} (hb : b ∈ X) (hk : k ∈ retsKids T b) :
    Treap.get c'.rest.rets k = Drv.get R k :=
  (hR.agree (h.good hI) ((hasR_iff _ k).mp
    ((h.good hI).closed.kid b ((hasR_iff _ b).mpr (h.2.2.1.has b (Or.inl hb))) k hk))).symm

/-- One more entry of `+inlined`, at `b`. -/
theorem InlI.enter {c c1 : CacheX} {b : Bell} {J : FinMap Bell Nomm} (h : InlI T S n X ent c c1)
    (hE : inlEnterO T S n c1.rest.inl b = some J) : InlI T S n X (ent ++ [b]) c (setInl c1 J) := by
  obtain ⟨hm, hg, hr, bs, hbs, f⟩ := h
  refine ⟨hm, hg, hr, bs ++ [b], fun a => ?_, foldlM_app _ _ _ _ _ _ f ?_⟩
  · show a ∈ bs ++ [b] ↔ (a ∈ ent ++ [b] ∨ (Treap.get c1.nary a ≠ none ∧ Treap.get c.nary a = none) ∨
      (Treap.get c1.rest.rets a ≠ none ∧ Treap.get c.rest.rets a = none))
    rw [List.mem_append, List.mem_append, hbs a]
    exact ⟨fun h => h.elim (fun h => h.imp Or.inl id) (fun h => Or.inl (Or.inr h)),
      fun h => h.elim (fun h => h.imp Or.inl id) (fun h => Or.inl (Or.inr h))⟩
  · show [b].foldlM (inlEnterO T S n) c1.rest.inl = some J
    simp [List.foldlM, hE]

/-- One more step of the compile on demand (`StepQ` of `NLeafX`), where `nary.cache` only grows. -/
theorem InlI.step {c c1 c2 : CacheX} (h : InlI T S n X ent c c1) (h2 : StepQ T S n c1 c2)
    (hm2 : ∀ b, Treap.get c1.nary b ≠ none → Treap.get c2.nary b ≠ none) : InlI T S n X ent c c2 := by
  obtain ⟨e1, hg, r1, bs1, hb1, f1⟩ := h
  obtain ⟨e2, r2, bs2, hb2, f2⟩ := h2
  refine ⟨e2.trans e1, fun b hb => hm2 b (hg b hb), r1.trans r2 fun b => ?_, bs1 ++ bs2, fun b => ?_,
    foldlM_app _ _ _ _ _ _ f1 f2⟩
  · rw [new_trans hg hm2 b, or_assoc]
  · rw [List.mem_append, hb1 b, hb2 b, new_trans hg hm2 b, new_trans r1.keep r2.keep b]
    constructor
    · rintro ((h | h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | (h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)

end Inl

/-! ## The member step -/

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-- **What holds of the Nock's cache in the walk of a member step** of the class of `x` entered at `c`, whose
roll gate was entered at `c1`, with `+inlined` entered at the members `ent`. -/
def PM (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (sccs0 : KC)
    (c0 U : Drv.Cache) (x : Bell) (c c1 : KX sccs0) (ent : List Bell) (c' : CacheX) : Prop :=
  ∃ h : c'.sccs = sccs0.sccs, PX (coX sccs0) T S c0 U x ⟨c', h⟩ ∧
    (∀ a ∈ (S x).1, Drv.get (coR sccs0.rets c').sure a = Drv.get (coX sccs0 c1).sure a) ∧
    InlI T S n (S x).1 ent c.1 c'

/-- **The member step of the final pass at `keep` `|`, from the links of the callees.**  `N.fin false` is the gate
of the roll of `final` on the pill (`hNfin`; `classNX` has it by `rfl`).  `hbp`: the member is not done yet. -/
theorem ifx_step_run {N : ClassN} {W : Option Noun} {c : KX sccs0} {V : Drv.Cache}
    (hVU : CacheLe [] V U) (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none)
    {p q : List Bell} {b : Bell} (hsplit : (S x).1 = p ++ b :: q) (hbp : b ∉ p) {y y' : EFin} {c1 : KX sccs0}
    (h : finalOneE T (S x).1 false V y b = some y') (hI : IFX T S n sccs0 N W x c false p y c1)
    (hPc1 : PX (coX sccs0) T S c0 U x c1) (hJ : InlJ T S sccs0 c) (hRT : RTable T S sccs0.rets) (hhot : ∀ a, T.hot a = Option.none)
    {L : LongB FinMap} (dn kd F scN lsN crest0 : Noun)
    (hheld : HeldRead lsN b.toNoun (T.held b))
    (hNfin : N.fin false = finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C (A 0) crest0))) compileSccContext) (flag false))
    (hinlM : ∀ nm, T.inl b = some nm → ∀ I : FinMap Bell Nomm, InlTab T I →
      ∃ J, inlinedX L n b (setInl c1.1 I) = some (nm, setInl c1.1 J) ∧ inlEnterO T S n I b = some J)
    (hsnd : ∀ nm, T.inl b = some nm → SndD T.code 3 nm)
    (hT1 : ∀ (cc : CacheX) (r : Nomm × CacheX), inlinedX L n b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C lsN (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hT2 : ∀ mN : FinMap Bell (Straight TM), RunGateText T S sccs0.rets x scN lsN (A 0) (mapN mN) b.toNoun y.1 y.2.2 V)
    (hcn : ∀ mN : FinMap Bell (Straight TM), MlNX (S x).1 y.1 y.2.1 mN →
      ∀ (k : Bell) (g1 : GenSf TM) (cc : CacheX) (nd : NeedOrd), g1.g.drop = false →
      PM T S n sccs0 c0 U x c c1 (p ++ [b]) cc → ∀ mi : Rets,
      (Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).need k = some nd →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 (p ++ [b])) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
        (readM fun e => (Drv.envOf T (S x).1 y.1 [] (over y.2.2 e)).need k) g1 cc (nd, g1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
            (memDoorK (genSfNoun g1 (Frame.cacheNoun cc) (C (A 0) mi.toNoun)) scN lsN (A 0) (mapN mN) b.toNoun))) Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (genSfNoun g1 (Frame.cacheNoun c') (C (A 0) mi.toNoun))))))
    (hT3 : ∀ (mN : FinMap Bell (Straight TM)) (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) (g : GenSf TM)
      (cN : Noun) (mi : Rets), g.g.drop = false →
      ∀ r, coerceLazyLS ned less o laz g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C clFol (C (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
          (memDoorK (genSfNoun g cN (C (A 0) mi.toNoun)) scN lsN (A 0) (mapN mN) b.toNoun))) clFol =
          some (Tone.zero (genSfNoun r.2 cN (C (A 0) mi.toNoun))))
    (hT4 : ∀ (mN : FinMap Bell (Straight TM)) (g : GenSf TM) (cN : Noun) (mi : Rets), g.g.drop = false →
      ∀ g', softDone (softEmit mi) TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (memDoorK (genSfNoun g cN (C (A 0) mi.toNoun)) scN lsN (A 0) (mapN mN) b.toNoun) sdFol =
          some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (C (A 0) mi.toNoun)))))
    (hT5 : ∀ (mN : FinMap Bell (Straight TM)) (g : Gen TM) (fr : Noun) (ned : Need) (o : Nat), g.drop = false →
      ∀ s, toStraightF g.cond g.blocks ned o = some s → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C tsFol (C (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0)) (C (A 0) (A o))))
          (memDoorK (genNoun g fr) scN lsN (A 0) (mapN mN) b.toNoun))) tsFol =
          some (Tone.zero (Straight.toNoun s))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => finalOneE T (S x).1 false C y b) y c1 y' (IFX T S n sccs0 N W x c false (p ++ [b]) y') := by
  have hb : b ∈ (S x).1 := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, -, hkeys, hmlk, ⟨⟨hs1, hs2⟩, hinl⟩, -⟩ := id hI
  have hinl' : InlI T S n (S x).1 p c.1 c1.1 := hinl
  -- `b` has no entry in the restated function's tables
  have hy1 : Drv.get y.1 b = Option.none := by
    cases hg : Drv.get y.1 b with
    | none => rfl
    | some v => exact absurd (hmlk rfl b (by rw [hg]; rfl)) hbp
  have hy2 : Drv.get y.2.1 b = Option.none := by
    cases hg : Drv.get y.2.1 b with
    | none => rfl
    | some v => exact absurd ((hkeys b).mp (by rw [hg]; rfl)) hbp
  refine ifx_step hVs (rets_of_PX hPc1 hVU) hsplit h hI
    (fun c' : KX sccs0 => PM T S n sccs0 c0 U x c c1 (p ++ [b]) c'.1)
    (fun c' hP => by
      obtain ⟨hh, hpx, hsu, -⟩ := hP
      exact ⟨hpx, hsu⟩) ?_
  intro mN hMl nm hnm mi hmi rs hrs
  have hprev : Treap.get mN b = none := by
    rw [hMl.1 b, hy2, hy1]
    rfl
  -- `+inlined` in front of the walk
  obtain ⟨J, hX, hE⟩ := hinlM nm hnm c1.1.rest.inl (hinl'.inlTab hJ.inl)
  have hX' : inlinedX L n b c1.1 = some (nm, setInl c1.1 J) := hX
  have hi := nock_of_minkR (hT1 c1.1 _ hX' (A 0) [])
  -- the predicate of the walk at the cache that `+inlined` left
  have hP1 : PM T S n sccs0 c0 U x c c1 (p ++ [b]) (setInl c1.1 J) :=
    ⟨c1.2, hPc1, fun _ _ => rfl, hinl'.enter hE⟩
  have W0 : RunLaws (CacheLe (S x).1) (PX (coR sccs0.rets : CacheX → Drv.Cache) T S c0 U x)
      (viewX (coR sccs0.rets : CacheX → Drv.Cache) S x)
      (fun C => (Drv.envOf T (S x).1 y.1 [] (over y.2.2 C)).withMine mi) V :=
    (runLaws_X y.1 [] y.2.2 (fun _ hb => hb) hVU hVs).withMine mi
  have W : RunLaws (CacheLe (S x).1) (PM T S n sccs0 c0 U x c c1 (p ++ [b])) (viewX (coR sccs0.rets) S x)
      (fun C => (Drv.envOf T (S x).1 y.1 [] (over y.2.2 C)).withMine mi) V :=
    ⟨W0.le, fun cc hP => by
      obtain ⟨hh, hpx, -, -⟩ := hP
      exact W0.drv cc hpx⟩
  -- the tie of `sure`
  have hsur : ∀ (cc : CacheX) (k : Bell) (nd : NeedOrd), PM T S n sccs0 c0 U x c c1 (p ++ [b]) cc →
      (Drv.envOf T (S x).1 y.1 [] (over y.2.2 (viewX (coR sccs0.rets) S x cc))).need k = some nd →
      (Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).need k = some nd →
      calleeSureX cc k = (Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).sure k := by
    intro cc k nd hP h1 h0
    refine Eq.trans ?_ ((W.drv cc hP).sure k nd h1 h0)
    obtain ⟨hh, -, hsu, -⟩ := hP
    show (Treap.get cc.rest.sure k).getD NeedOrd.none =
      Drv.sureOf T (over y.2.2 (viewX (coR sccs0.rets) S x cc)) k
    unfold Drv.sureOf
    rw [hhot k]
    show _ = (Drv.get (y.2.2 ++ (stripS (coR sccs0.rets cc) (S x).1).sure) k).getD NeedOrd.none
    rw [Total.get_append, ← get_tap (M := FinMap) cc.rest.sure k]
    by_cases hk : k ∈ (S x).1
    · rw [stripS_sure_in hk, ← hs1 k hk, ← hsu k hk]
      show (Drv.get (coR sccs0.rets cc).sure k).getD NeedOrd.none = _
      cases Drv.get (coR sccs0.rets cc).sure k <;> rfl
    · rw [stripS_sure_out hk, hs2 k hk]
      rfl
  -- the ties of `rets`
  have hVR : V.rets = sccs0.rets := rets_of_PX hPc1 hVU
  have hcr : ∀ k ∈ nommCallees nm, ∀ cc : CacheX, PM T S n sccs0 c0 U x c c1 (p ++ [b]) cc → ∀ rt,
      Drv.get V.rets k = some rt → Treap.get cc.rest.rets k = some rt := by
    intro k hk cc hP rt hrt
    obtain ⟨-, -, -, hin⟩ := hP
    rw [hin.rets_kid hRT hJ.good hb (retsKids_inl hnm hk), ← hVR]
    exact hrt
  have hmine : Treap.get (setInl c1.1 J).rest.rets b = some mi := by
    show Treap.get c1.1.rest.rets b = some mi
    rw [hinl'.rets_mem hRT hJ.good hb, ← hVR]
    exact hmi
  obtain ⟨c', asks, hR, hP, hG, hN⟩ := hT2 mN (PM T S n sccs0 c0 U x c c1 (p ++ [b])) mi W
    (fun k g1 cc nd hd hP hn => hcn mN hMl k g1 cc nd hd hP mi hn) hsur nm
    b (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self) rfl hnm (hsnd nm hnm) hcr (setInl c1.1 J) hP1 rs hrs
  obtain ⟨hs', hPX', hsure', hinl2⟩ := id hP
  refine ⟨⟨c', hs'⟩, asks, hR, hP, hG, hinl2, fun o ho => ?_⟩
  rw [hy1] at ho
  have hwas : Treap.get c'.rest.sure b = Drv.get y.2.2 b := by
    rw [← get_tap (M := FinMap) c'.rest.sure b, ← hs1 b hb]
    exact hsure' b hb
  have hr := nock_of_minkR (hN (A 0) [])
  rw [hNfin]
  exact memDone_open _ _ b nm _ _ false _ o ho mN hprev (Frame.cacheNoun c1.1) c' hwas dn kd F scN lsN (A 0) crest0
    hheld (retsRead_cache hmine) rs.1 rs.2 hrs hi hr (fun ned less o laz g cN => hT3 mN ned less o laz g cN mi)
    (fun g cN => hT4 mN g cN mi) (hT5 mN)

end Step

end Formalization.Link
