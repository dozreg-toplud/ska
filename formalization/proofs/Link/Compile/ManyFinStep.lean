import proofs.Link.Compile.ManyFinOpen
import proofs.Link.Compile.MemRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The member step of the roll of `final &`, from the links of the callees

`ifxT_step_run` is the counterpart of `ifx_step_run` (`MemRun.lean`) at `keep` `&`: the member step of the final pass of
a class that is NOT alone, behind the sweeps.  What differs from `keep` `|`:

* `+inlined` was entered at the members of the sweeps too, so the predicate of the walk is `PM` at the list
  `(S x).2 ++ (p ++ [b])` (the DFS order, then the members of the final roll so far);
* the bell may have an entry in `map-local` (the sweeps leave a shape `[need 0 ~]` for every member they
  compiled; the model's `member` is then at `prev = some need`).  The step splits on the restated function's table:
  no entry is `memDone_open` at `keep` `&`, an entry is `memDoneP_open` (`ManyFinOpen.lean`), whose Nock is the
  branch of `member` with `+msg-need-ord-kept` and, where the shape was pessimized, `+coerce-soft`;
* `hbp`, the member is not yet done in this roll, is what gives "no straight at `b` yet"; at the instance it
  follows from "the class list has no repeats" (`ManyFin.lean`: `tapKeys_nodup`, from `finTap_pairwise`).

`hCS` is the text of `+coerce-soft` at the door of `member`, with the ring of the bell read off the table
(`T.cole b`, which is the `ring` of the model's environment). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-- **The member step of the final pass at `keep` `&`, from the links of the callees.**  `N.fin true` is the gate
of the roll of `final` on the pill (`hNfin`; `classNF` has it by `rfl`).  `hbp`: the member is not done yet in
this roll. -/
theorem ifxT_step_run {N : ClassN} {W : Option Noun} {c : KX sccs0} {V : Drv.Cache}
    (hVU : CacheLe [] V U) (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none)
    {p q : List Bell} {b : Bell} (hsplit : (S x).1 = p ++ b :: q) (hbp : b ∉ p) {y y' : EFin} {c1 : KX sccs0}
    (h : finalOneE T (S x).1 true V y b = some y') (hI : IFX T S n sccs0 N W x c true p y c1)
    (hPc1 : PX (coX sccs0) T S c0 U x c1) (hJ : InlJ T S sccs0 c) (hRT : RTable T S sccs0.rets) (hhot : ∀ a, T.hot a = Option.none)
    {L : LongB FinMap} (dn kd F scN lsN crest0 : Noun) (hheld : HeldRead lsN b.toNoun (T.held b))
    (hNfin : N.fin true = finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C (A 0) crest0))) compileSccContext) (flag true))
    (hinlM : ∀ nm, T.inl b = some nm → ∀ I : FinMap Bell Nomm, InlTab T I →
      ∃ J, inlinedX L n b (setInl c1.1 I) = some (nm, setInl c1.1 J) ∧ inlEnterO T S n I b = some J)
    (hsnd : ∀ nm, T.inl b = some nm → SndD T.code 3 nm)
    (hT1 : ∀ (cc : CacheX) (r : Nomm × CacheX), inlinedX L n b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C lsN (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hT2 : ∀ mN : FinMap Bell (Straight TM), RunGateText T S sccs0.rets x scN lsN (A 0) (mapN mN) b.toNoun y.1 y.2.2 V)
    (hcn : ∀ mN : FinMap Bell (Straight TM), MlNX (S x).1 y.1 y.2.1 mN →
      ∀ (k : Bell) (g1 : GenSf TM) (cc : CacheX) (nd : NeedOrd), g1.g.drop = false →
      PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b]) cc → ∀ mi : Rets,
      (Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).need k = some nd →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b])) (viewX (coR sccs0.rets) S x)
        (BX (coR sccs0.rets) S x)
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
          some (Tone.zero (Straight.toNoun s)))
    (hCS : ∀ (mN : FinMap Bell (Straight TM)) (g : Gen TM) (cN sfN spN : Noun) (mi : Rets) (np : NeedOrd) (ned : Need) (o : Nat),
      g.drop = false →
      ∀ r, coerceSoftM mi b (T.cole b) np ned o g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C csFol (C (C np.toNoun (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0))
            (C (A 0) (A o)))))
          (memDoorK (genNoun g (C cN (C sfN (C spN (C (A 0) mi.toNoun))))) scN lsN (A 0) (mapN mN) b.toNoun))) csFol =
          some (Tone.zero (C (C (A 1954047342) (C (C (C (needNoun r.1.1) (A 0)) (A 0)) (C (A 0) (A r.1.2))))
            (genNoun r.2 (C cN (C sfN (C spN (C (A 0) mi.toNoun)))))))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => finalOneE T (S x).1 true C y b) y c1 y' (IFX T S n sccs0 N W x c true (p ++ [b]) y') := by
  have hb : b ∈ (S x).1 := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, -, hkeys, -, ⟨⟨hs1, hs2⟩, hinl⟩, -⟩ := id hI
  have hinl' : InlI T S n (S x).1 ((S x).2 ++ p) c.1 c1.1 := hinl
  -- `b` has no straight yet in the restated function's tables
  have hy2 : Drv.get y.2.1 b = Option.none := by
    cases hg : Drv.get y.2.1 b with
    | none => rfl
    | some v => exact absurd ((hkeys b).mp (by rw [hg]; rfl)) hbp
  have hVR : V.rets = sccs0.rets := rets_of_PX hPc1 hVU
  refine ifx_step hVs hVR hsplit h hI
    (fun c' : KX sccs0 => PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b]) c'.1)
    (fun c' hP => by
      obtain ⟨hh, hpx, hsu, -⟩ := hP
      exact ⟨hpx, hsu⟩) ?_
  intro mN hMl nm hnm mi hmi rs hrs
  -- `+inlined` in front of the walk
  obtain ⟨J, hX, hE⟩ := hinlM nm hnm c1.1.rest.inl (hinl'.inlTab hJ.inl)
  have hX' : inlinedX L n b c1.1 = some (nm, setInl c1.1 J) := hX
  have hi := nock_of_minkR (hT1 c1.1 _ hX' (A 0) [])
  -- the predicate of the walk at the cache that `+inlined` left
  have hP1 : PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b]) (setInl c1.1 J) :=
    ⟨c1.2, hPc1, fun _ _ => rfl, hinl'.enter hE⟩
  have W0 : RunLaws (CacheLe (S x).1) (PX (coR sccs0.rets : CacheX → Drv.Cache) T S c0 U x)
      (viewX (coR sccs0.rets : CacheX → Drv.Cache) S x)
      (fun C => (Drv.envOf T (S x).1 y.1 [] (over y.2.2 C)).withMine mi) V :=
    (runLaws_X y.1 [] y.2.2 (fun _ hb => hb) hVU hVs).withMine mi
  have W : RunLaws (CacheLe (S x).1) (PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b])) (viewX (coR sccs0.rets) S x)
      (fun C => (Drv.envOf T (S x).1 y.1 [] (over y.2.2 C)).withMine mi) V :=
    ⟨W0.le, fun cc hP => by
      obtain ⟨hh, hpx, -, -⟩ := hP
      exact W0.drv cc hpx⟩
  -- the tie of `sure`
  have hsur : ∀ (cc : CacheX) (k : Bell) (nd : NeedOrd), PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b]) cc →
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
  have hcr : ∀ k ∈ nommCallees nm, ∀ cc : CacheX, PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b]) cc → ∀ rt,
      Drv.get V.rets k = some rt → Treap.get cc.rest.rets k = some rt := by
    intro k hk cc hP rt hrt
    obtain ⟨-, -, -, hin⟩ := hP
    rw [hin.rets_kid hRT hJ.good hb (retsKids_inl hnm hk), ← hVR]
    exact hrt
  have hmine : Treap.get (setInl c1.1 J).rest.rets b = some mi := by
    show Treap.get c1.1.rest.rets b = some mi
    rw [hinl'.rets_mem hRT hJ.good hb, ← hVR]
    exact hmi
  obtain ⟨c', asks, hR, hP, hG, hN⟩ := hT2 mN (PM T S n sccs0 c0 U x c c1 ((S x).2 ++ p ++ [b])) mi W
    (fun k g1 cc nd hd hP hn => hcn mN hMl k g1 cc nd hd hP mi hn) hsur nm b hb rfl hnm (hsnd nm hnm) hcr (setInl c1.1 J) hP1 rs hrs
  obtain ⟨hs', hPX', hsure', hinl2⟩ := id hP
  have hinl3 : InlI T S n (S x).1 ((S x).2 ++ (p ++ [b])) c.1 c' := by
    rw [← List.append_assoc]
    exact hinl2
  refine ⟨⟨c', hs'⟩, asks, hR, hP, hG, hinl3, fun o ho => ?_⟩
  have hwas : Treap.get c'.rest.sure b = Drv.get y.2.2 b := by
    rw [← get_tap (M := FinMap) c'.rest.sure b, ← hs1 b hb]
    exact hsure' b hb
  have hr := nock_of_minkR (hN (A 0) [])
  rw [hNfin]
  cases hy1 : Drv.get y.1 b with
  | none =>
    rw [hy1] at ho
    have hprev : Treap.get mN b = none := by
      rw [hMl.1 b, hy2, hy1]
      rfl
    exact memDone_open _ _ b nm _ _ true _ o ho mN hprev (Frame.cacheNoun c1.1) c' hwas dn kd F scN lsN (A 0) crest0
      hheld (retsRead_cache hmine) rs.1 rs.2 hrs hi hr
      (fun ned less o laz g cN => hT3 mN ned less o laz g cN mi) (fun g cN => hT4 mN g cN mi) (hT5 mN)
  | some nd =>
    rw [hy1] at ho
    have hprev : Treap.get mN b = some (holdS nd) := by
      rw [hMl.1 b, hy2, hy1]
      rfl
    exact memDoneP_open _ _ b nm _ _ true _ o mN (holdS nd) hprev ho (Frame.cacheNoun c1.1) c' hwas dn kd F scN lsN
      (A 0) crest0 hheld (retsRead_cache hmine) rs.1 rs.2 hrs hi hr
      (fun ned less o laz g cN => hT3 mN ned less o laz g cN mi) (fun g cN => hT4 mN g cN mi) (hT5 mN)
      (fun g cN sfN spN => hCS mN g cN sfN spN mi)

end Step

end Formalization.Link
