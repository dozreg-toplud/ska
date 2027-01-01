import proofs.Link.Compile.BodyAlone

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The member step of the final pass against the invariant `IFX`

**`ifx_step`**: `hF` of `armGrowK_alone` / `armGrowK_many` with the invariant `IFX` (`BodyInv.lean`), from the
link of the walk of `member` at `%done` in ONE exact form (`hrun`).  It is the form of `finalOneE_arm`
(`Member.lean`: an `ArmGrow` of the walk `runLCS2` under the driver's environment, from the cache `c1` at which
the roll gate is entered), with the Nock's side said: behind the walk, at the cache `c'`,

* `InlI` from the entry cache of the class to `c'`, at the members entered with `b` among them (`+inlined` is
  entered at `b` in front of the walk, Hoon 4158; the compiles on demand of the walk enter it below);
* for the product `o` of the model's `memberDone` (the walk and the arms behind it, at the driving cache), the
  roll gate of `final` on `[b m cache(c1)]` returns `[(put m b o.str) cache(sureSet c' b o.sur)]`: the map with
  the straight (Hoon 4273), and the cache of the walk with `sure.cache` written at `b` (4224).

`P'` is the predicate at which the walk's link is taken (a binder of the theorem of the gate): it must give `PX` and
that the members' entries of `sure.cache` are as at `c1` (the leaf of `BodyLink` hands both on).

What the proof does: the member step of the restated function (`finalOneE_arm`), then the witness cache is `sureSet c' b
o.sur`, whose view is the view of `c'` (`stripS_sureSet`), so the chain of asks, `PX` and the model's side carry
over; the relations of `IFX` at the new tables are read off the puts.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

theorem drv_get_put {α : Type} (l : Drv.Tbl α) (b : Bell) (v : α) (a : Bell) :
    Drv.get (Drv.put l b v) a = if b = a then some v else Drv.get l a := rfl

theorem rollB_snoc (step : Noun → Noun → Option Noun) (p : List Bell) (b : Bell) (a0 acc : Noun)
    (h : rollB step p a0 = some acc) : rollB step (p ++ [b]) a0 = step acc b.toNoun := by
  unfold rollB at h ⊢
  rw [List.foldlM_append, h]
  simp [List.foldlM]

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-- The view of a cache of the Nock's side has the table of shapes of the compile. -/
theorem viewX_rets (c : KX sccs0) : (viewX (coX sccs0) S x c).rets = sccs0.rets := rfl

/-- A cache excluded behind a cache of the Nock's side has the table of shapes of the compile. -/
theorem BX_rets {a : List Bell} {c : KX sccs0} {e2 : Drv.Cache} (h : BX (coX sccs0) S x a c e2) :
    e2.rets = sccs0.rets := by
  obtain ⟨k, -, cn, h1, h2, -⟩ := h
  exact h2.2.2.trans h1.2.2

/-- A cache below the plan has the table of shapes of the compile, where `PX` holds of one cache. -/
theorem rets_of_PX {c : KX sccs0} {V : Drv.Cache} (h : PX (coX sccs0) T S c0 U x c) (hV : CacheLe [] V U) :
    V.rets = sccs0.rets := hV.2.2.symm.trans h.1.le.2.2

/-- **The member step of the final pass, with `IFX`.** -/
theorem ifx_step {N : ClassN} {W : Option Noun} {c : KX sccs0} {keep : Bool} {V : Drv.Cache}
    (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) (hVR : V.rets = sccs0.rets) {p q : List Bell} {b : Bell}
    (hsplit : (S x).1 = p ++ b :: q) {y y' : EFin} {c1 : KX sccs0}
    (h : finalOneE T (S x).1 keep V y b = some y') (hI : IFX T S n sccs0 N W x c keep p y c1)
    (P' : KX sccs0 → Prop)
    (hP' : ∀ c', P' c' → PX (coX sccs0) T S c0 U x c' ∧
      ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)
    (hrun : ∀ mN : FinMap Bell (Straight TM), MlNX (S x).1 y.1 y.2.1 mN → ∀ nm, T.inl b = some nm →
      ∀ r, Drv.mineOf V b = some r → ∀ rs,
      runLCS2 (S := LS) (Map := TM) ((Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).withMine r) (sndOf T.code) nm
        CGoalL.done [] (GenSf.ofGen gen0) = some rs →
      ArmGrow (RX (coX sccs0) T S x) P' (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C => runLCS2 (S := LS) (Map := TM) ((Drv.envOf T (S x).1 y.1 [] (over y.2.2 C)).withMine r)
          (sndOf T.code) nm CGoalL.done []) (GenSf.ofGen gen0) c1 rs
        (fun c' => InlI T S n (S x).1 (if keep then (S x).2 ++ (p ++ [b]) else p ++ [b]) c.1 c'.1 ∧
          ∀ o, memberDone ((Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).withMine r) (sndOf T.code) b nm (T.held b).1
              (T.held b).2 keep (Drv.get y.2.2 b) (Drv.get y.1 b) NeedOrd.none = some o →
            N.fin keep (C (mapN mN) (Frame.cacheNoun c1.1)) b.toNoun =
              some (C (mapN (Treap.put mN b o.str)) (Frame.cacheNoun (sureSet c'.1 b o.sur))))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => finalOneE T (S x).1 keep C y b) y c1 y' (IFX T S n sccs0 N W x c keep (p ++ [b]) y') := by
  obtain ⟨mN, ⟨hm1, hm2, hm3⟩, hkeys, hmlk, ⟨⟨hs1, hs2⟩, -⟩, a0, hpre, hW⟩ := hI
  have hb : b ∈ (S x).1 := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨c', asks, hR, hPc', hG, nm, rt, rs, hi, hrt, hr, hinl, hN⟩ :=
    finalOneE_arm (R := RX (coX sccs0) T S x) (P := P') (E := viewX (coX sccs0) S x)
      (B := BX (coX sccs0) S x) (hrun mN ⟨hm1, hm2, hm3⟩) (fun c' _ => stripS_sure_in hb) (hVs b hb)
      (fun c' _ => (viewX_rets c').trans hVR.symm) (fun a c' e2 _ he => (BX_rets he).trans hVR.symm) h
  obtain ⟨hPX, hkeep⟩ := hP' c' hPc'
  -- the product of the model's `memberDone`
  have h1 : (doneS T (S x).1 keep b V (y.1, y.2.2)).map
      (fun r => ((r.2.1, Drv.put y.2.1 b r.1.str, r.2.2) : EFin)) = some y' := h
  obtain ⟨r, hr0, rfl⟩ := Option.map_eq_some_iff.mp h1
  rw [doneS_eq, hi] at hr0
  simp only [Option.bind_some] at hr0
  rw [show Drv.mineOf V b = some rt from hrt] at hr0
  simp only [Option.bind_some] at hr0
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hr0
  have hwas : Drv.get (over y.2.2 V).sure b = Drv.get y.2.2 b := by
    show Drv.get (y.2.2 ++ V.sure) b = _
    rw [Total.get_append, hVs b hb]
    cases Drv.get y.2.2 b <;> rfl
  have ho' : memberDone ((Drv.envOf T (S x).1 y.1 [] (over y.2.2 V)).withMine rt) (sndOf T.code) b nm (T.held b).1
      (T.held b).2 keep (Drv.get y.2.2 b) (Drv.get y.1 b) NeedOrd.none = some o := by
    rw [← hwas]
    exact ho
  have hNock := hN o ho'
  -- the cache that `member` returns: the walk's, with `sure.cache` written at `b`
  have hv : viewX (coX sccs0) S x (⟨sureSet c'.1 b o.sur, c'.2⟩ : KX sccs0) = viewX (coX sccs0) S x c' :=
    stripS_sureSet sccs0.rets c'.1 hb o.sur
  have hB : BX (coX sccs0) S x asks (⟨sureSet c'.1 b o.sur, c'.2⟩ : KX sccs0) = BX (coX sccs0) S x asks c' := by
    unfold BX
    rw [hv]
  refine ⟨⟨sureSet c'.1 b o.sur, c'.2⟩, asks, ?_, ⟨?_, hPX.2⟩, ?_, ?_⟩
  · show RDem T S (S x).1 (viewX (coX sccs0) S x c1) asks (viewX (coX sccs0) S x ⟨sureSet c'.1 b o.sur, c'.2⟩) ∧ _
    rw [hv]
    exact hR
  · show PB T S c0 U x (viewX (coX sccs0) S x ⟨sureSet c'.1 b o.sur, c'.2⟩)
    rw [hv]
    exact hPX.1
  · rw [hv, hB]
    exact hG
  · refine ⟨Treap.put mN b o.str, ⟨fun a => ?_, fun a s hs => ?_, fun a ha => ?_⟩, fun a => ?_,
      fun hk a ha => ?_, ⟨⟨fun a ha => ?_, fun a ha => ?_⟩, hinl⟩, a0, ?_, hW⟩
    · show Treap.get (Treap.put mN b o.str) a = match Drv.get (Drv.put y.2.1 b o.str) a with
        | some s => some s
        | Option.none => (Drv.get (Drv.put y.1 b o.str.need) a).map holdS
      rw [Treap.get_put, drv_get_put, drv_get_put]
      by_cases e : a = b
      · rw [ite_eq_left e, ite_eq_left e.symm]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), ite_eq_right (Ne.symm e)]
        exact hm1 a
    · show Drv.get (Drv.put y.1 b o.str.need) a = some s.need
      have hs' : Drv.get (Drv.put y.2.1 b o.str) a = some s := hs
      rw [drv_get_put] at hs' ⊢
      by_cases e : b = a
      · rw [ite_eq_left e] at hs' ⊢
        cases hs'
        rfl
      · rw [ite_eq_right e] at hs' ⊢
        exact hm2 a s hs'
    · have ha' : (Drv.get (Drv.put y.1 b o.str.need) a).isSome = true := ha
      rw [drv_get_put] at ha'
      by_cases e : b = a
      · exact e ▸ hb
      · rw [ite_eq_right e] at ha'
        exact hm3 a ha'
    · show (Drv.get (Drv.put y.2.1 b o.str) a).isSome = true ↔ a ∈ p ++ [b]
      rw [drv_get_put, List.mem_append, List.mem_singleton]
      by_cases e : b = a
      · rw [ite_eq_left e]
        exact ⟨fun _ => Or.inr e.symm, fun _ => rfl⟩
      · rw [ite_eq_right e, hkeys a]
        exact ⟨Or.inl, fun h => h.elim id (fun h => absurd h.symm e)⟩
    · have ha' : (Drv.get (Drv.put y.1 b o.str.need) a).isSome = true := ha
      rw [drv_get_put] at ha'
      by_cases e : b = a
      · exact List.mem_append_right _ (e ▸ List.mem_singleton_self b)
      · rw [ite_eq_right e] at ha'
        exact List.mem_append_left _ (hmlk hk a ha')
    · show Drv.get (Treap.tap (Treap.put c'.1.rest.sure b o.sur)) a = Drv.get (Drv.put y.2.2 b o.sur) a
      rw [get_tap, Treap.get_put, drv_get_put]
      by_cases e : a = b
      · rw [ite_eq_left e, ite_eq_left e.symm]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), ← hs1 a ha, ← hkeep a ha]
        exact (get_tap c'.1.rest.sure a).symm
    · show Drv.get (Drv.put y.2.2 b o.sur) a = Option.none
      rw [drv_get_put, ite_eq_right (fun e : b = a => ha (e ▸ hb))]
      exact hs2 a ha
    · rw [rollB_snoc _ p b a0 _ hpre]
      exact hNock

end Step

end Formalization.Link
