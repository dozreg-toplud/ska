import proofs.Total.Scc
import proofs.Total.InlCache
import proofs.Total.RetsDrv
import proofs.Total.CacheKeep
import proofs.Total.DireKeys

/-!
# The rank of the callees of `+rets-scc` on the table read off the scan

`+rets-scc` descends from a member of an SCC into the SCCs of its callees, those of the nomm that `+inlined` gives
and those of the nomm of the code table.  `KidRank` (`proofs/Sound/Rets/RetsDom.lean`) is what the laws of
`+rets-scc` take of that descent: a callee has code, and it is in the SCC of the member or its rank is strictly
smaller.  On the table read off the scan it is a theorem, with the rank `rkOf` of `proofs/Total/Scc.lean` (the
number of bells of the code table that a bell reaches) and the SCCs that `+scc-of` computes (`SccIs`):

* `nommCallees_sub_infoB`: the callees `+nomm-callees` gives are the bells of the direct calls;
* `axis10_noAx0`: the two wordings of "no `%10` at the axis 0" are one;
* `rkOf_eq`: two bells that reach each other have one rank;
* **`kidRank_scan`**: `KidRank` on the table read off the scan with the model of `+inlined`;
* `inl_noAx0_scan`: `+inlined` returns at every bell with code, and its nomm has no `%10` at the axis 0;
* `RetsGoodX`: (RETS-GOOD) of `rets.cache` of a state, on the tables read off the state;
* `tabX_scan`: the table of the instance is the table read off the scan with the model of `+inlined`;
* **`retsX_isSome`**: the table of shapes the arms compile with (`retsX`, `InstanceX.lean`) returns;
* **`retsCoverAll_tabX`**, `retsCoverAll_cacheX`: it covers every bell with code (`Drv.RetsCoverAll`), the premise
  of the laws of the driver (`UnaryStable.lean`, `PreWire.lean`, `NaryWire.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M]

/-- The callees that `+nomm-callees` gives are the bells of the direct calls. -/
theorem nommCallees_sub_infoB : ∀ (nm : Nomm) (b : Bell), b ∈ nommCallees nm → b ∈ infoB nm
  | Nomm.cons p q, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB p b) (nommCallees_sub_infoB q b)
  | Nomm.n0 _, b, h => by simp [nommCallees] at h
  | Nomm.n1 _, b, h => by simp [nommCallees] at h
  | Nomm.n2 p q (some (c, _)), b, h => by
    simp only [nommCallees, infoB, List.mem_append, List.mem_cons] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (nommCallees_sub_infoB p b h))
    · exact Or.inr (Or.inr (nommCallees_sub_infoB q b h))
  | Nomm.n2 p q Option.none, b, h => by
    simp only [nommCallees, infoB, List.mem_append, List.nil_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB p b) (nommCallees_sub_infoB q b)
  | Nomm.n3 p, b, h => nommCallees_sub_infoB p b h
  | Nomm.n4 p, b, h => nommCallees_sub_infoB p b h
  | Nomm.n5 p q, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB p b) (nommCallees_sub_infoB q b)
  | Nomm.n6 p q r, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (nommCallees_sub_infoB p b h)
    · exact Or.inr (Or.inl (nommCallees_sub_infoB q b h))
    · exact Or.inr (Or.inr (nommCallees_sub_infoB r b h))
  | Nomm.n7 p q, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB p b) (nommCallees_sub_infoB q b)
  | Nomm.n10 _ v q, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB v b) (nommCallees_sub_infoB q b)
  | Nomm.n11s _ q _, b, h => nommCallees_sub_infoB q b h
  | Nomm.n11d _ hh q _, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB hh b) (nommCallees_sub_infoB q b)
  | Nomm.n12 p q, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB p b) (nommCallees_sub_infoB q b)
  | Nomm.mean p _ q _ _, b, h => by
    simp only [nommCallees, infoB, List.mem_append] at h ⊢
    exact h.imp (nommCallees_sub_infoB p b) (nommCallees_sub_infoB q b)

/-- (N10-AXIS) in the wording of the analysis. -/
theorem axis10_noAx0 : ∀ nm : Nomm, Axis10 nm → Bake.NoEdit0 nm
  | Nomm.cons p q, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2⟩
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n2 p q _, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2⟩
  | Nomm.n3 p, h => axis10_noAx0 p h
  | Nomm.n4 p, h => axis10_noAx0 p h
  | Nomm.n5 p q, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2⟩
  | Nomm.n6 p q r, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2.1, axis10_noAx0 r h.2.2⟩
  | Nomm.n7 p q, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2⟩
  | Nomm.n10 _ v q, h => ⟨h.1, axis10_noAx0 v h.2.1, axis10_noAx0 q h.2.2⟩
  | Nomm.n11s _ q _, h => axis10_noAx0 q h
  | Nomm.n11d _ hh q _, h => ⟨axis10_noAx0 hh h.1, axis10_noAx0 q h.2⟩
  | Nomm.n12 p q, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2⟩
  | Nomm.mean p _ q _ _, h => ⟨axis10_noAx0 p h.1, axis10_noAx0 q h.2⟩

open Classical in
/-- **Two bells that reach each other have one rank**: they reach the same bells. -/
theorem rkOf_eq {code : M Bell (VarEntry M)} {b k : Bell} (h1 : CReach code b k) (h2 : CReach code k b) :
    rkOf code k = rkOf code b := by
  unfold rkOf
  congr 1
  apply List.filter_congr
  intro p _
  rw [decide_eq_decide]
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

section Scan

variable {lib : Lib} {L : LongB M} {scc : Bell → List Bell} {held : Bell → Cape × Cape}

/-- **`+inlined` returns at a bell with code, and every callee of its nomm is reached from the bell and has
code** (`inlinedM_retC` at the relation "reached, with code"). -/
theorem inlined_reach_scan (hI : InvB lib L) (hcov : CallsCover L.code) (hs : SccIs L.code scc)
    (fl : Bell → Option Bool) (cole : Bell → Option Ring) {m : Bell} {mm : Nomm}
    (hm : realOf L.code m = some mm) :
    ∃ r, (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code)).inl m = some r ∧
      Axis10 r ∧ ∀ k, k ∈ callB r → CReach L.code m k ∧ ∃ m', realOf L.code k = some m' := by
  have hcode : (scanTab L fl cole held).code m = some mm := hm
  have hi := inlOK_scan (held := held) hI hcov hs fl cole
  exact inlinedM_retC (T := scanTab L fl cole held) (S := sccOrd (scanTab L fl cole held) scc)
    (rk := rkOf L.code) (C := fun a c => CReach L.code a c ∧ ∃ m', realOf L.code c = some m')
    (scan_a10 hI) (fun b => sccIs_self hs b) (downU_scan hcov hs fl cole) hi
    (fun a m' c ha hc => ⟨CReach.one (calls_of_callB hcov ha hc), hi.closed a m' ha c hc⟩)
    (fun a m' c x ha hc hx => ⟨(CReach.one (calls_of_callB hcov ha (infoB_sub_callB m' c hc))).trans hx.1, hx.2⟩)
    (rkOf L.code m + 1) m ⟨mm, hcode⟩ (Nat.lt_succ_self _)

/-- **`KidRank` on the table read off the scan** with the model of `+inlined`, at the rank `rkOf` and the SCCs of
`+scc-of`: the premise of the laws of `+rets-scc` (`proofs/Sound/Rets`, `proofs/Total/RetsDrv.lean`). -/
theorem kidRank_scan (hI : InvB lib L) (hcov : CallsCover L.code) (hs : SccIs L.code scc)
    (fl : Bell → Option Bool) (cole : Bell → Option Ring) :
    KidRank (fun b => ∃ m, realOf L.code b = some m)
      (retsKids (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code)))
      (fun b => (sccOrd (scanTab L fl cole held) scc b).1) (rkOf L.code) :=
  kidRank_of_reach (T := withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code))
    (S := sccOrd (scanTab L fl cole held) scc) (CReach L.code) CReach.refl
    (fun b x => hs.1 b x) (fun b k h1 h2 => hs.2 b k h1 h2)
    (fun b x hb hx => sccIs_code hs b hb x hx)
    (fun b k h1 h2 => rkOf_lt h1 h2) (fun b k h1 h2 => rkOf_eq h1 h2)
    (fun m c hm hc => by
      obtain ⟨mm, hmm⟩ := hm
      have hcode : (scanTab L fl cole held).code m = some mm := hmm
      have hi := inlOK_scan (held := held) hI hcov hs fl cole
      obtain ⟨r, hr, -, hrc⟩ := inlined_reach_scan (held := held) hI hcov hs fl cole hmm
      have hcd : (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code)).code m =
          some mm := hcode
      unfold retsKids at hc
      rw [hr, hcd] at hc
      rcases List.mem_append.mp hc with h | h
      · have h' : c ∈ nommCallees r := h
        obtain ⟨h1, h2⟩ := hrc c (infoB_sub_callB r c (nommCallees_sub_infoB r c h'))
        exact ⟨h2, h1⟩
      · have h' : c ∈ nommCallees mm := h
        have hcb : c ∈ callB mm := infoB_sub_callB mm c (nommCallees_sub_infoB mm c h')
        exact ⟨hi.closed m mm hcode c hcb, CReach.one (calls_of_callB hcov hcode hcb)⟩)

/-- **`+inlined` returns at every bell with code, and its nomm has no `%10` at the axis 0**: the premise `hinl`
of the laws of the table of shapes (`drvRets_isSome`, `drvRets_le_shapeAt`). -/
theorem inl_noAx0_scan (hI : InvB lib L) (hcov : CallsCover L.code) (hs : SccIs L.code scc)
    (fl : Bell → Option Bool) (cole : Bell → Option Ring) :
    ∀ m, (∃ mm, realOf L.code m = some mm) →
      ∃ nm, (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code)).inl m = some nm ∧
        Bake.NoEdit0 nm := fun m ⟨_, hmm⟩ =>
  let ⟨r, hr, h10, _⟩ := inlined_reach_scan (held := held) hI hcov hs fl cole hmm
  ⟨r, hr, axis10_noAx0 r h10⟩

end Scan

/-! ## The instance: the table of shapes `retsX` returns and covers every bell with code -/

section Instance

variable {R : Type}

/-- **(RETS-GOOD) of `rets.cache` of a state**: `RetsGood` (`proofs/Sound/Rets/RetsDom.lean`: a key has code, its
SCC is in the table wholly, its callees are keys, its entry is what the loop of `+rets-scc` gives on the table
itself) on the tables read off the state: the model of `+inlined` at the rank `rkOf`, the SCC of every bell the
`~(tap in s)` of its class (`SccT`; there is one such reading, `sccT_unique`).  The form of `InlInv`
(`InlCache.lean`). -/
def RetsGoodX (L : LongB M) (j : JX M R) (rets : M Bell Rets) : Prop :=
  ∀ sc, SccT L.code sc →
    RetsGood (withInl (tab0X L j) (sccOrd (tab0X L j) sc) (rkOf L.code)).inl
      (fun b => ((withInl (tab0X L j) (sccOrd (tab0X L j) sc) (rkOf L.code)).hot b).isSome)
      (fun b => ∃ m, realOf L.code b = some m)
      (retsKids (withInl (tab0X L j) (sccOrd (tab0X L j) sc) (rkOf L.code)))
      (fun b => (sccOrd (tab0X L j) sc b).1) (Treap.tap rets)

/-- A table of the state with no entry has (RETS-GOOD): the empty state, and the state behind a `%fast` poke that
drops the caches. -/
theorem retsGoodX_nil (L : LongB M) (j : JX M R) {rets : M Bell Rets}
    (h : ∀ b, Treap.get rets b = Option.none) : RetsGoodX L j rets := fun sc _ =>
  (retsGood_nil _ _ _ _ _).of_rget (fun b => by rw [rget_eq_get, tap_get_eq, h b]; rfl)

/-- The bells of the code table are the bells with code. -/
theorem tapKeys_code {L : LongB M} {b : Bell} : b ∈ tapKeys L.code ↔ ∃ m, realOf L.code b = some m := by
  rw [mem_tapKeys]
  unfold realOf
  cases Treap.get L.code b <;> simp

/-! ### The classes of the old bells, and (RETS-GOOD) over the scan -/

/-- **An old bell reaches the same bells in the old code table and in one that keeps its entries.** -/
theorem creach_old {L L' : LongB M} (hin : CallsIn L.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e) :
    (∀ a c, CReach L.code a c → CReach L'.code a c) ∧
    ∀ a c, CReach L'.code a c → (Treap.get L.code a).isSome = true →
      CReach L.code a c ∧ (Treap.get L.code c).isSome = true := by
  constructor
  · intro a c h
    induction h with
    | refl => exact CReach.refl _
    | step e _ ih => exact CReach.step ⟨e.choose, hold _ _ e.choose_spec.1, e.choose_spec.2⟩ ih
  · intro a c h
    induction h with
    | refl => exact fun ha => ⟨CReach.refl _, ha⟩
    | step e _ ih =>
      intro ha
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨e1, he1, hc⟩ := e
      rw [hold _ e0 he0] at he1
      cases he1
      obtain ⟨e2, he2⟩ := hin _ e0 _ he0 hc
      obtain ⟨g1, g2⟩ := ih (by rw [he2]; rfl)
      exact ⟨CReach.step ⟨e0, he0, hc⟩ g1, g2⟩

/-- **An old bell has the same class in both tables.** -/
theorem sccT_old {L L' : LongB M} (hin : CallsIn L.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e) {sc sc' : Bell → List Bell}
    (hsc : SccT L.code sc) (hsc' : SccT L'.code sc') {b : Bell} (hb : (Treap.get L.code b).isSome = true) :
    sc' b = sc b := by
  obtain ⟨hup, hdn⟩ := creach_old hin hold
  obtain ⟨t, e, ht⟩ := hsc b
  obtain ⟨t', e', ht'⟩ := hsc' b
  have hs : t' = t := set_ext (fun x => by
    rw [ht' x, ht x]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨g1, gy⟩ := hdn _ _ h1 hb
      exact ⟨g1, (hdn _ _ h2 gy).1⟩
    · exact fun h => ⟨hup _ _ h.1, hup _ _ h.2⟩)
  rw [e, e', hs]

/-- **What `+scc-of` gives on `sccs.cache` is the class of every bell** (`SccT`), under `SccsOK` and (CALLS-IN):
a reading of the SCCs that is a function of the state alone. -/
theorem sccRead_sccT {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {sccs : M Bell (M Bell Unit)}
    (hS : SccsOK L.code sccs) (hin : CallsIn L.code) : SccT L.code (sccRead fS L sccs) := by
  intro b
  obtain ⟨q, hq⟩ := hfS b L sccs
  refine ⟨q.1, by simp [sccRead, hq], ?_⟩
  cases hg : Treap.get sccs b with
  | some s =>
    have e : q = (s, sccs) := by
      unfold sccArmF at hq
      simp only [hg, Option.some.injEq] at hq
      exact hq.symm
    subst e
    exact hS.cls b s hg
  | none => exact (sccArmF_miss hS.closed hin hg hq).1

/-- **The scan keeps (RETS-GOOD)**: the code table grows and keeps its old entries whole (`hold`), so an old bell
keeps its class, its nomm of `+inlined` and its callees (`RetsGood.tabs`: the tables agree at the old bells).
`sc0` is a reading of the classes of the old table (`sccRead_sccT`). -/
theorem retsGoodX_scan {lib : Lib} {L L' : LongB M} {j j' : JX M R} {rets : M Bell Rets} (hB : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hB' : InvB lib L') (hcov' : CallsCover L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    {sc0 : Bell → List Bell} (hsc0 : SccT L.code sc0) (hg : RetsGoodX L j rets) : RetsGoodX L' j' rets := by
  intro sc' hsc'
  have hs : SccIs L.code sc0 := sccT_is hsc0
  have hs' : SccIs L'.code sc' := sccT_is hsc'
  have hD : ∀ b, (∃ m, realOf L.code b = some m) → (Treap.get L.code b).isSome = true := fun b hb => by
    obtain ⟨e, he⟩ := (mem_tapKeys L.code b).mp (tapKeys_code.mpr hb)
    rw [he]
    rfl
  have hcode : ∀ b, (Treap.get L.code b).isSome = true → realOf L'.code b = realOf L.code b := fun b hb => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hb
    unfold realOf
    rw [he, hold b e he]
  have hK := inlinedM_congr (T := tab0X L j) (T' := tab0X L' j') (S := sccOrd (tab0X L j) sc0)
    (S' := sccOrd (tab0X L' j') sc') (fun x => (Treap.get L.code x).isSome = true)
    (fun x m hx hm c hc => by
      obtain ⟨m', hm'⟩ := scan_closed hB x m hm c (infoB_sub_callB m c hc)
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm'
      rw [he]; rfl)
    (fun x hx => hcode x hx)
    (fun c hc => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hc
      have hsc := sccT_old hin hold hsc0 hsc' hc
      simp [inlCand, tab0X, scanTab, sccOrd, he, hold c e he, hsc])
    (max (Treap.tap L.code).length (Treap.tap L'.code).length + 1)
  have e1 := fun b => congrFun (congrArg Drv.Tab.inl (withInl_const hB hcov hs (flagX L)
    (fun b => Treap.get j.cole b) (held := fun b => Treap.gut j.held b (Cape.no, Cape.no))
    (Nat.le_max_left (Treap.tap L.code).length (Treap.tap L'.code).length))) b
  have e2 := fun b => congrFun (congrArg Drv.Tab.inl (withInl_const hB' hcov' hs' (flagX L')
    (fun b => Treap.get j'.cole b) (held := fun b => Treap.gut j'.held b (Cape.no, Cape.no))
    (Nat.le_max_right (Treap.tap L.code).length (Treap.tap L'.code).length))) b
  have hinl : ∀ b, (∃ m, realOf L.code b = some m) →
      (withInl (tab0X L' j') (sccOrd (tab0X L' j') sc') (rkOf L'.code)).inl b =
        (withInl (tab0X L j) (sccOrd (tab0X L j) sc0) (rkOf L.code)).inl b := fun b hb =>
    (e2 b).symm.trans ((hK b (hD b hb)).trans (e1 b))
  refine RetsGood.tabs (D := fun b => ∃ m, realOf L.code b = some m) ⟨hinl, fun _ _ => rfl, fun b hb => ?_,
    fun b hb => sccT_old hin hold hsc0 hsc' (hD b hb)⟩ (fun b hb => ?_) (fun b m hb hm => sccIs_code hs b hb m hm)
    (hg sc0 hsc0)
  · show ((withInl (tab0X L' j') (sccOrd (tab0X L' j') sc') (rkOf L'.code)).inl b).elim [] nommCallees ++
        (realOf L'.code b).elim [] nommCallees =
      ((withInl (tab0X L j) (sccOrd (tab0X L j) sc0) (rkOf L.code)).inl b).elim [] nommCallees ++
        (realOf L.code b).elim [] nommCallees
    rw [hinl b hb, hcode b (hD b hb)]
  · obtain ⟨m, hm⟩ := hb
    exact ⟨m, by rw [hcode b (hD b ⟨m, hm⟩)]; exact hm⟩

/-- **The table the driver of the instance runs on, as the proofs read it**: under `InlInv` the table `tabX`,
which reads `inl.cache` first, is the table read off the scan with the model of `+inlined` at the rank `rkOf`
(`tabX_eq`, `withInl_const`). -/
theorem tabX_scan {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) :
    tabX fS L j sccs scc inl =
      withInl (tab0X L j) (sccOrd (tab0X L j) (sccX fS L sccs scc)) (rkOf L.code) := by
  have hT := sccX_sccT hfS hS hin hscc
  rw [tabX_eq hinl hT]
  exact withInl_const hI hcov (sccT_is hT) _ _ (Nat.le_refl _)

/-! ## A nomm of `+inlined` is the nomm of a bell with code -/

theorem inlinedM_code {L : LongB M} {j : JX M R} {S : Bell → List Bell × List Bell} {n : Nat} {k : Bell}
    (h : (inlinedM (tab0X L j) S (n + 1) k).isSome = true) : ∃ e, Treap.get L.code k = some e := by
  have h' : ((realOf L.code k).bind (inlWalk (tab0X L j) S (inlinedM (tab0X L j) S n))).isSome = true := h
  cases hg : Treap.get L.code k with
  | some e => exact ⟨e, rfl⟩
  | none =>
    have e0 : realOf L.code k = none := by
      unfold realOf
      rw [hg]
      rfl
    rw [e0] at h'
    cases h'

/-- **A bell that the table of the instance gives a nomm of `+inlined` has code**: by the model of the arm, or by
`InlInv` of the entry of `inl.cache`.  `sc` is any witness of the classes. -/
theorem tabX_inl_code {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} {sc : Bell → List Bell} (hinl : InlInv L j inl)
    (hT : SccT L.code sc) {k : Bell} (h : ((tabX fS L j sccs scc inl).inl k).isSome = true) :
    ∃ e, Treap.get L.code k = some e := by
  have h' : ((Treap.get inl k).or ((tabX0 fS L j sccs scc).inl k)).isSome = true := h
  cases hg : Treap.get inl k with
  | some n =>
    have h1 := hinl sc hT k n hg
    exact inlinedM_code (by rw [h1]; rfl)
  | none =>
    rw [hg] at h'
    have h2 : (inlinedM (tab0X L j) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) k).isSome = true := h'
    exact inlinedM_code h2

/-- **A bell that the driver compiled has code**: a bell with a straight in the table the driver leaves and none
in `nary.cache` before (`newBells`), when a key of that table was a key or has a nomm of `+inlined` (`KeysIn`:
`demandRun_keys`, `demandScc_keys`, `DireKeys.lean`). -/
theorem newBells_code {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} {sc : Bell → List Bell} (hinl : InlInv L j inl)
    (hT : SccT L.code sc) {m : M Bell (Straight TM)} {l : Drv.Tbl (Straight TM)}
    (hk : KeysIn (tabX fS L j sccs scc inl) (Treap.tap m) l) :
    ∀ b, b ∈ newBells l m → ∃ mm, realOf L.code b = some mm := by
  intro b hb
  unfold newBells at hb
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb1
  obtain ⟨v, hv⟩ := tbl_mem_some l p.1 p.2 hp
  rcases hk p.1 (by rw [hv]; rfl) with h1 | h1
  · exfalso
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h1
    have h2 : Treap.get m p.1 = some s := by rw [← tap_get_eq]; exact hs
    have h3 : Treap.has m p.1 = true := (has_iff m p.1).mpr ⟨s, h2⟩
    rw [h3] at hb2
    cases hb2
  · obtain ⟨e, he⟩ := tabX_inl_code hinl hT h1
    exact ⟨e.nomm, by unfold realOf; rw [he]; rfl⟩

/-- **`+rets-scc` at the SCCs of bells with code returns** on a state of the scan, at the fuel "number of bells of
the code table, and one": the table the driver compiles with (`retsX`) and the table the arms write back
(`retsBack`) are both of this form. -/
theorem drvRets_tabX_isSome {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) {bs : List Bell}
    (hbs : ∀ b, b ∈ bs → ∃ m, realOf L.code b = some m) (r : RTbl) :
    (drvRets (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) bs r).isSome =
      true := by
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  unfold ordX
  rw [tabX_scan hfS hI hcov hin hS hscc hinl]
  unfold tab0X
  exact drvRets_isSome (kidRank_scan hI hcov hs _ _) (inl_noAx0_scan hI hcov hs _ _)
    hbs (fun m _ => Nat.lt_succ_of_le (rkOf_le L.code m)) (Nat.succ_ne_zero _) _

/-- **`retsBack` returns** at bells with code. -/
theorem retsBack_isSome {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) {new : List Bell}
    (hnew : ∀ b, b ∈ new → ∃ m, realOf L.code b = some m) (rets : M Bell Rets) :
    (retsBack fS L j sccs scc inl new rets).isSome = true :=
  drvRets_tabX_isSome hfS hI hcov hin hS hscc hinl hnew _

/-- **`rets.cache` behind the write-back of `retsBack` has (RETS-GOOD)**, and its list reads as the table
`retsBack` gives, which has every entry of `rets.cache` before. -/
theorem retsBack_good {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) {rets : M Bell Rets} (hg : RetsGoodX L j rets) {new : List Bell}
    (hnew : ∀ b, b ∈ new → ∃ m, realOf L.code b = some m) {rs : RTbl}
    (h : retsBack fS L j sccs scc inl new rets = some rs) :
    RetsGoodX L j (writeBack rs rets) ∧
      (∀ b, Drv.get (Treap.tap (writeBack rs rets)) b = Drv.get rs b) ∧
      ∀ b v, Drv.get (Treap.tap rets) b = some v → Drv.get rs b = some v := by
  have hT := sccX_sccT hfS hS hin hscc
  have hs : SccIs L.code (sccX fS L sccs scc) := sccT_is hT
  have hg' := hg _ hT
  unfold retsBack ordX at h
  rw [tabX_scan hfS hI hcov hin hS hscc hinl] at h
  unfold tab0X at h hg'
  have hK := kidRank_scan (held := fun b => Treap.gut j.held b (Cape.no, Cape.no)) hI hcov hs (flagX L)
    (fun b => Treap.get j.cole b)
  obtain ⟨hgood, hext, -⟩ := retsTab_good hK (allSccs_cls hK hnew) hg' h
  have hext' : ∀ b v, Drv.get (Treap.tap rets) b = some v → Drv.get rs b = some v := fun b v hv => by
    rw [← rget_eq_get] at hv ⊢
    exact hext b v hv
  have hrd : ∀ b, Drv.get (Treap.tap (writeBack rs rets)) b = Drv.get rs b := writeBack_ext_get hext'
  refine ⟨fun sc hsc => ?_, hrd, hext'⟩
  have e : sc = sccX fS L sccs scc := sccT_unique hsc hT
  subst e
  unfold tab0X
  exact hgood.of_rget (fun b => by rw [rget_eq_get, rget_eq_get]; exact hrd b)

/-- **`retsX` returns** on a state of the scan: `+rets-scc` at the SCC of every bell of the code table, at the
fuel "number of bells of the code table, and one". -/
theorem retsX_isSome {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (rets : M Bell Rets) :
    (retsX fS L j sccs scc inl rets).isSome = true :=
  drvRets_tabX_isSome hfS hI hcov hin hS hscc hinl (fun _ hb => tapKeys_code.mp hb) _

/-- **The cover at the instance** (`Drv.RetsCoverAll`: every bell with code and each of its callees has its
entry), at a cache whose `rets` is the table `retsX` gives from a `rets.cache` with (RETS-GOOD). -/
theorem retsCoverAll_tabX {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) {rets : M Bell Rets} (hg : RetsGoodX L j rets)
    {rt : RTbl} (h : retsX fS L j sccs scc inl rets = some rt) {c : Drv.Cache} (hc : c.rets = rt) :
    Drv.RetsCoverAll (tabX fS L j sccs scc inl) c := by
  have hT := sccX_sccT hfS hS hin hscc
  have hs : SccIs L.code (sccX fS L sccs scc) := sccT_is hT
  have hg' := hg _ hT
  unfold retsX ordX at h
  rw [tabX_scan hfS hI hcov hin hS hscc hinl] at h ⊢
  unfold tab0X at h hg' ⊢
  exact drvRets_coverAll (kidRank_scan hI hcov hs _ _) (fun b hb => tapKeys_code.mp hb)
    (fun b m hm => tapKeys_code.mpr ⟨m, hm⟩) hg' h hc

/-- **The cover at the cache the arms hand to the driver** (`cacheX`), where `retsX` returns. -/
theorem retsCoverAll_cacheX {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hg : RetsGoodX L j c.rest.rets)
    {rt : RTbl} (h : retsX fS L j c.sccs scc c.rest.inl c.rest.rets = some rt) :
    Drv.RetsCoverAll (tabX fS L j c.sccs scc c.rest.inl) (cacheX fS L j scc c) :=
  retsCoverAll_tabX hfS hI hcov hin hS hscc hinl hg h (cacheX_rets h)

end Instance

end Formalization.SkaModel.Total
