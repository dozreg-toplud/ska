import proofs.Total.DrvMono
import proofs.Total.StartWhole

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile on demand keeps the cache it starts from

`Dem T S c so c'` (`DemBridge.lean`) is the relation "`+compile-scc-in` of `so` from the cache `c`, with its compiles
on demand, ends in `c'`".  Here, for a table of classes `S` (`PartS`: the second order of a class lists members,
two classes that share a bell are one) and a cache in which every class is wholly in or wholly out (`WholeS`):

* `dem_keep` (THEOREM): `Dem T S c (S b0) c'` gives `CacheLe [] c c'` (every straight of `c` is in `c'` with the
  sure need it had), `WholeS S c'`, and a straight in `c'` for every member of the class.
* `demL_keep` (THEOREM): the compiles on demand inside the compile of the class `X`, `DemL T S X c asks cn`, give
  `CacheLe X c cn` and `WholeS S cn`: so each walk of the compile of `X`, run under the cache of its moment, returns
  the same under the cache `cn` (`DrvMono.lean`).
* `CacheLe.delKey` (THEOREM): a cache above `c` stays above it without the straight of a bell that `c` has no
  straight of (the cache of the clause "asked" of `Dem.miss`).
* `compileScc_canon` (THEOREM, (CANON)): two compiles of one class, under two caches that hold nothing of it and
  lie below one cache, give the same straights and the same sure needs of the members (through the common cache
  without the class, `delClass`).  This is the step of the bridge where the compile on demand of a class meets
  the plan's earlier compile of it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **The classes of `S`**: the second order of a class lists members of it, and two classes that share a bell
have the same members. -/
structure PartS (S : Bell → List Bell × List Bell) : Prop where
  ord : ∀ k, ∀ b ∈ (S k).2, b ∈ (S k).1
  part : ∀ k k' a, a ∈ (S k).1 → a ∈ (S k').1 → ∀ x ∈ (S k').1, x ∈ (S k).1

theorem WholeS.same {S : Bell → List Bell × List Bell} {c d : Drv.Cache} (h : WholeS S c)
    (e : ∀ b, Drv.get d.nary b = Drv.get c.nary b) : WholeS S d := by
  intro k a ha hs x hx
  rw [e] at hs ⊢
  exact h k a ha hs x hx

/-- `+compile-scc-in` of a class that is wholly in or out keeps what the cache had. -/
theorem compileScc_cacheLe {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hord : ∀ b ∈ order, b ∈ scc) (hw : Drv.Whole c scc)
    (h : Drv.compileScc T fuel scc order c log = some r) : CacheLe [] c r.2.1 := by
  have hk := compileScc_keepS hord hw h
  refine ⟨fun a s ha => (hk a s ha).1, fun a ha => ?_, Drv.compileScc_rets h⟩
  rcases ha with ha | ha
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ha
    exact (hk a s hs).2
  · cases ha

/-- A cache above `c` stays above it without the straight of a bell that `c` has no straight of. -/
theorem CacheLe.delKey {X : List Bell} {c cn : Drv.Cache} (h : CacheLe X c cn) {k : Bell}
    (hk : Drv.get c.nary k = Option.none) : CacheLe X c (delKey cn k) := by
  refine ⟨fun b s hb => ?_, h.2⟩
  have hbk : b ≠ k := fun e => by rw [e, hk] at hb; cases hb
  show Drv.get (cn.nary.filter fun p => !decide (p.1 = k)) b = some s
  rw [get_filter_key (fun x => !decide (x = k)) cn.nary b]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, hbk, not_false_eq_true, ite_true]
  exact h.1 b s hb

/-! ## Two compiles of one class under two caches with a common upper cache -/

/-- The cache without the straights and the sure needs of the bells `X`; the table of shapes is kept. -/
def delClass (C : Drv.Cache) (X : List Bell) : Drv.Cache :=
  { nary := C.nary.filter fun p => !decide (p.1 ∈ X)
    sure := C.sure.filter fun p => !decide (p.1 ∈ X)
    rets := C.rets }

theorem delClass_nary_in {C : Drv.Cache} {X : List Bell} {b : Bell} (hb : b ∈ X) :
    Drv.get (delClass C X).nary b = Option.none := by
  show Drv.get (C.nary.filter fun p => !decide (p.1 ∈ X)) b = Option.none
  rw [get_filter_key (fun x => !decide (x ∈ X)) C.nary b]
  simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]

theorem delClass_sure_in {C : Drv.Cache} {X : List Bell} {b : Bell} (hb : b ∈ X) :
    Drv.get (delClass C X).sure b = Option.none := by
  show Drv.get (C.sure.filter fun p => !decide (p.1 ∈ X)) b = Option.none
  rw [get_filter_key (fun x => !decide (x ∈ X)) C.sure b]
  simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]

theorem delClass_nary_out {C : Drv.Cache} {X : List Bell} {b : Bell} (hb : b ∉ X) :
    Drv.get (delClass C X).nary b = Drv.get C.nary b := by
  show Drv.get (C.nary.filter fun p => !decide (p.1 ∈ X)) b = _
  rw [get_filter_key (fun x => !decide (x ∈ X)) C.nary b]
  simp only [hb, decide_false, Bool.not_false, ite_true]

theorem delClass_sure_out {C : Drv.Cache} {X : List Bell} {b : Bell} (hb : b ∉ X) :
    Drv.get (delClass C X).sure b = Drv.get C.sure b := by
  show Drv.get (C.sure.filter fun p => !decide (p.1 ∈ X)) b = _
  rw [get_filter_key (fun x => !decide (x ∈ X)) C.sure b]
  simp only [hb, decide_false, Bool.not_false, ite_true]

/-- A cache with nothing at `X` that is below `C` is below `C` without `X`, for the compiles of `X`. -/
theorem CacheLe.delClass {X : List Bell} {c C : Drv.Cache} (h : CacheLe [] c C)
    (hn : ∀ b ∈ X, Drv.get c.nary b = Option.none) (hs : ∀ b ∈ X, Drv.get c.sure b = Option.none) :
    CacheLe X c (Total.delClass C X) := by
  refine ⟨fun b s hb => ?_, fun b hb => ?_, h.2.2⟩
  · have hx : b ∉ X := fun hx => by rw [hn b hx] at hb; cases hb
    rw [delClass_nary_out hx]
    exact h.1 b s hb
  · by_cases hx : b ∈ X
    · rw [delClass_sure_in hx, hs b hx]
    · rw [delClass_sure_out hx]
      exact h.2.1 b (Or.inl (hb.resolve_right hx))

theorem all_none {X : List Bell} {c d : Drv.Cache} (hc : ∀ b ∈ X, Drv.get c.nary b = Option.none)
    (hd : ∀ b ∈ X, Drv.get d.nary b = Option.none) :
    (X.all fun b => (Drv.get d.nary b).isSome) = (X.all fun b => (Drv.get c.nary b).isSome) := by
  induction X with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, hc a List.mem_cons_self, hd a List.mem_cons_self]
    rfl

/-- **(CANON): two compiles of one class agree.**  The class `X` compiled under two caches that hold nothing of
it and lie below one cache `C` gives the same straights, and the same sure needs of its members. -/
theorem compileScc_canon {T : Drv.Tab} {fuel : Nat} {X order : List Bell} (hord : ∀ b ∈ order, b ∈ X)
    {c1 c2 C : Drv.Cache} {log1 log2 : List Drv.Ev} (h1 : CacheLe [] c1 C) (h2 : CacheLe [] c2 C)
    (hn1 : ∀ b ∈ X, Drv.get c1.nary b = Option.none) (hs1 : ∀ b ∈ X, Drv.get c1.sure b = Option.none)
    (hn2 : ∀ b ∈ X, Drv.get c2.nary b = Option.none) (hs2 : ∀ b ∈ X, Drv.get c2.sure b = Option.none)
    {r1 r2 : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (e1 : Drv.compileScc T fuel X order c1 log1 = some r1) (e2 : Drv.compileScc T fuel X order c2 log2 = some r2) :
    r1.1 = r2.1 ∧ ∀ b ∈ X, Drv.get r1.2.1.sure b = Drv.get r2.2.1.sure b := by
  have hD : ∀ b ∈ X, Drv.get (delClass C X).nary b = Option.none := fun b hb => delClass_nary_in hb
  obtain ⟨cO, lO, hc, hle⟩ := compileScc_le (log' := []) (fun b hb => hb) hord (h1.delClass hn1 hs1)
    (all_none hn1 hD) e1
  obtain ⟨cO', lO', hc', hle'⟩ := compileScc_le (log' := []) (fun b hb => hb) hord (h2.delClass hn2 hs2)
    (all_none hn2 hD) e2
  rw [hc] at hc'
  simp only [Option.some.injEq, Prod.mk.injEq] at hc'
  obtain ⟨e, rfl, -⟩ := hc'
  exact ⟨e, fun b hb => by rw [← hle.2.1 b (Or.inr hb), ← hle'.2.1 b (Or.inr hb)]⟩

mutual
/-- **The compile on demand of a class keeps the table of shapes** (`SameBut`, and the driver does not write it:
`Drv.compileScc_rets`). -/
theorem dem_rets {T : Drv.Tab} {S : Bell → List Bell × List Bell} :
    ∀ {c : Drv.Cache} {so : List Bell × List Bell} {c' : Drv.Cache}, Dem T S c so c' → c'.rets = c.rets
  | _, _, _, Dem.hit _ => rfl
  | _, _, _, @Dem.miss _ _ _ _ _ _ _ _ _ _ hL _ _ hc => (Drv.compileScc_rets hc).trans (demL_rets hL)
/-- The compiles on demand inside the compile of a class keep the table of shapes. -/
theorem demL_rets {T : Drv.Tab} {S : Bell → List Bell × List Bell} :
    ∀ {X : List Bell} {c : Drv.Cache} {ks : List Bell} {cn : Drv.Cache}, DemL T S X c ks cn → cn.rets = c.rets
  | _, _, _, _, DemL.nil => rfl
  | _, _, _, _, @DemL.cons _ _ _ _ _ _ _ _ _ _ _ _ hs hD hs' _ hL =>
    (demL_rets hL).trans (hs'.2.2.trans ((dem_rets hD).trans hs.2.2))
end

mutual
/-- **The compile on demand of a class keeps the cache it starts from.** -/
theorem dem_keep {T : Drv.Tab} {S : Bell → List Bell × List Bell} (hP : PartS S) :
    ∀ {c : Drv.Cache} {so : List Bell × List Bell} {c' : Drv.Cache}, Dem T S c so c' → ∀ b0, so = S b0 →
      WholeS S c → CacheLe [] c c' ∧ WholeS S c' ∧ ∀ b ∈ so.1, (Drv.get c'.nary b).isSome = true
  | c, so, _, Dem.hit hh, _, _, hw => ⟨CacheLe.refl [] c, hw, fun b hb => List.all_eq_true.mp hh b hb⟩
  | c, so, _, @Dem.miss _ _ _ cn _ asks fuel log r hmiss hL hin hask hc, b0, hso, hw => by
    obtain ⟨h1, hwn⟩ := demL_keep hP hL hw
    subst hso
    have hord := hP.ord b0
    have h2 := compileScc_cacheLe hord (hwn b0) hc
    refine ⟨(h1.sub (fun b hb => by cases hb)).trans h2, fun k => ?_, (compileScc_all hc).1⟩
    exact compileScc_whole hc (hwn k) (hP.part b0 k)
/-- **The compiles on demand inside the compile of the class `X` keep the cache, and the sure needs at `X`.** -/
theorem demL_keep {T : Drv.Tab} {S : Bell → List Bell × List Bell} (hP : PartS S) :
    ∀ {X : List Bell} {c : Drv.Cache} {ks : List Bell} {cn : Drv.Cache}, DemL T S X c ks cn →
      WholeS S c → CacheLe X c cn ∧ WholeS S cn
  | X, c, _, _, DemL.nil, hw => ⟨CacheLe.refl X c, hw⟩
  | X, c, _, cn, @DemL.cons _ _ _ _ d d' c1 _ k ks hk hkX hs hD hs' hsure hL, hw => by
    obtain ⟨hdd, hwd', -⟩ := dem_keep hP hD k rfl (hw.same hs.1)
    have hw1 : WholeS S c1 := hwd'.same hs'.1
    obtain ⟨h1n, hwn⟩ := demL_keep hP hL hw1
    refine ⟨CacheLe.trans ⟨fun b s hb => ?_, fun b hb => ?_, by rw [hs'.2.2, hdd.2.2, hs.2.2]⟩ h1n, hwn⟩
    · rw [hs'.1 b]
      exact hdd.1 b s (by rw [hs.1 b]; exact hb)
    · by_cases hx : b ∈ X
      · exact hsure b hx
      · have hb' : (Drv.get c.nary b).isSome = true := hb.resolve_right hx
        rw [hs'.2.1 b hx, hdd.2.1 b (Or.inl (by rw [hs.1 b]; exact hb')), hs.2.1 b hx]
end

end Formalization.SkaModel.Total
