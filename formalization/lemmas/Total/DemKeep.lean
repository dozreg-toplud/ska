import lemmas.Total.DrvMono
import lemmas.Total.StartWhole

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile on demand keeps the cache it starts from (track TOT, run twenty-seven)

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

/-- Every class of `S` is wholly in `nary.cache` or wholly out of it. -/
def WholeS (S : Bell → List Bell × List Bell) (c : Drv.Cache) : Prop := ∀ k, Drv.Whole c (S k).1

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
  refine ⟨fun a s ha => (hk a s ha).1, fun a ha => ?_⟩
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
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, hbk, not_false_eq_true, if_true]
  exact h.1 b s hb

mutual
/-- **The compile on demand of a class keeps the cache it starts from.** -/
theorem dem_keep {T : Drv.Tab} {S : Bell → List Bell × List Bell} (hP : PartS S) :
    ∀ {c : Drv.Cache} {so : List Bell × List Bell} {c' : Drv.Cache}, Dem T S c so c' → ∀ b0, so = S b0 →
      WholeS S c → CacheLe [] c c' ∧ WholeS S c' ∧ ∀ b ∈ so.1, (Drv.get c'.nary b).isSome = true
  | c, so, _, Dem.hit hh, _, _, hw => ⟨CacheLe.refl [] c, hw, fun b hb => List.all_eq_true.mp hh b hb⟩
  | c, so, _, @Dem.miss _ _ _ cn _ asks fuel log r hmiss hL hask hc, b0, hso, hw => by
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
    refine ⟨CacheLe.trans ⟨fun b s hb => ?_, fun b hb => ?_⟩ h1n, hwn⟩
    · rw [hs'.1 b]
      exact hdd.1 b s (by rw [hs.1 b]; exact hb)
    · by_cases hx : b ∈ X
      · exact hsure b hx
      · have hb' : (Drv.get c.nary b).isSome = true := hb.resolve_right hx
        rw [hs'.2 b hx, hdd.2 b (Or.inl (by rw [hs.1 b]; exact hb')), hs.2 b hx]
end

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.dem_keep
#print axioms Formalization.SkaModel.Total.demL_keep
#print axioms Formalization.SkaModel.Total.CacheLe.delKey
