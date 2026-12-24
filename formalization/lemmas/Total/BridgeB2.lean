import lemmas.Total.BridgeB1
import lemmas.Total.DrvMonoA

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The bridge, parts two and three: (DEM-BRIDGE) is a theorem (track TOT, run twenty-eight)

`bridge_b1` (`BridgeB1.lean`): the cache `c'` of the compile on demand is below the cache `U` of the driver on the
plan.  Here: the bells with a straight in `c'` are those of the start cache and the WANTED ones (`wanted`, what
`demandScc` keeps of `U`), and the sure needs follow.

* `asked_has` (THEOREM; "not asked, so not wanted"): the class of `x`, compiled by the plan from the cache `C` and
  by a miss of the compile on demand from a cache `cn` (both below `U`, both without the class); a bell `k` outside
  the class (run twenty-nine: it need not be an ask of the class) that has NO straight in `cn`: the plan's compile returns without the straight of `k` too, so `k` is not in
  `askedScc`.  Proof: the compile returns under `cn`, so under `U` without the class and without `k`
  (`compileScc_le`); the plan's cache without `k` is above that cache AT THE ASKS of the class (every ask has a
  straight in `C`: (L-ORDER)), so the compile returns under it (`compileScc_leA`), and at the plan's fuel
  (`compileScc_fuelA`).
* `asked_of_node` (THEOREM; "asked, so wanted"): the same two compiles, `k` with the clause "asked" of `Dem.miss`:
  the plan's compile does not return without the straight of `k`.  Proof: if it did, it would return under `U`
  without the class and without `k` (`compileScc_le`), at the fuel of the miss (`compileScc_fuelA`), which the
  clause excludes.
* `wanted_char` (THEOREM): along the plan's list, from each of its caches `C`: a wanted bell has a straight in
  `c'`; a straight of `c'` is in `C` or wanted; the asks of a miss whose class `C` does not hold are wanted.
* **`bridge`**, **`bridge_thm : Bridge`** (THEOREMS): (DEM-BRIDGE), `Bridge` of `DemBridge.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The cache without the straight of a bell -/

theorem delKey_nary_self (c : Drv.Cache) (k : Bell) : Drv.get (delKey c k).nary k = Option.none := by
  show Drv.get (c.nary.filter fun p => !decide (p.1 = k)) k = Option.none
  rw [get_filter_key (fun x => !decide (x = k)) c.nary k]
  simp

theorem delKey_nary_ne (c : Drv.Cache) {k b : Bell} (h : b ≠ k) :
    Drv.get (delKey c k).nary b = Drv.get c.nary b := by
  show Drv.get (c.nary.filter fun p => !decide (p.1 = k)) b = _
  rw [get_filter_key (fun x => !decide (x = k)) c.nary b]
  simp [h]

theorem delKey_none {c : Drv.Cache} {k b : Bell} (h : Drv.get c.nary b = Option.none) :
    Drv.get (delKey c k).nary b = Option.none := by
  by_cases hb : b = k
  · rw [hb]; exact delKey_nary_self c k
  · rw [delKey_nary_ne c hb]; exact h

theorem delKey_some {c : Drv.Cache} {k b : Bell} {s : Straight TM} (h : Drv.get (delKey c k).nary b = some s) :
    b ≠ k ∧ Drv.get c.nary b = some s := by
  by_cases hb : b = k
  · rw [hb, delKey_nary_self] at h; cases h
  · rw [delKey_nary_ne c hb] at h; exact ⟨hb, h⟩

/-- The cache without the straight of `k` is below the cache. -/
theorem delKey_le (X : List Bell) (c : Drv.Cache) (k : Bell) : CacheLe X (delKey c k) c :=
  ⟨fun b s hb => (delKey_some hb).2, fun _ _ => rfl⟩

/-- Two caches in order stay in order without the straight of `k`. -/
theorem CacheLe.delKey2 {X : List Bell} {c d : Drv.Cache} (h : CacheLe X c d) (k : Bell) :
    CacheLe X (Total.delKey c k) (Total.delKey d k) := by
  refine ⟨fun b s hb => ?_, fun b hb => ?_⟩
  · obtain ⟨hbk, hb'⟩ := delKey_some hb
    rw [delKey_nary_ne d hbk]
    exact h.1 b s hb'
  · refine h.2 b (hb.imp (fun hb => ?_) id)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hb
    rw [(delKey_some hs).2]; rfl

theorem all_false_of_none {X : List Bell} {c : Drv.Cache} {x : Bell} (hx : x ∈ X)
    (h : ∀ a ∈ X, Drv.get c.nary a = Option.none) : (X.all fun b => (Drv.get c.nary b).isSome) = false :=
  all_false_of_not (fun h' => by
    have := List.all_eq_true.mp h' x hx
    rw [h x hx] at this
    cases this)

theorem askCov_asksOf {T : Drv.Tab} {S : Bell → List Bell × List Bell} (hS : ClsS S) (x : Bell) :
    AskCov T (S x).1 (asksOf T (S x)) :=
  fun m hm nm hnm b hb hh hs => mem_asksOf (hS.mem x m hm) hnm hb hh hs

theorem asksOf_out {T : Drv.Tab} {so : List Bell × List Bell} {k : Bell} (h : k ∈ asksOf T so) : k ∉ so.1 := by
  obtain ⟨m, nm, -, -, -, -, hs⟩ := asksOf_mem h
  exact hs

/-- A class that the cache holds asked nothing. -/
theorem askedScc_hit {T : Drv.Tab} {n : Nat} {so : List Bell × List Bell} {C : Drv.Cache}
    (hall : (so.1.all fun b => (Drv.get C.nary b).isSome) = true) : ∀ k, k ∉ askedScc T n so C := by
  intro k hk
  unfold askedScc at hk
  obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
  have hkX := asksOf_out hk1
  have hall' : (so.1.all fun b => (Drv.get (delKey C k).nary b).isSome) = true :=
    List.all_eq_true.mpr fun b hb => by
      rw [delKey_nary_ne C (fun e => hkX (by rw [← e]; exact hb))]
      exact List.all_eq_true.mp hall b hb
  unfold Drv.compileScc at hk2
  rw [if_pos hall'] at hk2
  cases hk2

theorem compileScc_hitC {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true)
    (h : Drv.compileScc T fuel scc order c log = some r) : r.2.1 = c := by
  unfold Drv.compileScc at h
  rw [if_pos hall] at h
  cases h
  rfl

/-! ## The two directions at one class -/

section One

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell}

/-- **"Not asked, so not wanted."** -/
theorem asked_has (hS : ClsS S) {x k : Bell} {C U cn : Drv.Cache} {m F : Nat} {lg lgn : List Drv.Ev}
    {r rn : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hCU : CacheLe [] C U)
    (hXn : ∀ a ∈ (S x).1, Drv.get C.nary a = Option.none) (hXs : ∀ a ∈ (S x).1, Drv.get C.sure a = Option.none)
    (hthere : ∀ b ∈ asksOf T (S x), (Drv.get C.nary b).isSome = true)
    (hC : Drv.compileScc T m (S x).1 (S x).2 C lg = some r) (hcnU : CacheLe [] cn U)
    (hn : ∀ a ∈ (S x).1, Drv.get cn.nary a = Option.none) (hs : ∀ a ∈ (S x).1, Drv.get cn.sure a = Option.none)
    (hcn : Drv.compileScc T F (S x).1 (S x).2 cn lgn = some rn) (hkX : k ∉ (S x).1)
    (hkn : Drv.get cn.nary k = Option.none) :
    (Drv.compileScc T m (S x).1 (S x).2 (delKey C k) []).isNone = false := by
  have hord := hS.ord x
  have hx := hS.self x
  have hW1n : ∀ b ∈ (S x).1, Drv.get (delKey (delClass U (S x).1) k).nary b = Option.none :=
    fun b hb => delKey_none (delClass_nary_in hb)
  have hDn : ∀ b ∈ (S x).1, Drv.get (delKey C k).nary b = Option.none := fun b hb => delKey_none (hXn b hb)
  obtain ⟨cO, lO, e1, -⟩ := compileScc_le (log' := []) (fun b hb => hb) hord ((hcnU.delClass hn hs).delKey hkn)
    (all_none hn hW1n) hcn
  have hA : CacheLeA (asksOf T (S x)) (S x).1 (delKey (delClass U (S x).1) k) (delKey C k) := by
    refine ⟨fun b hbA s hb => ?_, fun b hb => ?_⟩
    · obtain ⟨hbk, hb'⟩ := delKey_some hb
      rw [delClass_nary_out (asksOf_out hbA)] at hb'
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (hthere b hbA)
      rw [hCU.1 b s' hs'] at hb'
      rw [delKey_nary_ne C hbk, hs']
      exact hb'
    · show Drv.get C.sure b = Drv.get (delClass U (S x).1).sure b
      rcases hb with ⟨-, hbA⟩ | hbX
      · rw [delClass_sure_out (asksOf_out hbA)]
        exact (hCU.2 b (Or.inl (hthere b hbA))).symm
      · rw [delClass_sure_in hbX, hXs b hbX]
  obtain ⟨cO2, lO2, e2, -⟩ := compileScc_leA (log' := []) (fun b hb => hb) (askCov_asksOf hS x) hord hA
    (all_false_of_none hx hW1n) (all_false_of_none hx hDn) e1
  have e3 := compileScc_fuelA (fun b hb => hb) (askCov_asksOf hS x) hord
    ((delKey_le (S x).1 C k).toA (asksOf T (S x))) (all_false_of_none hx hDn) (all_false_of_none hx hXn) e2 hC
  rw [e3]
  rfl

/-- **"Asked, so wanted."** -/
theorem asked_of_node (hS : ClsS S) {x k : Bell} {C U cn : Drv.Cache} {m F : Nat} {lgn : List Drv.Ev}
    {rn : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hCU : CacheLe [] C U)
    (hXn : ∀ a ∈ (S x).1, Drv.get C.nary a = Option.none) (hXs : ∀ a ∈ (S x).1, Drv.get C.sure a = Option.none)
    (hcnU : CacheLe [] cn U)
    (hn : ∀ a ∈ (S x).1, Drv.get cn.nary a = Option.none) (hs : ∀ a ∈ (S x).1, Drv.get cn.sure a = Option.none)
    (hcn : Drv.compileScc T F (S x).1 (S x).2 cn lgn = some rn)
    (hask : ∀ (c2 : Drv.Cache) (log2 : List Drv.Ev), CacheLe (S x).1 (delKey cn k) c2 →
      Drv.get c2.nary k = Option.none → (∀ b ∈ (S x).1, Drv.get c2.nary b = Option.none) →
      Drv.compileScc T F (S x).1 (S x).2 c2 log2 = Option.none) :
    (Drv.compileScc T m (S x).1 (S x).2 (delKey C k) []).isNone = true := by
  have hord := hS.ord x
  have hx := hS.self x
  cases h : Drv.compileScc T m (S x).1 (S x).2 (delKey C k) [] with
  | none => rfl
  | some r2 =>
    have hW'n : ∀ b ∈ (S x).1, Drv.get (delClass U (S x).1).nary b = Option.none := fun b hb => delClass_nary_in hb
    have hWn : ∀ b ∈ (S x).1, Drv.get (delKey (delClass U (S x).1) k).nary b = Option.none :=
      fun b hb => delKey_none (hW'n b hb)
    have hDn : ∀ b ∈ (S x).1, Drv.get (delKey C k).nary b = Option.none := fun b hb => delKey_none (hXn b hb)
    obtain ⟨cO, lO, e1, -⟩ := compileScc_le (log' := []) (fun b hb => hb) hord
      ((hCU.delClass hXn hXs).delKey2 k) (all_none hDn hWn) h
    obtain ⟨cO', lO', e2, -⟩ := compileScc_le (log' := []) (fun b hb => hb) hord (hcnU.delClass hn hs)
      (all_none hn hW'n) hcn
    have e3 := compileScc_fuelA (fun b hb => hb) (askCov_asksOf hS x) hord
      ((delKey_le (S x).1 (delClass U (S x).1) k).toA (asksOf T (S x))) (all_false_of_none hx hWn)
      (all_false_of_none hx hW'n) e1 e2
    rw [hask _ [] ((hcnU.delClass hn hs).delKey2 k) (delKey_nary_self _ k) hWn] at e3
    cases e3

end One

/-! ## Along the plan's list -/

/-- A class with a straight in the cache is in the start cache, or all its asks have a straight in the cache. -/
def AskClosed (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 C : Drv.Cache) : Prop :=
  ∀ x, (Drv.get C.nary x).isSome = true → (Drv.get c0.nary x).isSome = true ∨
    ∀ k ∈ asksOf T (S x), (Drv.get C.nary k).isSome = true

/-- What the walk along the list holds fixed: the cache `c'` of the compile on demand, with what `bridge_b1` and
`dem_keep` say of it. -/
structure B2Ctx (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 U c' : Drv.Cache) (R : List Bell) : Prop where
  cls : ClsS S
  le : CacheLe [] c' U
  whole : WholeS S c'
  start : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c'.nary a).isSome = true
  roots : ∀ a ∈ R, (Drv.get c'.nary a).isSome = true
  made1 : ∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c0.nary a).isSome = true ∨ (∃ k ∈ R, a ∈ (S k).1) ∨
    ∃ y ks k, NodeIn T S c0 U c' y ks ∧ k ∈ ks ∧ a ∈ (S k).1
  made2 : ∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c0.nary a).isSome = true ∨
    ∃ ks, NodeIn T S c0 U c' a ks

/-- **The wanted bells along the plan's list.** -/
theorem wanted_char {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U c' : Drv.Cache} {R : List Bell}
    {m : Nat} (hB : B2Ctx T S c0 U c' R) :
    ∀ (l : List (List Bell × List Bell)) (C : Drv.Cache) (lg lgU : List Drv.Ev)
      (E : List (List Bell × List Bell)), (∀ so ∈ l, ∃ k, so = S k) →
      ListOrder T l (fun k => (Drv.get C.nary k).isSome = true) →
      compileAllD T m l C lg = some ((U, lgU), E) → PlanInv T S c0 C →
      (∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get C.nary a).isSome = true) → AskClosed T S c0 C →
      (∀ a ∈ wanted E R, (Drv.get c'.nary a).isSome = true) ∧
      (∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get C.nary a).isSome = true ∨ a ∈ wanted E R) ∧
      ∀ y ks, NodeIn T S c0 U c' y ks → (∀ a ∈ (S y).1, Drv.get C.nary a = Option.none) →
        ∀ k ∈ ks, k ∈ wanted E R
  | [], C, lg, lgU, E, _, _, h, _, _, _ => by
    have e : some ((C, lg), ([] : List (List Bell × List Bell))) = some ((U, lgU), E) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl⟩ := e
    refine ⟨fun a ha => hB.roots a ha, fun a ha => ?_, fun y ks hN hYn k hk => ?_⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ha
      exact Or.inl (by rw [hB.le.1 a s hs]; rfl)
    · obtain ⟨cn, F, lgn, rn, -, n2, -⟩ := hN
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (n2 y (hB.cls.self y))
      have := hB.le.1 y s hs
      rw [hYn y (hB.cls.self y)] at this
      cases this
  | so :: l, C, lg, lgU, E, hl, ho, h, hI, h0, hac => by
    have hS := hB.cls
    obtain ⟨x, rfl⟩ := hl so List.mem_cons_self
    have hl' : ∀ so ∈ l, ∃ k, so = S k := fun so hso => hl so (List.mem_cons_of_mem _ hso)
    have h' : ((Drv.compileScc T m (S x).1 (S x).2 C lg).bind fun r =>
      (compileAllD T m l r.2.1 r.2.2).map fun q => (q.1, ((S x).1, askedScc T m (S x) C) :: q.2)) =
        some ((U, lgU), E) := h
    obtain ⟨r, hr, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨⟨U', lgU'⟩, E'⟩ := q
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨h1, h2⟩, rfl⟩ := e
    rw [h1, h2] at hq
    obtain ⟨hI1, hle1⟩ := planInv_step hS hI hr
    have ho' := (listOrder_cons _ _ _).mp ho
    have hthere : ∀ k ∈ asksOf T (S x), (Drv.get C.nary k).isSome = true := fun k hk => by
      obtain ⟨m', nm, hm, hi, hkn, hh, hs⟩ := asksOf_mem hk
      exact ho'.1 m' hm nm hi k hkn hh hs
    have hall1 := compileScc_all hr
    have ho1 : ListOrder T l (fun k => (Drv.get r.2.1.nary k).isSome = true) :=
      ListOrder.mono l (fun k hk => hk.elim (hall1.2 k) (hall1.1 k)) ho'.2
    have h01 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get r.2.1.nary a).isSome = true :=
      fun a ha => hall1.2 a (h0 a ha)
    have new1 : ∀ a, (Drv.get r.2.1.nary a).isSome = true → (Drv.get C.nary a).isSome = true ∨ a ∈ (S x).1 := by
      intro a ha
      by_cases hall : ((S x).1.all fun b => (Drv.get C.nary b).isSome) = true
      · rw [compileScc_hitC hall hr] at ha
        exact Or.inl ha
      · obtain ⟨fin, c1, log1⟩ := r
        obtain ⟨f1, f2, -⟩ := compileScc_fin (all_false_of_not hall) hr
        have ha' : (Drv.get (fin ++ C.nary) a).isSome = true := by rw [← f1]; exact ha
        rw [get_append] at ha'
        cases hf : Drv.get fin a with
        | some v => exact Or.inr (f2 a v hf)
        | none => rw [hf] at ha'; exact Or.inl ha'
    have hac1 : AskClosed T S c0 r.2.1 := by
      intro x' hx'
      rcases new1 x' hx' with h | h
      · exact (hac x' h).imp id (fun hh k hk => hall1.2 k (hh k hk))
      · refine Or.inr (fun k hk => hall1.2 k (hthere k ?_))
        rw [← hS.same x x' h]; exact hk
    have hrun : Drv.compileAll T m l r.2.1 r.2.2 = some (U, lgU) := by
      have := compileAllD_fst T m l r.2.1 r.2.2
      rw [hq] at this
      exact this.symm
    have hCU : CacheLe [] C U := hle1.trans (planInv_all hS l hl' r.2.1 r.2.2 (U, lgU) hI1 hrun).2
    obtain ⟨b1, a1, a2⟩ := wanted_char hB l r.2.1 r.2.2 lgU E' hl' ho1 hq hI1 h01 hac1
    -- a class of the step with a straight in `c'` and none in `C` has a wanted member
    have hmem : ∀ a ∈ (S x).1, (Drv.get c'.nary a).isSome = true →
        (∀ a ∈ (S x).1, Drv.get C.nary a = Option.none) →
        ((S x).1.any fun mm => decide (mm ∈ wanted E' R)) = true := by
      intro a hax hca hXn
      rcases hB.made1 a hca with h | ⟨k, hkR, hak⟩ | ⟨y, ks, k, hN, hk, hak⟩
      · have := h0 a h
        rw [hXn a hax] at this; cases this
      · have hSk : S k = S x := (hS.same k a hak).symm.trans (hS.same x a hax)
        have hkX : k ∈ (S x).1 := hSk ▸ hS.self k
        exact List.any_eq_true.mpr ⟨k, hkX, decide_eq_true (mem_wanted_roots hkR E')⟩
      · have hSk : S k = S x := (hS.same k a hak).symm.trans (hS.same x a hax)
        have hkX : k ∈ (S x).1 := hSk ▸ hS.self k
        have hN' := hN
        obtain ⟨cn, F, lgn, rn, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hN'
        have hYn : ∀ a' ∈ (S y).1, Drv.get r.2.1.nary a' = Option.none := by
          intro a' ha'
          cases hg : Drv.get r.2.1.nary a' with
          | none => rfl
          | some v =>
            exfalso
            rcases new1 a' (by rw [hg]; rfl) with h | h
            · rcases hac a' h with h | h
              · have := n3 a' h
                rw [n4 a' ha'] at this; cases this
              · have := h k (by rw [hS.same y a' ha']; exact n8 k hk)
                rw [hXn k hkX] at this; cases this
            · have hSy : S y = S x := (hS.same y a' ha').symm.trans (hS.same x a' h)
              exact asksOf_out (n8 k hk) (hSy ▸ hkX)
        exact List.any_eq_true.mpr ⟨k, hkX, decide_eq_true (a2 y ks hN hYn k hk)⟩
    have hwhole : ((S x).1.any fun mm => decide (mm ∈ wanted E' R)) = true → ∀ a ∈ (S x).1,
        (Drv.get c'.nary a).isSome = true := fun hany a ha => by
      obtain ⟨a0, ha0, hd⟩ := List.any_eq_true.mp hany
      exact hB.whole x a0 ha0 (b1 a0 (of_decide_eq_true hd)) a ha
    by_cases hall : ((S x).1.all fun b => (Drv.get C.nary b).isSome) = true
    · have hC1 : r.2.1 = C := compileScc_hitC hall hr
      refine ⟨fun a ha => ?_, fun a ha => ?_, fun y ks hN hYn k hk => ?_⟩
      · rcases wanted_cases ha with ⟨hany, h | h⟩ | h
        · exact hwhole hany a h
        · exact absurd h (askedScc_hit hall a)
        · exact b1 a h
      · rcases a1 a ha with h | h
        · exact Or.inl (by rw [← hC1]; exact h)
        · exact Or.inr (wanted_mono h)
      · exact wanted_mono (a2 y ks hN (by rw [hC1]; exact hYn) k hk)
    · have hnot := all_false_of_not hall
      obtain ⟨hXn, hXs'⟩ := members_none (hI.whole x) hnot
      have hXs := hXs' hI.dom
      refine ⟨fun a ha => ?_, fun a ha => ?_, fun y ks hN hYn k hk => ?_⟩
      · rcases wanted_cases ha with ⟨hany, h | h⟩ | h
        · exact hwhole hany a h
        · apply Classical.byContradiction
          intro hna
          obtain ⟨hk, hnone⟩ := List.mem_filter.mp h
          obtain ⟨a0, ha0, hd⟩ := List.any_eq_true.mp hany
          have hca0 := b1 a0 (of_decide_eq_true hd)
          rcases hB.made2 a0 hca0 with h | ⟨ks, hN⟩
          · have := h0 a0 h
            rw [hXn a0 ha0] at this; cases this
          · unfold NodeIn at hN
            rw [hS.same x a0 ha0] at hN
            obtain ⟨cn, F, lgn, rn, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hN
            have hkn : Drv.get cn.nary a = Option.none := by
              cases hg : Drv.get cn.nary a with
              | none => rfl
              | some v => exact absurd (n1 a (by rw [hg]; rfl)) hna
            have := asked_has hS hCU hXn hXs hthere hr n6 n4 n5 n7 (asksOf_out hk) hkn
            rw [this] at hnone
            cases hnone
        · exact b1 a h
      · rcases a1 a ha with h | h
        · rcases new1 a h with h | h
          · exact Or.inl h
          · exact Or.inr (wanted_head (e := ((S x).1, askedScc T m (S x) C)) (hmem a h ha hXn) a h)
        · exact Or.inr (wanted_mono h)
      · by_cases hY1 : ∀ a' ∈ (S y).1, Drv.get r.2.1.nary a' = Option.none
        · exact wanted_mono (a2 y ks hN hY1 k hk)
        · have hex : ∃ a', a' ∈ (S y).1 ∧ (Drv.get r.2.1.nary a').isSome = true := by
            apply Classical.byContradiction
            intro hne
            apply hY1
            intro a' ha'
            cases hg : Drv.get r.2.1.nary a' with
            | none => rfl
            | some v => exact absurd ⟨a', ha', by rw [hg]; rfl⟩ hne
          obtain ⟨a', ha'y, ha'⟩ := hex
          rcases new1 a' ha' with h | h
          · rw [hYn a' ha'y] at h; cases h
          · have hSy : S y = S x := (hS.same y a' ha'y).symm.trans (hS.same x a' h)
            unfold NodeIn at hN
            rw [hSy] at hN
            obtain ⟨cn, F, lgn, rn, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hN
            have hany := hmem x (hS.self x) (n2 x (hS.self x)) hXn
            have hka : k ∈ askedScc T m (S x) C :=
              List.mem_filter.mpr ⟨n8 k hk, asked_of_node hS hCU hXn hXs n6 n4 n5 n7 (n9 k hk)⟩
            rw [wanted_cons, if_pos hany]
            exact List.mem_append_right _ (List.mem_append_left _ hka)

/-! ## (DEM-BRIDGE) -/

/-- **(DEM-BRIDGE): the compile on demand of the class of `b` ends in the cache of `demandScc` on the plan of
`b`**: the two read alike at every bell (straights and sure needs). -/
theorem bridge {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {b : Bell}
    {c0 c' cm : Drv.Cache} {log : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk) (hN : rk b ≤ N)
    (hw : WholeS S c0) (hd : SureDom c0) (hD : Dem T S c0 (S b) c')
    (hm : demandScc T n (plan T S N b) (S b).1 c0 = some (cm, log)) :
    ∀ k, Drv.get c'.nary k = Drv.get cm.nary k ∧ Drv.get c'.sure k = Drv.get cm.sure k := by
  unfold demandScc at hm
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨⟨U, lgU⟩, E⟩ := q
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  have hU : Drv.compileAll T n (plan T S N b) c0 [] = some (U, lgU) := by
    have := compileAllD_fst T n (plan T S N b) c0 []
    rw [hq] at this
    exact this.symm
  obtain ⟨hC, hle0⟩ := b1Ctx_plan hS hr hN hw hd hU
  obtain ⟨b1, b4, b5, b6, b7⟩ := bridge_b1 hS hr hN hw hd hU hD
  obtain ⟨hk1, hk2, hk3⟩ := dem_keep hS.partS hD b rfl hw
  have hstart : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c'.nary a).isSome = true := fun a ha => by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ha
    rw [hk1.1 a s hs]; rfl
  have hB : B2Ctx T S c0 U c' (S b).1 := ⟨hS, b1, hk2, hstart, hk3,
    fun a ha => (b6 a ha).imp id (fun h => h.imp (fun h => ⟨a, h, hS.self a⟩) id), b7⟩
  have hl : ∀ so ∈ plan T S N b, ∃ k, so = S k := fun so hso => by
    obtain ⟨k, -, e⟩ := plan_mem (Q := fun _ => True) (fun _ _ _ _ => trivial) N b trivial so hso
    exact ⟨k, e⟩
  obtain ⟨w1, w2, -⟩ := wanted_char hB (plan T S N b) c0 [] lgU E hl (plan_order hr N b hN _) hq
    (planInv_start hw hd) (fun _ h => h) (fun x hx => Or.inl hx)
  intro k
  constructor
  · show Drv.get c'.nary k = Drv.get (U.nary.filter fun p => (Drv.get c0.nary p.1).isSome ||
      decide (p.1 ∈ wanted E (S b).1)) k
    rw [get_filter_key (fun x => (Drv.get c0.nary x).isSome || decide (x ∈ wanted E (S b).1)) U.nary k]
    cases hc : Drv.get c'.nary k with
    | some s =>
      have hcond : ((Drv.get c0.nary k).isSome || decide (k ∈ wanted E (S b).1)) = true := by
        rcases w2 k (by rw [hc]; rfl) with h | h
        · rw [h]; rfl
        · rw [decide_eq_true h]; exact Bool.or_true _
      rw [if_pos hcond, b1.1 k s hc]
    | none =>
      by_cases hcond : ((Drv.get c0.nary k).isSome || decide (k ∈ wanted E (S b).1)) = true
      · exfalso
        rcases Bool.or_eq_true_iff.mp hcond with h | h
        · have := hstart k h
          rw [hc] at this; cases this
        · have := w1 k (of_decide_eq_true h)
          rw [hc] at this; cases this
      · rw [if_neg hcond]
  · show Drv.get c'.sure k = Drv.get (U.sure.filter fun p => (Drv.get c0.sure p.1).isSome ||
      decide (p.1 ∈ wanted E (S b).1)) k
    rw [get_filter_key (fun x => (Drv.get c0.sure x).isSome || decide (x ∈ wanted E (S b).1)) U.sure k]
    by_cases hs : (Drv.get c'.nary k).isSome = true
    · have e1 : Drv.get U.sure k = Drv.get c'.sure k := b1.2 k (Or.inl hs)
      by_cases hcond : ((Drv.get c0.sure k).isSome || decide (k ∈ wanted E (S b).1)) = true
      · rw [if_pos hcond, e1]
      · rw [if_neg hcond, ← e1]
        have hc2 : ¬ k ∈ wanted E (S b).1 := fun hk => hcond (by rw [decide_eq_true hk]; exact Bool.or_true _)
        have hc0 : (Drv.get c0.nary k).isSome = true := (w2 k hs).resolve_right hc2
        rw [hle0.2 k (Or.inl hc0)]
        cases hg : Drv.get c0.sure k with
        | none => rfl
        | some v => exact absurd (by rw [hg]; rfl) hcond
    · have hc0 : Drv.get c0.sure k = Option.none := by
        cases hg : Drv.get c0.sure k with
        | none => rfl
        | some v => exact absurd (hstart k (hd k (by rw [hg]; rfl))) hs
      have hc' : Drv.get c'.sure k = Option.none := by
        rcases b4 k with h | h
        · rw [h, hc0]
        · exact absurd h hs
      have hcond : ¬ ((Drv.get c0.sure k).isSome || decide (k ∈ wanted E (S b).1)) = true := by
        intro hcond
        rcases Bool.or_eq_true_iff.mp hcond with h | h
        · rw [hc0] at h; cases h
        · exact hs (w1 k (of_decide_eq_true h))
      rw [if_neg hcond, hc']

/-- **`Bridge` (`DemBridge.lean`) is a theorem.** -/
theorem bridge_thm : Bridge :=
  fun _ _ _ _ _ _ _ _ _ _ hS hr hN hw hd hD hm => bridge hS hr hN hw hd hD hm

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.bridge_thm
#print axioms Formalization.SkaModel.Total.asked_has
#print axioms Formalization.SkaModel.Total.asked_of_node
#print axioms Formalization.SkaModel.Total.wanted_char
#print axioms Formalization.SkaModel.Total.bridge
