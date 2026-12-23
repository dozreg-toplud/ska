import lemmas.Total.BridgeB2
import lemmas.Total.DemBridgeU

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The bridge of the compile by subject: (DEM-BRIDGE-U) is a theorem (track TOT, run twenty-nine)

`BridgeU` (`DemBridgeU.lean`): `+compile-unary` of `func` with the compile on demand (`DemU`) ends in the straight
and the cache of `demandRun` on the plan by subject of `func`.  The plan `planU` is followed by the compile of the
class of `func` inside `Drv.compileUnary`; `U` below is the cache behind that compile, that is the cache of
`Drv.compileAll` on `planU ++ [S func]`.

* `wanted_congr`, `wanted_snoc_mem`, `compileAllD_snoc`: the list `planU ++ [S func]` has the wanted bells of
  `planU` when the roots hold the class of `func` and what its compile asked.
* `envOf_congr`, `compileScc_tbl`, `compileUnary_hitD`: the code by subject compiled behind the compile of the class
  is the code by subject compiled under a cache that holds the class and reads alike (the hit branch).
* `compileScc_delKey` (the lemma behind the row `planU asked-split`): the compile of a class under a cache without
  the straight of an outer bell `a` leaves the cache of the compile with `a`, without the straight of `a`.
* `demL_b1U`: (B1) for the asks of the walk at mono `&` (`DemL` at `X := []`), by `dem_b1` at each ask.
* `prune_reads`: the tail of `bridge`: a cache below `U` whose bells are those of the start and the wanted ones
  reads as `pruneC`.
* **`bridgeU`**, **`bridgeU_thm : BridgeU`** (THEOREMS), and **`bridgeUX`**: the instance at `tabX` / `ordX` /
  `cacheOf c`, as `bridgeX`.

How the parts of `DemU` are read.  (U1) by `dem_b1` with the root `func`.  (U2) by `demL_b1U`, each ask with its own
root (an ask of `asksU` goes down in the rank, `AskRank.downU`, so its plan is in `planU`).  (U3) gives that the
asks are candidates of `askedU`.  (U4), "asked": an ask `k` of the walk is in `askedU`: if the model's compile by
subject returned under the plan's cache without `k`, it would return under `U` without `k` (`compileScc_delKey`,
`compileUnary_hitD`), which (U4) excludes.  (U5) with `compileUnary_le` gives the straight, and "not asked, so not
in `askedU`": a candidate without a straight in the cache of the walk: the compile of the class returns without it
(`asked_has` at the miss of (U1)), and so does the code by subject (`compileUnary_le` from the cache of the walk).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The wanted bells of a list with one more class at its end -/

/-- The wanted bells read the roots as a set. -/
theorem wanted_congr {R R' : List Bell} (h : ∀ a, a ∈ R ↔ a ∈ R') :
    ∀ (E : List (List Bell × List Bell)) (a : Bell), a ∈ wanted E R ↔ a ∈ wanted E R'
  | [], a => h a
  | e :: E, a => by
    have ih := wanted_congr h E
    have hany : e.1.any (fun m => decide (m ∈ wanted E R)) = e.1.any (fun m => decide (m ∈ wanted E R')) := by
      congr 1
      funext m
      exact decide_eq_decide.mpr (ih m)
    rw [wanted_cons, wanted_cons, hany]
    split
    · simp only [List.mem_append, ih a]
    · exact ih a

theorem wanted_append (E : List (List Bell × List Bell)) (e : List Bell × List Bell) (R : List Bell) :
    wanted (E ++ [e]) R = wanted E (wanted [e] R) := by
  unfold wanted
  rw [List.foldr_append]

/-- A class at the end of the list whose members and asks are roots changes nothing. -/
theorem wanted_snoc_mem (E : List (List Bell × List Bell)) (e : List Bell × List Bell) {R : List Bell}
    (h1 : ∀ a ∈ e.1, a ∈ R) (h2 : ∀ a ∈ e.2, a ∈ R) (a : Bell) : a ∈ wanted (E ++ [e]) R ↔ a ∈ wanted E R := by
  rw [wanted_append]
  refine wanted_congr (fun x => ?_) E a
  rw [wanted_cons]
  show (x ∈ if e.1.any (fun m => decide (m ∈ R)) = true then e.1 ++ (e.2 ++ R) else R) ↔ x ∈ R
  split
  · simp only [List.mem_append]
    exact ⟨fun h => h.elim (h1 x) (fun h => h.elim (h2 x) id), fun h => Or.inr (Or.inr h)⟩
  · exact Iff.rfl

/-- `compileAllD` on a list with one more class at its end. -/
theorem compileAllD_snoc (T : Drv.Tab) (n : Nat) (so : List Bell × List Bell) :
    ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache) (log : List Drv.Ev)
      (q : (Drv.Cache × List Drv.Ev) × List (List Bell × List Bell)), compileAllD T n l c log = some q →
      ∀ r, Drv.compileScc T n so.1 so.2 q.1.1 q.1.2 = some r →
      compileAllD T n (l ++ [so]) c log = some ((r.2.1, r.2.2), q.2 ++ [(so.1, askedScc T n so q.1.1)])
  | [], c, log, q, h, r, hr => by
    have e : some ((c, log), ([] : List (List Bell × List Bell))) = some q := h
    cases e
    show ((Drv.compileScc T n so.1 so.2 c log).bind fun r =>
      (compileAllD T n [] r.2.1 r.2.2).map fun q => (q.1, (so.1, askedScc T n so c) :: q.2)) = _
    rw [hr]
    rfl
  | s :: l, c, log, q, h, r, hr => by
    have h' : ((Drv.compileScc T n s.1 s.2 c log).bind fun r0 =>
      (compileAllD T n l r0.2.1 r0.2.2).map fun q0 => (q0.1, (s.1, askedScc T n s c) :: q0.2)) = some q := h
    obtain ⟨r0, hr0, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨q0, hq0, e⟩ := Option.map_eq_some_iff.mp h'
    subst e
    have ih := compileAllD_snoc T n so l r0.2.1 r0.2.2 q0 hq0 r hr
    show ((Drv.compileScc T n s.1 s.2 c log).bind fun r0 =>
      (compileAllD T n (l ++ [so]) r0.2.1 r0.2.2).map fun q0 => (q0.1, (s.1, askedScc T n s c) :: q0.2)) = _
    rw [hr0]
    simp only [Option.bind_some]
    rw [ih]
    rfl

/-! ## The code by subject behind the compile of the class -/

/-- The environment of a compile reads the straights of the members at the members, and the cache by its
entries. -/
theorem envOf_congr {T : Drv.Tab} {X : List Bell} {ml ml' top : Drv.Tbl NeedOrd} {c c' : Drv.Cache}
    (hml : ∀ b ∈ X, Drv.get ml b = Drv.get ml' b) (hn : ∀ b, Drv.get c.nary b = Drv.get c'.nary b)
    (hs : ∀ b, Drv.get c.sure b = Drv.get c'.sure b) :
    Drv.envOf T X ml top c = Drv.envOf T X ml' top c' := by
  have e1 : Drv.needOf T X ml top c = Drv.needOf T X ml' top c' := by
    funext b
    unfold Drv.needOf
    cases T.hot b with
    | some nd => rfl
    | none =>
      dsimp only
      by_cases hb : b ∈ X
      · rw [if_pos hb, if_pos hb, hml b hb]
      · rw [if_neg hb, if_neg hb, hn b]
  have e2 : Drv.sureOf T c = Drv.sureOf T c' := by
    funext b
    unfold Drv.sureOf
    rw [hs b]
  unfold Drv.envOf
  rw [e1, e2]

/-- The table of the entries of a list of bells. -/
theorem get_filterMap_if {α : Type} (m : Drv.Tbl α) : ∀ (l : List Bell) (b : Bell),
    Drv.get (l.filterMap fun b => (Drv.get m b).map fun s => (b, s)) b = if b ∈ l then Drv.get m b else Option.none
  | [], _ => rfl
  | k :: l, b => by
    have ih := get_filterMap_if m l b
    by_cases hk : k = b
    · subst hk
      cases hg : Drv.get m k with
      | none =>
        simp only [List.filterMap_cons, hg, Option.map_none]
        rw [ih, hg]
        simp only [ite_self]
      | some s => simp only [List.filterMap_cons, hg, Option.map_some, Drv.get, if_true, List.mem_cons, true_or]
    · have e : (b ∈ k :: l) = (b ∈ l) := by
        simp only [List.mem_cons, eq_iff_iff]
        exact ⟨fun h => h.resolve_left (fun e => hk e.symm), Or.inr⟩
      cases hg : Drv.get m k with
      | none =>
        simp only [List.filterMap_cons, hg, Option.map_none]
        rw [ih]
        simp only [e]
      | some s =>
        simp only [List.filterMap_cons, hg, Option.map_some, Drv.get, if_neg hk]
        rw [ih]
        simp only [e]

theorem get_filterMap_in {α : Type} (m : Drv.Tbl α) (l : List Bell) (b : Bell) (h : b ∈ l) :
    Drv.get (l.filterMap fun b => (Drv.get m b).map fun s => (b, s)) b = Drv.get m b := by
  rw [get_filterMap_if, if_pos h]

theorem get_needs (t : Drv.Tbl (Straight TM)) (b : Bell) :
    Drv.get (t.map fun e => (e.1, e.2.need)) b = (Drv.get t b).map (fun s => s.need) :=
  get_map (fun s : Straight TM => s.need) t b

/-- **The straights that the compile of a class hands back are those of the cache it leaves.** -/
theorem compileScc_tbl {T : Drv.Tab} {n : Nat} {X O : List Bell} {C : Drv.Cache} {lg : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hw : Drv.Whole C X)
    (h : Drv.compileScc T n X O C lg = some r) : ∀ b ∈ X, Drv.get r.1 b = Drv.get r.2.1.nary b := by
  intro b hb
  by_cases hall : (X.all fun b => (Drv.get C.nary b).isSome) = true
  · unfold Drv.compileScc at h
    rw [if_pos hall] at h
    cases h
    exact get_filterMap_in C.nary X b hb
  · obtain ⟨fin, c1, l1⟩ := r
    have hnot := all_false_of_not hall
    obtain ⟨f1, -, -⟩ := compileScc_fin hnot h
    show Drv.get fin b = Drv.get c1.nary b
    rw [f1, get_append, (members_none hw hnot).1 b hb]
    cases Drv.get fin b <;> rfl

/-- **The code by subject behind the compile of the class is the code by subject under a cache with the class**
that reads as the cache behind the compile (there `Drv.compileScc` is its hit branch, at every fuel). -/
theorem compileUnary_hitD {T : Drv.Tab} {n f : Nat} {X O : List Bell} {func : Bell} {C D : Drv.Cache}
    {lg lg' : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (hr : Drv.compileScc T n X O C lg = some r) (htbl : ∀ b ∈ X, Drv.get r.1 b = Drv.get r.2.1.nary b)
    (hn : ∀ b, Drv.get D.nary b = Drv.get r.2.1.nary b) (hs : ∀ b, Drv.get D.sure b = Drv.get r.2.1.sure b) :
    (Drv.compileUnary T f X O func D lg').map (fun u => u.1) =
      (Drv.compileUnary T n X O func C lg).map (fun u => u.1) := by
  have hall : (X.all fun b => (Drv.get D.nary b).isSome) = true :=
    List.all_eq_true.mpr fun b hb => by rw [hn b]; exact (compileScc_all hr).1 b hb
  unfold Drv.compileUnary
  rw [hr]
  unfold Drv.compileScc
  rw [if_pos hall]
  simp only [Option.bind_some]
  cases T.code func with
  | none => rfl
  | some nm =>
    simp only [Option.bind_some]
    have e : Drv.envOf T X ((X.filterMap fun b => (Drv.get D.nary b).map fun s => (b, s)).map
        fun e => (e.1, e.2.need)) [] D = Drv.envOf T X (r.1.map fun e => (e.1, e.2.need)) [] r.2.1 := by
      refine envOf_congr (fun b hb => ?_) hn hs
      rw [get_needs, get_needs, get_filterMap_in D.nary X b hb, hn b, htbl b hb]
    rw [e]
    cases unaryDone (Drv.envOf T X (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) (sndOf T.code) nm <;> rfl

theorem whole_delKey {C : Drv.Cache} {X : List Bell} {a : Bell} (hw : Drv.Whole C X) (ha : a ∉ X) :
    Drv.Whole (delKey C a) X := by
  have e : ∀ b ∈ X, Drv.get (delKey C a).nary b = Drv.get C.nary b :=
    fun b hb => delKey_nary_ne C (fun e => ha (e ▸ hb))
  intro x hx hs k hk
  rw [e x hx] at hs
  rw [e k hk]
  exact hw x hx hs k hk

/-- **The compile of a class without the straight of an outer bell** (the lemma behind the row `planU
asked-split`): where the compile of the class `X` returns under `C` and under `C` without the straight of `a`, a
bell outside `X`, the second cache is the first without the straight of `a`. -/
theorem compileScc_delKey {T : Drv.Tab} {n : Nat} {X O : List Bell} (hord : ∀ b ∈ O, b ∈ X) {C : Drv.Cache}
    {lg lg' : List Drv.Ev} {r ra : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} {a : Bell}
    (hw : Drv.Whole C X) (hd : SureDom C) (ha : a ∉ X) (hr : Drv.compileScc T n X O C lg = some r)
    (hra : Drv.compileScc T n X O (delKey C a) lg' = some ra) :
    (∀ b, Drv.get ra.2.1.nary b = Drv.get (delKey r.2.1 a).nary b) ∧
      ∀ b, Drv.get ra.2.1.sure b = Drv.get r.2.1.sure b := by
  have hsameX : ∀ b ∈ X, Drv.get (delKey C a).nary b = Drv.get C.nary b :=
    fun b hb => delKey_nary_ne C (fun e => ha (e ▸ hb))
  by_cases hall : (X.all fun b => (Drv.get C.nary b).isSome) = true
  · have hall' : (X.all fun b => (Drv.get (delKey C a).nary b).isSome) = true :=
      List.all_eq_true.mpr fun b hb => by rw [hsameX b hb]; exact List.all_eq_true.mp hall b hb
    rw [compileScc_hitC hall hr, compileScc_hitC hall' hra]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have hnot := all_false_of_not hall
    obtain ⟨hXn, hXs'⟩ := members_none hw hnot
    have hXs := hXs' hd
    have hXn' : ∀ b ∈ X, Drv.get (delKey C a).nary b = Option.none := fun b hb => delKey_none (hXn b hb)
    have hXsd : ∀ b ∈ X, Drv.get (delKey C a).sure b = Option.none := hXs
    have hnot' : (X.all fun b => (Drv.get (delKey C a).nary b).isSome) = false := by
      rw [all_none hXn hXn']; exact hnot
    obtain ⟨efin, esure⟩ := compileScc_canon2 hord (delKey_le [] C a) (CacheLe.refl [] C) hXn' hXsd hXn hXs hra hr
    obtain ⟨fin, c1, l1⟩ := r
    obtain ⟨fina, ca, la⟩ := ra
    obtain ⟨f1, f2, -⟩ := compileScc_fin hnot hr
    obtain ⟨g1, g2, -⟩ := compileScc_fin hnot' hra
    have efin' : fina = fin := efin
    subst efin'
    have so1 : ∀ k, k ∉ X → Drv.get c1.sure k = Drv.get C.sure k := compileScc_sureOut hord hr
    have so2 : ∀ k, k ∉ X → Drv.get ca.sure k = Drv.get C.sure k := compileScc_sureOut hord hra
    refine ⟨fun b => ?_, fun b => ?_⟩
    · show Drv.get ca.nary b = Drv.get (delKey c1 a).nary b
      rw [g1, get_append]
      by_cases hb : b = a
      · subst hb
        rw [delKey_nary_self, delKey_nary_self]
        cases hf : Drv.get fina b with
        | none => rfl
        | some v => exact absurd (g2 b v hf) ha
      · rw [delKey_nary_ne C hb, delKey_nary_ne c1 hb, f1, get_append]
    · by_cases hb : b ∈ X
      · exact esure b hb
      · show Drv.get ca.sure b = Drv.get c1.sure b
        rw [so2 b hb, so1 b hb]

/-! ## (B1) for the asks of the walk -/

/-- The order of two caches reads them by their entries. -/
theorem CacheLe.reads {X : List Bell} {c c' d d' : Drv.Cache} (h : CacheLe X c d)
    (hc1 : ∀ b, Drv.get c'.nary b = Drv.get c.nary b) (hc2 : ∀ b, Drv.get c'.sure b = Drv.get c.sure b)
    (hd1 : ∀ b, Drv.get d'.nary b = Drv.get d.nary b) (hd2 : ∀ b, Drv.get d'.sure b = Drv.get d.sure b) :
    CacheLe X c' d' :=
  ⟨fun b s hb => by rw [hd1 b]; exact h.1 b s (by rw [← hc1 b]; exact hb),
    fun b hb => by rw [hd2 b, hc2 b]; exact h.2 b (hb.imp (fun hb => by rw [← hc1 b]; exact hb) id)⟩

/-- **The compiles on demand of the walk at mono `&`** (`DemL` at `X := []`: no class is open), each ask with the
classes it reaches in the plan's cache `U`: the cache stays below `U`, keeps `WholeS` and `SureDom`, changes a sure
need only where it leaves a straight; a straight it adds is of the class of an ask or of the class of an ask of a
miss (`NodeIn`), and its class was compiled at a miss. -/
theorem demL_b1U {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache}
    (hS : ClsS S) (hr : AskRank T S rk) (hI : PlanInv T S c0 U) :
    ∀ (ks : List Bell) {c cn : Drv.Cache}, DemL T S [] c ks cn →
      (∀ k ∈ ks, ∀ x, AskReach T S k x → ∀ a ∈ (S x).1, (Drv.get U.nary a).isSome = true) →
      CacheLe [] c U → WholeS S c →
      (∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c.nary a).isSome = true) → SureDom c →
      CacheLe [] cn U ∧ WholeS S cn ∧ SureDom cn ∧ CacheLe [] c cn ∧
        (∀ a, Drv.get cn.sure a = Drv.get c.sure a ∨ (Drv.get cn.nary a).isSome = true) ∧
        (∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨
          (∃ k, k ∈ ks ∧ a ∈ (S k).1) ∨ ∃ y ks' k', NodeIn T S c0 U cn y ks' ∧ k' ∈ ks' ∧ a ∈ (S k').1) ∧
        ∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨
          ∃ ks', NodeIn T S c0 U cn a ks' := by
  intro ks
  induction ks with
  | nil =>
    intro c cn hL _ h1 h2 _ h4
    cases hL
    exact ⟨h1, h2, h4, CacheLe.refl [] c, fun _ => Or.inl rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | cons k ks ih =>
    intro c cn hL hcov h1 h2 h3 h4
    cases hL with
    | @cons _ _ d d' c1 _ _ _ hk hkX hs hD hs' hsure hL' =>
      have rn : ∀ b, Drv.get d.nary b = Drv.get c.nary b := hs.1
      have rs : ∀ b, Drv.get d.sure b = Drv.get c.sure b := fun b => hs.2 b List.not_mem_nil
      have rn' : ∀ b, Drv.get c1.nary b = Drv.get d'.nary b := hs'.1
      have rs' : ∀ b, Drv.get c1.sure b = Drv.get d'.sure b := fun b => hs'.2 b List.not_mem_nil
      have hCk : B1Ctx T S rk c0 U k := ⟨hS, hr, hI, hcov k List.mem_cons_self⟩
      have d1 : CacheLe [] d U := h1.reads rn rs (fun _ => rfl) (fun _ => rfl)
      have d2 : WholeS S d := h2.same rn
      have d3 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get d.nary a).isSome = true := fun a ha => by
        rw [rn a]; exact h3 a ha
      have d4 : SureDom d := fun a ha => by
        rw [rn a]; rw [rs a] at ha; exact h4 a ha
      obtain ⟨e1, e4, -, e6, e7⟩ := dem_b1 hCk hD k rfl (AskReach.refl k) d1 d2 d3 (fun a ha => Or.inl (d4 a ha))
      obtain ⟨hdd, hwd', -⟩ := dem_keep hS.partS hD k rfl d2
      have up : ∀ a, (Drv.get d.nary a).isSome = true → (Drv.get d'.nary a).isSome = true := fun a h => by
        obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp h
        rw [hdd.1 a s hs0]; rfl
      have d'4 : SureDom d' := fun a ha => by
        rcases e4 a with h | h
        · rw [h] at ha; exact up a (d4 a ha)
        · exact h
      have c11 : CacheLe [] c1 U := e1.reads rn' rs' (fun _ => rfl) (fun _ => rfl)
      have c12 : WholeS S c1 := hwd'.same rn'
      have c13 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c1.nary a).isSome = true := fun a ha => by
        rw [rn' a]; exact up a (d3 a ha)
      have c14 : SureDom c1 := fun a ha => by
        rw [rn' a]; rw [rs' a] at ha; exact d'4 a ha
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ :=
        ih hL' (fun k' hk' => hcov k' (List.mem_cons_of_mem _ hk')) c11 c12 c13 c14
      have cc1 : CacheLe [] c c1 := hdd.reads (fun b => (rn b).symm) (fun b => (rs b).symm) rn' rs'
      have d'cn : ∀ a, (Drv.get d'.nary a).isSome = true → (Drv.get cn.nary a).isSome = true := fun a h => by
        obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp h
        rw [g4.1 a s (by rw [rn' a]; exact hs0)]; rfl
      refine ⟨g1, g2, g3, cc1.trans g4, fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · rcases g5 a with h | h
        · rcases e4 a with h' | h'
          · exact Or.inl (h.trans ((rs' a).trans (h'.trans (rs a))))
          · exact Or.inr (d'cn a h')
        · exact Or.inr h
      · rcases g6 a ha with h | ⟨k', hk', hak⟩ | ⟨y, ks', k', hN, hk', hak⟩
        · have hd' : (Drv.get d'.nary a).isSome = true := by rw [← rn' a]; exact h
          rcases e6 a hd' with h' | h' | ⟨y, ks', k', hN, hk', hak⟩
          · exact Or.inl (by rw [← rn a]; exact h')
          · exact Or.inr (Or.inl ⟨k, List.mem_cons_self, h'⟩)
          · exact Or.inr (Or.inr ⟨y, ks', k', hN.mono d'cn, hk', hak⟩)
        · exact Or.inr (Or.inl ⟨k', List.mem_cons_of_mem _ hk', hak⟩)
        · exact Or.inr (Or.inr ⟨y, ks', k', hN, hk', hak⟩)
      · rcases g7 a ha with h | ⟨ks', hN⟩
        · have hd' : (Drv.get d'.nary a).isSome = true := by rw [← rn' a]; exact h
          rcases e7 a hd' with h' | ⟨ks', hN⟩
          · exact Or.inl (by rw [← rn a]; exact h')
          · exact Or.inr ⟨ks', hN.mono d'cn⟩
        · exact Or.inr ⟨ks', hN⟩

/-! ## A cache below `U` with the bells of the start and the wanted ones reads as `pruneC` -/

/-- The tail of `bridge` (`BridgeB2.lean`), at any list of kept bells. -/
theorem prune_reads {c0 c' U : Drv.Cache} {W : List Bell} (b1 : CacheLe [] c' U) (hle0 : CacheLe [] c0 U)
    (b4 : ∀ a, Drv.get c'.sure a = Drv.get c0.sure a ∨ (Drv.get c'.nary a).isSome = true)
    (hstart : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c'.nary a).isSome = true) (hd : SureDom c0)
    (w1 : ∀ a ∈ W, (Drv.get c'.nary a).isSome = true)
    (w2 : ∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c0.nary a).isSome = true ∨ a ∈ W) :
    ∀ k, Drv.get c'.nary k = Drv.get (pruneC c0 U W).nary k ∧
      Drv.get c'.sure k = Drv.get (pruneC c0 U W).sure k := by
  intro k
  constructor
  · show Drv.get c'.nary k = Drv.get (U.nary.filter fun p => (Drv.get c0.nary p.1).isSome || decide (p.1 ∈ W)) k
    rw [get_filter_key (fun x => (Drv.get c0.nary x).isSome || decide (x ∈ W)) U.nary k]
    cases hc : Drv.get c'.nary k with
    | some s =>
      have hcond : ((Drv.get c0.nary k).isSome || decide (k ∈ W)) = true := by
        rcases w2 k (by rw [hc]; rfl) with h | h
        · rw [h]; rfl
        · rw [decide_eq_true h]; exact Bool.or_true _
      rw [if_pos hcond, b1.1 k s hc]
    | none =>
      by_cases hcond : ((Drv.get c0.nary k).isSome || decide (k ∈ W)) = true
      · exfalso
        rcases Bool.or_eq_true_iff.mp hcond with h | h
        · have := hstart k h
          rw [hc] at this; cases this
        · have := w1 k (of_decide_eq_true h)
          rw [hc] at this; cases this
      · rw [if_neg hcond]
  · show Drv.get c'.sure k = Drv.get (U.sure.filter fun p => (Drv.get c0.sure p.1).isSome || decide (p.1 ∈ W)) k
    rw [get_filter_key (fun x => (Drv.get c0.sure x).isSome || decide (x ∈ W)) U.sure k]
    by_cases hs : (Drv.get c'.nary k).isSome = true
    · have e1 : Drv.get U.sure k = Drv.get c'.sure k := b1.2 k (Or.inl hs)
      by_cases hcond : ((Drv.get c0.sure k).isSome || decide (k ∈ W)) = true
      · rw [if_pos hcond, e1]
      · rw [if_neg hcond, ← e1]
        have hc2 : ¬ k ∈ W := fun hk => hcond (by rw [decide_eq_true hk]; exact Bool.or_true _)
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
      have hcond : ¬ ((Drv.get c0.sure k).isSome || decide (k ∈ W)) = true := by
        intro hcond
        rcases Bool.or_eq_true_iff.mp hcond with h | h
        · rw [hc0] at h; cases h
        · exact hs (w1 k (of_decide_eq_true h))
      rw [if_neg hcond, hc']

/-! ## (DEM-BRIDGE-U) -/

/-- **(DEM-BRIDGE-U): `+compile-unary` of `func` with the compile on demand ends in the straight and the cache of
`demandRun` on the plan by subject of `func`**: the same straight, and the two caches read alike at every bell
(straights and sure needs). -/
theorem bridgeU {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {func : Bell}
    {c0 c' cm : Drv.Cache} {s sm : Straight TM} {log : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk)
    (hN : rk func ≤ N) (hw : WholeS S c0) (hd : SureDom c0) (hD : DemU T S c0 func s c')
    (hm : demandRun T n (planU T S N func) (asksU T S func ++ asksOf T (S func)) (S func).1 (S func).2 func c0 =
      some (sm, cm, log)) :
    s = sm ∧ ∀ k, Drv.get c'.nary k = Drv.get cm.nary k ∧ Drv.get c'.sure k = Drv.get cm.sure k := by
  cases hD with
  | @mk c1 cn _ asks fuel lgU u hD1 hDL hin hask hU5 =>
  -- the model's run
  unfold demandRun at hm
  obtain ⟨q, hq, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨um, hum, e⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨⟨Cp, lgp⟩, E⟩ := q
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  have hum' := hum
  unfold Drv.compileUnary at hum'
  obtain ⟨r, hr0, -⟩ := Option.bind_eq_some_iff.mp hum'
  have hord := hS.ord func
  have hPl : Drv.compileAll T n (planU T S N func) c0 [] = some (Cp, lgp) := by
    have := compileAllD_fst T n (planU T S N func) c0 []
    rw [hq] at this
    exact this.symm
  have hl : ∀ so ∈ planU T S N func, ∃ k, so = S k := fun so hso => by
    obtain ⟨k0, -, hso⟩ := List.mem_flatMap.mp hso
    obtain ⟨k, -, e⟩ := plan_mem (Q := fun _ => True) (fun _ _ _ _ => trivial) N k0 trivial so hso
    exact ⟨k, e⟩
  obtain ⟨hIp, hle0p⟩ := planInv_all hS (planU T S N func) hl c0 [] (Cp, lgp) (planInv_start hw hd) hPl
  obtain ⟨hIU, hlepU⟩ := planInv_step hS hIp hr0
  have hle0 : CacheLe [] c0 r.2.1 := hle0p.trans hlepU
  have hallP := compileAll_all _ _ _ _ hPl
  have hallU := compileScc_all hr0
  have hrank : ∀ k ∈ asksU T S func ++ asksOf T (S func), rk k < rk func := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · exact hr.downU func k hk
    · exact hr.down func k hk
  have hcovK : ∀ k ∈ asksU T S func ++ asksOf T (S func), ∀ x, AskReach T S k x → ∀ a ∈ (S x).1,
      (Drv.get r.2.1.nary a).isSome = true := fun k hk x hx a ha =>
    hallU.2 a (hallP.1 (S x) (List.mem_flatMap.mpr ⟨k, hk, plan_cov hr N k (by have := hrank k hk; omega) x hx⟩)
      a ha)
  have hCf : B1Ctx T S rk c0 r.2.1 func := ⟨hS, hr, hIU, fun x hx a ha => by
    cases hx with
    | refl => exact hallU.1 a ha
    | step hk hx' => exact hcovK _ (List.mem_append_right _ hk) x hx' a ha⟩
  -- (U1), (U2): below the plan's cache
  obtain ⟨b1, b4, -, b6, b7⟩ := dem_b1 hCf hD1 func rfl (AskReach.refl func) hle0 hw (fun _ h => h)
    (fun a ha => Or.inl (hd a ha))
  obtain ⟨k1, k2, k3⟩ := dem_keep hS.partS hD1 func rfl hw
  have start1 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c1.nary a).isSome = true := fun a ha => by
    obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp ha
    rw [k1.1 a s0 hs0]; rfl
  have sd1 : SureDom c1 := fun a ha => by
    rcases b4 a with h | h
    · rw [h] at ha; exact start1 a (hd a ha)
    · exact h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := demL_b1U hS hr hIU asks hDL
    (fun k hk => hcovK k (List.mem_append_left _ (hin k hk))) b1 k2 start1 sd1
  have up1 : ∀ a, (Drv.get c1.nary a).isSome = true → (Drv.get cn.nary a).isSome = true := fun a ha => by
    obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp ha
    rw [g4.1 a s0 hs0]; rfl
  have hXcn : ∀ b ∈ (S func).1, (Drv.get cn.nary b).isSome = true := fun b hb => up1 b (k3 b hb)
  have hallcn : ((S func).1.all fun b => (Drv.get cn.nary b).isSome) = true := List.all_eq_true.mpr hXcn
  have hallUX : ((S func).1.all fun b => (Drv.get r.2.1.nary b).isSome) = true := List.all_eq_true.mpr hallU.1
  have hXle : CacheLe (S func).1 cn r.2.1 :=
    ⟨g1.1, fun b hb => g1.2 b (Or.inl (hb.elim id (fun hb => hXcn b hb)))⟩
  -- (U5): the cache of `DemU` is the cache of the walk
  have ecn : u.2.1 = cn := by
    have h5 := hU5
    unfold Drv.compileUnary at h5
    obtain ⟨r5, hr5, h5⟩ := Option.bind_eq_some_iff.mp h5
    obtain ⟨nm, hnm, h5⟩ := Option.bind_eq_some_iff.mp h5
    obtain ⟨s5, hs5, rfl⟩ := Option.map_eq_some_iff.mp h5
    exact compileScc_hitC hallcn hr5
  have htblP : ∀ b ∈ (S func).1, Drv.get r.1 b = Drv.get r.2.1.nary b := compileScc_tbl (hIp.whole func) hr0
  -- the straight
  have hstr : u.1 = um.1 := by
    obtain ⟨cO, lO, hUU, -⟩ := compileUnary_le (X := (S func).1) (log' := []) (fun b hb => hb) hord hXle
      (by rw [hallUX, hallcn]) hU5
    have e := compileUnary_hitD (f := fuel) (D := r.2.1) (lg' := []) (func := func) hr0 htblP (fun _ => rfl)
      (fun _ => rfl)
    rw [hUU, hum] at e
    simp only [Option.map_some, Option.some.injEq] at e
    exact e
  have hthere : ∀ b ∈ asksOf T (S func), (Drv.get Cp.nary b).isSome = true := fun b hb =>
    hallP.1 (S b) (List.mem_flatMap.mpr ⟨b, List.mem_append_right _ hb, plan_last T S N b⟩) b (hr.self b)
  have hcandX : ∀ a ∈ asksU T S func ++ asksOf T (S func), a ∉ (S func).1 := fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨_, -, -, -, h⟩ := asksU_mem ha
      exact h
    · exact asksOf_out ha
  -- the compile of the class returns without a bell that the walk's cache has no straight of
  have hsccDel : ∀ a, a ∉ (S func).1 → Drv.get cn.nary a = Option.none →
      ∃ ra, Drv.compileScc T n (S func).1 (S func).2 (delKey Cp a) [] = some ra := by
    intro a haX hg
    by_cases hallP' : ((S func).1.all fun b => (Drv.get Cp.nary b).isSome) = true
    · have hall' : ((S func).1.all fun b => (Drv.get (delKey Cp a).nary b).isSome) = true :=
        List.all_eq_true.mpr fun b hb => by
          rw [delKey_nary_ne (k := a) (b := b) Cp (fun e => haX (e ▸ hb))]; exact List.all_eq_true.mp hallP' b hb
      unfold Drv.compileScc
      rw [if_pos hall']
      exact ⟨_, rfl⟩
    · have hnot := all_false_of_not hallP'
      obtain ⟨hXn, hXs'⟩ := members_none (hIp.whole func) hnot
      have hXs := hXs' hIp.dom
      rcases b7 func (k3 func (hS.self func)) with h | ⟨ks, hNd⟩
      · have := hallP.2 func h
        rw [hXn func (hS.self func)] at this; cases this
      · obtain ⟨cn1, F, lgn, rn, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hNd
        have hkn : Drv.get cn1.nary a = Option.none := by
          cases hg1 : Drv.get cn1.nary a with
          | none => rfl
          | some v =>
            have := up1 a (n1 a (by rw [hg1]; rfl))
            rw [hg] at this; cases this
        have hh := asked_has hS hlepU hXn hXs hthere hr0 n6 n4 n5 n7 haX hkn
        cases hc : Drv.compileScc T n (S func).1 (S func).2 (delKey Cp a) [] with
        | none => rw [hc] at hh; cases hh
        | some ra => exact ⟨ra, rfl⟩
  -- "not asked, so not in `askedU`"
  have hroots : ∀ a ∈ (S func).1 ++ askedU T n (S func).1 (S func).2 func (asksU T S func ++ asksOf T (S func)) Cp,
      (Drv.get cn.nary a).isSome = true := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hXcn a ha
    · obtain ⟨hac, hnone⟩ := List.mem_filter.mp ha
      cases hg : Drv.get cn.nary a with
      | some v => rfl
      | none =>
        exfalso
        have haX := hcandX a hac
        obtain ⟨ra, hra⟩ := hsccDel a haX hg
        obtain ⟨rdn, rds⟩ := compileScc_delKey hord (hIp.whole func) hIp.dom haX hr0 hra
        have hallD : ((S func).1.all fun b => (Drv.get (delKey r.2.1 a).nary b).isSome) = true :=
          List.all_eq_true.mpr fun b hb => by
            rw [delKey_nary_ne (k := a) (b := b) r.2.1 (fun e => haX (e ▸ hb))]; exact hallU.1 b hb
        obtain ⟨cO, lO, hUd, -⟩ := compileUnary_le (X := (S func).1) (log' := []) (fun b hb => hb) hord
          (hXle.delKey hg) (by rw [hallD, hallcn]) hU5
        have e := compileUnary_hitD (f := fuel) (D := delKey r.2.1 a) (lg' := []) (func := func) hra
          (compileScc_tbl (whole_delKey (hIp.whole func) haX) hra) (fun b => (rdn b).symm)
          (fun b => (rds b).symm)
        rw [hUd] at e
        cases hc : Drv.compileUnary T n (S func).1 (S func).2 func (delKey Cp a) [] with
        | none => rw [hc] at e; cases e
        | some v => rw [hc] at hnone; cases hnone
  -- "asked, so in `askedU`"
  have hasked : ∀ k ∈ asks,
      k ∈ askedU T n (S func).1 (S func).2 func (asksU T S func ++ asksOf T (S func)) Cp := by
    intro k hk
    have hkc : k ∈ asksU T S func ++ asksOf T (S func) := List.mem_append_left _ (hin k hk)
    refine List.mem_filter.mpr ⟨hkc, ?_⟩
    cases hc : Drv.compileUnary T n (S func).1 (S func).2 func (delKey Cp k) [] with
    | none => rfl
    | some uk =>
      exfalso
      have hkX := hcandX k hkc
      have hc' := hc
      unfold Drv.compileUnary at hc'
      obtain ⟨rk', hrk, -⟩ := Option.bind_eq_some_iff.mp hc'
      obtain ⟨rdn, rds⟩ := compileScc_delKey hord (hIp.whole func) hIp.dom hkX hr0 hrk
      have e := compileUnary_hitD (f := fuel) (D := delKey r.2.1 k) (lg' := []) (func := func) hrk
        (compileScc_tbl (whole_delKey (hIp.whole func) hkX) hrk) (fun b => (rdn b).symm)
        (fun b => (rds b).symm)
      rw [hc, hask k hk (delKey r.2.1 k) [] (g1.delKey2 k) (delKey_nary_self _ k)] at e
      cases e
  -- the context of the walk along the list
  have hstart : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get cn.nary a).isSome = true :=
    fun a ha => up1 a (start1 a ha)
  have hB : B2Ctx T S c0 r.2.1 cn
      ((S func).1 ++ askedU T n (S func).1 (S func).2 func (asksU T S func ++ asksOf T (S func)) Cp) := by
    refine ⟨hS, g1, g2, hstart, hroots, fun a ha => ?_, fun a ha => ?_⟩
    · rcases g6 a ha with h | ⟨k, hk, hak⟩ | h3
      · rcases b6 a h with h | h | ⟨y, ks, k, hNd, hk, hak⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨func, List.mem_append_left _ (hS.self func), h⟩)
        · exact Or.inr (Or.inr ⟨y, ks, k, hNd.mono up1, hk, hak⟩)
      · exact Or.inr (Or.inl ⟨k, List.mem_append_right _ (hasked k hk), hak⟩)
      · exact Or.inr (Or.inr h3)
    · rcases g7 a ha with h | h
      · rcases b7 a h with h | ⟨ks, hNd⟩
        · exact Or.inl h
        · exact Or.inr ⟨ks, hNd.mono up1⟩
      · exact Or.inr h
  -- the list `planU ++ [S func]`
  have hq2 := compileAllD_snoc T n (S func) (planU T S N func) c0 [] ((Cp, lgp), E) hq r hr0
  have hl2 : ∀ so ∈ planU T S N func ++ [S func], ∃ k, so = S k := fun so hso => by
    rcases List.mem_append.mp hso with h | h
    · exact hl so h
    · exact ⟨func, List.mem_singleton.mp h⟩
  have hord2 : ListOrder T (planU T S N func ++ [S func]) (fun k => (Drv.get c0.nary k).isSome = true) := by
    refine listOrder_append _ _ _ (listOrder_flatMap _ _
      (fun k hk P => plan_order hr N k (by have := hrank k hk; omega) P) _) ?_
    rw [listOrder_cons]
    refine ⟨fun m hm nm hi k hk hh hs => Or.inr ⟨S k, ?_, hr.self k⟩, trivial⟩
    exact List.mem_flatMap.mpr ⟨k, List.mem_append_right _ (mem_asksOf hm hi hk hh hs), plan_last T S N k⟩
  obtain ⟨w1, w2, -⟩ := wanted_char hB (planU T S N func ++ [S func]) c0 [] r.2.2 _ hl2 hord2 hq2
    (planInv_start hw hd) (fun _ h => h) (fun x hx => Or.inl hx)
  have hconv := wanted_snoc_mem E ((S func).1, askedScc T n (S func) Cp)
    (R := (S func).1 ++ askedU T n (S func).1 (S func).2 func (asksU T S func ++ asksOf T (S func)) Cp)
    (fun a ha => List.mem_append_left _ ha)
    (fun a ha => by
      obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_append_right _ ha1, ?_⟩)
      unfold Drv.compileUnary
      rw [Option.isNone_iff_eq_none.mp ha2]
      rfl)
  have b4n : ∀ a, Drv.get cn.sure a = Drv.get c0.sure a ∨ (Drv.get cn.nary a).isSome = true := fun a => by
    rcases g5 a with h | h
    · rcases b4 a with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (up1 a h')
    · exact Or.inr h
  have ecache : um.2.1 = r.2.1 := by
    obtain ⟨r', hr', h⟩ := Option.bind_eq_some_iff.mp hum'
    rw [hr0] at hr'
    cases hr'
    obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s5, hs5, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  refine ⟨hstr, ?_⟩
  rw [ecn, ecache]
  exact prune_reads g1 hle0 b4n hstart hd (fun a ha => w1 a ((hconv a).mpr ha))
    (fun a ha => (w2 a ha).imp id (fun h => (hconv a).mp h))

/-- **`BridgeU` (`DemBridgeU.lean`) is a theorem.** -/
theorem bridgeU_thm : BridgeU :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hS hr hN hw hd hD hm => bridgeU hS hr hN hw hd hD hm

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.bridgeU_thm
#print axioms Formalization.SkaModel.Total.bridgeU
#print axioms Formalization.SkaModel.Total.demL_b1U
#print axioms Formalization.SkaModel.Total.compileScc_delKey
#print axioms Formalization.SkaModel.Total.compileUnary_hitD
