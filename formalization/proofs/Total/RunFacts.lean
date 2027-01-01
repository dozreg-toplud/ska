import proofs.Total.SccParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What a run of the driver keeps, and how an entry was made

* `compileScc_keepS`: a compile of an SCC keeps every straight of the cache, with its sure need;
* `MadeAt`: the compile of an SCC inside a run: the cache it ran on (`ci`) does not hold the SCC, holds the start
  cache, is held by the end cache, has (ORDER) of the SCC and the `rets.cache` of the start cache; the end cache
  has at the members what the compile made;
* `compileAll_facts`: a run keeps every straight of the start cache with its sure need, keeps `SureDom`, and a
  straight of the end cache at a bell where the start cache has none was made by the compile of an SCC of the list
  that holds the bell (`MadeAt`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

theorem all_false_of_not {α : Type} {p : α → Bool} {l : List α} (h : ¬ l.all p = true) : l.all p = false := by
  cases hx : l.all p with
  | false => rfl
  | true => exact absurd hx h

/-- **A compile of an SCC keeps every straight of the cache, with its sure need.** -/
theorem compileScc_keepS {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hord : ∀ b ∈ order, b ∈ scc) (hw : Drv.Whole c scc)
    (h : Drv.compileScc T fuel scc order c log = some r) :
    ∀ a s, Drv.get c.nary a = some s →
      Drv.get r.2.1.nary a = some s ∧ Drv.get r.2.1.sure a = Drv.get c.sure a := by
  intro a s hg
  obtain ⟨fin, c', log'⟩ := r
  refine ⟨Drv.compileScc_keep hw h a s hg, ?_⟩
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · unfold Drv.compileScc at h
    rw [ite_eq_left hall] at h
    cases h
    rfl
  · have hnot := all_false_of_not hall
    have ha : a ∉ scc := fun ha => by
      have := (members_none hw hnot).1 a ha
      rw [hg] at this
      cases this
    exact compileScc_sureOut hord h a ha

/-- **The compile of the SCC `so` inside a run from `c` to `c'`**, on the cache `ci`. -/
structure MadeAt (T : Drv.Tab) (fuel : Nat) (c c' : Drv.Cache) (so : List Bell × List Bell)
    (ci : Drv.Cache) (logi : List Drv.Ev) (r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev) : Prop where
  run : Drv.compileScc T fuel so.1 so.2 ci logi = some r
  miss : (so.1.all fun b => (Drv.get ci.nary b).isSome) = false
  whole : Drv.Whole ci so.1
  dom : SureDom c → SureDom ci
  ord : OrderOK T so.1 so.2 ci.nary
  pre : ∀ a s, Drv.get c.nary a = some s → Drv.get ci.nary a = some s ∧ Drv.get ci.sure a = Drv.get c.sure a
  post : ∀ a s, Drv.get ci.nary a = some s → Drv.get c'.nary a = some s ∧ Drv.get c'.sure a = Drv.get ci.sure a
  mem : ∀ y ∈ so.1, Drv.get c'.nary y = Drv.get r.1 y ∧ Drv.get c'.sure y = Drv.get r.2.1.sure y
  /-- The driver does not write `rets.cache`: the compile ran on that of the start cache. -/
  rets : ci.rets = c.rets

/-- **What a run keeps, and how an entry was made.** -/
theorem compileAll_facts {T : Drv.Tab} (ht : TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache) (log : List Drv.Ev) (c' : Drv.Cache) (log' : List Drv.Ev),
      (∀ so ∈ l, ∀ b ∈ so.2, b ∈ so.1) → Drv.ListPart l → (∀ so ∈ l, Drv.Whole c so.1) →
      Drv.ListStat T l c → Drv.compileAll T fuel l c log = some (c', log') →
      (∀ a s, Drv.get c.nary a = some s →
        Drv.get c'.nary a = some s ∧ Drv.get c'.sure a = Drv.get c.sure a) ∧
      (SureDom c → SureDom c') ∧
      ∀ x, Drv.get c.nary x = Option.none → (Drv.get c'.nary x).isSome = true →
        ∃ so ∈ l, x ∈ so.1 ∧ ∃ ci logi r, MadeAt T fuel c c' so ci logi r
  | [], c, log, c', log', _, _, _, _, h => by
    simp only [Drv.compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun a s hg => ⟨hg, rfl⟩, fun hd => hd, fun x hx hs => by rw [hx] at hs; cases hs⟩
  | (scc, order) :: l, c, log, c', log', hord, hpart, hw, hls, h => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    have hord0 : ∀ b ∈ order, b ∈ scc := hord (scc, order) List.mem_cons_self
    have hw0 : Drv.Whole c scc := hw (scc, order) List.mem_cons_self
    have hk1 := compileScc_keepS hord0 hw0 h1
    have hw1 : ∀ so ∈ l, Drv.Whole c1 so.1 := fun so hso =>
      compileScc_whole h1 (hw so (List.mem_cons_of_mem _ hso))
        (fun a ha ha' k hk => hpart so (List.mem_cons_of_mem _ hso) (scc, order) List.mem_cons_self a ha' ha k hk)
    obtain ⟨ihK, ihD, ihM⟩ := compileAll_facts ht l c1 log1 c' log'
      (fun so hso => hord so (List.mem_cons_of_mem _ hso))
      (fun so hso so' hso' => hpart so (List.mem_cons_of_mem _ hso) so' (List.mem_cons_of_mem _ hso'))
      hw1 (Drv.ListStat.tail ht hls h1) h2
    have hK : ∀ a s, Drv.get c.nary a = some s →
        Drv.get c'.nary a = some s ∧ Drv.get c'.sure a = Drv.get c.sure a := by
      intro a s hg
      obtain ⟨g1, g2⟩ := hk1 a s hg
      obtain ⟨g3, g4⟩ := ihK a s g1
      exact ⟨g3, g4.trans g2⟩
    refine ⟨hK, fun hd => ihD (compileScc_sureDom hord0 h1 hd), ?_⟩
    intro x hx hs
    cases hx1 : Drv.get c1.nary x with
    | none =>
      obtain ⟨so, hso, hxs, ci, logi, r, hm⟩ := ihM x hx1 hs
      refine ⟨so, List.mem_cons_of_mem _ hso, hxs, ci, logi, r, ?_⟩
      exact
        { run := hm.run, miss := hm.miss, whole := hm.whole
          dom := fun hd => hm.dom (compileScc_sureDom hord0 h1 hd)
          ord := hm.ord
          pre := fun a s hg => by
            obtain ⟨g1, g2⟩ := hk1 a s hg
            obtain ⟨g3, g4⟩ := hm.pre a s g1
            exact ⟨g3, g4.trans g2⟩
          post := hm.post, mem := hm.mem
          rets := hm.rets.trans (Drv.compileScc_rets h1) }
    | some sx =>
      have hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false := by
        cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) with
        | false => rfl
        | true =>
          exfalso
          have h1' := h1
          unfold Drv.compileScc at h1'
          rw [ite_eq_left hall] at h1'
          cases h1'
          rw [hx] at hx1
          cases hx1
      obtain ⟨f1, f2, f3⟩ := compileScc_fin hnot h1
      have hxin : x ∈ scc := by
        rw [f1, get_append, hx] at hx1
        cases hf : Drv.get fin x with
        | none => rw [hf] at hx1; simp at hx1
        | some v => exact f2 x v hf
      refine ⟨(scc, order), List.mem_cons_self, hxin, c, log, (fin, c1, log1), ?_⟩
      exact
        { run := h1, miss := hnot, whole := hw0, dom := fun hd => hd, ord := hls.order
          pre := fun a s hg => ⟨hg, rfl⟩
          post := hK
          mem := fun y hy => by
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (f3 y hy)
            have hy1 : Drv.get c1.nary y = some w := by rw [f1, get_append, hw]; rfl
            obtain ⟨g3, g4⟩ := ihK y w hy1
            exact ⟨by rw [g3]; exact hw.symm, g4⟩
          rets := rfl }

end Formalization.SkaModel.Total
