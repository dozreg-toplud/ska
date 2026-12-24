import lemmas.Link.L2Base
import lemmas.Link.CacheForm
import lemmas.Link.Drv.InlinedN
import lemmas.Link.State.Molds
import lemmas.Total.ScanLoopRet

/-!
# `+inlined` (Hoon 3323 to 3413): what the two script entries of helper k16 need

* `inlHotF`: the gate `hot` of Hoon 3334 (`s6/inlined/$/^0/$`) as the Nock computes it on a `jets-hot` that is `~`:
  the `+biff` of `get:by` on `call.cole` and `get:by` on the empty map.  `inlHotF_eq`: it is `|`, the `hot` of
  track DRV's `inlinedX`.
* `inlCallsF`: the `calls` of DRV's `inlinedX` over any map `cm` whose entry `e` has the set of callees `cf e`
  (`cm := L.code`, `cf := (·.calls)` is DRV's text).  `inlGut_set` reads the product of
  `(~(gut by calls.long-ska) c ~)` as a set noun; `inlCalls_has`: the test `has:in` of 3363 is the model's
  `contains`.
-/

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.Compiler Formalization.SkaModel.Total

/-- **The gate `hot` of `+inlined`** (Hoon 3334), with `jets-hot` the empty map:
`?=(^ (biff (~(get by call.cole.jets.long-ska) c) ~(get by jets-hot)))`. -/
noncomputable def inlHotF (callm : FinMap Bell Noun) (c : Bell) : Bool :=
  ((Treap.get callm c).bind (Treap.get (Treap.empty : FinMap Noun NeedOrd))).isSome

theorem inlHotF_eq (callm : FinMap Bell Noun) (c : Bell) : inlHotF callm c = false := by
  unfold inlHotF
  rw [bind_hot_empty]
  rfl

/-- The members of `(~(gut by calls) c ~)`, the map `cm` with the set `cf e` in its entry `e`. -/
noncomputable def inlCallsF {ν : Type} (cm : FinMap Bell ν) (cf : ν → FinMap Bell Unit) (x : Bell) : List Bell :=
  ((Treap.get cm x).map fun e => (Treap.tap (cf e)).map Prod.fst).getD []

/-- The product of `gut:by` with the default `~` on a map of sets is the noun of a set. -/
theorem inlGut_set {ν : Type} (cf : ν → FinMap Bell Unit) (o : Option ν) :
    (o.map fun e => FinMap.setNoun (cf e)).getD (A 0) = FinMap.setNoun ((o.map cf).getD Treap.empty) := by
  cases o with
  | none => exact State.setNoun_empty.symm
  | some e => rfl

/-- The test `has:in` of Hoon 3363 is the model's `contains` on the members. -/
theorem inlCalls_has {ν : Type} (cm : FinMap Bell ν) (cf : ν → FinMap Bell Unit) (x : Bell) :
    (inlCallsF cm cf x).contains x = Treap.has ((Treap.get cm x |>.map cf).getD Treap.empty) x := by
  unfold inlCallsF
  cases Treap.get cm x with
  | none =>
    show false = Treap.has (Treap.empty : FinMap Bell Unit) x
    unfold Treap.has
    rw [Treap.get_empty]
    rfl
  | some e =>
    show ((Treap.tap (cf e)).map Prod.fst).contains x = Treap.has (cf e) x
    have hm := mem_tapKeys (M := FinMap) (cf e) x
    unfold tapKeys at hm
    cases h : Treap.get (cf e) x with
    | none =>
      have : Treap.has (cf e) x = false := by unfold Treap.has; rw [h]; rfl
      rw [this]
      apply Bool.eq_false_iff.mpr
      intro hc
      obtain ⟨v, hv⟩ := hm.mp (List.contains_iff_mem.mp hc)
      rw [h] at hv
      cases hv
    | some v =>
      have : Treap.has (cf e) x = true := by unfold Treap.has; rw [h]; rfl
      rw [this]
      exact List.contains_iff_mem.mpr (hm.mpr ⟨v, h⟩)

/-- The same test with the members read as a membership (the form `simp` leaves of `contains`). -/
theorem inlCalls_mem {ν : Type} (cm : FinMap Bell ν) (cf : ν → FinMap Bell Unit) (x : Bell) :
    (x ∈ inlCallsF cm cf x) ↔ Treap.has ((Treap.get cm x |>.map cf).getD Treap.empty) x = true := by
  rw [← inlCalls_has, List.contains_iff_mem]

/-- The noun of a cache read part by part is the noun of the cache (the run reads `sccs.cache` and writes the cache
back with the same parts: the product, and the cache of the next call, are literals of the projections). -/
theorem inl_cacheNoun_eta (c : PokeM.Cache FinMap Raw.RawStGenCheck.TM (CRX FinMap)) :
    C (FinMap.toNoun Straight.toNoun c.nary) (C (FinMap.toNoun Straight.toNoun c.mono)
      (C (FinMap.toNoun FinMap.setNoun c.sccs)
        (C (FinMap.toNoun Nomm.toNoun c.rest.inl) (FinMap.toNoun NeedOrd.toNoun c.rest.sure)))) = Frame.cacheNoun c :=
  rfl

/-- An induction hypothesis of `inlWalkN` over a pair whose nomm it does not read (lesson (d) of the brief). -/
theorem inl_forall_nomm_const {p : Prop} : (∀ _ : Nomm, p) ↔ p := ⟨fun h => h (Nomm.n0 0), fun h _ => h⟩

/-! ## `?=([* ~ ~] s)` (Hoon 3362) on the noun of a set of bells -/


open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.Compiler Formalization.SkaModel.Total
open Formalization.Hoon

theorem inl_filterMap_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    rw [List.filterMap_cons, hy]
    simp only [List.length_cons]
    rw [inl_filterMap_length f l (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem inl_tap_length (s : FinMap Bell Unit) :
    (Treap.tap s).length = (tapList (s.toNoun fun _ => A 0)).length := by
  show ((tapList (s.toNoun fun _ => A 0)).filterMap s.entry).length = _
  apply inl_filterMap_length
  intro x hx
  obtain ⟨kn, vn, rfl, hg⟩ := (mem_tapList (FinMap.isMap_toNoun _ s) x).mp hx
  obtain ⟨k, v, h1, rfl, rfl⟩ := (FinMap.get_toNoun _ s _ _).mp hg
  simp [FinMap.entry, FinMap.decode?_enc, h1]

theorem inl_oneL_iff (l : List Bell) : oneL l = true ↔ l.length = 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [oneL]

theorem inl_unMap_zero {l : Noun} (h : IsMap mugF l) : FinMap.unMap l = A 0 ↔ l = A 0 := by
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | node => simp [FinMap.unMap]

theorem inl_tapList_nil {l : Noun} (h : IsMap mugF l) : tapList l = [] ↔ l = A 0 := by
  cases h with
  | nil => simp [tapList]
  | node => simp [tapList]

/-- **The three shapes of the noun of a set** as `?=([* ~ ~] s)` reads it: empty, one member, more. -/
theorem inl_setNoun_cases (s : FinMap Bell Unit) :
    (FinMap.setNoun s = A 0 ∧ oneB (M := FinMap) s = false) ∨
    (∃ n, FinMap.setNoun s = C n (C (A 0) (A 0)) ∧ oneB (M := FinMap) s = true) ∨
    (∃ n l r, FinMap.setNoun s = C n (C l r) ∧ ¬(l = A 0 ∧ r = A 0) ∧ oneB (M := FinMap) s = false) := by
  have hlen := inl_tap_length s
  have hone : oneB (M := FinMap) s = true ↔ (Treap.tap s).length = 1 := by
    unfold oneB tapKeys
    rw [inl_oneL_iff, List.length_map]
  have hm := FinMap.isMap_toNoun (fun _ : Unit => A 0) s
  have hs : FinMap.setNoun s = FinMap.unMap (s.toNoun fun _ => A 0) := rfl
  generalize s.toNoun (fun _ => A 0) = N at hm hs hlen
  cases hm with
  | nil =>
    refine Or.inl ⟨hs, ?_⟩
    apply Bool.eq_false_iff.mpr
    intro h
    have h1 := hone.mp h
    have h0 : (tapList (A 0)).length = 0 := rfl
    omega
  | @node p q l r hl hr _ _ =>
    have hs' : FinMap.setNoun s = C p (C (FinMap.unMap l) (FinMap.unMap r)) := hs
    simp only [tapList, List.length_append, List.length_cons] at hlen
    by_cases e : FinMap.unMap l = A 0 ∧ FinMap.unMap r = A 0
    · refine Or.inr (Or.inl ⟨p, by rw [hs', e.1, e.2], hone.mpr ?_⟩)
      rw [(inl_tapList_nil hl).mpr ((inl_unMap_zero hl).mp e.1),
        (inl_tapList_nil hr).mpr ((inl_unMap_zero hr).mp e.2)] at hlen
      simpa using hlen
    · refine Or.inr (Or.inr ⟨p, _, _, hs', e, ?_⟩)
      apply Bool.eq_false_iff.mpr
      intro h
      have h1 := hone.mp h
      apply e
      have hl0 : tapList l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr0 : tapList r = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨(inl_unMap_zero hl).mpr ((inl_tapList_nil hl).mp hl0),
        (inl_unMap_zero hr).mpr ((inl_tapList_nil hr).mp hr0)⟩

/-- The same with the third shape parted by the test the Nock makes first (`=(0 +6.s)`, then `=(0 +7.s)`): the
facts are in the text of the run's tests (`A 0 = l`), so `simp` settles them; a split of `A 0 = l` by cases would
leave an equation that `simp [*]` reads as the rewrite of `A 0` into `l` (track PS, 2026-12-24). -/
theorem inl_setNoun_cases4 (s : FinMap Bell Unit) :
    (FinMap.setNoun s = A 0 ∧ oneB (M := FinMap) s = false) ∨
    (∃ n, FinMap.setNoun s = C n (C (A 0) (A 0)) ∧ oneB (M := FinMap) s = true) ∨
    (∃ n l r, FinMap.setNoun s = C n (C l r) ∧ ¬(A 0 = l) ∧ oneB (M := FinMap) s = false) ∨
    (∃ n r, FinMap.setNoun s = C n (C (A 0) r) ∧ ¬(A 0 = r) ∧ oneB (M := FinMap) s = false) := by
  rcases inl_setNoun_cases s with h | h | ⟨n, l, r, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases hl : A 0 = l
    · subst hl
      exact Or.inr (Or.inr (Or.inr ⟨n, r, h1, fun hr => h2 ⟨rfl, hr.symm⟩, h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨n, l, r, h1, hl, h3⟩))

/-- At the test `?=([* ~ ~] s)` of a set of bells the run reads: its four shapes, the noun rewritten. -/
elab "inl_one" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let isSet (e : Lean.Expr) : Bool :=
    e.isAppOfArity ``Formalization.Compiler.FinMap.setNoun 3 && e.appArg!.isFVar
  let hit (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``Nock.slot? 2 && isSet e.appArg!) || (e.isAppOfArity ``Nock.wut 1 && isSet e.appArg!)
  let some x := g.find? hit | Lean.throwError "inl_one: the run reads no set noun"
  let stx ← Lean.Elab.Term.exprToSyntax x.appArg!.appArg!
  -- the fact about `oneB` is named `l2c` (no hygiene), for `l2_settle l2c [..]` of `L2Test.lean` (track PS)
  let c := Lean.mkIdent `l2c
  -- the run holds the set noun in two texts: `FinMap.setNoun s` where a `wut` reads it, and its unfolding
  -- `FinMap.unMap (s.toNoun fun _ => A 0)` where the simproc `slotLit` has walked into it (the reads `+3`, `+6`, `+7`
  -- of the same test, in the continuation): both are rewritten (with the first alone `l2_peek` then split the noun
  -- of the map and the equation was lost; track PS, 2026-12-24)
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    (rcases inl_setNoun_cases4 $stx with
        ⟨h1, $c:ident⟩ | ⟨n, h1, $c:ident⟩ | ⟨n, l, r, h1, h2, $c:ident⟩ | ⟨n, r, h1, h2, $c:ident⟩ <;>
      (have h1u : FinMap.unMap (FinMap.toNoun (fun _ => A 0) $stx) = _ := h1) <;> simp only [h1, h1u])))

/-! ## The gate: `nomm:(~(got by code.long-ska) b)` (Hoon 3340) on the code noun of the state -/

open Formalization.Pill in
/-- **`+got:by` on `code.long-ska`** at a bell with an entry: the entry `[nomm flags]`. -/
theorem inl_gotCode_l2 (lib : Lib) (fl : FinMap Bell (Bool × Bool)) (code : FinMap Bell (Bake.VarEntry FinMap))
    (b : Bell) (e : Bake.VarEntry FinMap) (h : Treap.get code b = some e) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.got.battery (C b.toNoun (C by.battery (C (Frame.codeNoun fl code) layer2))))
      by.got.battery = some (Tone.zero (C e.nomm.toNoun (Frame.flagsNoun (fl.1 b)))) :=
  gotByB_l2 lib (fun x => x) _ b _ gul tr (by
    show (code.1 b).map _ = _
    rw [show code.1 b = some e from h]
    rfl)

end Formalization.Link

#print axioms Formalization.Link.inlHotF_eq
#print axioms Formalization.Link.inlGut_set
#print axioms Formalization.Link.inlCalls_has
#print axioms Formalization.Link.inlCalls_mem
#print axioms Formalization.Link.inl_setNoun_cases
#print axioms Formalization.Link.inl_setNoun_cases4
#print axioms Formalization.Link.inl_cacheNoun_eta
#print axioms Formalization.Link.inl_gotCode_l2
