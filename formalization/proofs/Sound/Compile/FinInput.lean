import proofs.Sound.Compile.FinFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+to-straight` as one renaming

`toStraightF_spec`: when `+to-straight` returns on a need whose registers are distinct and none of them a proxy,
there is an INJECTIVE renaming `ρ` that sends the registers of the need, in the order of `+flatten-need`, to
`0, 1, ..`; the ordered need of the product is the need without its registers; and the blocks of the product are
the kept blocks of the code with block `o` at 0, read through `ρ ∘ unproxy cond`, terminators chased (`Chased`).

The three ways through the arm:
* the inputs are a run and there is no proxy: `ρ = renReg r0 n`, the fold `renameBlocks`;
* the inputs are a run and there are proxies: `ρ = renReg r0 n`, the map path with a stateless `+rer`;
* the inputs are not a run (the common case after the bake): the map path numbers registers as it meets them;
  `ρ` is the last map, and `re-gen + r` on a register it never met (`lastF`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Small facts -/

theorem bindR_some {α β : Type} {x : RM TM α} {f : α → RM TM β} {st : RSt} {r : β × RSt}
    (h : (x >>= f) st = some r) : ∃ a st1, x st = some (a, st1) ∧ f a st1 = some r := by
  rw [bindR_apply] at h
  cases e : x st with
  | none => rw [e] at h; cases h
  | some p => rw [e] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem hasProxies_false {cond : TM (Nat × List Nat)} (h : hasProxies cond = false) (r : Nat) :
    HoonMap.get cond r = none := by
  unfold hasProxies at h
  have hk : HoonMapKeys.keys cond = [] := by
    cases e : HoonMapKeys.keys cond with
    | nil => rfl
    | cons a l => rw [e] at h; cases h
  cases hg : HoonMap.get cond r with
  | none => rfl
  | some v =>
    have := (HoonMapKeys.mem_keys cond r).2 (by rw [hg]; rfl)
    rw [hk] at this
    cases this

theorem unproxy_of_none {cond : TM (Nat × List Nat)} {r : Nat} (h : HoonMap.get cond r = none) :
    unproxy cond r = r := by
  unfold unproxy; rw [h]

theorem renReg_inj (r0 n : Nat) : Inj (renReg r0 n) := by
  intro a b h
  unfold renReg at h
  by_cases a1 : a < r0 <;> by_cases a2 : a < r0 + n <;> by_cases b1 : b < r0 <;> by_cases b2 : b < r0 + n <;>
    simp only [a1, a2, b1, b2, ↓reduceIte] at h <;> omega

/-- On a run of inputs the renaming sends them to `0, 1, ..`. -/
theorem isRun_map (r0 n : Nat) : ∀ (ins : List Nat) (i : Nat), isRun ins r0 i = true → i + ins.length ≤ n →
    ins.map (renReg r0 n) = List.range' i ins.length
  | [], _, _, _ => rfl
  | r :: rs, i, h, hl => by
    simp only [isRun, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [List.length_cons] at hl
    have hl' : (i + 1) + rs.length ≤ n := by omega
    rw [List.map_cons, isRun_map r0 n rs (i + 1) h2 hl']
    have e : renReg r0 n (r0 + i) = i := by
      unfold renReg; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    rw [e]; rfl

/-- The ordered need that `+rewrite-input` makes is the need without its registers, whatever `+rer` is. -/
theorem rewriteInputGo_ord (rr : Nat → RM TM Nat) : ∀ (ned : Need) (st : RSt) (x : NeedOrd) (st' : RSt),
    rewriteInputGo rr ned st = some (x, st') → x = needToOrd ned
  | Need.none, st, x, st', h => by
    have h' : some (NeedOrd.none, st) = some (x, st') := h
    cases h'; rfl
  | Need.lax _ _ _ _, _, x, st', h => by
    have h' : (Option.none : Option (NeedOrd × RSt)) = some (x, st') := h
    cases h'
  | Need.this r, st, x, st', h => by
    obtain ⟨a, st1, _, h2⟩ := bindR_some (x := rr r) (f := fun _ => pure NeedOrd.this) h
    have h' : some (NeedOrd.this, st1) = some (x, st') := h2
    cases h'; rfl
  | Need.pair p q, st, x, st', h => by
    obtain ⟨l, st1, h1, h2⟩ := bindR_some (x := rewriteInputGo rr p)
      (f := fun l => do let r ← rewriteInputGo rr q; pure (NeedOrd.pair l r)) h
    obtain ⟨r, st2, h3, h4⟩ := bindR_some (x := rewriteInputGo rr q) (f := fun r => pure (NeedOrd.pair l r)) h2
    have h' : some (NeedOrd.pair l r, st2) = some (x, st') := h4
    cases h'
    rw [rewriteInputGo_ord rr p _ _ _ h1, rewriteInputGo_ord rr q _ _ _ h3]; rfl
  | Need.both r0 hh t, st, x, st', h => by
    obtain ⟨a, st0, _, h0⟩ := bindR_some (x := rr r0)
      (f := fun _ => do let h' ← rewriteInputGo rr hh; let t' ← rewriteInputGo rr t; pure (NeedOrd.both h' t')) h
    obtain ⟨l, st1, h1, h2⟩ := bindR_some (x := rewriteInputGo rr hh)
      (f := fun l => do let r ← rewriteInputGo rr t; pure (NeedOrd.both l r)) h0
    obtain ⟨r, st2, h3, h4⟩ := bindR_some (x := rewriteInputGo rr t) (f := fun r => pure (NeedOrd.both l r)) h2
    have h' : some (NeedOrd.both l r, st2) = some (x, st') := h4
    cases h'
    rw [rewriteInputGo_ord rr hh _ _ _ h1, rewriteInputGo_ord rr t _ _ _ h3]; rfl

/-! ## 2. The numbering of the map path -/

/-- The state after `+rer` met the registers `l`, none of them known before. -/
def allocL : List Nat → RSt → RSt
  | [], st => st
  | r :: l, st => allocL l (st.1 + 1, HoonMap.put st.2 r st.1)

theorem allocL_append : ∀ (l1 l2 : List Nat) (st : RSt), allocL (l1 ++ l2) st = allocL l2 (allocL l1 st)
  | [], _, _ => rfl
  | r :: l1, l2, st => allocL_append l1 l2 _

theorem allocL_get : ∀ (l : List Nat) (st : RSt) (r : Nat), r ∉ l →
    HoonMap.get (allocL l st).2 r = HoonMap.get st.2 r
  | [], _, _, _ => rfl
  | a :: l, st, r, h => by
    have h1 : r ≠ a := fun e => h (e ▸ List.mem_cons_self)
    have h2 : r ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    show HoonMap.get (allocL l (st.1 + 1, HoonMap.put st.2 a st.1)).2 r = _
    rw [allocL_get l _ r h2]
    show HoonMap.get (HoonMap.put st.2 a st.1) r = _
    rw [HoonMap.get_put, ite_eq_right h1]

/-- The numbers given are below `re-gen`, and no number is given twice. -/
def StInv (st : RSt) : Prop :=
  (∀ r v, HoonMap.get st.2 r = some v → v < st.1) ∧
  ∀ r r' v, HoonMap.get st.2 r = some v → HoonMap.get st.2 r' = some v → r = r'

/-- The renaming `F` agrees with the map of the state. -/
def AgrS (F : Nat → Nat) (st : RSt) : Prop := ∀ r v, HoonMap.get st.2 r = some v → F r = v

theorem stInv_put {st : RSt} {r : Nat} (hi : StInv st) (hg : HoonMap.get st.2 r = none) :
    StInv (st.1 + 1, HoonMap.put st.2 r st.1) := by
  refine ⟨fun a v h => ?_, fun a b v ha hb => ?_⟩
  · have h' : HoonMap.get (HoonMap.put st.2 r st.1) a = some v := h
    rw [HoonMap.get_put] at h'
    show v < st.1 + 1
    by_cases e : a = r
    · rw [ite_eq_left e] at h'; cases h'; omega
    · rw [ite_eq_right e] at h'; have := hi.1 a v h'; omega
  · have ha' : HoonMap.get (HoonMap.put st.2 r st.1) a = some v := ha
    have hb' : HoonMap.get (HoonMap.put st.2 r st.1) b = some v := hb
    rw [HoonMap.get_put] at ha' hb'
    by_cases ea : a = r
    · rw [ite_eq_left ea] at ha'
      cases ha'
      by_cases eb : b = r
      · rw [ea, eb]
      · rw [ite_eq_right eb] at hb'; have := hi.1 b _ hb'; omega
    · rw [ite_eq_right ea] at ha'
      by_cases eb : b = r
      · rw [ite_eq_left eb] at hb'; cases hb'; have := hi.1 a _ ha'; omega
      · rw [ite_eq_right eb] at hb'; exact hi.2 a b v ha' hb'

theorem agr_put {F : Nat → Nat} {st : RSt} {r : Nat} (hg : HoonMap.get st.2 r = none)
    (h : AgrS F (st.1 + 1, HoonMap.put st.2 r st.1)) : AgrS F st ∧ F r = st.1 := by
  refine ⟨fun a v ha => h a v ?_, h r st.1 ?_⟩
  · show HoonMap.get (HoonMap.put st.2 r st.1) a = some v
    rw [HoonMap.get_put, ite_eq_right (fun e => by rw [e, hg] at ha; cases ha)]
    exact ha
  · show HoonMap.get (HoonMap.put st.2 r st.1) r = some st.1
    rw [HoonMap.get_put, ite_eq_left rfl]

/-- Registers met for the first time, all distinct: they get `re-gen, re-gen + 1, ..` in order. -/
theorem allocL_spec : ∀ (l : List Nat) (st : RSt), l.Nodup → (∀ r ∈ l, HoonMap.get st.2 r = none) → StInv st →
    StInv (allocL l st) ∧ ∀ F, AgrS F (allocL l st) → AgrS F st ∧ l.map F = List.range' st.1 l.length
  | [], st, _, _, hi => ⟨hi, fun F h => ⟨h, rfl⟩⟩
  | r :: l, st, hnd, hf, hi => by
    rw [List.nodup_cons] at hnd
    have hg : HoonMap.get st.2 r = none := hf r List.mem_cons_self
    have hf' : ∀ a ∈ l, HoonMap.get (st.1 + 1, HoonMap.put st.2 r st.1).2 a = none := by
      intro a ha
      show HoonMap.get (HoonMap.put st.2 r st.1) a = none
      rw [HoonMap.get_put, ite_eq_right (fun (e : a = r) => hnd.1 (e ▸ ha))]
      exact hf a (List.mem_cons_of_mem _ ha)
    obtain ⟨i, g⟩ := allocL_spec l (st.1 + 1, HoonMap.put st.2 r st.1) hnd.2 hf' (stInv_put hi hg)
    refine ⟨i, fun F hF => ?_⟩
    obtain ⟨a1, e1⟩ := g F hF
    obtain ⟨a0, e0⟩ := agr_put hg a1
    refine ⟨a0, ?_⟩
    rw [List.map_cons, e1, e0]
    rfl

section Alloc
variable {rr : Nat → RM TM Nat} {In : Nat → Prop}
  (hrr : ∀ r (st : RSt), In r → HoonMap.get st.2 r = none →
    rr r st = some (st.1, (st.1 + 1, HoonMap.put st.2 r st.1)))
include hrr

/-- `+rewrite-input` on distinct registers that the map does not know: it numbers them in order. -/
theorem rewriteInputGo_alloc : ∀ (ned : Need) (st : RSt) (x : NeedOrd) (st' : RSt),
    rewriteInputGo rr ned st = some (x, st') → (flattenNeed ned).Nodup →
    (∀ r ∈ flattenNeed ned, In r ∧ HoonMap.get st.2 r = none) → st' = allocL (flattenNeed ned) st
  | Need.none, st, x, st', h, _, _ => by
    have h' : some (NeedOrd.none, st) = some (x, st') := h
    cases h'; rfl
  | Need.lax _ _ _ _, _, x, st', h, _, _ => by
    have h' : (Option.none : Option (NeedOrd × RSt)) = some (x, st') := h
    cases h'
  | Need.this r, st, x, st', h, _, hf => by
    obtain ⟨a, st1, h1, h2⟩ := bindR_some (x := rr r) (f := fun _ => pure NeedOrd.this) h
    have h' : some (NeedOrd.this, st1) = some (x, st') := h2
    cases h'
    obtain ⟨hin, hg⟩ := hf r (List.mem_singleton.2 rfl)
    rw [hrr r st hin hg] at h1
    cases h1; rfl
  | Need.pair p q, st, x, st', h, hnd, hf => by
    obtain ⟨l, st1, h1, h2⟩ := bindR_some (x := rewriteInputGo rr p)
      (f := fun l => do let r ← rewriteInputGo rr q; pure (NeedOrd.pair l r)) h
    obtain ⟨r, st2, h3, h4⟩ := bindR_some (x := rewriteInputGo rr q) (f := fun r => pure (NeedOrd.pair l r)) h2
    have h' : some (NeedOrd.pair l r, st2) = some (x, st') := h4
    cases h'
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    rw [List.nodup_append] at hnd'
    have hf' : ∀ r ∈ flattenNeed p ++ flattenNeed q, In r ∧ HoonMap.get st.2 r = none := hf
    have e1 := rewriteInputGo_alloc p st l st1 h1 hnd'.1 fun a ha => hf' a (List.mem_append_left _ ha)
    subst e1
    have e2 := rewriteInputGo_alloc q _ r _ h3 hnd'.2.1 fun a ha =>
      ⟨(hf' a (List.mem_append_right _ ha)).1, by
        rw [allocL_get _ _ _ (fun hp => hnd'.2.2 a hp a ha rfl)]
        exact (hf' a (List.mem_append_right _ ha)).2⟩
    subst e2
    exact (allocL_append _ _ _).symm
  | Need.both r0 hh t, st, x, st', h, hnd, hf => by
    obtain ⟨a, st0, h0', h0⟩ := bindR_some (x := rr r0)
      (f := fun _ => do let h' ← rewriteInputGo rr hh; let t' ← rewriteInputGo rr t; pure (NeedOrd.both h' t')) h
    obtain ⟨l, st1, h1, h2⟩ := bindR_some (x := rewriteInputGo rr hh)
      (f := fun l => do let r ← rewriteInputGo rr t; pure (NeedOrd.both l r)) h0
    obtain ⟨r, st2, h3, h4⟩ := bindR_some (x := rewriteInputGo rr t) (f := fun r => pure (NeedOrd.both l r)) h2
    have h' : some (NeedOrd.both l r, st2) = some (x, st') := h4
    cases h'
    have hnd0 : (r0 :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd0
    have hf' : ∀ r ∈ r0 :: (flattenNeed hh ++ flattenNeed t), In r ∧ HoonMap.get st.2 r = none := hf
    obtain ⟨hin, hg⟩ := hf' r0 List.mem_cons_self
    rw [hrr r0 st hin hg] at h0'
    cases h0'
    have fr : ∀ a ∈ flattenNeed hh ++ flattenNeed t,
        In a ∧ HoonMap.get (st.1 + 1, HoonMap.put st.2 r0 st.1).2 a = none := by
      intro a ha
      refine ⟨(hf' a (List.mem_cons_of_mem _ ha)).1, ?_⟩
      show HoonMap.get (HoonMap.put st.2 r0 st.1) a = none
      rw [HoonMap.get_put, ite_eq_right (fun (e : a = r0) => hnd0.1 (e ▸ ha))]
      exact (hf' a (List.mem_cons_of_mem _ ha)).2
    have e1 := rewriteInputGo_alloc hh _ l st1 h1 hnd0.2.1 fun a ha => fr a (List.mem_append_left _ ha)
    subst e1
    have e2 := rewriteInputGo_alloc t _ r _ h3 hnd0.2.2.1 fun a ha =>
      ⟨(fr a (List.mem_append_right _ ha)).1, by
        rw [allocL_get _ _ _ (fun hp => hnd0.2.2.2 a hp a ha rfl)]
        exact (fr a (List.mem_append_right _ ha)).2⟩
    subst e2
    show _ = allocL (flattenNeed hh ++ flattenNeed t) (st.1 + 1, HoonMap.put st.2 r0 st.1)
    exact (allocL_append _ _ _).symm

end Alloc

/-! ## 3. `+rer` -/

/-- `+rer` on the map path that numbers afresh. -/
theorem rer_ok (cond : TM (Nat × List Nat)) (proxies : Bool) (ren : Nat → Nat) (r : Nat) :
    RwOK StInv AgrS (rer cond proxies false ren r) (fun F v => v = F (if proxies then unproxy cond r else r)) := by
  intro st y st' e hi
  have e' : (match HoonMap.get st.2 (if proxies then unproxy cond r else r) with
      | some r1 => some (r1, st)
      | Option.none => some (st.1, (st.1 + 1, HoonMap.put st.2 (if proxies then unproxy cond r else r) st.1))) =
      some (y, st') := e
  generalize (if proxies then unproxy cond r else r) = q at e'
  cases hg : HoonMap.get st.2 q with
  | some r1 =>
    rw [hg] at e'
    have e2 : some (r1, st) = some (y, st') := e'
    cases e2
    exact ⟨hi, fun _ h => h, fun F hF => (hF q _ hg).symm⟩
  | none =>
    rw [hg] at e'
    have e2 : some (st.1, (st.1 + 1, HoonMap.put st.2 q st.1)) = some (y, st') := e'
    cases e2
    exact ⟨stInv_put hi hg, fun F hF => (agr_put hg hF).1, fun F hF => (agr_put hg hF).2.symm⟩

theorem rer_fresh (cond : TM (Nat × List Nat)) (proxies : Bool) (ren : Nat → Nat) (r : Nat) (st : RSt)
    (hp : (if proxies then unproxy cond r else r) = r) (hg : HoonMap.get st.2 r = none) :
    rer cond proxies false ren r st = some (st.1, (st.1 + 1, HoonMap.put st.2 r st.1)) := by
  show (match HoonMap.get st.2 (if proxies then unproxy cond r else r) with
      | some r1 => some (r1, st)
      | Option.none => some (st.1, (st.1 + 1, HoonMap.put st.2 (if proxies then unproxy cond r else r) st.1))) = _
  rw [hp, hg]

/-- `+rer` when the inputs are a run: no state. -/
theorem rer_run (cond : TM (Nat × List Nat)) (proxies : Bool) (ren : Nat → Nat) (r : Nat) :
    RwOK (fun _ => True) (fun F _ => F = ren) (rer cond proxies true ren r)
      (fun F v => v = F (if proxies then unproxy cond r else r)) := by
  intro st y st' e _
  have e' : some (ren (if proxies then unproxy cond r else r), st) = some (y, st') := e
  cases e'
  exact ⟨trivial, fun _ h => h, fun F hF => by rw [hF]⟩

/-- The renaming that the last state of the map path names: the map where it is defined, and a number past
`re-gen` on a register that was never met. -/
def lastF (st : RSt) (r : Nat) : Nat :=
  match HoonMap.get st.2 r with
  | some v => v
  | Option.none => st.1 + r

theorem lastF_some {st : RSt} {r v : Nat} (h : HoonMap.get st.2 r = some v) : lastF st r = v := by
  unfold lastF; rw [h]

theorem lastF_none {st : RSt} {r : Nat} (h : HoonMap.get st.2 r = none) : lastF st r = st.1 + r := by
  unfold lastF; rw [h]

theorem lastF_agr (st : RSt) : AgrS (lastF st) st := fun _ _ h => lastF_some h

theorem lastF_inj {st : RSt} (hi : StInv st) : Inj (lastF st) := by
  intro a b h
  cases ha : HoonMap.get st.2 a with
  | some va =>
    rw [lastF_some ha] at h
    cases hb : HoonMap.get st.2 b with
    | some vb =>
      rw [lastF_some hb] at h
      subst h
      exact hi.2 a b _ ha hb
    | none =>
      rw [lastF_none hb] at h
      have := hi.1 a va ha
      omega
  | none =>
    rw [lastF_none ha] at h
    cases hb : HoonMap.get st.2 b with
    | some vb =>
      rw [lastF_some hb] at h
      have := hi.1 b vb hb
      omega
    | none =>
      rw [lastF_none hb] at h
      omega

/-! ## 4. The arm -/

theorem straight_core {cond : TM (Nat × List Nat)} {ned : Need} {str : Straight TM} (run proxies : Bool)
    (r0 n : Nat) (bs : TM Blob) (hrun : run = isRun (flattenNeed ned) r0 0) (hn : n = (flattenNeed ned).length)
    (hprox : proxies = hasProxies cond)
    (h : ((rewriteInput (rer cond proxies run (renReg r0 n)) ned (0, HoonMap.empty)).bind fun (input, st) =>
      (countArgs input).bind fun nargs =>
        if run && !proxies then
          (renameBlocks bs (renReg r0 n)).map fun new => (⟨input, nargs, new⟩ : Straight TM)
        else
          (mapBlocks (rer cond proxies run (renReg r0 n)) bs st).map fun new => ⟨input, nargs, new⟩) = some str)
    (hnd : (flattenNeed ned).Nodup) (hnp : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = none) :
    ∃ ρ, Inj ρ ∧ (flattenNeed ned).map ρ = List.range' 0 (flattenNeed ned).length ∧
      str.need = needToOrd ned ∧ Chased bs str.blocks (ρ ∘ unproxy cond) := by
  have hpre : (fun r => if proxies then unproxy cond r else r) = unproxy cond := by
    funext r
    cases proxies with
    | true => rfl
    | false => exact (unproxy_of_none (hasProxies_false hprox.symm r)).symm
  cases hi : rewriteInput (rer cond proxies run (renReg r0 n)) ned (0, HoonMap.empty) with
  | none => rw [hi] at h; cases h
  | some p =>
    obtain ⟨input, st⟩ := p
    rw [hi] at h
    simp only [Option.bind_some] at h
    have hi' : rewriteInputGo (rer cond proxies run (renReg r0 n)) ned (0, HoonMap.empty) = some (input, st) := hi
    have hord := rewriteInputGo_ord _ ned _ _ _ hi'
    subst hord
    cases hc : countArgs (needToOrd ned) with
    | none => rw [hc] at h; cases h
    | some nargs =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      cases run with
      | true =>
        have hmap : (flattenNeed ned).map (renReg r0 n) = List.range' 0 (flattenNeed ned).length :=
          isRun_map r0 n _ 0 hrun.symm (by omega)
        cases proxies with
        | false =>
          have h' : (renameBlocks bs (renReg r0 n)).map
              (fun new => (⟨needToOrd ned, nargs, new⟩ : Straight TM)) = some str := h
          cases hr : renameBlocks bs (renReg r0 n) with
          | none => rw [hr] at h'; cases h'
          | some new =>
            rw [hr] at h'
            simp only [Option.map_some, Option.some.injEq] at h'
            subst h'
            have e : renReg r0 n ∘ unproxy cond = renReg r0 n := by
              funext r
              show renReg r0 n (unproxy cond r) = _
              rw [unproxy_of_none (hasProxies_false hprox.symm r)]
            refine ⟨renReg r0 n, renReg_inj r0 n, hmap, rfl, ?_⟩
            rw [e]
            exact renameBlocks_spec hr
        | true =>
          have h' : (mapBlocks (rer cond true true (renReg r0 n)) bs st).map
              (fun new => (⟨needToOrd ned, nargs, new⟩ : Straight TM)) = some str := h
          cases hr : mapBlocks (rer cond true true (renReg r0 n)) bs st with
          | none => rw [hr] at h'; cases h'
          | some new =>
            rw [hr] at h'
            simp only [Option.map_some, Option.some.injEq] at h'
            subst h'
            obtain ⟨stN, _, _, g⟩ := mapBlocks_spec (Inv := fun _ => True) (Agr := fun F _ => F = renReg r0 n)
              (pre := fun r => if true then unproxy cond r else r)
              (fun r => rer_run cond true (renReg r0 n) r) bs hr trivial
            exact ⟨renReg r0 n, renReg_inj r0 n, hmap, rfl, g _ rfl⟩
      | false =>
        have h' : (mapBlocks (rer cond proxies false (renReg r0 n)) bs st).map
            (fun new => (⟨needToOrd ned, nargs, new⟩ : Straight TM)) = some str := h
        cases hr : mapBlocks (rer cond proxies false (renReg r0 n)) bs st with
        | none => rw [hr] at h'; cases h'
        | some new =>
          rw [hr] at h'
          simp only [Option.map_some, Option.some.injEq] at h'
          subst h'
          have hfr : ∀ r ∈ flattenNeed ned,
              (if proxies then unproxy cond r else r) = r ∧ HoonMap.get (0, (HoonMap.empty : TM Nat)).2 r = none :=
            fun r hr => ⟨(congrFun hpre r).trans (unproxy_of_none (hnp r hr)), HoonMap.get_empty r⟩
          have est := rewriteInputGo_alloc (In := fun r => (if proxies then unproxy cond r else r) = r)
            (fun r st hin hg => rer_fresh cond proxies (renReg r0 n) r st hin hg) ned _ _ _ hi' hnd hfr
          have he : ∀ r v, HoonMap.get (HoonMap.empty : TM Nat) r = some v → False := by
            intro r v hg
            rw [HoonMap.get_empty] at hg
            cases hg
          have hi0 : StInv (0, (HoonMap.empty : TM Nat)) :=
            ⟨fun r v hg => (he r v hg).elim, fun r _ v hg _ => (he r v hg).elim⟩
          obtain ⟨ist, gst⟩ := allocL_spec (flattenNeed ned) (0, HoonMap.empty) hnd (fun r hr => (hfr r hr).2) hi0
          rw [← est] at ist gst
          obtain ⟨stN, iN, aN, g⟩ := mapBlocks_spec (pre := fun r => if proxies then unproxy cond r else r)
            (fun r => rer_ok cond proxies (renReg r0 n) r) bs hr ist
          have key := g (lastF stN) (lastF_agr stN)
          rw [hpre] at key
          exact ⟨lastF stN, lastF_inj iN, (gst _ (aN _ (lastF_agr stN))).2, rfl, key⟩

/-- **`+to-straight` is one injective renaming of the kept blocks, chased**, and it sends the registers of the
need to `0, 1, ..` in the order of `+flatten-need`. -/
theorem toStraightF_spec {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks ned o = some str) (hnd : (flattenNeed ned).Nodup)
    (hnp : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = none) :
    ∃ start ρ, HoonMap.get blocks o = some start ∧ Inj ρ ∧
      (flattenNeed ned).map ρ = List.range' 0 (flattenNeed ned).length ∧ str.need = needToOrd ned ∧
      Chased (HoonMap.put (HoonMap.del blocks o) 0 start) str.blocks (ρ ∘ unproxy cond) := by
  have h1 : (HoonMap.get blocks o).bind _ = some str := h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h1; cases h1
  | some start =>
    rw [hs] at h1
    obtain ⟨ρ, k⟩ := straight_core (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0) (hasProxies cond)
      ((flattenNeed ned).headD 0) (flattenNeed ned).length (HoonMap.put (HoonMap.del blocks o) 0 start)
      rfl rfl rfl h1 hnd hnp
    exact ⟨start, ρ, rfl, k⟩

end Formalization.SkaModel.RunSpec
