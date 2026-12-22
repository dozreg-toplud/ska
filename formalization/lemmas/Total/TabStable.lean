import lemmas.Total.RunAgree
import lemmas.Total.InlCache

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (TAB-STABLE) is a theorem (track TOT, run twenty-five, the lift)

**`tabStable : TabStable M`** (the statement of `NeedKeeps.lean`): over `GrowS` (the code table keeps its
entries, the flags and the rings of the old bells stay) with the scan invariants at both states, the table of the
driver read off the new state gives an old bell the same SCC with the same two orders, and reads like the old
table at every list of old bells (`Drv.TabAgree`).

The parts, each a congruence at the bells the function reads:

* `efGo_congrB`: `+eval-finalized`'s trap reads the flags at the bells its nomm calls (for `konst`);
* `sfAt_grow`, `soundFar_grow`: `+sound-far` on a code table that grows, at a nomm whose callees are old, the old
  table closed under calls (for `code`);
* `orderGo_congr`, `ordUnv_congr`, `orderM_congr`: `order` (the DFS postorder) reads `calls` at the members;
* `creach_old`, `sccT_old`: an old bell reaches the same bells in both tables ((CALLS-IN) of the old one), so it
  has the same class;
* `inl`: `inlInv_scan` (`InlCache.lean`) at the one-entry cache `b ↦ +inlined b`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## `+eval-finalized` -/

/-- **`+eval-finalized`'s trap reads the flags at the bells its nomm calls.** -/
theorem efGo_congrB (ft ft' : FlagTab) :
    ∀ (n : Nomm) (s : Sock), (∀ c ∈ callB n, ft c = ft' c) → efGo ft s n = efGo ft' s n := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro s h
    have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hp, hq]
  | n0 p => intro s _; rfl
  | n1 p => intro s _; rfl
  | n2 p q info ihp ihq =>
    intro s h
    cases info with
    | none =>
      have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
      have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
      simp only [efGo, hp, hq]
    | some i =>
      obtain ⟨b, k⟩ := i
      have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
      have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
      have hb : ft b = ft' b := h b (by simp [callB])
      simp only [efGo, hp, hq, hb]
  | n3 p ihp =>
    intro s h
    have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hp]
  | n4 p _ => intro s _; rfl
  | n5 p q ihp ihq =>
    intro s h
    have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hp, hq]
  | n6 p q r _ ihq ihr =>
    intro s h
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    have hr := fun s => ihr s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hq, hr]
  | n7 p q ihp ihq =>
    intro s h
    have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hp, hq]
  | n10 a v q ihv ihq =>
    intro s h
    have hv := fun s => ihv s (fun c hc => h c (by simp [callB, hc]))
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hv, hq]
  | n11s tag q body ihq =>
    intro s h
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hq]
  | n11d tag hh q body ihh ihq =>
    intro s h
    have hh' := fun s => ihh s (fun c hc => h c (by simp [callB, hc]))
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hh', hq]
  | n12 p q _ _ => intro s _; rfl
  | mean p b q body k ihp ihq =>
    intro s h
    have hp := fun s => ihp s (fun c hc => h c (by simp [callB, hc]))
    have hq := fun s => ihq s (fun c hc => h c (by simp [callB, hc]))
    simp only [efGo, hp, hq]

/-! ## `+sound-far` -/

/-- One depth of `+sound-far` on a code table that grows. -/
theorem sfAt_grow {cod cod' : Bell → Option Nomm} (hold : ∀ c n, cod c = some n → cod' c = some n) (dep : Nat)
    (rec rec' : Nomm → NeedOrd → Option Bool) (hrec : ∀ c n, cod c = some n → ∀ nd, rec' n nd = rec n nd) :
    ∀ (m : Nomm) (nd : NeedOrd), (∀ c ∈ callB m, (cod c).isSome = true) →
      sfAt cod' dep rec' m nd = sfAt cod dep rec m nd
  | Nomm.n0 _, nd, _ => by cases nd <;> rfl
  | Nomm.n1 _, nd, _ => by cases nd <;> rfl
  | Nomm.n3 _, nd, _ => by cases nd <;> rfl
  | Nomm.n4 _, nd, _ => by cases nd <;> rfl
  | Nomm.n5 _ _, nd, _ => by cases nd <;> rfl
  | Nomm.n12 _ _, nd, _ => by cases nd <;> rfl
  | Nomm.n2 _ _ Option.none, nd, _ => by cases nd <;> rfl
  | Nomm.cons p q, nd, h => by
    have hp := fun nd => sfAt_grow hold dep rec rec' hrec p nd (fun c hc => h c (by simp [callB, hc]))
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hp, hq]
  | Nomm.n6 _ q t, nd, h => by
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    have ht := fun nd => sfAt_grow hold dep rec rec' hrec t nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hq, ht]
  | Nomm.n7 _ q, nd, h => by
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.n11s _ q _, nd, h => by
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.n11d _ _ q _, nd, h => by
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.mean _ _ q _ _, nd, h => by
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.n10 _ v q, nd, h => by
    have hv := fun nd => sfAt_grow hold dep rec rec' hrec v nd (fun c hc => h c (by simp [callB, hc]))
    have hq := fun nd => sfAt_grow hold dep rec rec' hrec q nd (fun c hc => h c (by simp [callB, hc]))
    cases nd <;> simp only [sfAt, hv, hq]
  | Nomm.n2 _ _ (some (b, _)), nd, h => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (h b (by simp [callB]))
    have hn' := hold b n hn
    have hr := hrec b n hn
    cases nd <;> simp only [sfAt, hn, hn', Option.bind_some, hr]

/-- **`+sound-far` on a code table that grows**: the same at a nomm whose callees are bells of the old table, the
old table closed under the calls of its nomms. -/
theorem soundFar_grow {cod cod' : Bell → Option Nomm} (hold : ∀ c n, cod c = some n → cod' c = some n)
    (hcl : ∀ c n, cod c = some n → ∀ c' ∈ callB n, (cod c').isSome = true) :
    ∀ (d : Nat) (m : Nomm) (nd : NeedOrd), (∀ c ∈ callB m, (cod c).isSome = true) →
      soundFar cod' d m nd = soundFar cod d m nd
  | 0, m, nd, h => sfAt_grow hold 0 _ _ (fun _ _ _ _ => rfl) m nd h
  | d + 1, m, nd, h =>
    sfAt_grow hold (d + 1) (soundFar cod d) (soundFar cod' d)
      (fun c n hn nd => soundFar_grow hold hcl d n nd (hcl c n hn)) m nd h

/-! ## `order` -/

/-- **The trap of `order` reads `kids` at the bells it visits.** -/
theorem orderGo_congr {kids kids' : Bell → List Bell} (P : Bell → Prop) (hk : ∀ b, P b → kids' b = kids b)
    (hcl : ∀ b k, P b → k ∈ kids b → P k) :
    ∀ (n : Nat) (vis out : List Bell) (stk : List (Bell × List Bell)) (roots : List Bell),
      (∀ f ∈ stk, ∀ k ∈ f.2, P k) → (∀ r ∈ roots, P r) →
      orderGo kids' n vis out stk roots = orderGo kids n vis out stk roots
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, [], [], _, _ => rfl
  | n + 1, vis, out, [], r :: roots, hs, hr => by
    have hPr := hr r List.mem_cons_self
    simp only [orderGo]
    rw [hk r hPr]
    by_cases hv : r ∈ vis
    · simp only [if_pos hv]
      exact orderGo_congr P hk hcl n vis out [] roots hs (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    · simp only [if_neg hv]
      exact orderGo_congr P hk hcl n (r :: vis) out [(r, kids r)] roots
        (fun f hf k hkf => by
          rw [List.mem_singleton.mp hf] at hkf
          exact hcl r k hPr hkf)
        (fun x hx => hr x (List.mem_cons_of_mem _ hx))
  | n + 1, vis, out, (b, []) :: stk, roots, hs, hr => by
    simp only [orderGo]
    exact orderGo_congr P hk hcl n vis (b :: out) stk roots (fun f hf => hs f (List.mem_cons_of_mem _ hf)) hr
  | n + 1, vis, out, (b, k :: ks) :: stk, roots, hs, hr => by
    have hPk : P k := hs (b, k :: ks) List.mem_cons_self k List.mem_cons_self
    have hs1 : ∀ f ∈ (b, ks) :: stk, ∀ x ∈ f.2, P x := by
      intro f hf x hx
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs (b, k :: ks) List.mem_cons_self x (List.mem_cons_of_mem _ hx)
      · exact hs f (List.mem_cons_of_mem _ hf) x hx
    simp only [orderGo]
    rw [hk k hPk]
    by_cases hv : k ∈ vis
    · simp only [if_pos hv]
      exact orderGo_congr P hk hcl n vis out ((b, ks) :: stk) roots hs1 hr
    · simp only [if_neg hv]
      exact orderGo_congr P hk hcl n (k :: vis) out ((k, kids k) :: (b, ks) :: stk) roots
        (fun f hf x hx => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hcl k x hPk hx
          · exact hs1 f hf x hx)
        hr

theorem ordUnv_congr {kids kids' : Bell → List Bell} (vis : List Bell) :
    ∀ (scc : List Bell), (∀ b ∈ scc, kids' b = kids b) → ordUnv kids' vis scc = ordUnv kids vis scc
  | [], _ => rfl
  | u :: scc, h => by
    simp only [ordUnv]
    rw [h u List.mem_cons_self, ordUnv_congr vis scc (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- **`order` of an SCC reads `calls` at its members.** -/
theorem orderM_congr {T T' : Drv.Tab} {scc : List Bell} (h : ∀ b ∈ scc, T'.calls b = T.calls b) :
    orderM T' scc = orderM T scc := by
  have hk : ∀ b, b ∈ scc → Drv.kids T' scc b = Drv.kids T scc b := fun b hb => by
    unfold Drv.kids
    rw [h b hb]
  unfold orderM ordFuel ordMu
  rw [ordUnv_congr [] scc hk]
  exact orderGo_congr (fun b => b ∈ scc) hk
    (fun b k _ hkb => of_decide_eq_true (List.mem_filter.mp hkb).2) _ [] [] [] scc
    (fun f hf => by cases hf) (fun r hr => hr)

/-! ## The classes of the old bells -/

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

theorem realOf_some_iff {code : M Bell (VarEntry M)} {b : Bell} :
    (realOf code b).isSome = true ↔ (Treap.get code b).isSome = true := by
  unfold realOf
  cases Treap.get code b <;> simp

/-! ## (TAB-STABLE) -/

/-- **(TAB-STABLE).** -/
theorem tabStable : TabStable M := by
  intro lib L L' j j' sccs sccs' scc scc' hB hcov hin _ hB' hcov' _ _ hG hsc hsc'
  have hold := hG.code
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccT_is hsc
  have hreal : ∀ b n, realOf L.code b = some n → realOf L'.code b = some n := by
    intro b n h
    have h' : (Treap.get L.code b).map (·.nomm) = some n := h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h'
    show (Treap.get L'.code b).map (·.nomm) = _
    rw [hold b e he]
    rfl
  have hcl : ∀ c n, realOf L.code c = some n → ∀ c' ∈ callB n, (realOf L.code c').isSome = true := by
    intro c n h c' hc'
    obtain ⟨m', hm'⟩ := scan_closed hB c n h c' hc'
    rw [hm']
    rfl
  have hcalls : ∀ b, (Treap.get L.code b).isSome = true →
      (tab0X L' j').calls b = (tab0X L j).calls b := by
    intro b hb
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hb
    show ((Treap.get L'.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD [] =
      ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
    rw [he, hold b e he]
  constructor
  · intro b hb
    have hS : sccX sccFuelX L' sccs' scc' b = sccX sccFuelX L sccs scc b := sccT_old hin hold hsc hsc' hb
    have hm : ∀ x ∈ sccX sccFuelX L sccs scc b, (tab0X L' j').calls x = (tab0X L j).calls x := by
      intro x hx
      obtain ⟨m, hm⟩ := sccIs_code hs b (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hb)) x hx
      exact hcalls x (realOf_some_iff.mp (by rw [hm]; rfl))
    unfold ordX sccOrd
    rw [hS, orderM_congr hm]
  · intro bs hbs
    refine { inl := ?_, flag := ?_, cole := ?_, hot := ?_, calls := ?_, code := ?_, konst := ?_ }
    · intro b hb
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hbs b hb)
      obtain ⟨r, hr, -, -⟩ := inlinedM_ret (T := tab0X L j) (S := ordX sccFuelX L j sccs scc) (rk := rkOf L.code)
        (scan_a10 hB) (sccIs_self hs) (downU_scan hcov hs _ _) (inlOK_scan hB hcov hs _ _)
        ((Treap.tap L.code).length + 1) b (Option.isSome_iff_exists.mp (realOf_some_iff.mpr (hbs b hb)))
        (Nat.lt_succ_of_le (rkOf_le L.code b))
      have hi : InlInv L j (Treap.put (Treap.empty : M Bell Nomm) b r) := by
        intro sc hsc0 b' n hg
        rw [Treap.get_put] at hg
        by_cases eb : b' = b
        · subst eb
          rw [if_pos rfl] at hg
          cases hg
          rw [sccT_unique hsc0 hsc]
          exact hr
        · rw [if_neg eb, Treap.get_empty] at hg
          cases hg
      have hi' := inlInv_scan (j := j) (j' := j') hB hin hB' hcov' hold hi
      have h' := hi' _ hsc' b r (by rw [Treap.get_put, if_pos rfl])
      show inlinedM (tab0X L' j') (ordX sccFuelX L' j' sccs' scc') ((Treap.tap L'.code).length + 1) b =
        inlinedM (tab0X L j) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1) b
      rw [hr]
      exact h'
    · intro b hb
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hbs b hb)
      show (Treap.get j'.flags b).map (·.1) = (Treap.get j.flags b).map (·.1)
      rw [hG.flags b e he]
    · intro b hb
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hbs b hb)
      exact hG.cole b e he
    · intro b _
      rfl
    · intro b hb
      exact hcalls b (hbs b hb)
    · intro m nd hm
      exact soundFar_grow hreal hcl 3 m nd (fun c hc => realOf_some_iff.mpr (hbs c (hm c hc)))
    · intro b hb
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hbs b hb)
      have hn : realOf L.code b = some e.nomm := by
        unfold realOf
        rw [he]
        rfl
      have ef := efGo_congrB (fun c => (flagX j' c).map fun p => (p, false))
        (fun c => (flagX j c).map fun p => (p, false)) e.nomm b.less (fun c hc => by
          obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (realOf_some_iff.mp (hcl b e.nomm hn c hc))
          show (flagX j' c).map _ = (flagX j c).map _
          unfold flagX
          rw [hG.flags c e' he'])
      show meanKonstF (realOf L'.code) (flagX j') b = meanKonstF (realOf L.code) (flagX j) b
      unfold meanKonstF
      rw [hn, hreal b _ hn]
      simp only [Option.bind_some]
      rw [ef]

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.tabStable
