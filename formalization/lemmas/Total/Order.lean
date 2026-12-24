import lemmas.Fin.FinEnvDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `order`: the DFS postorder of the members of an SCC returns (track TOT, run fourteen, task 3)

`+compile-scc-in` sweeps over the members in the list `order` (Hoon 3676 to 3697 of
`desk/lib/nock-compilation.hoon`): a depth-first walk over `kids` (the callees of a member in the SCC) from the
roots `~(tap in scc)`, with an explicit stack; a member goes to the output when its kids are done.  In the model of
the driver (`Drv.compileScc`, `lemmas/Fin/FinEnvDef.lean`) `order` is a PARAMETER.  This file models the loop and
proves that it returns:

* `orderGo`: the trap, one Hoon turn a step, with a fuel.  `vis` is the set `vis` as a list, `out` the list `out`
  (the newest first), `stk` the stack of `[b kids]`, `roots` what is left of `~(tap in scc)`;
* `orderM T scc`: the loop from the state the Hoon starts in, at the fuel `ordFuel` (one more than the measure
  `ordMu` of that state), over `Drv.kids T scc` (the kids of a member in the tap order of the set: a sub-set taps in
  the order of the set, so the filter of the tap of `calls` is the tap of the intersection; executed, row `kidsTap`);
* **`orderM_ret`**: `orderM T scc` returns a list with exactly the members of `scc`.  So (L-SAME) (`scc ⊆ order`,
  a hypothesis of `compileScc_ret` and of the theorems behind it) is a theorem of `order`, and so is `order ⊆ scc`.

The measure `ordMu`: the roots left, one and the kids left for every stack frame, and two and its kids for every
member that is not visited.  Every turn of the trap lowers it.

EXECUTED against the Hoon (scratch `total/t14/rows/Or1.lean`): `orderM` against the text of the Hoon run on the SCC
of each of the 83 bells of the tie table, and against the `order` that the real `+compile-scc-in` computed in the
18 SCCs that sweep.  No file of `lemmas/Fin` is edited; of it only the model `FinEnvDef.lean` is read. -/

namespace Formalization.SkaModel.Total

open Formalization.SkaModel Formalization.SkaModel.RunSpec

/-- **The trap of `order`** (Hoon 3680 to 3697), `n` turns at most. -/
def orderGo (kids : Bell → List Bell) :
    Nat → List Bell → List Bell → List (Bell × List Bell) → List Bell → Option (List Bell)
  | 0, _, _, _, _ => Option.none
  | _ + 1, _, out, [], [] => some out.reverse
  | n + 1, vis, out, [], r :: roots =>
    if r ∈ vis then orderGo kids n vis out [] roots else orderGo kids n (r :: vis) out [(r, kids r)] roots
  | n + 1, vis, out, (b, []) :: stk, roots => orderGo kids n vis (b :: out) stk roots
  | n + 1, vis, out, (b, k :: ks) :: stk, roots =>
    if k ∈ vis then orderGo kids n vis out ((b, ks) :: stk) roots
    else orderGo kids n (k :: vis) out ((k, kids k) :: (b, ks) :: stk) roots

/-- The weight of the members that are not visited: two and its kids for each. -/
def ordUnv (kids : Bell → List Bell) (vis : List Bell) : List Bell → Nat
  | [] => 0
  | u :: scc => (if u ∈ vis then 0 else 2 + (kids u).length) + ordUnv kids vis scc

/-- The weight of the stack: one and the kids left for each frame. -/
def ordStk : List (Bell × List Bell) → Nat
  | [] => 0
  | f :: stk => 1 + f.2.length + ordStk stk

/-- **The measure of the trap.** -/
def ordMu (kids : Bell → List Bell) (scc vis : List Bell) (stk : List (Bell × List Bell)) (roots : List Bell) : Nat :=
  roots.length + ordStk stk + ordUnv kids vis scc

/-- The fuel: one more than the measure of the first state. -/
def ordFuel (kids : Bell → List Bell) (scc : List Bell) : Nat := ordMu kids scc [] [] scc + 1

/-- **`order`** (Hoon 3676): the DFS postorder of the members of `scc` (given in the order of `~(tap in scc)`). -/
def orderM (T : Drv.Tab) (scc : List Bell) : Option (List Bell) :=
  orderGo (Drv.kids T scc) (ordFuel (Drv.kids T scc) scc) [] [] [] scc

theorem ordUnv_le (kids : Bell → List Bell) (vis : List Bell) (k : Bell) : ∀ scc : List Bell,
    ordUnv kids (k :: vis) scc ≤ ordUnv kids vis scc
  | [] => Nat.le_refl _
  | u :: scc => by
    have ih := ordUnv_le kids vis k scc
    simp only [ordUnv]
    by_cases h1 : u ∈ vis
    · simp only [h1, List.mem_cons, or_true, if_true]
      omega
    · by_cases h2 : u = k
      · simp only [h2, List.mem_cons, true_or, if_true]
        omega
      · simp only [h1, List.mem_cons, h2, or_self, if_false]
        omega

/-- Visiting a member that was not visited takes its weight off. -/
theorem ordUnv_visit (kids : Bell → List Bell) (vis : List Bell) (k : Bell) (hk : k ∉ vis) : ∀ scc : List Bell,
    k ∈ scc → ordUnv kids (k :: vis) scc + (2 + (kids k).length) ≤ ordUnv kids vis scc
  | [], h => nomatch h
  | u :: scc, h => by
    simp only [ordUnv]
    by_cases h2 : u = k
    · subst h2
      have := ordUnv_le kids vis u scc
      simp only [hk, List.mem_cons, true_or, if_true, if_false]
      omega
    · have ih := ordUnv_visit kids vis k hk scc (by
        rcases List.mem_cons.mp h with e | h
        · exact absurd e.symm h2
        · exact h)
      by_cases h1 : u ∈ vis
      · simp only [h1, List.mem_cons, or_true, if_true]
        omega
      · simp only [h1, List.mem_cons, h2, or_self, if_false]
        omega

/-- The invariant of the trap: everything is a member; a visited member is in the output or on the stack; a
member is visited or still a root. -/
structure OrdInv (scc vis out : List Bell) (stk : List (Bell × List Bell)) (roots : List Bell) : Prop where
  hout : ∀ x, x ∈ out → x ∈ scc
  hstk : ∀ f, f ∈ stk → f.1 ∈ scc ∧ ∀ k, k ∈ f.2 → k ∈ scc
  hroots : ∀ r, r ∈ roots → r ∈ scc
  hvis : ∀ x, x ∈ vis → x ∈ out ∨ ∃ f, f ∈ stk ∧ f.1 = x
  hall : ∀ x, x ∈ scc → x ∈ vis ∨ x ∈ roots

/-- **The trap returns** from a state of the invariant at a fuel above the measure, with exactly the members. -/
theorem orderGo_ret {kids : Bell → List Bell} {scc : List Bell} (hk : ∀ b k, k ∈ kids b → k ∈ scc) :
    ∀ (n : Nat) (vis out : List Bell) (stk : List (Bell × List Bell)) (roots : List Bell),
      OrdInv scc vis out stk roots → ordMu kids scc vis stk roots < n →
      ∃ r, orderGo kids n vis out stk roots = some r ∧ ∀ x, x ∈ r ↔ x ∈ scc
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, vis, out, [], [], hI, _ => by
    refine ⟨out.reverse, rfl, fun x => ⟨fun hx => hI.hout x (List.mem_reverse.mp hx), fun hx => ?_⟩⟩
    rcases hI.hall x hx with h | h
    · rcases hI.hvis x h with h | ⟨f, hf, -⟩
      · exact List.mem_reverse.mpr h
      · cases hf
    · cases h
  | n + 1, vis, out, [], r :: roots, hI, hm => by
    by_cases hr : r ∈ vis
    · have e : orderGo kids (n + 1) vis out [] (r :: roots) = orderGo kids n vis out [] roots := by
        simp only [orderGo, hr, if_true]
      rw [e]
      refine orderGo_ret hk n vis out [] roots ⟨hI.hout, hI.hstk, fun x hx => hI.hroots x (List.mem_cons_of_mem _ hx),
        hI.hvis, fun x hx => ?_⟩ ?_
      · rcases hI.hall x hx with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with e | h
          · subst e; exact Or.inl hr
          · exact Or.inr h
      · simp only [ordMu, List.length_cons] at hm ⊢
        omega
    · have e : orderGo kids (n + 1) vis out [] (r :: roots) =
          orderGo kids n (r :: vis) out [(r, kids r)] roots := by
        simp only [orderGo, hr, if_false]
      rw [e]
      have hrs : r ∈ scc := hI.hroots r List.mem_cons_self
      refine orderGo_ret hk n (r :: vis) out [(r, kids r)] roots ⟨hI.hout, fun f hf => ?_,
        fun x hx => hI.hroots x (List.mem_cons_of_mem _ hx), fun x hx => ?_, fun x hx => ?_⟩ ?_
      · rw [List.mem_singleton.mp hf]
        exact ⟨hrs, fun k hk' => hk r k hk'⟩
      · rcases List.mem_cons.mp hx with e | h
        · exact Or.inr ⟨(r, kids r), List.mem_singleton.mpr rfl, e.symm⟩
        · rcases hI.hvis x h with h | ⟨f, hf, -⟩
          · exact Or.inl h
          · cases hf
      · rcases hI.hall x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with e | h
          · exact Or.inl (e ▸ List.mem_cons_self)
          · exact Or.inr h
      · have := ordUnv_visit kids vis r hr scc hrs
        simp only [ordMu, List.length_cons, ordStk] at hm ⊢
        omega
  | n + 1, vis, out, (b, []) :: stk, roots, hI, hm => by
    have e : orderGo kids (n + 1) vis out ((b, []) :: stk) roots = orderGo kids n vis (b :: out) stk roots := by
      simp only [orderGo]
    rw [e]
    refine orderGo_ret hk n vis (b :: out) stk roots ⟨fun x hx => ?_,
      fun f hf => hI.hstk f (List.mem_cons_of_mem _ hf), hI.hroots, fun x hx => ?_, hI.hall⟩ ?_
    · rcases List.mem_cons.mp hx with e | h
      · rw [e]; exact (hI.hstk (b, []) List.mem_cons_self).1
      · exact hI.hout x h
    · rcases hI.hvis x hx with h | ⟨f, hf, hfx⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hf with e | h
        · subst e; exact Or.inl (hfx ▸ List.mem_cons_self)
        · exact Or.inr ⟨f, h, hfx⟩
    · simp only [ordMu, ordStk] at hm ⊢
      omega
  | n + 1, vis, out, (b, k :: ks) :: stk, roots, hI, hm => by
    have hb := hI.hstk (b, k :: ks) List.mem_cons_self
    by_cases hkv : k ∈ vis
    · have e : orderGo kids (n + 1) vis out ((b, k :: ks) :: stk) roots =
          orderGo kids n vis out ((b, ks) :: stk) roots := by
        simp only [orderGo, hkv, if_true]
      rw [e]
      refine orderGo_ret hk n vis out ((b, ks) :: stk) roots ⟨hI.hout, fun f hf => ?_, hI.hroots, fun x hx => ?_,
        hI.hall⟩ ?_
      · rcases List.mem_cons.mp hf with e | h
        · subst e; exact ⟨hb.1, fun k' hk' => hb.2 k' (List.mem_cons_of_mem _ hk')⟩
        · exact hI.hstk f (List.mem_cons_of_mem _ h)
      · rcases hI.hvis x hx with h | ⟨f, hf, hfx⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp hf with e | h
          · subst e; exact Or.inr ⟨(b, ks), List.mem_cons_self, hfx⟩
          · exact Or.inr ⟨f, List.mem_cons_of_mem _ h, hfx⟩
      · simp only [ordMu, ordStk, List.length_cons] at hm ⊢
        omega
    · have e : orderGo kids (n + 1) vis out ((b, k :: ks) :: stk) roots =
          orderGo kids n (k :: vis) out ((k, kids k) :: (b, ks) :: stk) roots := by
        simp only [orderGo, hkv, if_false]
      rw [e]
      have hks : k ∈ scc := hb.2 k List.mem_cons_self
      refine orderGo_ret hk n (k :: vis) out ((k, kids k) :: (b, ks) :: stk) roots ⟨hI.hout, fun f hf => ?_,
        hI.hroots, fun x hx => ?_, fun x hx => (hI.hall x hx).imp (List.mem_cons_of_mem _) id⟩ ?_
      · rcases List.mem_cons.mp hf with e | h
        · subst e; exact ⟨hks, fun k' hk' => hk k k' hk'⟩
        · rcases List.mem_cons.mp h with e | h
          · subst e; exact ⟨hb.1, fun k' hk' => hb.2 k' (List.mem_cons_of_mem _ hk')⟩
          · exact hI.hstk f (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hx with e | h
        · exact Or.inr ⟨(k, kids k), List.mem_cons_self, e.symm⟩
        · rcases hI.hvis x h with h | ⟨f, hf, hfx⟩
          · exact Or.inl h
          · rcases List.mem_cons.mp hf with e | h
            · subst e
              exact Or.inr ⟨(b, ks), List.mem_cons_of_mem _ List.mem_cons_self, hfx⟩
            · exact Or.inr ⟨f, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), hfx⟩
      · have := ordUnv_visit kids vis k hkv scc hks
        simp only [ordMu, ordStk, List.length_cons] at hm ⊢
        omega

/-- **`order` returns, with exactly the members of the SCC**: (L-SAME) and its converse are theorems of `order`. -/
theorem orderM_ret (T : Drv.Tab) (scc : List Bell) :
    ∃ order, orderM T scc = some order ∧ ∀ x, x ∈ order ↔ x ∈ scc := by
  refine orderGo_ret (kids := Drv.kids T scc) (fun b k hk => ?_) _ [] [] [] scc
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => h, fun _ h => (nomatch h), fun _ h => Or.inr h⟩
    (Nat.lt_succ_self _)
  unfold Drv.kids at hk
  exact of_decide_eq_true (List.mem_filter.mp hk).2

end Formalization.SkaModel.Total
