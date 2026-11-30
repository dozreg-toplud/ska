import lemmas.Ska.ConvArms

/-!
# Convergence: `+cull`, `+sweep`, and the stable pass

`+cull` keeps the convergence invariant with the same frozen entries: a live
member's callees among the members are live (`liveLoop_closed`), and every
member it keeps above the root is reachable from the root
(`liveLoop_sound`).  `+sweep` lists every member reachable from the root
(`sweepLoop_closed`), so after a cull the sweep of the next pass lists every
member above the root.
-/

namespace Formalization
namespace SkaModel

open Nock

namespace Ana

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## Reachability over the callees -/

/-- `c` is reachable from `a` over the callees in `st`, through identities
in `W`. -/
inductive Reach (st : SkaState M R) (W : Ident → Prop) (a : Ident) : Ident → Prop where
  | refl : Reach st W a a
  | step {b c : Ident} : Reach st W a b → c ∈ kids st b → W c → Reach st W a c

/-- **The live set of `+cull` is closed**: a live member's callees among the
members are live. -/
theorem liveLoop_closed {st : SkaState M R} {members : M Ident Unit} :
    ∀ (n : Nat) (q : List Ident) (live live' : M Ident Unit), liveLoop st members n q live = some live' →
    (∀ x, Treap.has live x = true → ∀ k ∈ kids st x, Treap.has members k = true → Treap.has live k = true ∨ k ∈ q) →
    ∀ x, Treap.has live' x = true → ∀ k ∈ kids st x, Treap.has members k = true → Treap.has live' k = true
  | 0, _, _, _, h, _ => by simp [liveLoop] at h
  | n + 1, [], live, live', h, hI => by
    simp only [liveLoop, Option.some.injEq] at h; subst h
    intro x hx k hk hm
    rcases hI x hx k hk hm with h | h
    · exact h
    · cases h
  | n + 1, i :: q, live, live', h, hI => by
    unfold liveLoop at h
    split at h
    · rename_i hc
      refine liveLoop_closed n q live live' h (fun x hx k hk hm => ?_)
      rcases hI x hx k hk hm with h1 | h1
      · exact Or.inl h1
      · rcases List.mem_cons.mp h1 with rfl | h1
        · rcases hc with hc | hc
          · exact Or.inl hc
          · rw [hm] at hc; cases hc
        · exact Or.inr h1
    · refine liveLoop_closed n _ _ live' h (fun x hx k hk hm => ?_)
      rcases (Treap.has_ins _ _ _).mp hx with rfl | hx
      · exact Or.inr (List.mem_append_right _ hk)
      · rcases hI x hx k hk hm with h1 | h1
        · exact Or.inl ((Treap.has_ins _ _ _).mpr (Or.inr h1))
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact Or.inl ((Treap.has_ins _ _ _).mpr (Or.inl rfl))
          · exact Or.inr (List.mem_append_left _ h1)

/-- **The live set of `+cull` is reachable** from the root, through members. -/
theorem liveLoop_sound {st : SkaState M R} {members : M Ident Unit} {a : Ident} :
    ∀ (n : Nat) (q : List Ident) (live live' : M Ident Unit), liveLoop st members n q live = some live' →
    (∀ x, Treap.has live x = true → Reach st (fun y => Treap.has members y = true) a x) →
    (∀ x ∈ q, Reach st (fun y => Treap.has members y = true) a x ∨
      ∃ y, Reach st (fun y => Treap.has members y = true) a y ∧ x ∈ kids st y) →
    ∀ x, Treap.has live' x = true → Reach st (fun y => Treap.has members y = true) a x
  | 0, _, _, _, h, _, _ => by simp [liveLoop] at h
  | n + 1, [], live, live', h, hL, _ => by
    simp only [liveLoop, Option.some.injEq] at h; subst h; exact hL
  | n + 1, i :: q, live, live', h, hL, hQ => by
    unfold liveLoop at h
    split at h
    · exact liveLoop_sound n q live live' h hL (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
    · rename_i hc
      have hmi : Treap.has members i = true := by
        cases e : Treap.has members i
        · exact absurd (Or.inr (by simp [e])) hc
        · rfl
      have hri : Reach st (fun y => Treap.has members y = true) a i := by
        rcases hQ i List.mem_cons_self with h1 | ⟨y, hy, hk⟩
        · exact h1
        · exact Reach.step hy hk hmi
      refine liveLoop_sound n _ _ live' h (fun x hx => ?_) (fun x hx => ?_)
      · rcases (Treap.has_ins _ _ _).mp hx with rfl | hx
        · exact hri
        · exact hL x hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hQ x (List.mem_cons_of_mem _ hx)
        · exact Or.inr ⟨i, hri, hx⟩

/-! ## `+sweep` lists what the root reaches -/

/-- **`+sweep` lists every member the root reaches**: its output is closed
under the callees in `was`, and holds the root. -/
theorem sweepLoop_closed {st : SkaState M R} {was : M Ident Unit} :
    ∀ (n : Nat) (seen : M Ident Unit) (stack : List (Ident × List Ident)) (out res : List Ident),
    sweepLoop st was n seen stack out = some res →
    (∀ x, Treap.has seen x = true → x ∈ out ∨ x ∈ stack.map (·.1)) →
    (∀ y ∈ out, ∀ k ∈ kids st y, Treap.has was k = true → Treap.has seen k = true) →
    (∀ p ∈ stack, ∃ pre, kids st p.1 = pre ++ p.2 ∧
      ∀ k ∈ pre, Treap.has was k = true → Treap.has seen k = true) →
    (∀ x, Treap.has seen x = true → x ∈ res) ∧
      ∀ y ∈ res, ∀ k ∈ kids st y, Treap.has was k = true → k ∈ res
  | 0, _, _, _, _, h, _, _, _ => by simp [sweepLoop] at h
  | n + 1, seen, [], out, res, h, hA, hB, _ => by
    simp only [sweepLoop, Option.some.injEq] at h
    subst h
    refine ⟨fun x hx => ?_, fun y hy k hk hw => ?_⟩
    · rcases hA x hx with h1 | h1
      · exact List.mem_reverse.mpr h1
      · simp at h1
    · rcases hA k (hB y (List.mem_reverse.mp hy) k hk hw) with h1 | h1
      · exact List.mem_reverse.mpr h1
      · simp at h1
  | n + 1, seen, (i, []) :: rest, out, res, h, hA, hB, hC => by
    simp only [sweepLoop] at h
    refine sweepLoop_closed n seen rest (i :: out) res h (fun x hx => ?_) (fun y hy k hk hw => ?_)
      (fun p hp => hC p (List.mem_cons_of_mem _ hp))
    · rcases hA x hx with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · simp only [List.map_cons, List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h1
    · rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨pre, hpre, hp⟩ := hC (y, []) List.mem_cons_self
        simp only [List.append_nil] at hpre
        rw [hpre] at hk
        exact hp k hk hw
      · exact hB y hy k hk hw
  | n + 1, seen, (i, k :: ks) :: rest, out, res, h, hA, hB, hC => by
    unfold sweepLoop at h
    split at h
    · rename_i hc
      refine sweepLoop_closed n seen ((i, ks) :: rest) out res h (fun x hx => ?_) hB (fun p hp => ?_)
      · rcases hA x hx with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by simpa using h1)
      · rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨pre, hpre, hp'⟩ := hC (i, k :: ks) List.mem_cons_self
          refine ⟨pre ++ [k], by rw [hpre]; simp, fun k' hk' hw => ?_⟩
          rcases List.mem_append.mp hk' with hk' | hk'
          · exact hp' k' hk' hw
          · rw [List.mem_singleton.mp hk'] at hw ⊢
            rcases hc with hc | hc
            · exact hc
            · rw [hw] at hc; cases hc
        · exact hC p (List.mem_cons_of_mem _ hp)
    · refine (fun key => ⟨fun x hx => key.1 x ((Treap.has_ins _ _ _).mpr (Or.inr hx)), key.2⟩)
        (sweepLoop_closed n (Treap.ins seen k) ((k, kids st k) :: (i, ks) :: rest) out res h (fun x hx => ?_)
        (fun y hy k' hk' hw => (Treap.has_ins _ _ _).mpr (Or.inr (hB y hy k' hk' hw))) (fun p hp => ?_))
      · rcases (Treap.has_ins _ _ _).mp hx with rfl | hx
        · exact Or.inr (by simp)
        · rcases hA x hx with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (by simp at h1 ⊢; rcases h1 with h1 | h1 <;> simp [h1])
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact ⟨[], by simp, fun _ h => by simp at h⟩
        · obtain ⟨pre, hpre, hp'⟩ := hC (i, k :: ks) List.mem_cons_self
          refine ⟨pre ++ [k], by rw [hpre]; simp, fun k' hk' hw => ?_⟩
          rcases List.mem_append.mp hk' with hk' | hk'
          · exact (Treap.has_ins _ _ _).mpr (Or.inr (hp' k' hk' hw))
          · rw [List.mem_singleton.mp hk']; exact (Treap.has_ins _ _ _).mpr (Or.inl rfl)
        · obtain ⟨pre, hpre, hp'⟩ := hC p (List.mem_cons_of_mem _ hp)
          exact ⟨pre, hpre, fun k' hk' hw => (Treap.has_ins _ _ _).mpr (Or.inr (hp' k' hk' hw))⟩

/-- **The sweep from `id` lists everything `id` reaches through `was`.** -/
theorem sweep_reach {n : Nat} {id : Ident} {was : M Ident Unit} {st : SkaState M R} {res : List Ident}
    (h : sweep n id was st = some res) {x : Ident} (hx : Reach st (fun y => Treap.has was y = true) id x) :
    x ∈ res := by
  unfold sweep at h
  obtain ⟨h1, h2⟩ := sweepLoop_closed n _ _ [] res h
    (fun x hx => by
      rcases (Treap.has_ins _ _ _).mp hx with rfl | hx
      · exact Or.inr (by simp)
      · simp [Treap.has, Treap.get_empty] at hx)
    (fun y hy => by simp at hy)
    (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨[], by simp, fun _ h => by simp at h⟩)
  induction hx with
  | refl => exact h1 id ((Treap.has_ins _ _ _).mpr (Or.inl rfl))
  | step _ hk hw ih => exact h2 _ ih _ hk hw

/-! ## `+cull` -/

theorem cullFold_more : ∀ (l : List (Ident × Unit)) (st : SkaState M R),
    (∀ k, Treap.get (l.foldl cullStep st).ticks k = if k ∈ l.map (·.1) then none else Treap.get st.ticks k) ∧
    (l.foldl cullStep st).next = st.next ∧ (l.foldl cullStep st).tick = st.tick
  | [], st => ⟨fun k => by simp, rfl, rfl⟩
  | x :: l, st => by
    obtain ⟨a1, a2, a3⟩ := cullFold_more l (cullStep st x)
    refine ⟨fun k => ?_, a2, a3⟩
    rw [List.foldl_cons, a1]
    simp only [cullStep, Treap.get_del, List.map_cons, List.mem_cons]
    by_cases h1 : k ∈ l.map (·.1) <;> by_cases h2 : k = x.1 <;> simp [h1, h2]

/-- **What `+cull` does**: it deletes the dead members, those above the root
that the root does not reach, from the stack, `order`, `ticks` and the
graph. -/
theorem cull_eff {n : Nat} {id : Ident} {st st' : SkaState M R} {ab0 rest : List Ident} (hi : SInv st)
    (hs : st.stk = ab0 ++ id :: rest) (h : cull n id st = some st') :
    ∃ live, liveLoop st (Treap.silt (ab0 ++ [id])) n [id] Treap.empty = some live ∧
      (∀ j, Treap.get st'.order j =
        if j ∈ ab0 ++ [id] ∧ Treap.has live j = false then none else Treap.get st.order j) ∧
      (∀ j, Treap.get st'.g j = if j ∈ ab0 ++ [id] ∧ Treap.has live j = false then none else Treap.get st.g j) ∧
      (∀ j, Treap.get st'.ticks j =
        if j ∈ ab0 ++ [id] ∧ Treap.has live j = false then none else Treap.get st.ticks j) ∧
      st'.stk = st.stk.filter (fun j => !(decide (j ∈ ab0 ++ [id]) && !Treap.has live j)) ∧
      st'.done = st.done ∧ st'.next = st.next ∧ st'.tick = st.tick := by
  rw [cull_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ab, hab, live, hlive, hst⟩ := h
  obtain ⟨ab0', rest', rfl, hs', _⟩ := above_eq hab
  obtain ⟨rfl, rfl⟩ := nodup_split_unique (hs ▸ hi.nodup) (hs.symm.trans hs')
  refine ⟨live, hlive, ?_⟩
  have hdead : ∀ j, Treap.has (Treap.dif (Treap.silt (ab0 ++ [id]) : M Ident Unit) live) j = true ↔
      (j ∈ ab0 ++ [id] ∧ Treap.has live j = false) := by
    intro j
    have e : Treap.has (Treap.dif (Treap.silt (ab0 ++ [id]) : M Ident Unit) live) j =
        (Treap.get (Treap.dif (Treap.silt (ab0 ++ [id]) : M Ident Unit) live) j).isSome := rfl
    rw [e, Treap.get_dif]
    by_cases hl : Treap.has live j = true
    · simp [hl]
    · have hl' : Treap.has live j = false := by simpa using hl
      rw [if_neg hl, ← Treap.has, Treap.has_silt]
      simp [hl']
  generalize hdd : (Treap.dif (Treap.silt (ab0 ++ [id])) live : M Ident Unit) = dead at hst hdead
  have hL : ∀ k, k ∈ (Treap.rap dead).map (·.1) ↔ (k ∈ ab0 ++ [id] ∧ Treap.has live k = false) :=
    fun k => (mem_rap_keys dead k).trans (hdead k)
  split at hst
  · rename_i hemp
    subst hst
    have hnone : ∀ j, ¬ (j ∈ ab0 ++ [id] ∧ Treap.has live j = false) := by
      intro j hj
      obtain ⟨v, hv⟩ := (Treap.has_iff dead j).mp ((hdead j).mpr hj)
      have := (Treap.mem_tap dead j v).mpr hv
      rw [hemp] at this; cases this
    refine ⟨fun j => by rw [if_neg (hnone j)], fun j => by rw [if_neg (hnone j)],
      fun j => by rw [if_neg (hnone j)], ?_, rfl, rfl, rfl⟩
    symm
    apply List.filter_eq_self.mpr
    intro j _
    have := hnone j
    by_cases h1 : j ∈ ab0 ++ [id] <;> by_cases h2 : Treap.has live j = true <;> simp_all
  · subst hst
    obtain ⟨a1, a2, a3, a4, _⟩ := cullFold_ok (Treap.rap dead)
      { st with stats := { st.stats with culled := st.stats.culled + Treap.wyt dead },
                stk := st.stk.filter (fun i => !Treap.has dead i), moved := Treap.dif st.moved dead }
    obtain ⟨b1, b2, b3⟩ := cullFold_more (Treap.rap dead)
      { st with stats := { st.stats with culled := st.stats.culled + Treap.wyt dead },
                stk := st.stk.filter (fun i => !Treap.has dead i), moved := Treap.dif st.moved dead }
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, a2, b2, b3⟩
    · rw [a3]; simp only [hL]
    · rw [a4]; simp only [hL]
    · rw [b1]; simp only [hL]
    · rw [a1]
      show List.filter (fun i => !Treap.has dead i) st.stk = _
      congr 1
      funext j
      by_cases h1 : j ∈ ab0 ++ [id] <;> by_cases h2 : Treap.has live j = true
      all_goals
        have h3 := hdead j
        cases e : Treap.has dead j <;> simp_all

/-- The live set is reachable through live identities. -/
theorem liveLoop_reach {st : SkaState M R} {members : M Ident Unit} {a : Ident} {live' : M Ident Unit} :
    ∀ (n : Nat) (q : List Ident) (live : M Ident Unit), liveLoop st members n q live = some live' →
    (∀ x, Treap.has live x = true → Reach st (fun y => Treap.has live' y = true) a x) →
    (∀ x ∈ q, Reach st (fun y => Treap.has live' y = true) a x ∨
      ∃ y, Reach st (fun y => Treap.has live' y = true) a y ∧ x ∈ kids st y) →
    ∀ x, Treap.has live' x = true → Reach st (fun y => Treap.has live' y = true) a x
  | 0, _, _, h, _, _ => by simp [liveLoop] at h
  | n + 1, [], live, h, hL, _ => by
    simp only [liveLoop, Option.some.injEq] at h; subst h; exact hL
  | n + 1, i :: q, live, h, hL, hQ => by
    have hfin := h
    unfold liveLoop at h
    split at h
    · exact liveLoop_reach n q live h hL (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
    · have hli : Treap.has live' i = true :=
        liveLoop_mono n _ _ live' h i ((Treap.has_ins _ _ _).mpr (Or.inl rfl))
      have hri : Reach st (fun y => Treap.has live' y = true) a i := by
        rcases hQ i List.mem_cons_self with h1 | ⟨y, hy, hk⟩
        · exact h1
        · exact Reach.step hy hk hli
      refine liveLoop_reach n _ _ h (fun x hx => ?_) (fun x hx => ?_)
      · rcases (Treap.has_ins _ _ _).mp hx with rfl | hx
        · exact hri
        · exact hL x hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hQ x (List.mem_cons_of_mem _ hx)
        · exact Or.inr ⟨i, hri, hx⟩

theorem liveLoop_sub {st : SkaState M R} {members : M Ident Unit} :
    ∀ (n : Nat) (q : List Ident) (live live' : M Ident Unit), liveLoop st members n q live = some live' →
    (∀ x, Treap.has live x = true → Treap.has members x = true) →
    ∀ x, Treap.has live' x = true → Treap.has members x = true
  | 0, _, _, _, h, _ => by simp [liveLoop] at h
  | n + 1, [], live, live', h, hL => by
    simp only [liveLoop, Option.some.injEq] at h; subst h; exact hL
  | n + 1, i :: q, live, live', h, hL => by
    unfold liveLoop at h
    split at h
    · exact liveLoop_sub n q live live' h hL
    · rename_i hc
      refine liveLoop_sub n _ _ live' h (fun x hx => ?_)
      rcases (Treap.has_ins _ _ _).mp hx with rfl | hx
      · cases e : Treap.has members x
        · exact absurd (Or.inr (by simp [e])) hc
        · rfl
      · exact hL x hx

theorem kids_of_inCallees {st : SkaState M R} {m c : Ident} (h : InCallees (calleesOf st m) c) : c ∈ kids st m := by
  obtain ⟨seat, hs⟩ := h
  obtain ⟨v, hv⟩ := (Treap.has_iff _ _).mp hs
  exact List.mem_map.mpr ⟨(⟨seat, c⟩, v), (Treap.mem_tap _ _ _).mpr hv, rfl⟩

theorem reach_cases {st : SkaState M R} {W : Ident → Prop} {a b : Ident} (h : Reach st W a b) : b = a ∨ W b := by
  cases h with
  | refl => exact Or.inl rfl
  | step _ _ hw => exact Or.inr hw

/-- **`+cull` keeps the graph closed**: a culled member is called only by
culled members, given that no entry outside the component of `id` calls a
member of it. -/
theorem cull_closed {n : Nat} {id : Ident} {st st' : SkaState M R} {ab0 rest : List Ident} (hi : SInv st)
    (hs : st.stk = ab0 ++ id :: rest) (h : cull n id st = some st') (hc : Closed st)
    (hout : ∀ x d, Treap.get st.g x = some d → x ∉ ab0 ++ [id] → ∀ c, InCallees d.callees c → c ∉ ab0 ++ [id]) :
    Closed st' := by
  obtain ⟨live, hlive, -, hg, -⟩ := cull_eff hi hs h
  have hcl := liveLoop_closed n [id] Treap.empty live hlive (fun x hx => by simp [Treap.has, Treap.get_empty] at hx)
  intro x d hx c hce
  rw [hg] at hx ⊢
  by_cases hdx : x ∈ ab0 ++ [id] ∧ Treap.has live x = false
  · rw [if_pos hdx] at hx; cases hx
  rw [if_neg hdx] at hx
  have hcg := hc x d hx c hce
  by_cases hdc : c ∈ ab0 ++ [id] ∧ Treap.has live c = false
  · exfalso
    by_cases hxm : x ∈ ab0 ++ [id]
    · have hxl : Treap.has live x = true := by
        cases e : Treap.has live x
        · exact absurd ⟨hxm, e⟩ hdx
        · rfl
      have hk : c ∈ kids st x := kids_of_inCallees (by simpa only [calleesOf, gitG, Treap.gut, hx, Option.getD_some] using hce)
      have := hcl x hxl c hk ((Treap.has_silt _ _).mpr hdc.1)
      rw [hdc.2] at this; cases this
    · exact hout x d hx hxm c hce hdc.1
  · rw [if_neg hdc]; exact hcg

/-- **The members below the root call nothing above it**: every callee on
the stack of a member of `rest` has a DFS number below `index`. -/
def RestBelow (st : SkaState M R) (rest : List Ident) (index : Nat) : Prop :=
  ∀ m ∈ rest, ∀ c, InCallees (calleesOf st m) c → ∀ o, Treap.get st.order c = some o → o < index

/-- The identities on the stack and not in `rest` are numbered from the root's
number on. -/
theorem up_of_split {st : SkaState M R} (ho : OrdInv st) {ab0 rest : List Ident} {id : Ident} {index : Nat}
    (hs : st.stk = ab0 ++ id :: rest) (hidx : Treap.get st.order id = some index) :
    ∀ c ∈ st.stk, c ∉ rest → ∀ o, Treap.get st.order c = some o → index ≤ o := by
  intro c hc hcr o hco
  refine (ordInv_split ho hs hidx).1 c ?_ o hco
  rw [hs] at hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with h | h | h
  · simp [h]
  · simp [h]
  · exact absurd h hcr

/-- **`RestBelow` is kept** by an arm that keeps the entries and numbers of
`rest` and the finalized entries, in a closed graph. -/
theorem restBelow_keep {st st' : SkaState M R} {bt : Ident → Prop} {rest : List Ident} {index : Nat}
    (hi : SInv st) (hcl : Closed st) (hr : RestBelow st rest index) (hsub : ∀ m ∈ rest, m ∈ st.stk)
    (hg : ∀ m ∈ rest, Treap.get st'.g m = Treap.get st.g m)
    (ho : ∀ c ∈ rest, Treap.get st'.order c = Treap.get st.order c) (hf : Frame bt st st')
    (hup : ∀ c ∈ st.stk, c ∉ rest → ∀ o, Treap.get st.order c = some o → index ≤ o) :
    RestBelow st' rest index := by
  intro m hm c hce o hco
  obtain ⟨dm, hdm⟩ := hi.mem_g (hsub m hm)
  have hce' : InCallees dm.callees c := by
    simpa only [calleesOf, gitG, Treap.gut, hg m hm, hdm, Option.getD_some] using hce
  have hce0 : InCallees (calleesOf st m) c := by
    simpa only [calleesOf, gitG, Treap.gut, hdm, Option.getD_some] using hce'
  by_cases hcr : c ∈ rest
  · rw [ho c hcr] at hco; exact hr m hm c hce0 o hco
  · cases e : Treap.get st.order c with
    | none =>
      obtain ⟨dc, hdc⟩ := Option.ne_none_iff_exists'.mp (hcl m dm hdm c hce')
      rw [(hf.fin c dc hdc e).2] at hco; cases hco
    | some o' =>
      have h1 := hup c ((hi.ord_stk c).mp ⟨o', e⟩) hcr o' e
      have h2 := hr m hm c hce0 o' e
      omega

/-- **`+cull` keeps the convergence invariant**, with the same frozen
entries, given that the members below the root read only below it; it
leaves every member above the root reachable from the root. -/
theorem cull_ok2 {memoF : Memo M} {n : Nat} {id : Ident} {st st' : SkaState M R} {F : Entry → Prop}
    {ab0 rest : List Ident} {index : Nat} (hc : CInv memoF st F) (hs : st.stk = ab0 ++ id :: rest)
    (hidx : Treap.get st.order id = some index)
    (hrest : ∀ m ∈ rest, MemOK st F m index) (hrb : MemoNoCallees memoF → RestBelow st rest index)
    (h : cull n id st = some st') :
    CInv memoF st' F ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep (id :: rest) (· ∈ id :: rest) st st' ∧
    Frame (· ∈ id :: rest) st st' ∧
    (∀ x, Treap.get st'.order x ≠ none → Treap.get st'.g x = Treap.get st.g x ∧
      Treap.get st'.ticks x = Treap.get st.ticks x ∧ Treap.get st'.order x = Treap.get st.order x) ∧
    (∀ x o, Treap.get st'.order x = some o → x ∉ rest →
      Reach st' (fun y => Treap.get st'.order y ≠ none ∧ y ∉ rest) id x) := by
  obtain ⟨si, sg, sk⟩ := cull_ok hc.s h hs
  obtain ⟨live, hlive, eo, eg, et, es, ed, en, etk⟩ := cull_eff hc.s hs h
  have hnd : (ab0 ++ id :: rest).Nodup := hs ▸ hc.s.nodup
  have hnd2 : ((ab0 ++ [id]) ++ rest).Nodup := by simpa using hnd
  have hmem : ∀ k, Treap.has (Treap.silt (ab0 ++ [id]) : M Ident Unit) k = true ↔ k ∈ ab0 ++ [id] :=
    fun k => Treap.has_silt _ k
  have hid : Treap.has live id = true := liveLoop_head hlive ((hmem id).mpr (by simp))
  -- the dead identities
  let D : Ident → Prop := fun j => j ∈ ab0 ++ [id] ∧ Treap.has live j = false
  have hDo : ∀ j, ¬ D j → Treap.get st'.order j = Treap.get st.order j := fun j hj => by
    rw [eo, if_neg hj]
  have hDg : ∀ j, ¬ D j → Treap.get st'.g j = Treap.get st.g j := fun j hj => by rw [eg, if_neg hj]
  have hDt : ∀ j, ¬ D j → Treap.get st'.ticks j = Treap.get st.ticks j := fun j hj => by rw [et, if_neg hj]
  have hDo' : ∀ j, D j → Treap.get st'.order j = none := fun j hj => by rw [eo, if_pos hj]
  have hDg' : ∀ j, D j → Treap.get st'.g j = none := fun j hj => by rw [eg, if_pos hj]
  have hDt' : ∀ j, D j → Treap.get st'.ticks j = none := fun j hj => by rw [et, if_pos hj]
  have hrestD : ∀ j ∈ rest, ¬ D j := fun j hj hD =>
    (List.nodup_append.mp hnd2).2.2 j hD.1 j hj rfl
  have hidD : ¬ D id := fun hD => by have h2 := hD.2; rw [hid] at h2; cases h2
  have hPstk : ∀ j ∈ ab0 ++ [id], j ∈ st.stk := fun j hj => by
    rw [hs]
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ List.mem_cons_self
  have hfinD : ∀ j, Treap.get st.order j = none → ¬ D j := fun j hj hD => by
    obtain ⟨o, ho⟩ := (hc.s.ord_stk j).mpr (hPstk j hD.1)
    rw [hj] at ho; cases ho
  have hsurv : ∀ x, Treap.get st'.order x ≠ none → ¬ D x := fun x hx hD => hx (hDo' x hD)
  have hran : ∀ x, ¬ D x → ranOf st' x = ranOf st x := fun x hx => by simp only [ranOf, Treap.gut, hDt x hx]
  have hchg : ∀ x, ¬ D x → chgOf st' x = chgOf st x := fun x hx => by simp only [chgOf, Treap.gut, hDt x hx]
  have hcal : ∀ x, ¬ D x → calleesOf st' x = calleesOf st x := fun x hx => by
    simp only [calleesOf, gitG, Treap.gut, hDg x hx]
  -- the closure of the live set
  have hclosed := liveLoop_closed n [id] Treap.empty live hlive
    (fun x hx => by simp [Treap.has, Treap.get_empty] at hx)
  obtain ⟨hup, hdown⟩ := ordInv_split hc.ord hs hidx
  -- the members keep their answers
  have hmemOK : ∀ m L Lm, ¬ D m → MemOK st F m L → (∀ c, InCallees (calleesOf st m) c → ∀ o,
      Treap.get st.order c = some o → o < L → ¬ D c) → L ≤ Lm → MemOK st' F m Lm := by
    intro m L Lm hm h hw hL
    intro d hd hr
    rw [hDg m hm] at hd; rw [hran m hm] at hr
    obtain ⟨P, L', hL', hrun, hP⟩ := h d hd hr
    refine ⟨P, L', Nat.le_trans hL' hL, hrun, fun s f a hp => (hP s f a hp).mono (fun e he => ?_)⟩
    rcases he with ⟨he, hce⟩ | ⟨hce, ⟨o, hco, hlt⟩, htab⟩
    · exact Or.inl ⟨he, by rw [hcal m hm]; exact hce⟩
    · have hcD := hw _ hce o hco (Nat.lt_of_lt_of_le hlt hL')
      refine Or.inr ⟨by rw [hcal m hm]; exact hce, ⟨o, by rw [hDo _ hcD]; exact hco, hlt⟩, fun hlt' => ?_⟩
      rw [hchg _ hcD, hran m hm] at hlt'
      obtain ⟨dc, hdc, htc⟩ := htab hlt'
      exact ⟨dc, by rw [hDg _ hcD]; exact hdc, htc⟩
  have hcalF : ∀ e, F e → calleesOf st' (e.more, e.fol) = calleesOf st (e.more, e.fol) := fun e he =>
    hcal _ (hfinD _ (hc.frz.sub e he).2)
  refine ⟨⟨si, fun m => ?_, ⟨fun i o hio => ?_, ?_⟩, ⟨fun e he => hc.frz.ok.mono (fun _ h => h) hcalF he,
    fun i d h1 h2 => ?_, fun e he => ?_, hc.frz.wf,
    fun f ms s ent h1 h2 => ?_⟩, fun m o hmo => ?_, fun j hj => ?_, fun i d hd => ?_,
    fun i d hd => ?_, fun i d hd => ?_, fun hm => ?_⟩, sg, sk, ⟨fun i d h1 h2 => ?_, fun j hj => ?_,
    by rw [en]; exact Nat.le_refl _, by rw [etk]; exact Nat.le_refl _, fun x o hxo hx => ?_⟩, fun x hx => ?_,
    fun x o hxo hx => ?_⟩
  · -- ticks
    by_cases hm : D m
    · simp only [ranOf, chgOf, Treap.gut, hDt' m hm, etk]; simp
    · rw [hran m hm, hchg m hm, etk]; exact hc.tick m
  · by_cases hi : D i
    · rw [hDo' i hi] at hio; cases hio
    · rw [hDo i hi] at hio; rw [en]; exact hc.ord.1 i o hio
  · rw [es]
    refine (List.Pairwise.filter _ hc.ord.2).imp_of_mem (fun {a b} ha hb hab oa ob h1 h2 => ?_)
    have ha' : ¬ D a := fun hD => by
      have := (List.mem_filter.mp ha).2
      simp [hD.1, hD.2] at this
    have hb' : ¬ D b := fun hD => by
      have := (List.mem_filter.mp hb).2
      simp [hD.1, hD.2] at this
    rw [hDo a ha'] at h1; rw [hDo b hb'] at h2
    exact hab oa ob h1 h2
  · by_cases hi : D i
    · rw [hDg' i hi] at h1; cases h1
    · rw [hDg i hi] at h1; rw [hDo i hi] at h2; exact hc.frz.cover i d h1 h2
  · obtain ⟨⟨d, hd, hl⟩, ho⟩ := hc.frz.sub e he
    have hn := hfinD _ ho
    exact ⟨⟨d, by rw [hDg _ hn]; exact hd, hl⟩, by rw [hDo _ hn]; exact ho⟩
  · rw [ed] at h1
    obtain ⟨hF, hk, hge⟩ := hc.frz.done f ms s ent h1 h2
    have hn : ¬ D ent.1 := hfinD _ (by simpa [entOf] using (hc.frz.sub _ hF).2)
    exact ⟨hF, hk, by rw [hDg _ hn]; exact hge⟩
  · -- the members
    have hm := hsurv m (by rw [hmo]; simp)
    rw [hDo m hm] at hmo
    rw [en]
    have hms : m ∈ st.stk := (hc.s.ord_stk m).mp ⟨o, hmo⟩
    rw [hs] at hms
    simp only [List.mem_append, List.mem_cons] at hms
    by_cases hmr : m ∈ rest
    · refine hmemOK m index _ hm (hrest m hmr) (fun c _ oc hco hlt hcD => ?_)
        (Nat.le_of_lt (hc.ord.1 id index hidx))
      have := hup c hcD.1 oc hco
      omega
    · have hml : m ∈ ab0 ++ [id] := by
        rcases hms with h | rfl | h
        · simp [h]
        · simp
        · exact absurd h hmr
      have hlm : Treap.has live m = true := by
        cases e : Treap.has live m
        · exact absurd ⟨hml, e⟩ hm
        · rfl
      refine hmemOK m st.next _ hm (hc.mem m o hmo) (fun c hce oc hco _ hcD => ?_) (Nat.le_refl _)
      have := hclosed m hlm c (kids_of_inCallees hce) ((hmem c).mpr hcD.1)
      have h2 := hcD.2
      rw [this] at h2; cases h2
  · -- the keys of the ticks
    by_cases hjD : D j
    · rw [hDt' j hjD] at hj; exact absurd rfl hj
    · rw [hDt j hjD] at hj; rw [hDo j hjD]; exact hc.tkeys j hj
  · -- no `%void` identity
    by_cases hiD : D i
    · rw [hDg' i hiD] at hd; cases hd
    · rw [hDg i hiD] at hd; exact hc.nv i d hd
  · -- normal capes
    by_cases hiD : D i
    · rw [hDg' i hiD] at hd; cases hd
    · rw [hDg i hiD] at hd; exact hc.norm i d hd
  · -- the datums
    by_cases hiD : D i
    · rw [hDg' i hiD] at hd; cases hd
    · rw [hDg i hiD] at hd; rw [hDo i hiD]; exact hc.dat i d hd
  · -- closure: nothing outside the component calls into it
    obtain ⟨hcl, hfc⟩ := hc.clo hm
    refine ⟨cull_closed hc.s hs h hcl (fun x d hx hxn c hce hcm => ?_), fun i d h1 h2 c hce => ?_⟩
    · obtain ⟨oc, hoc⟩ := (hc.s.ord_stk c).mpr (hPstk c hcm)
      have hle := hup c hcm oc hoc
      cases hxo : Treap.get st.order x with
      | none => rw [hfc x d hx hxo c hce] at hoc; cases hoc
      | some ox =>
        have hxs : x ∈ st.stk := (hc.s.ord_stk x).mp ⟨ox, hxo⟩
        have hxr : x ∈ rest := by
          rw [hs] at hxs
          simp only [List.mem_append, List.mem_cons] at hxs
          rcases hxs with h1 | h1 | h1
          · exact absurd (by simp [h1]) hxn
          · exact absurd (by simp [h1]) hxn
          · exact h1
        have hce' : InCallees (calleesOf st x) c := by
          simpa only [calleesOf, gitG, Treap.gut, hx, Option.getD_some] using hce
        have := hrb hm x hxr c hce' oc hoc
        omega
    · by_cases hiD : D i
      · rw [hDg' i hiD] at h1; cases h1
      · rw [hDg i hiD] at h1; rw [hDo i hiD] at h2
        have hc0 := hfc i d h1 h2 c hce
        by_cases hcD : D c
        · exact hDo' c hcD
        · rw [hDo c hcD]; exact hc0
  · -- frame: finalized
    have hn := hfinD i h2
    exact ⟨by rw [hDg i hn]; exact h1, by rw [hDo i hn]; exact h2⟩
  · -- frame: ticks
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hDt _ hidD
    · exact hDt j (hrestD j hj)
  · -- frame: no new members
    have hxD := hsurv x (by rw [hxo]; simp)
    rw [hDo x hxD] at hxo
    exact absurd hxo hx
  · have hxD := hsurv x hx
    exact ⟨hDg x hxD, hDt x hxD, hDo x hxD⟩
  · -- reachability
    have hxD := hsurv x (by rw [hxo]; simp)
    rw [hDo x hxD] at hxo
    have hxs : x ∈ st.stk := (hc.s.ord_stk x).mp ⟨o, hxo⟩
    have hxl : x ∈ ab0 ++ [id] := by
      rw [hs] at hxs
      simp only [List.mem_append, List.mem_cons] at hxs
      rcases hxs with h | rfl | h
      · simp [h]
      · simp
      · exact absurd h hx
    have hlx : Treap.has live x = true := by
      cases e : Treap.has live x
      · exact absurd ⟨hxl, e⟩ hxD
      · rfl
    have hR := liveLoop_reach n [id] Treap.empty hlive (fun y hy => by simp [Treap.has, Treap.get_empty] at hy)
      (fun y hy => by simp at hy; subst hy; exact Or.inl Reach.refl) x hlx
    have hsub := liveLoop_sub n [id] Treap.empty live hlive (fun y hy => by simp [Treap.has, Treap.get_empty] at hy)
    -- carry the path over to `st'`
    have key : ∀ y, Reach st (fun y => Treap.has live y = true) id y →
        Reach st' (fun y => Treap.get st'.order y ≠ none ∧ y ∉ rest) id y := by
      intro y hy
      induction hy with
      | refl => exact Reach.refl
      | @step b c hr hk hw ih =>
        have hbD : ¬ D b := by
          rcases reach_cases hr with rfl | hb
          · exact hidD
          · intro hD; have h2 := hD.2; rw [hb] at h2; cases h2
        have hcD : ¬ D c := fun hD => by have h2 := hD.2; rw [hw] at h2; cases h2
        have hcl : c ∈ ab0 ++ [id] := (hmem c).mp (hsub c hw)
        refine Reach.step ih ?_ ⟨?_, ?_⟩
        · unfold kids; rw [show gitG st'.g b = gitG st.g b by simp only [gitG, Treap.gut, hDg b hbD]]; exact hk
        · obtain ⟨oc, hoc⟩ := (hc.s.ord_stk c).mpr (hPstk c hcl)
          rw [hDo c hcD, hoc]; simp
        · exact fun hcr => (List.nodup_append.mp hnd2).2.2 c hcl c hcr rfl
    exact key x hR

/-! ## The member loop -/

theorem dirty_eq (m : Ident) (st : SkaState M R) :
    dirty m st = (Treap.tap (calleesOf st m)).any (fun ce => decide (ranOf st m ≤ chgOf st ce.1.id)) := rfl

/-- A member that is not dirty: its callees changed before its last run. -/
theorem not_dirty {m : Ident} {st : SkaState M R} (h : dirty m st = false) :
    ∀ c, InCallees (calleesOf st m) c → chgOf st c < ranOf st m := by
  intro c ⟨seat, hs⟩
  rw [dirty_eq, List.any_eq_false] at h
  obtain ⟨v, hv⟩ := (Treap.has_iff _ _).mp hs
  have := h (⟨seat, c⟩, v) ((Treap.mem_tap _ _ _).mpr hv)
  simp only [decide_eq_true_eq] at this
  omega

theorem dirty_false_of {m : Ident} {st : SkaState M R}
    (h : ∀ c, InCallees (calleesOf st m) c → chgOf st c < ranOf st m) : dirty m st = false := by
  rw [dirty_eq, List.any_eq_false]
  intro ce hce
  have hin : InCallees (calleesOf st m) ce.1.id :=
    ⟨ce.1.seat, (Treap.has_iff _ _).mpr ⟨ce.2, (Treap.mem_tap _ _ _).mp (by simpa using hce)⟩⟩
  have := h _ hin
  simp only [decide_eq_true_eq]
  omega

/-- What the member loop of a pass at the root `id` keeps and gives: the
members below the root keep their answers with the bound `index`; every
member above the root has run and reads nothing below the `low` it returns;
and in a pass with no change and no new MEMBER (the stack is the same; the
functions it pushed have finished and left the stack), the members listed
are not dirty at the end, and nothing else moved: a finished callee has no
ticks, so it makes no member dirty. -/
def MemP2 (memoF : Memo M) (mem : MemGo M R) : Prop :=
  ∀ index pass ms st r st' (F : Entry → Prop) (ab0 rest : List Ident) (id : Ident),
    CInv memoF st F → st.stk = ab0 ++ id :: rest → Treap.get st.order id = some index →
    (∀ m ∈ ms, m ∈ st.stk ∧ m ∉ rest) → (∀ m ∈ rest, MemOK st F m index) →
    (∀ x o, Treap.get st.order x = some o → x ∉ rest → 1 ≤ ranOf st x ∧ LowB st x index) →
    mem index pass ms st = some (r, st') →
    (∃ F', (∀ e, F e → F' e) ∧ CInv memoF st' F' ∧ ∀ m ∈ rest, MemOK st' F' m index) ∧
    GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (· ∈ rest) st st' ∧ Frame (· ∈ rest) st st' ∧
    r.1 ≤ index ∧ (∀ x o, Treap.get st'.order x = some o → x ∉ rest → 1 ≤ ranOf st' x ∧ LowB st' x r.1) ∧
    (r.1 = index → r.2 = false → st'.stk = st.stk →
      (∀ x, Treap.get st'.order x = Treap.get st.order x) ∧ (∀ j, chgOf st' j = chgOf st j) ∧
      (∀ j ∈ st.stk, j ∉ ms → ranOf st' j = ranOf st j ∧ calleesOf st' j = calleesOf st j) ∧
      ∀ m ∈ ms, dirty m st' = false)

theorem lowB_mono {st : SkaState M R} {x : Ident} {a b : Nat} (h : LowB st x b) (hab : a ≤ b) : LowB st x a :=
  fun c hc o ho => Nat.le_trans hab (h c hc o ho)

/-- The part of the member loop after the dirty check, at `st1`, which is
`st` up to the statistics. -/
theorem member_tail2 {memoF : Memo M} {run : RunGo M R} {mem : MemGo M R} (hrun : RunP2 memoF run)
    (hmem : MemP2 memoF mem) {index pass : Nat} {m : Ident} {ms : List Ident} {st st1 st' : SkaState M R}
    {r : Nat × Bool} {F : Entry → Prop} {ab0 rest : List Ident} {id : Ident}
    (hc : CInv memoF st F) (hs : st.stk = ab0 ++ id :: rest) (hidx : Treap.get st.order id = some index)
    (hm : m ∈ st.stk ∧ m ∉ rest) (hms : ∀ m ∈ ms, m ∈ st.stk ∧ m ∉ rest)
    (hrest : ∀ m ∈ rest, MemOK st F m index)
    (hcl : ∀ x o, Treap.get st.order x = some o → x ∉ rest → 1 ≤ ranOf st x ∧ LowB st x index)
    (h1 : st1.g = st.g) (h2 : st1.done = st.done) (h3 : st1.order = st.order) (h4 : st1.stk = st.stk)
    (h5 : st1.next = st.next) (h6 : st1.tick = st.tick) (h7 : st1.ticks = st.ticks)
    (e : ((Treap.get st.order m).bind fun o => (run m o st1).bind fun q =>
      if q.1.1 < index then some ((q.1.1, q.1.2.2), q.2) else
      (mem index pass ms q.2).map fun t => ((min q.1.1 t.1.1, q.1.2.2 || t.1.2), t.2)) = some (r, st')) :
    (∃ F', (∀ e, F e → F' e) ∧ CInv memoF st' F' ∧ ∀ m ∈ rest, MemOK st' F' m index) ∧
    GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (· ∈ rest) st st' ∧ Frame (· ∈ rest) st st' ∧
    r.1 ≤ index ∧ (∀ x o, Treap.get st'.order x = some o → x ∉ rest → 1 ≤ ranOf st' x ∧ LowB st' x r.1) ∧
    (r.1 = index → r.2 = false → st'.stk = st.stk →
      (∀ x, Treap.get st'.order x = Treap.get st.order x) ∧ (∀ j, chgOf st' j = chgOf st j) ∧
      (∀ j ∈ st.stk, j ∉ m :: ms → ranOf st' j = ranOf st j ∧ calleesOf st' j = calleesOf st j) ∧
      dirty m st' = false ∧ ∀ m' ∈ ms, dirty m' st' = false) := by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨o, ho, ⟨r1, st2⟩, hr, e⟩ := e
  have c1 : CInv memoF st1 F := hc.congr h1 h2 h3 h4 h5 h6 h7
  obtain ⟨⟨F2, hF2, c2, hmo2⟩, s2, k2, fr2, hran2, htick2, hch2, _, hlow2, hlb2, hpush2, _⟩ :=
    hrun m o st1 r1 st2 F c1 (by rw [h4]; exact hm.1) (by rw [h3]; exact ho) hr
  have hrest1 : ∀ x ∈ rest, MemOK st1 F x index := fun x hx => memOK_congr h1 h3 h7 (hrest x hx)
  have hrest2 : ∀ x ∈ rest, MemOK st2 F2 x index := fun x hx =>
    hmo2 x index (by rw [h4, hs]; simp [hx]) (fun e => hm.2 (e ▸ hx)) (hrest1 x hx)
  have hS1 : ∀ j ∈ st.stk, j ≠ m → Treap.get st2.g j = Treap.get st.g j ∧
      Treap.get st2.order j = Treap.get st.order j ∧ Treap.get st2.ticks j = Treap.get st.ticks j := by
    intro j hj hjm
    refine ⟨by rw [k2.2.2 j ⟨by rw [h4]; exact hj, hjm⟩, h1], by rw [k2.2.1 j (by rw [h4]; exact hj), h3],
      by rw [fr2.ticks j ⟨by rw [h4]; exact hj, hjm⟩, h7]⟩
  have hordm : Treap.get st2.order m = Treap.get st.order m := by rw [k2.2.1 m (by rw [h4]; exact hm.1), h3]
  have hst2 : ∃ l, st2.stk = l ++ st.stk := by obtain ⟨l, el⟩ := k2.1; exact ⟨l, by rw [el, h4]⟩
  have hnew : ∀ c oc, Treap.get st2.order c = some oc → c ∉ st.stk → st.next ≤ oc := fun c oc hco hcn => by
    have := fr2.newOrd c oc hco (fun h => hcn ((hc.s.ord_stk c).mp ⟨oc, by rw [← h3]; exact h⟩))
    rw [h5] at this; exact this
  have hidx0 : index < st.next := hc.ord.1 id index hidx
  have hcalm : ∀ j ∈ st.stk, j ≠ m → calleesOf st2 j = calleesOf st j := fun j hj hjm => by
    simp only [calleesOf, gitG, Treap.gut, (hS1 j hj hjm).1]
  have hranj : ∀ j ∈ st.stk, j ≠ m → ranOf st2 j = ranOf st j := fun j hj hjm => by
    simp only [ranOf, Treap.gut, (hS1 j hj hjm).2.2]
  have hchgj : ∀ j ∈ st.stk, j ≠ m → chgOf st2 j = chgOf st j := fun j hj hjm => by
    simp only [chgOf, Treap.gut, (hS1 j hj hjm).2.2]
  -- the members after the run read nothing below `low` of the run
  have hcl2 : ∀ L, L ≤ index → L ≤ r1.1 → ∀ x ox, Treap.get st2.order x = some ox → x ∉ rest →
      1 ≤ ranOf st2 x ∧ LowB st2 x L := by
    intro L hL hL' x ox hxo hxr
    by_cases hxs : x ∈ st.stk
    · by_cases hxm : x = m
      · subst hxm
        refine ⟨by rw [hran2]; have := htick2; omega, lowB_mono hlb2 hL'⟩
      · have hox : Treap.get st.order x = some ox := by rw [← (hS1 x hxs hxm).2.1]; exact hxo
        obtain ⟨hr0, hlb0⟩ := hcl x ox hox hxr
        refine ⟨by rw [hranj x hxs hxm]; exact hr0, fun c hce oc hco => ?_⟩
        rw [hcalm x hxs hxm] at hce
        by_cases hcs : c ∈ st.stk
        · by_cases hcm : c = m
          · subst hcm; rw [hordm] at hco; exact Nat.le_trans hL (hlb0 c hce oc hco)
          · rw [(hS1 c hcs hcm).2.1] at hco; exact Nat.le_trans hL (hlb0 c hce oc hco)
        · have := hnew c oc hco hcs; omega
    · exact ⟨(hpush2 x ox hxo (by rw [h4]; exact hxs)).1,
        lowB_mono (hpush2 x ox hxo (by rw [h4]; exact hxs)).2 hL'⟩
  have hkeep2 : Keep st.stk (· ∈ rest) st st2 := by
    obtain ⟨l, el⟩ := hst2
    refine ⟨⟨l, el⟩, fun j hj => by rw [k2.2.1 j (by rw [h4]; exact hj), h3], fun j hj => ?_⟩
    have hjs : j ∈ st.stk := by rw [hs]; simp [hj]
    exact (hS1 j hjs (fun e => hm.2 (e ▸ hj))).1
  have hfr2 : Frame (· ∈ rest) st st2 := by
    refine ⟨fun i d a b => ?_, fun j hj => ?_, by rw [← h5]; exact fr2.next, by rw [← h6]; exact fr2.tick,
      fun x ox hxo hx => ?_⟩
    · exact fr2.fin i d (by rw [h1]; exact a) (by rw [h3]; exact b)
    · have hjs : j ∈ st.stk := by rw [hs]; simp [hj]
      exact (hS1 j hjs (fun e => hm.2 (e ▸ hj))).2.2
    · rw [← h5]; exact fr2.newOrd x ox hxo (by rw [h3]; exact hx)
  split at e
  · -- the run reached below the root: the pass stops
    rename_i hlt
    simp only at hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨F2, hF2, c2, hrest2⟩, by rw [← h1]; exact s2, hkeep2, hfr2, by omega,
      hcl2 r1.1 (by omega) (Nat.le_refl _), fun h => absurd h (by omega)⟩
  · rename_i hge
    simp only at hge
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨⟨t, st3⟩, ht, e⟩ := e
    cases e
    have hst2' : st2.stk = ((st2.stk.take (st2.stk.length - st.stk.length)) ++ ab0) ++ id :: rest := by
      obtain ⟨l, el⟩ := hst2
      rw [el, hs]; simp
    obtain ⟨⟨F3, hF3, c3, hrest3⟩, s3, k3, fr3, hlow3, hcl3, hstab3⟩ :=
      hmem index pass ms st2 t st3 F2 _ rest id c2 hst2'
        (by rw [k2.2.1 id (by rw [h4, hs]; simp), h3]; exact hidx)
        (fun m' hm' => by
          obtain ⟨hm1, hm2⟩ := hms m' hm'
          obtain ⟨l, el⟩ := hst2
          exact ⟨by rw [el]; exact List.mem_append_right _ hm1, hm2⟩)
        hrest2 (hcl2 index (Nat.le_refl _) (by omega)) ht
    have hk23 : Keep st.stk (· ∈ rest) st st3 := by
      obtain ⟨l, el⟩ := hst2
      refine hkeep2.trans (k3.weaken ⟨l, el⟩ (fun j hj => hj))
    refine ⟨⟨F3, fun e he => hF3 e (hF2 e he), c3, hrest3⟩, gStepsR_trans (by rw [← h1]; exact s2) s3, hk23,
      hfr2.trans fr3 (fun j hj => hj) k3.2.1 c2.s, by simp only; omega,
      fun x ox hxo hxr => ⟨(hcl3 x ox hxo hxr).1, lowB_mono (hcl3 x ox hxo hxr).2 (Nat.min_le_right _ _)⟩, ?_⟩
    intro hidx' hch hnx
    simp only at hidx' hch hnx
    have hchb : r1.2.2 = false ∧ t.2 = false := by simpa using hch
    obtain ⟨hch1, hch2'⟩ := hchb
    have ht1 : t.1 = index := by have := Nat.min_le_right r1.1 t.1; omega
    have hs12 : st2.stk = st.stk := by
      obtain ⟨l, el⟩ := hst2
      obtain ⟨l', el'⟩ := k3.1
      have hl := congrArg List.length (el'.symm.trans hnx)
      rw [el] at hl
      simp only [List.length_append] at hl
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [el, hl0, List.nil_append]
    obtain ⟨o3, c3', rc3, d3⟩ := hstab3 ht1 hch2' (by rw [hnx, hs12])
    -- the run made no new member and no change
    have hord2 : ∀ x, Treap.get st2.order x = Treap.get st.order x := by
      intro x
      by_cases hxs : x ∈ st.stk
      · by_cases hxm : x = m
        · rw [hxm, hordm]
        · exact (hS1 x hxs hxm).2.1
      · cases hx2 : Treap.get st2.order x with
        | none =>
          cases hx1 : Treap.get st.order x with
          | none => rfl
          | some ox => exact absurd ((hc.s.ord_stk x).mp ⟨ox, hx1⟩) hxs
        | some ox => exact absurd (hs12 ▸ (c2.s.ord_stk x).mp ⟨ox, hx2⟩) hxs
    have hchg2 : ∀ j, chgOf st2 j = chgOf st j := by
      intro j
      by_cases hjs : j ∈ st.stk
      · by_cases hjm : j = m
        · subst hjm
          rw [(hch2 hch1).1]
          simp only [chgOf, Treap.gut, h7]
        · exact hchgj j hjs hjm
      · have hn1 : Treap.get st.order j = none := by
          cases e1 : Treap.get st.order j with
          | none => rfl
          | some oj => exact absurd ((hc.s.ord_stk j).mp ⟨oj, e1⟩) hjs
        have t1 : Treap.get st.ticks j = none := by
          cases e2 : Treap.get st.ticks j with
          | none => rfl
          | some v => exact absurd hn1 (hc.tkeys j (by rw [e2]; simp))
        have t2 : Treap.get st2.ticks j = none := by
          cases e2 : Treap.get st2.ticks j with
          | none => rfl
          | some v => exact absurd (by rw [hord2 j]; exact hn1) (c2.tkeys j (by rw [e2]; simp))
        simp only [chgOf, Treap.gut, t1, t2]
    have hdm2 : dirty m st2 = false := by
      apply dirty_false_of
      intro c _
      rw [hran2, hchg2 c]
      have := (hc.tick c).2
      have := htick2
      rw [h6] at this
      omega
    refine ⟨fun x => by rw [o3, hord2], fun j => by rw [c3', hchg2], fun j hj hjn => ?_, ?_, d3⟩
    · have hjm : j ≠ m := fun e => hjn (e ▸ List.mem_cons_self)
      have hjms : j ∉ ms := fun h => hjn (List.mem_cons_of_mem _ h)
      obtain ⟨l, el⟩ := hst2
      obtain ⟨a1, a2⟩ := rc3 j (by rw [el]; exact List.mem_append_right _ hj) hjms
      exact ⟨by rw [a1, hranj j hj hjm], by rw [a2, hcalm j hj hjm]⟩
    · by_cases hmm : m ∈ ms
      · exact d3 m hmm
      · obtain ⟨l, el⟩ := hst2
        obtain ⟨a1, a2⟩ := rc3 m (by rw [el]; exact List.mem_append_right _ hm.1) hmm
        rw [dirty_eq, a1, a2]
        have hc3 : (fun ce : CalleeEntry × Unit => decide (ranOf st2 m ≤ chgOf st3 ce.1.id)) =
            (fun ce => decide (ranOf st2 m ≤ chgOf st2 ce.1.id)) := by funext ce; rw [c3']
        rw [hc3, ← dirty_eq]; exact hdm2

theorem dirty_congr {m : Ident} {st st' : SkaState M R} (h1 : ranOf st' m = ranOf st m)
    (h2 : calleesOf st' m = calleesOf st m) (h3 : ∀ j, chgOf st' j = chgOf st j) : dirty m st' = dirty m st := by
  rw [dirty_eq, dirty_eq, h1, h2]
  have : (fun ce : CalleeEntry × Unit => decide (ranOf st m ≤ chgOf st' ce.1.id)) =
      (fun ce => decide (ranOf st m ≤ chgOf st ce.1.id)) := by funext ce; rw [h3]
  rw [this]

/-- **The member loop keeps the convergence invariant.** -/
theorem memberStep_ok2 {memoF : Memo M} {run : RunGo M R} {mem : MemGo M R} (hrun : RunP2 memoF run)
    (hmem : MemP2 memoF mem) : MemP2 memoF (memberStep run mem) := by
  intro index pass ms st r st' F ab0 rest id hc hs hidx hms hrest hcl e
  cases ms with
  | nil =>
    simp only [memberStep, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨F, fun _ h => h, hc, hrest⟩, GStepsR.refl _, Keep.refl' _ rfl rfl rfl,
      Frame.refl' rfl rfl rfl rfl rfl rfl hc.s, Nat.le_refl _, hcl,
      fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ h => by simp at h⟩⟩
  | cons m ms =>
    have hm := hms m List.mem_cons_self
    have hms' : ∀ m' ∈ ms, m' ∈ st.stk ∧ m' ∉ rest := fun m' h => hms m' (List.mem_cons_of_mem _ h)
    simp only [memberStep] at e
    split at e
    · rename_i hd
      obtain ⟨A, B, C, D, E, G, H⟩ := hmem index pass ms st r st' F ab0 rest id hc hs hidx hms' hrest hcl e
      refine ⟨A, B, C, D, E, G, fun h1 h2 h3 => ?_⟩
      obtain ⟨o1, o2, o3, o4⟩ := H h1 h2 h3
      refine ⟨o1, o2, fun j hj hjn => o3 j hj (fun h => hjn (List.mem_cons_of_mem _ h)), fun m' hm' => ?_⟩
      rcases List.mem_cons.mp hm' with rfl | hm'
      · by_cases hmm : m' ∈ ms
        · exact o4 m' hmm
        · obtain ⟨a1, a2⟩ := o3 m' hm.1 hmm
          rw [dirty_congr a1 a2 o2]; exact hd
      · exact o4 m' hm'
    · have fin : ∀ (st1 : SkaState M R), st1.g = st.g → st1.done = st.done → st1.order = st.order →
          st1.stk = st.stk → st1.next = st.next → st1.tick = st.tick → st1.ticks = st.ticks →
          ((Treap.get st.order m).bind fun o => (run m o st1).bind fun q =>
            if q.1.1 < index then some ((q.1.1, q.1.2.2), q.2) else
            (mem index pass ms q.2).map fun t => ((min q.1.1 t.1.1, q.1.2.2 || t.1.2), t.2)) = some (r, st') →
          (∃ F', (∀ e, F e → F' e) ∧ CInv memoF st' F' ∧ ∀ m ∈ rest, MemOK st' F' m index) ∧
          GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (· ∈ rest) st st' ∧ Frame (· ∈ rest) st st' ∧
          r.1 ≤ index ∧ (∀ x o, Treap.get st'.order x = some o → x ∉ rest → 1 ≤ ranOf st' x ∧ LowB st' x r.1) ∧
          (r.1 = index → r.2 = false → st'.stk = st.stk →
            (∀ x, Treap.get st'.order x = Treap.get st.order x) ∧ (∀ j, chgOf st' j = chgOf st j) ∧
            (∀ j ∈ st.stk, j ∉ m :: ms → ranOf st' j = ranOf st j ∧ calleesOf st' j = calleesOf st j) ∧
            ∀ m' ∈ m :: ms, dirty m' st' = false) := by
        intro st1 h1 h2 h3 h4 h5 h6 h7 e
        obtain ⟨A, B, C, D, E, G, H⟩ := member_tail2 hrun hmem hc hs hidx hm hms' hrest hcl h1 h2 h3 h4 h5 h6 h7 e
        refine ⟨A, B, C, D, E, G, fun a b c => ?_⟩
        obtain ⟨o1, o2, o3, o4, o5⟩ := H a b c
        exact ⟨o1, o2, o3, fun m' hm' => by
          rcases List.mem_cons.mp hm' with rfl | hm'
          · exact o4
          · exact o5 m' hm'⟩
      by_cases hp : pass > 1
      · simp only [hp, if_true] at e
        exact fin { st with stats := { st.stats with lateRuns := st.stats.lateRuns + 1 } }
          rfl rfl rfl rfl rfl rfl rfl e
      · simp only [hp, if_false] at e
        exact fin _ rfl rfl rfl rfl rfl rfl rfl e

/-! ## The pass loop -/

theorem Reach.mono {st : SkaState M R} {W W' : Ident → Prop} (hW : ∀ y, W y → W' y) {a b : Ident}
    (h : Reach st W a b) : Reach st W' a b := by
  induction h with
  | refl => exact Reach.refl
  | step _ hk hw ih => exact Reach.step ih hk (hW _ hw)

/-- The members below the root keep their answers across what keeps the
root and what is below it. -/
theorem memOK_keepRest {st st' : SkaState M R} {F F' : Entry → Prop} {ab0 rest : List Ident} {id : Ident}
    {index : Nat} (ho : OrdInv st) (hi : SInv st) (hs : st.stk = ab0 ++ id :: rest)
    (hidx : Treap.get st.order id = some index)
    (hk : Keep (id :: rest) (· ∈ id :: rest) st st') (hts : ∀ j ∈ id :: rest, Treap.get st'.ticks j = Treap.get st.ticks j)
    (hF : ∀ e, F e → F' e) {m : Ident} (hm : m ∈ rest) (h : MemOK st F m index) : MemOK st' F' m index := by
  obtain ⟨_, hdown⟩ := ordInv_split ho hs hidx
  have hmr : m ∈ id :: rest := List.mem_cons_of_mem _ hm
  intro d hd hr
  have hgm : Treap.get st'.g m = Treap.get st.g m := hk.2.2 m hmr
  have hran : ranOf st' m = ranOf st m := by simp only [ranOf, Treap.gut, hts m hmr]
  rw [hgm] at hd; rw [hran] at hr
  obtain ⟨P, L, hL, hrun, hP⟩ := h d hd hr
  refine ⟨P, L, hL, hrun, fun s f a hp => (hP s f a hp).mono (fun e he => ?_)⟩
  have hcal : calleesOf st' m = calleesOf st m := by simp only [calleesOf, gitG, Treap.gut, hgm]
  rcases he with ⟨he, hce⟩ | ⟨hce, ⟨o, hco, hlt⟩, htab⟩
  · exact Or.inl ⟨hF e he, by rw [hcal]; exact hce⟩
  · have hcs : (e.more, e.fol) ∈ id :: rest := by
      have hst : (e.more, e.fol) ∈ st.stk := (hi.ord_stk _).mp ⟨o, hco⟩
      rw [hs] at hst
      simp only [List.mem_append, List.mem_cons] at hst
      rcases hst with h1 | h1 | h1
      · exact absurd (Nat.lt_of_lt_of_le hlt hL) (Nat.not_lt.mpr ((ordInv_split ho hs hidx).1 _ (by simp [h1]) o hco))
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h1
    refine Or.inr ⟨by rw [hcal]; exact hce, ⟨o, by rw [hk.2.1 _ hcs]; exact hco, hlt⟩, fun hlt' => ?_⟩
    have hchg : chgOf st' (e.more, e.fol) = chgOf st (e.more, e.fol) := by
      simp only [chgOf, Treap.gut, hts _ hcs]
    rw [hchg, hran] at hlt'
    obtain ⟨dc, hdc, htc⟩ := htab hlt'
    exact ⟨dc, by rw [hk.2.2 _ hcs]; exact hdc, htc⟩

theorem mem_split_of {α : Type} {j id : α} {ab0 rest : List α} (h : j ∈ ab0 ++ [id]) : j ∈ ab0 ++ id :: rest := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ List.mem_cons_self

/-- `+pop` as a frame for what stays below the root. -/
theorem pop_frame {id : Ident} {st st' : SkaState M R} {ab0 rest : List Ident} (hi : SInv st)
    (hs : st.stk = ab0 ++ id :: rest) (h : pop id st = some st') : Frame (· ∈ rest) st st' := by
  have hnd : (ab0 ++ id :: rest).Nodup := hs ▸ hi.nodup
  have hin : ∀ j ∈ ab0 ++ [id], ∃ d, Treap.get st.g j = some d := fun j hj =>
    hi.mem_g (by rw [hs]; exact mem_split_of hj)
  obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := popGo_eff ab0 st st' rest hs hnd hin (by unfold pop at h; exact h)
  have hnotP : ∀ j, Treap.get st.order j = none → j ∉ ab0 ++ [id] := fun j hj hP => by
    obtain ⟨d, hd⟩ := hin j hP
    have : j ∈ st.stk := by rw [hs]; exact mem_split_of hP
    obtain ⟨o, ho⟩ := (hi.ord_stk j).mpr this
    rw [hj] at ho; cases ho
  have hnd2 : ((ab0 ++ [id]) ++ rest).Nodup := by simpa using hnd
  refine ⟨fun i d h1 h2 => ?_, fun j hj => ?_, by omega, by omega, fun x o hxo hx => ?_⟩
  · have hn := hnotP i h2
    exact ⟨by rw [a6, if_neg hn]; exact h1, by rw [a4, if_neg hn]; exact h2⟩
  · have hn : j ∉ ab0 ++ [id] := fun hP => (List.nodup_append.mp hnd2).2.2 j hP j hj rfl
    rw [a5, if_neg hn]
  · rw [a4] at hxo
    split at hxo
    · cases hxo
    · exact absurd hxo hx

/-- What the pass loop at the root `id` keeps and gives. -/
def PassP2 (memoF : Memo M) (pass : PassGo M R) : Prop :=
  ∀ id index p st low st' (F : Entry → Prop) (ab0 rest : List Ident),
    CInv memoF st F → st.stk = ab0 ++ id :: rest → Treap.get st.order id = some index →
    (∀ m ∈ rest, MemOK st F m index) → (MemoNoCallees memoF → RestBelow st rest index) →
    (∀ x o, Treap.get st.order x = some o → x ∉ rest → 1 ≤ ranOf st x ∧ LowB st x index) →
    pass id index p st = some (low, st') →
    (∃ F', (∀ e, F e → F' e) ∧ CInv memoF st' F') ∧
    GStepsR (gCore st.g) (gCore st'.g) ∧ Keep rest (· ∈ rest) st st' ∧ Frame (· ∈ rest) st st' ∧
    (∀ x o, Treap.get st'.order x = some o → x ∉ rest → 1 ≤ ranOf st' x ∧ LowB st' x low) ∧
    (∃ d, Treap.get st'.g id = some d) ∧ (∀ o, Treap.get st'.order id = some o → low ≤ o) ∧
    (∀ x o, Treap.get st'.order x = some o → x ∉ rest → low < index)

theorem Frame.trans2 {bt bt' : Ident → Prop} {st1 st2 st3 : SkaState M R} (h1 : Frame bt st1 st2)
    (h2 : Frame bt' st2 st3) (hb : ∀ j, bt j → bt' j) : Frame bt st1 st3 where
  fin := fun i d a b => by
    obtain ⟨a', b'⟩ := h1.fin i d a b
    exact h2.fin i d a' b'
  ticks := fun j hj => (h2.ticks j (hb j hj)).trans (h1.ticks j hj)
  next := Nat.le_trans h1.next h2.next
  tick := Nat.le_trans h1.tick h2.tick
  newOrd := fun x o h hx => by
    by_cases h2o : Treap.get st2.order x = some o
    · exact h1.newOrd x o h2o hx
    · exact Nat.le_trans h1.next (h2.newOrd x o h h2o)

theorem Frame.weaken {bt bt' : Ident → Prop} {st st' : SkaState M R} (h : Frame bt st st') (hb : ∀ j, bt' j → bt j) :
    Frame bt' st st' := ⟨h.fin, fun j hj => h.ticks j (hb j hj), h.next, h.tick, h.newOrd⟩

/-- A path in `st'` through numbered identities whose graph entries are the
same in `st` is a path in `st`. -/
theorem Reach.back {st st' : SkaState M R} {W W' : Ident → Prop} {a b : Ident}
    (ha : Treap.get st'.order a ≠ none) (hWo : ∀ y, W y → Treap.get st'.order y ≠ none)
    (hg : ∀ y, Treap.get st'.order y ≠ none → Treap.get st'.g y = Treap.get st.g y)
    (hW : ∀ y, W y → W' y) (h : Reach st' W a b) : Reach st W' a b := by
  induction h with
  | refl => exact Reach.refl
  | @step b c hb hk hw ih =>
    have ho : Treap.get st'.order b ≠ none := by
      rcases reach_cases hb with rfl | h
      · exact ha
      · exact hWo _ h
    have e := hg b ho
    have hkk : kids st' b = kids st b := by simp only [kids, gitG, Treap.gut, e]
    rw [hkk] at hk
    exact Reach.step ih hk (hW _ hw)

/-- **The pass loop keeps the convergence invariant.** -/
theorem passStep_ok2 {memoF : Memo M} {n : Nat} {mem : MemGo M R} {pass : PassGo M R}
    (hmem : MemP2 memoF mem) (hpass : PassP2 memoF pass) : PassP2 memoF (passStep n mem pass) := by
  intro id index p st low st' F ab0 rest hc hs hidx hrest hrb hcl e
  unfold passStep at e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨ab, hab, members, hsw, e⟩ := e
  obtain ⟨ab0', rest', rfl, hs', _⟩ := above_eq hab
  obtain ⟨rfl, rfl⟩ := nodup_split_unique (hs ▸ hc.s.nodup) (hs.symm.trans hs')
  have hnd2 : ((ab0 ++ [id]) ++ rest).Nodup := by simpa using (hs ▸ hc.s.nodup)
  have hmembers : ∀ m ∈ members, m ∈ st.stk ∧ m ∉ rest := by
    intro m hm
    have hm' : m ∈ ab0 ++ [id] := by
      rcases sweep_mem hsw m hm with rfl | h
      · simp
      · exact (Treap.has_silt _ _).mp h
    exact ⟨by rw [hs]; exact mem_split_of hm', fun hr => (List.nodup_append.mp hnd2).2.2 m hm' m hr rfl⟩
  obtain ⟨⟨r1, st2⟩, hml, e⟩ := e
  obtain ⟨⟨F2, hF2, c2, hrest2⟩, s2, k2, fr2, hlow2, hcl2, hstab2⟩ :=
    hmem index p members ({ st with stats := { st.stats with passes := st.stats.passes + 1 } } : SkaState M R)
      r1 st2 F ab0 rest id (hc.congr rfl rfl rfl rfl rfl rfl rfl) hs hidx hmembers
      (fun m hm => memOK_congr rfl rfl rfl (hrest m hm)) hcl hml
  have fr2' : Frame (· ∈ rest) st st2 := ⟨fr2.fin, fr2.ticks, fr2.next, fr2.tick, fr2.newOrd⟩
  have k2' : Keep rest (· ∈ rest) st st2 :=
    (Keep.weaken (bo' := rest) k2 ⟨ab0 ++ [id], by rw [hs]; simp⟩ (fun j hj => hj) : _)
  have hidx2 : Treap.get st2.order id = some index := by
    rw [k2.2.1 id (by rw [hs]; simp)]; exact hidx
  have hst2 : ∃ l, st2.stk = (l ++ ab0) ++ id :: rest := by
    obtain ⟨l, el⟩ := k2.1; exact ⟨l, by rw [el]; show l ++ st.stk = _; rw [hs]; simp⟩
  obtain ⟨l2, el2⟩ := hst2
  simp only at e
  split at e
  · -- the pass reached below the root
    rename_i hne0
    have hne : r1.1 ≠ index := by simpa using hne0
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨⟨F2, hF2, c2⟩, s2, k2', fr2', hcl2, ?_, fun o ho => ?_, fun _ _ _ _ => ?_⟩
    · obtain ⟨d, hd⟩ := c2.s.ord_g id index hidx2; exact ⟨d, hd⟩
    · rw [hidx2] at ho; cases ho; exact hlow2
    · omega
  · rename_i hidxr
    have hr1 : r1.1 = index := by simpa using hidxr
    have hsub : ∀ m ∈ rest, m ∈ st.stk := fun m hm => by rw [hs]; simp [hm]
    have hrb2 : MemoNoCallees memoF → RestBelow st2 rest index := fun hm =>
      restBelow_keep hc.s (hc.clo hm).1 (hrb hm) hsub (fun m hm' => k2.2.2 m hm')
        (fun c hc' => k2.2.1 c (hsub c hc')) fr2' (up_of_split hc.ord hs hidx)
    have hcl2' : ∀ x o, Treap.get st2.order x = some o → x ∉ rest → 1 ≤ ranOf st2 x ∧ LowB st2 x index := by
      intro x o hxo hx; rw [← hr1]; exact hcl2 x o hxo hx
    split at e
    · -- no entry changed and no function found: `passEnd`
      unfold passEnd at e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨ab2, hab2, ms2, hsw2, e⟩ := e
      obtain ⟨ab0', rest', rfl, hs2', _⟩ := above_eq hab2
      obtain ⟨rfl, rfl⟩ := nodup_split_unique (el2 ▸ c2.s.nodup) (el2.symm.trans hs2')
      split at e
      · -- a reached member is dirty: the next pass, with nothing dropped
        obtain ⟨⟨F4, hF4, c4⟩, s4, k4, fr4, hcl4, hid4, hlo4, hlt4⟩ :=
          hpass id index (p + 1) st2 low st' F2 (l2 ++ ab0) rest c2 el2 hidx2 hrest2 hrb2 hcl2' e
        exact ⟨⟨F4, fun e he => hF4 e (hF2 e he), c4⟩, gStepsR_trans s2 s4, k2'.trans k4,
          fr2'.trans2 fr4 (fun j hj => hj), hcl4, hid4, hlo4, hlt4⟩
      · -- every reached member is clean: `+cull`, then `+pop`
        rename_i hclean
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨st3, hcu, st4, hpop, e⟩ := e
        cases e
        obtain ⟨c3, s3, k3, fr3, hsurv3, hreach3⟩ := cull_ok2 c2 el2 hidx2 hrest2 hrb2 hcu
        have hrest3 : ∀ m ∈ rest, MemOK st3 F2 m index := fun m hm =>
          memOK_keepRest c2.ord c2.s el2 hidx2 k3 fr3.ticks (fun _ h => h) hm (hrest2 m hm)
        obtain ⟨l3, el3⟩ := k3.1
        have hidx3 : Treap.get st3.order id = some index := by rw [k3.2.1 id List.mem_cons_self]; exact hidx2
        have hsv : ∀ x, Treap.get st3.order x ≠ none → ranOf st3 x = ranOf st2 x ∧
            calleesOf st3 x = calleesOf st2 x ∧ chgOf st3 x = chgOf st2 x ∧
            Treap.get st3.order x = Treap.get st2.order x :=
          fun x hx => by
            obtain ⟨a, b, c⟩ := hsurv3 x hx
            exact ⟨by simp only [ranOf, Treap.gut, b], by simp only [calleesOf, gitG, Treap.gut, a],
              by simp only [chgOf, Treap.gut, b], c⟩
        have hcl3 : ∀ x o, Treap.get st3.order x = some o → x ∉ rest → 1 ≤ ranOf st3 x ∧ LowB st3 x index := by
          intro x o hxo hx
          obtain ⟨a, b, _, d⟩ := hsv x (by rw [hxo]; simp)
          obtain ⟨h1, h2⟩ := hcl2' x o (by rw [← d]; exact hxo) hx
          refine ⟨by rw [a]; exact h1, fun c hce oc hco => ?_⟩
          rw [b] at hce
          obtain ⟨_, _, _, dc⟩ := hsv c (by rw [hco]; simp)
          exact h2 c hce oc (by rw [← dc]; exact hco)
        have k23 : Keep rest (· ∈ rest) st st3 :=
          k2'.trans (k3.weaken ⟨[id], rfl⟩ (fun j hj => List.mem_cons_of_mem _ hj))
        have fr23 : Frame (· ∈ rest) st st3 :=
          fr2'.trans2 (fr3.weaken (fun j hj => List.mem_cons_of_mem _ hj)) (fun j hj => hj)
        -- a survivor of the cull is reached in `st2`, so the end sweep lists it
        have hW2 : ∀ y, (Treap.get st3.order y ≠ none ∧ y ∉ rest) →
            Treap.has (Treap.silt ((l2 ++ ab0) ++ [id]) : M Ident Unit) y = true := by
          intro y ⟨hy1, hy2⟩
          obtain ⟨oy, hoy⟩ := Option.ne_none_iff_exists'.mp hy1
          have hoy2 : Treap.get st2.order y = some oy := by rw [← (hsv y hy1).2.2.2]; exact hoy
          have hys : y ∈ st2.stk := (c2.s.ord_stk y).mp ⟨oy, hoy2⟩
          rw [el2] at hys
          refine (Treap.has_silt _ _).mpr ?_
          rcases List.mem_append.mp hys with h | h
          · exact List.mem_append_left _ h
          · rcases List.mem_cons.mp h with h | h
            · exact List.mem_append_right _ (List.mem_singleton.mpr h)
            · exact absurd h hy2
        have hclean' : ∀ x ∈ ms2, dirty x st2 = false := by
          intro x hx
          cases hd : dirty x st2
          · rfl
          · exact absurd (List.any_eq_true.mpr ⟨x, hx, hd⟩) hclean
        have hnd3 : ((l3 ++ [id]) ++ rest).Nodup := by
          have := c3.s.nodup; rw [el3] at this; simpa using this
        have hready : ∀ x ∈ l3 ++ [id], 1 ≤ ranOf st3 x ∧ ∀ c, InCallees (calleesOf st3 x) c → ∀ o,
            Treap.get st3.order c = some o → chgOf st3 c < ranOf st3 x ∧ index ≤ o := by
          intro x hx
          have hxs : x ∈ st3.stk := by rw [el3]; exact mem_split_of hx
          have hxr : x ∉ rest := fun hr => (List.nodup_append.mp hnd3).2.2 x hx x hr rfl
          obtain ⟨ox, hox⟩ := (c3.s.ord_stk x).mpr hxs
          obtain ⟨h1, h2⟩ := hcl3 x ox hox hxr
          obtain ⟨a, b, _, _⟩ := hsv x (by rw [hox]; simp)
          have hr2 : Reach st2 (fun y => Treap.has (Treap.silt ((l2 ++ ab0) ++ [id]) : M Ident Unit) y = true)
              id x :=
            Reach.back (by rw [hidx3]; simp) (fun y hy => hy.1) (fun y hy => (hsurv3 y hy).1) hW2
              (hreach3 x ox hox hxr)
          have hnd := not_dirty (hclean' x (sweep_reach hsw2 hr2))
          refine ⟨h1, fun c hce o hco => ⟨?_, h2 c hce o hco⟩⟩
          obtain ⟨_, _, cc, _⟩ := hsv c (by rw [hco]; simp)
          rw [cc, a]
          rw [b] at hce
          exact hnd c hce
        obtain ⟨F3, hF3, c4⟩ := pop_frozen c3 el3 hidx3 hrest3 hready hpop
        obtain ⟨a1, _, _, a4, _, a6, _⟩ := popGo_eff l3 st3 _ rest el3 (by rw [← el3]; exact c3.s.nodup)
          (fun j hj => c3.s.mem_g (by rw [el3]; exact mem_split_of hj)) (by unfold pop at hpop; exact hpop)
        obtain ⟨_, s4, k4⟩ := pop_ok c3.s hpop el3
        refine ⟨⟨F3, fun e he => hF3 e (hF2 e he), c4⟩, gStepsR_trans s2 (gStepsR_trans s3 s4), k23.trans k4,
          fr23.trans2 (pop_frame c3.s el3 hpop) (fun j hj => hj), fun x o hxo hx => ?_, ?_,
          fun o ho => ?_, fun x o hxo hx => ?_⟩
        · exfalso
          have hxs := (c4.s.ord_stk x).mp ⟨o, hxo⟩
          rw [a1] at hxs; exact hx hxs
        · obtain ⟨d, hd⟩ := c3.s.mem_g (by rw [el3]; exact List.mem_append_right _ List.mem_cons_self)
          rw [a6, if_pos (List.mem_append_right _ (List.mem_singleton.mpr rfl)), hd]; exact ⟨_, rfl⟩
        · rw [a4, if_pos (List.mem_append_right _ (List.mem_singleton.mpr rfl))] at ho; cases ho
        · exfalso
          have hxs := (c4.s.ord_stk x).mp ⟨o, hxo⟩
          rw [a1] at hxs; exact hx hxs
    · -- an entry changed or a function was found: the next pass, with nothing dropped
      obtain ⟨⟨F4, hF4, c4⟩, s4, k4, fr4, hcl4, hid4, hlo4, hlt4⟩ :=
        hpass id index (p + 1) st2 low st' F2 (l2 ++ ab0) rest c2 el2 hidx2 hrest2 hrb2 hcl2' e
      exact ⟨⟨F4, fun e he => hF4 e (hF2 e he), c4⟩, gStepsR_trans s2 s4, k2'.trans k4,
        fr2'.trans2 fr4 (fun j hj => hj), hcl4, hid4, hlo4, hlt4⟩

end Ana
end SkaModel
end Formalization
