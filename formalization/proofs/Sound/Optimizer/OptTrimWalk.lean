import proofs.Sound.Optimizer.OptTrim

/-!
# The walk of `+trim-trace-hints`

**`trimWalk_ok`**: where the walk returns a state on a `topo` with `TopoOK`, the state has `TrimOK`: every
reachable block was walked with a stack (block `0` has one at the start, and a block that a walked block jumps to
has one from that jump on, which is before its own turn in `topo`), and what the walk made sure of at a block
(`BlockOK`, at the state behind the block: `trimStep_spec`) stays as the walk goes on (`BlockOK.mono`: the stacks
and the frames that stay only grow, and `ends` changes only at the sites of the block that is walked).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

theorem idxOf_cons_ne' {a b : Nat} {l : List Nat} (h : a ≠ b) : (a :: l).idxOf b = l.idxOf b + 1 := by
  rw [List.idxOf_cons]; have : (a == b) = false := by simpa using h
  rw [this]; rfl

theorem idxOf_pre {pre l : List Nat} {o : Nat} (ho : o ∉ pre) : (pre ++ o :: l).idxOf o = pre.length := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have hne : a ≠ o := fun e => ho (e ▸ List.mem_cons_self)
    have ho' : o ∉ pre := fun h => ho (List.mem_cons_of_mem _ h)
    rw [List.cons_append, idxOf_cons_ne' hne, ih ho']
    rfl

theorem mem_pre_of_idx {pre l : List Nat} {p : Nat} (hp : (pre ++ l).idxOf p < pre.length) : p ∈ pre := by
  induction pre with
  | nil => simp at hp
  | cons a pre ih =>
    by_cases e : a = p
    · subst e; exact List.mem_cons_self
    · rw [List.cons_append, idxOf_cons_ne' e] at hp
      exact List.mem_cons_of_mem _ (ih (by simp at hp; omega))

/-- **A reachable predecessor of the next label was walked.** -/
theorem mem_pre_of_jump {bl : Map Blob} {pre l : List Nat} {o p : Nat} {b : Blob} {j : Jmp}
    (ht : TopoOK bl (pre ++ o :: l)) (hp : Reach bl p) (hb : HoonMap.get bl p = some b) (hj : j ∈ getJmps b.fin)
    (he : j.there = o) : p ∈ pre := by
  obtain ⟨hnd, -, -, hr, hf⟩ := ht
  have hpm := hr p hp
  have hl : (pre ++ o :: l).idxOf p < (pre ++ o :: l).length := List.idxOf_lt_length_of_mem hpm
  have hx : (pre ++ o :: l)[(pre ++ o :: l).idxOf p]? = some p := by
    rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
  obtain ⟨k, hk, hk'⟩ := hf _ p b j hx hb hj
  obtain ⟨hkl, hkv⟩ := List.getElem?_eq_some_iff.mp hk'
  have hko : (pre ++ o :: l).idxOf j.there = k := by rw [← hkv, hnd.idxOf_getElem k hkl]
  rw [he] at hko
  have hop : o ∉ pre := fun h => by
    have := (List.nodup_append.mp hnd).2.2 o h o List.mem_cons_self
    exact this rfl
  rw [idxOf_pre hop] at hko
  exact mem_pre_of_idx (l := o :: l) (by omega)

/-! ## One body -/

theorem OpOK.congr {keep keep' : Keep} {ends ends' : Ends} {s : Site} {gm : List Site} {op : Pole}
    (hk : ∀ e, keep e = true → keep' e = true) (he : ends' s = ends s) (h : OpOK keep ends s gm op) :
    OpOK keep' ends' s gm op := by
  unfold OpOK at h ⊢
  cases hop : trimKind op with
  | push stay => rw [hop] at h; exact fun hs => hk _ (h hs)
  | pop => rw [hop] at h; rw [he]; exact h
  | quiet => trivial
  | loud => rw [hop] at h; exact fun e hm => hk _ (h e hm)

/-- **The loop over a body**: the stack is the one of `stkBody`, the frames that stay only grow, `ends` changes
only at the places of this body from `i` on, and every op has `OpOK` at the values the loop returns. -/
theorem trimBody_spec (o : Nat) : ∀ (body : List Pole) (i : Nat) (g : List Site) (keep : Keep) (ends : Ends)
    (g' : List Site) (keep' : Keep) (ends' : Ends), trimBody o i body g keep ends = some (g', keep', ends') →
    stkBody o i body g = some g' ∧ (∀ e, keep e = true → keep' e = true) ∧
    (∀ s : Site, s.1 ≠ o ∨ s.2 < i → ends' s = ends s) ∧
    ∀ pre op rest gm, body = pre ++ op :: rest → stkBody o i pre g = some gm →
      OpOK keep' ends' (o, i + pre.length) gm op
  | [], i, g, keep, ends, g', keep', ends', h => by
    simp only [trimBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => h, fun _ _ => rfl, fun pre op rest gm hb _ => by simp at hb⟩
  | op :: body, i, g, keep, ends, g', keep', ends', h => by
    -- the facts of the rest, behind the head `op` whose own fact is `h0`
    have fin : ∀ (g1 : List Site) (keep1 : Keep) (ends1 : Ends),
        trimBody o (i + 1) body g1 keep1 ends1 = some (g', keep', ends') →
        stkOp (o, i) g (trimKind op) = some g1 → (∀ e, keep e = true → keep1 e = true) →
        (∀ s : Site, s.1 ≠ o ∨ s.2 < i → ends1 s = ends s) →
        ((∀ e, keep1 e = true → keep' e = true) → ends' (o, i) = ends1 (o, i) → OpOK keep' ends' (o, i) g op) →
        stkBody o i (op :: body) g = some g' ∧ (∀ e, keep e = true → keep' e = true) ∧
        (∀ s : Site, s.1 ≠ o ∨ s.2 < i → ends' s = ends s) ∧
        ∀ pre op' rest gm, op :: body = pre ++ op' :: rest → stkBody o i pre g = some gm →
          OpOK keep' ends' (o, i + pre.length) gm op' := by
      intro g1 keep1 ends1 h1 hst hk1 he1 h0
      obtain ⟨a1, a2, a3, a4⟩ := trimBody_spec o body (i + 1) g1 keep1 ends1 g' keep' ends' h1
      refine ⟨by simp only [stkBody, hst, Option.bind_some, a1], fun e he => a2 e (hk1 e he),
        fun s hs => (a3 s (hs.imp id fun h => Nat.lt_succ_of_lt h)).trans (he1 s hs), ?_⟩
      intro pre op' rest gm hb hg
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only [stkBody, Option.some.injEq] at hg
        subst hg
        exact h0 a2 (a3 (o, i) (Or.inr (Nat.lt_succ_self i)))
      | cons p0 pre =>
        simp only [List.cons_append, List.cons.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only [stkBody, hst, Option.bind_some] at hg
        have := a4 pre op' rest gm rfl hg
        rw [show i + (op :: pre).length = i + 1 + pre.length by simp only [List.length_cons]; omega]
        exact this
    unfold trimBody at h
    cases hop : trimKind op with
    | push stay =>
      rw [hop] at h
      refine fin _ _ _ h (by rw [hop]; rfl) (fun e he => ?_) (fun _ _ => rfl) (fun hk _ => ?_)
      · cases stay with
        | true => simp only [ite_true, Keep.put, he, Bool.true_or]
        | false => exact he
      · unfold OpOK; rw [hop]
        intro hs
        subst hs
        exact hk _ (by simp only [ite_true, Keep.put, decide_true, Bool.or_true])
    | pop =>
      rw [hop] at h
      cases g with
      | nil => cases h
      | cons s g1 =>
        refine fin _ _ _ h (by rw [hop]; rfl) (fun _ he => he) (fun s' hs' => ?_) (fun _ he => ?_)
        · have hne : s' ≠ (o, i) := by
            rintro rfl
            rcases hs' with h | h
            · exact h rfl
            · exact Nat.lt_irrefl _ h
          simp only [Ends.put, hne, ite_false]
        · unfold OpOK; rw [hop]
          exact ⟨s, g1, rfl, by rw [he]; simp only [Ends.put, ite_true]⟩
    | quiet =>
      rw [hop] at h
      exact fin _ _ _ h (by rw [hop]; rfl) (fun _ he => he) (fun _ _ => rfl)
        (fun _ _ => by unfold OpOK; rw [hop]; trivial)
    | loud =>
      rw [hop] at h
      refine fin _ _ _ h (by rw [hop]; rfl) (fun e he => by simp only [Keep.gas, he, Bool.true_or])
        (fun _ _ => rfl) (fun hk _ => ?_)
      unfold OpOK; rw [hop]
      exact fun e he => hk _ (by simp only [Keep.gas, he, decide_true, Bool.or_true])

/-! ## The jumps -/

theorem keepDiff_mono : ∀ (a c : List Site) (keep : Keep) (e : Site), keep e = true → keepDiff a c keep e = true
  | [], _, _, _, h => by simpa only [keepDiff] using h
  | _ :: _, [], _, _, h => by simpa only [keepDiff] using h
  | a :: as, c :: cs, keep, e, h => by
    simp only [keepDiff]
    refine keepDiff_mono as cs _ e ?_
    split
    · exact h
    · simp only [Keep.put, h, Bool.true_or]

theorem keepDiff_same : ∀ (a c : List Site) (keep : Keep), a.length = c.length → SameKept (keepDiff a c keep) a c
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, c :: cs, keep, h => by
    simp only [keepDiff]
    refine ⟨?_, keepDiff_same as cs _ (by simpa using h)⟩
    by_cases e : a = c
    · exact Or.inl e
    · refine Or.inr ⟨keepDiff_mono as cs _ a ?_, keepDiff_mono as cs _ c ?_⟩ <;>
        simp only [e, ite_false, Keep.put, decide_true, Bool.or_true, Bool.true_or]

/-- **The loop over the jumps**: the stacks and the frames that stay only grow, and every target has a stack that
agrees with the stack at the end up to sites that stay. -/
theorem trimJumps_spec (g : List Site) : ∀ (js : List Jmp) (stk : Map (List Site)) (keep : Keep)
    (stk' : Map (List Site)) (keep' : Keep), trimJumps g js stk keep = some (stk', keep') →
    (∀ o x, HoonMap.get stk o = some x → HoonMap.get stk' o = some x) ∧ (∀ e, keep e = true → keep' e = true) ∧
    ∀ j ∈ js, ∃ had, HoonMap.get stk' j.there = some had ∧ SameKept keep' had g
  | [], stk, keep, stk', keep', h => by
    simp only [trimJumps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ h => h, fun _ h => h, fun j hj => absurd hj List.not_mem_nil⟩
  | j :: js, stk, keep, stk', keep', h => by
    unfold trimJumps at h
    cases hg : HoonMap.get stk j.there with
    | none =>
      rw [hg] at h
      obtain ⟨a1, a2, a3⟩ := trimJumps_spec g js _ keep stk' keep' h
      have hput : ∀ o x, HoonMap.get stk o = some x → HoonMap.get (HoonMap.put stk j.there g) o = some x := by
        intro o x hx
        rw [HoonMap.get_put]
        by_cases e : o = j.there
        · rw [e, hg] at hx; cases hx
        · rw [ite_eq_right e]; exact hx
      refine ⟨fun o x hx => a1 o x (hput o x hx), a2, fun j' hj' => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact ⟨g, a1 _ _ (by rw [HoonMap.get_put, ite_eq_left rfl]), SameKept.refl _ g⟩
      · exact a3 j' hj'
    | some had =>
      rw [hg] at h
      simp only at h
      by_cases hl : had.length = g.length
      · rw [ite_eq_left hl] at h
        obtain ⟨a1, a2, a3⟩ := trimJumps_spec g js stk _ stk' keep' h
        refine ⟨a1, fun e he => a2 e (keepDiff_mono had g keep e he), fun j' hj' => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact ⟨had, a1 _ _ hg, (keepDiff_same had g keep hl).mono a2⟩
        · exact a3 j' hj'
      · rw [ite_eq_right hl] at h; cases h

/-! ## One label -/

theorem BlockOK.mono {s s' : TSt Map} {o : Nat} {b : Blob}
    (hstk : ∀ x g, HoonMap.get s.stk x = some g → HoonMap.get s'.stk x = some g)
    (hk : ∀ e, s.keep e = true → s'.keep e = true) (he : ∀ e : Site, e.1 = o → s'.ends e = s.ends e)
    (h : BlockOK s o b) : BlockOK s' o b := by
  obtain ⟨top, g, h1, h2, h3, h4, h5⟩ := h
  refine ⟨top, g, hstk _ _ h1, h2, fun pre op rest gm hb hg => (h3 pre op rest gm hb hg).congr hk (he _ rfl),
    fun hq e hm => hk _ (h4 hq e hm), fun j hj => ?_⟩
  obtain ⟨had, hh, hs⟩ := h5 j hj
  exact ⟨had, hstk _ _ hh, hs.mono hk⟩

/-- **One label of the walk**: the stacks and the frames that stay only grow, `ends` changes only at the sites of
the label, and a label that had a stack has `BlockOK` at the state behind it. -/
theorem trimStep_spec {bl : Map Blob} {o : Nat} {s s' : TSt Map} (h : trimStep bl o s = some (some s')) :
    (∀ x g, HoonMap.get s.stk x = some g → HoonMap.get s'.stk x = some g) ∧
    (∀ e, s.keep e = true → s'.keep e = true) ∧ (∀ e : Site, e.1 ≠ o → s'.ends e = s.ends e) ∧
    ((HoonMap.get s.stk o).isSome → ∀ b, HoonMap.get bl o = some b → BlockOK s' o b) := by
  unfold trimStep at h
  cases hs : HoonMap.get s.stk o with
  | none =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ h => h, fun _ h => h, fun _ _ => rfl, fun h => by cases h⟩
  | some top =>
    rw [hs] at h
    simp only at h
    cases hb : HoonMap.get bl o with
    | none => rw [hb] at h; cases h
    | some b0 =>
      rw [hb] at h
      simp only [Option.bind_some] at h
      cases hbd : trimBody o 0 b0.body top s.keep s.ends with
      | none => rw [hbd] at h; cases h
      | some r =>
        obtain ⟨g, keep1, ends1⟩ := r
        rw [hbd] at h
        simp only at h
        obtain ⟨b1, b2, b3, b4⟩ := trimBody_spec o b0.body 0 top s.keep s.ends g keep1 ends1 hbd
        cases hj : trimJumps g (getJmps b0.fin) s.stk (if finQuiet b0.fin then keep1 else keep1.gas g) with
        | none => rw [hj] at h; cases h
        | some r2 =>
          obtain ⟨stk2, keep2⟩ := r2
          rw [hj] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨c1, c2, c3⟩ := trimJumps_spec g _ _ _ _ _ hj
          have hk12 : ∀ e, keep1 e = true → keep2 e = true := by
            intro e he
            refine c2 e ?_
            split
            · exact he
            · simp only [Keep.gas, he, Bool.true_or]
          refine ⟨c1, fun e he => hk12 e (b2 e he), fun e he => b3 e (Or.inl he), fun _ b hb' => ?_⟩
          cases hb'
          refine ⟨top, g, c1 _ _ hs, b1, fun pre op rest gm hbody hg => ?_, fun hq e hm => ?_, c3⟩
          · have := b4 pre op rest gm hbody hg
            rw [Nat.zero_add] at this
            exact this.congr hk12 rfl
          · refine c2 e ?_
            rw [hq]
            simp only [Bool.false_eq_true, ite_false, Keep.gas, hm, decide_true, Bool.or_true]

/-! ## The walk -/

theorem trimWalk_append (bl : Map Blob) : ∀ (l1 l2 : List Nat) (s : TSt Map),
    trimWalk bl (l1 ++ l2) s = stepThen (trimWalk bl l1 s) (trimWalk bl l2)
  | [], _, _ => rfl
  | o :: l1, l2, s => by
    simp only [List.cons_append, trimWalk]
    rcases trimStep bl o s with _ | _ | s1
    · rfl
    · rfl
    · exact trimWalk_append bl l1 l2 s1

/-- Along the walk the stacks and the frames that stay only grow, and `ends` changes only at the sites of the
labels walked. -/
theorem trimWalk_mono {bl : Map Blob} : ∀ (l : List Nat) (s s' : TSt Map), trimWalk bl l s = some (some s') →
    (∀ x g, HoonMap.get s.stk x = some g → HoonMap.get s'.stk x = some g) ∧
    (∀ e, s.keep e = true → s'.keep e = true) ∧ ∀ e : Site, e.1 ∉ l → s'.ends e = s.ends e
  | [], s, s', h => by
    simp only [trimWalk, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ h => h, fun _ h => h, fun _ _ => rfl⟩
  | o :: l, s, s', h => by
    simp only [trimWalk] at h
    obtain ⟨s1, h1, h2⟩ := stepThen_eq_some.mp h
    obtain ⟨a1, a2, a3, -⟩ := trimStep_spec h1
    obtain ⟨b1, b2, b3⟩ := trimWalk_mono l s1 s' h2
    exact ⟨fun x g hx => b1 x g (a1 x g hx), fun e he => b2 e (a2 e he), fun e he =>
      (b3 e fun hm => he (List.mem_cons_of_mem _ hm)).trans (a3 e fun hm => he (hm ▸ List.mem_cons_self))⟩

/-- The walk at a label in the middle of its list. -/
theorem trimWalk_split {bl : Map Blob} {pre post : List Nat} {o : Nat} {s0 s : TSt Map}
    (h : trimWalk bl (pre ++ o :: post) s0 = some (some s)) :
    ∃ s1 s2, trimWalk bl pre s0 = some (some s1) ∧ trimStep bl o s1 = some (some s2) ∧
      trimWalk bl post s2 = some (some s) := by
  rw [trimWalk_append] at h
  obtain ⟨s1, h1, h2⟩ := stepThen_eq_some.mp h
  simp only [trimWalk] at h2
  obtain ⟨s2, h3, h4⟩ := stepThen_eq_some.mp h2
  exact ⟨s1, s2, h1, h3, h4⟩

/-- **The walk makes `TrimOK`**, on a `topo` with `TopoOK`. -/
theorem trimWalk_ok {bl : Map Blob} {topo : List Nat} {s : TSt Map} (ht : TopoOK bl topo)
    (h : trimWalk bl topo trimInit = some (some s)) : TrimOK bl s := by
  obtain ⟨hnd, hhd, -, hr, hf⟩ := ht
  -- a label walked with a stack
  have vis : ∀ o, Reach bl o → ∃ pre post s1, topo = pre ++ o :: post ∧
      trimWalk bl pre trimInit = some (some s1) ∧ (HoonMap.get s1.stk o).isSome := by
    intro o ho
    induction ho with
    | zero =>
      cases topo with
      | nil => cases hhd
      | cons a post =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact ⟨[], post, trimInit, rfl, rfl, by simp [trimInit, HoonMap.get_put]⟩
    | @jump o b j _ hb hj ih =>
      obtain ⟨pre, post, s1, e, hw, hs⟩ := ih
      subst e
      obtain ⟨s1', s2, hw1, hstep, hw2⟩ := trimWalk_split h
      rw [hw] at hw1
      cases hw1
      obtain ⟨-, -, -, hok⟩ := trimStep_spec hstep
      obtain ⟨top0, g0, _, _, _, _, hjm⟩ := hok hs b hb
      obtain ⟨had, hhad, -⟩ := hjm j hj
      -- the target is behind `o` in `topo`
      have hi : (pre ++ o :: post)[pre.length]? = some o := by simp
      obtain ⟨k, hk, hk'⟩ := hf _ o b j hi hb hj
      have hk2 : post[k - pre.length - 1]? = some j.there := by
        rw [List.getElem?_append_right (by omega)] at hk'
        rw [show k - pre.length = (k - pre.length - 1) + 1 by omega, List.getElem?_cons_succ] at hk'
        exact hk'
      obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp hk2
      have hpost : post = post.take (k - pre.length - 1) ++ j.there :: post.drop (k - pre.length - 1 + 1) := by
        rw [← hv, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      rw [hpost] at hw2
      rw [trimWalk_append] at hw2
      obtain ⟨s3, hw3, -⟩ := stepThen_eq_some.mp hw2
      refine ⟨pre ++ o :: post.take (k - pre.length - 1), post.drop (k - pre.length - 1 + 1), s3, ?_, ?_, ?_⟩
      · rw [List.append_assoc, List.cons_append, ← hpost]
      · rw [trimWalk_append, hw]
        simp only [stepThen, trimWalk, hstep]
        exact hw3
      · rw [(trimWalk_mono _ _ _ hw3).1 _ _ hhad]; rfl
  refine ⟨(trimWalk_mono _ _ _ h).1 0 [] (by simp [trimInit, HoonMap.get_put]), fun o b ho hb => ?_⟩
  obtain ⟨pre, post, s1, e, hw, hs⟩ := vis o ho
  subst e
  obtain ⟨s1', s2, hw1, hstep, hw2⟩ := trimWalk_split h
  rw [hw] at hw1
  cases hw1
  obtain ⟨-, -, -, hok⟩ := trimStep_spec hstep
  have hop : o ∉ post := fun hm => by
    have h1 := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp h1).1 hm
  obtain ⟨m1, m2, m3⟩ := trimWalk_mono _ _ _ hw2
  exact (hok hs b hb).mono m1 m2 fun e he => m3 e (he ▸ hop)

end Opt
end SkaModel
end Formalization
