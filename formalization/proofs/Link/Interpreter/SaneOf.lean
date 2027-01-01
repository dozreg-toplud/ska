import proofs.Link.Interpreter.EvalSane
import proofs.Sound.Optimizer.SaneInv

/-!
# `+eval-sane` passes on blocks with the static invariant

**`evalSane_of_inv`**: a straight whose blocks have `Opt.SaneInv` at its argument count
(`proofs/Sound/Optimizer/SaneInv.lean`) passes the check of `+eval-blob`: `evalSane s = true`
(`evalSane` is the model of `+eval-sane`, `EvalSane.lean`).

Every block has `EndsOK`, which is the test of `+eval-ends` (`evalEnds_of`).  The walk of `+eval-flow` returns
and its order is forward (`Opt.SaneInv.topo`).  The first loop of the check, `saneFwd`, holds
the blocks it has passed: a jump of a block goes to a later member of the order, which has no duplicates, so
not to one of those (`saneFwd_true`).  The second loop, `saneDef`, holds the registers the blocks it has passed
define: a block defines each of its registers once (`blockDefs_nodup`, from the distinct parameters and
`DefOnceR`), none below the argument count, and none that another block defines (`saneDef_true`).
-/

namespace Formalization
namespace Compiler

open Nock SkaModel Hoon Link SkaModel.Comp

/-- The first loop of `+eval-sane` passes on an order without duplicates in which every jump goes forward. -/
theorem saneFwd_true (bl : TreapMap mugF Blob) (topo : List Nat) (hn : topo.Nodup)
    (hb : ∀ o ∈ topo, (HoonMap.get bl o).isSome)
    (hf : ∀ (i o : Nat) (b : Blob) (j : Jmp), topo[i]? = some o → HoonMap.get bl o = some b →
      j ∈ Opt.getJmps b.fin → ∃ k : Nat, i < k ∧ topo[k]? = some j.there) :
    ∀ (suf pre : List Nat) (don : CSet), pre ++ suf = topo → (∀ x, x ∈ HoonSet.toList don ↔ x ∈ pre) →
      saneFwd bl suf don = some true
  | [], _, _, _, _ => rfl
  | o :: t, pre, don, he, hd => by
    have ho : o ∈ topo := by rw [← he]; simp
    obtain ⟨b, hbo⟩ := Option.isSome_iff_exists.1 (hb o ho)
    have hi : topo[pre.length]? = some o := by rw [← he]; simp
    have hn' : (pre ++ o :: t).Nodup := he ▸ hn
    have hall : (Opt.getJmps b.fin).all
        (fun j => !decide (j.there ∈ HoonSet.toList (HoonSet.put don o))) = true := by
      rw [List.all_eq_true]
      intro j hj
      obtain ⟨k, hk, hkt⟩ := hf _ o b j hi hbo hj
      have hjt : j.there ∈ t := by
        rw [← he, List.getElem?_append_right (Nat.le_of_lt hk)] at hkt
        obtain ⟨m, hm⟩ : ∃ m, k - pre.length = m + 1 := ⟨k - pre.length - 1, by omega⟩
        rw [hm, List.getElem?_cons_succ] at hkt
        exact List.mem_of_getElem? hkt
      have hdis := (List.nodup_append.1 hn').2.2
      have hnc := List.nodup_cons.1 (List.nodup_append.1 hn').2.1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, HoonSet.mem_put, hd]
      rintro (e | hp)
      · exact hnc.1 (e ▸ hjt)
      · exact hdis _ hp _ (List.mem_cons_of_mem _ hjt) rfl
    simp only [saneFwd, hbo, Option.bind_some, hall, ite_true]
    exact saneFwd_true bl topo hn hb hf t (pre ++ [o]) (HoonSet.put don o) (by rw [← he]; simp)
      (fun x => by simp only [HoonSet.mem_put, hd, List.mem_append, List.mem_singleton]; exact Or.comm)

/-- The innermost loop of `+eval-sane` passes on distinct registers, none below `nargs` and none seen; the set
it returns holds them too. -/
theorem saneDefs_some (nargs : Nat) : ∀ (ds : List Nat) (saw : CSet), ds.Nodup →
    (∀ d ∈ ds, nargs ≤ d ∧ d ∉ HoonSet.toList saw) →
    ∃ saw', saneDefs nargs ds saw = some saw' ∧ ∀ x, x ∈ HoonSet.toList saw' ↔ x ∈ HoonSet.toList saw ∨ x ∈ ds
  | [], saw, _, _ => ⟨saw, rfl, fun x => by simp⟩
  | d :: t, saw, hn, h => by
    have hn' := List.nodup_cons.1 hn
    have hd := h d (by simp)
    obtain ⟨saw', hs, hm⟩ := saneDefs_some nargs t (HoonSet.put saw d) hn'.2 (fun e he => by
      refine ⟨(h e (by simp [he])).1, ?_⟩
      rw [HoonSet.mem_put]
      rintro (rfl | hx)
      · exact hn'.1 he
      · exact (h e (by simp [he])).2 hx)
    refine ⟨saw', ?_, fun x => ?_⟩
    · simp only [saneDefs]
      rw [ite_eq_left ⟨hd.1, hd.2⟩]
      exact hs
    · rw [hm, HoonSet.mem_put, List.mem_cons]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1

/-- The second loop of `+eval-sane` passes on an order without duplicates whose blocks define each register
once, none below `nargs`, and no register in two blocks. -/
theorem saneDef_true (nargs : Nat) (bl : TreapMap mugF Blob) (topo : List Nat) (hn : topo.Nodup)
    (hb : ∀ o ∈ topo, ∃ b, HoonMap.get bl o = some b ∧ (blobDefs b).Nodup ∧ ∀ r ∈ blobDefs b, nargs ≤ r)
    (hd : ∀ o o' b b' r, o ∈ topo → o' ∈ topo → HoonMap.get bl o = some b → HoonMap.get bl o' = some b' →
      r ∈ blobDefs b → r ∈ blobDefs b' → o = o') :
    ∀ (suf pre : List Nat) (saw : CSet), pre ++ suf = topo →
      (∀ x, x ∈ HoonSet.toList saw ↔ ∃ o ∈ pre, ∃ b, HoonMap.get bl o = some b ∧ x ∈ blobDefs b) →
      saneDef nargs bl suf saw = some true
  | [], _, _, _, _ => rfl
  | o :: t, pre, saw, he, hs => by
    have ho : o ∈ topo := by rw [← he]; simp
    obtain ⟨b, hbo, hbn, hba⟩ := hb o ho
    have hn' : (pre ++ o :: t).Nodup := he ▸ hn
    have hdis := (List.nodup_append.1 hn').2.2
    obtain ⟨saw', hsd, hm⟩ := saneDefs_some nargs (blobDefs b) saw hbn (fun d hdm => by
      refine ⟨hba d hdm, fun hx => ?_⟩
      obtain ⟨o', ho', b', hb', hd'⟩ := (hs d).1 hx
      have e := hd o o' b b' d ho (by rw [← he]; simp [ho']) hbo hb' hdm hd'
      exact hdis o' ho' o (by simp) e.symm)
    simp only [saneDef, hbo, Option.bind_some, hsd]
    refine saneDef_true nargs bl topo hn hb hd t (pre ++ [o]) saw' (by rw [← he]; simp) (fun x => ?_)
    rw [hm, hs]
    constructor
    · rintro (⟨o', ho', b', hb', hx⟩ | hx)
      · exact ⟨o', by simp [ho'], b', hb', hx⟩
      · exact ⟨o, by simp, b, hbo, hx⟩
    · rintro ⟨o', ho', b', hb', hx⟩
      rcases List.mem_append.1 ho' with h1 | h1
      · exact Or.inl ⟨o', h1, b', hb', hx⟩
      · rw [List.mem_singleton] at h1
        subst h1
        rw [hbo] at hb'
        cases hb'
        exact Or.inr hx

/-- The images of a partial function on a list are distinct where two places with one image are one. -/
theorem filterMap_nodup_of_inj {α β : Type} (g : α → Option β) : ∀ (l : List α),
    (∀ (i i' : Nat) x x' r, l[i]? = some x → l[i']? = some x' → g x = some r → g x' = some r → i = i') →
    (l.filterMap g).Nodup
  | [], _ => List.nodup_nil
  | p :: t, h => by
    have ht := filterMap_nodup_of_inj g t (fun i i' x x' r h1 h2 h3 h4 => by
      have := h (i + 1) (i' + 1) x x' r (by simpa using h1) (by simpa using h2) h3 h4
      omega)
    cases hg : g p with
    | none => rw [List.filterMap_cons_none hg]; exact ht
    | some r =>
      rw [List.filterMap_cons_some hg]
      refine List.nodup_cons.2 ⟨fun hm => ?_, ht⟩
      obtain ⟨x, hx, hgx⟩ := List.mem_filterMap.1 hm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      have := h 0 (i + 1) p x r (by simp) (by simpa using hi) hg hgx
      omega

/-- A register that a block defines has a definition site in the block. -/
theorem defSite_of_mem {bl : TreapMap mugF Blob} {o : Nat} {b : Blob} {r : Nat} (hb : HoonMap.get bl o = some b)
    (h : r ∈ blobDefs b) : ∃ s : Nat × Option Nat, s.1 = o ∧ Opt.DefSite bl r s := by
  rcases List.mem_append.1 h with h1 | h1
  · exact ⟨(o, none), rfl, b, hb, h1⟩
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h1
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hop
    exact ⟨(o, some i), rfl, b, op, hb, hi, hd⟩

/-- A reachable block of blocks with `SaneInv` defines each of its registers once. -/
theorem blobDefs_nodup {n : Nat} {bl : TreapMap mugF Blob} (h : Opt.SaneInv n bl) {o : Nat} {b : Blob}
    (hr : Opt.Reach bl o) (hb : HoonMap.get bl o = some b) : (blobDefs b).Nodup := by
  refine List.nodup_append.2 ⟨h.par o b hr hb, ?_, fun x hx y hy e => ?_⟩
  · refine filterMap_nodup_of_inj _ _ (fun i i' x x' r h1 h2 h3 h4 => ?_)
    have := h.once r (o, some i) (o, some i') hr ⟨b, x, hb, h1, h3⟩ hr ⟨b, x', hb, h2, h4⟩
    simpa using this
  · subst e
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hop
    have := h.once x (o, none) (o, some i) hr ⟨b, hb, hx⟩ hr ⟨b, op, hb, hi, hd⟩
    simp at this

/-- `+eval-ends` passes where every block has `EndsOK`. -/
theorem evalEnds_of {s : Straight (TreapMap mugF)}
    (h : ∀ o b, HoonMap.get s.blocks o = some b → Opt.EndsOK s.blocks b) : evalEnds s = true := by
  simp only [evalEnds, List.all_eq_true]
  rintro ⟨o, b⟩ hp
  obtain ⟨hl, hd, hr, hj⟩ := h o b ((TreapMap.mem_tap s.blocks o b).1 hp)
  simp only [blobEnds, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, ?_, fun p hpm => ?_, fun j hjm => ?_⟩
  · cases hf : b.fin with
    | lti n x z o' => simpa [ltiOK] using hl n x z o' hf
    | _ => rfl
  · cases hf : b.fin with
    | dox v n => simpa [doxOK] using hd v n hf
    | _ => rfl
  · cases p with
    | rtl i d => simpa [rtlOK] using hr i d hpm
    | _ => rfl
  · obtain ⟨t, ht, hlen, hh⟩ := hj j hjm
    simp only [endOK, ht, hlen, decide_true, Bool.true_and, Bool.or_eq_true]
    rcases hh with ⟨t', ht'⟩ | hh
    · exact Or.inl (by rw [ht']; rfl)
    · exact Or.inr (by rw [hh]; rfl)

/-- **A straight whose blocks have `SaneInv` passes `+eval-sane`.** -/
theorem evalSane_of_inv {s : Straight (TreapMap mugF)} (h : Opt.SaneInv s.nargs s.blocks) : evalSane s = true := by
  obtain ⟨topo, ht, hn, hr, hf⟩ := h.topo (keys := HoonMapKeys.keys s.blocks)
    (fun o ho => (HoonMapKeys.mem_keys s.blocks o).2 ho)
  have hb : ∀ o ∈ topo, (HoonMap.get s.blocks o).isSome := fun o ho => h.closed o (hr o ho)
  have h1 := saneFwd_true s.blocks topo hn hb hf topo [] HoonSet.empty rfl
    (fun x => by simp [HoonSet.mem_empty])
  have h2 := saneDef_true s.nargs s.blocks topo hn
    (fun o ho => by
      obtain ⟨b, hbo⟩ := Option.isSome_iff_exists.1 (hb o ho)
      exact ⟨b, hbo, blobDefs_nodup h (hr o ho) hbo, h.args o b (hr o ho) hbo⟩)
    (fun o o' b b' r ho ho' hbo hbo' hx hx' => by
      obtain ⟨s1, e1, d1⟩ := defSite_of_mem hbo hx
      obtain ⟨s2, e2, d2⟩ := defSite_of_mem hbo' hx'
      have := h.once r s1 s2 (e1 ▸ hr o ho) d1 (e2 ▸ hr o' ho') d2
      rw [← e1, ← e2, this])
    topo [] HoonSet.empty rfl (fun x => by simp [HoonSet.mem_empty])
  simp [evalSane, evalSaneM, evalFlowM, evalEnds_of h.ends, ht, h1, h2]

end Compiler
end Formalization
