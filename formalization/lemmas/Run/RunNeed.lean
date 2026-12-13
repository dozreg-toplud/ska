import lemmas.Run.RunMerge

/-! # Tidy needs (track RN1, 2026-12-13)

Two facts about the shape of every lazy need that `$` of `+run` takes in a goal or hands back, which the case
`[%6 p q r]` reads on the path of `+leap` (`RunLeap.lean`).  Both are facts about the nouns alone: no premise on
the state.

* `NormA` (of `RunLaw.lean`): no request of the need, sure or entry, holds a `%pair` of two `%none`s.
  `+cons-need` (line 6642) never makes one, and `+lazy-leap` rebuilds the needs it cuts with `+cons-need`: a
  need with such a pair would crash on an atom before the cut and not after it.
* `KeysOK` (`RunLaw.lean`): a list of forks or of bonds holds a block once.  `+copy-lazy` indexes the entries of
  its second need by their blocks and loses an entry whose block is held twice.
* `Tidy`: both.

1. `mem_aboutForks`, `mem_aboutBonds`, `NormA.yes`, `NormA.no`, `NormA.bond`, `normA_mk`.
2. `pairOK_of_noPNN`, `mergeOK_of_keys`: **tidy needs can be merged without loss** (`MergeOK` of
   `RunMerge.lean`, the premise of the law of `+copy`).
3. `copyNeed_norm`, `copyLazyL_tidy`, `copyL_tidy`, `copyAll_tidy`: `+copy-lazy` of tidy needs is tidy.
4. `Shape.noPNN`, `forkLoop_tidy`, `forkL_tidy`: the two copies that `+fork` makes hold fresh blocks, each once,
   and are normal when the need is.  The proof follows `bo-gen` through the loop and assumes nothing of the
   state.
5. `pastFork_tidy`, `tidy_ofSure`, `tidy_sect`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Normal needs -/

/-- A tidy need: normal, and every list of forks or bonds in it holds a block once. -/
def Tidy (l : Lazy LS) : Prop := KeysOK l ∧ NormA l

theorem mem_aboutForks {v : Noun} {q : Req} : ∀ {fk : List (ForkE LS)},
    q ∈ aboutForks v fk ↔ ∃ e ∈ fk, q ∈ about v e.1.1 e.1.2 ∨ q ∈ about v e.2.1 e.2.2
  | [] => by simp [aboutForks]
  | ((oy, y), (on, n)) :: rest => by
    simp only [aboutForks, List.mem_append, mem_aboutForks (fk := rest), List.mem_cons, exists_eq_or_imp]

theorem mem_aboutBonds {v : Noun} {q : Req} : ∀ {bd : List (Nat × Lazy LS)},
    q ∈ aboutBonds v bd ↔ ∃ e ∈ bd, q ∈ about v e.1 e.2
  | [] => by simp [aboutBonds]
  | (o, l) :: rest => by
    simp only [aboutBonds, List.mem_append, mem_aboutBonds (bd := rest), List.mem_cons, exists_eq_or_imp]

theorem mem_entries {v : Noun} {q : Req} {l : Lazy LS} :
    q ∈ entries v l ↔ (∃ e ∈ l.fork, q ∈ about v e.1.1 e.1.2 ∨ q ∈ about v e.2.1 e.2.2) ∨
      ∃ e ∈ l.bond, q ∈ about v e.1 e.2 := by
  unfold entries
  rw [List.mem_append, mem_aboutForks, mem_aboutBonds]

theorem normA_of_about {l : Lazy LS} {o : Nat} (h : ∀ q ∈ about (A 0) o l, NoPNN q.sur.ned) : NormA l :=
  ⟨h ⟨o, l.sure, A 0⟩ (by rw [about_eq]; simp), fun q hq => h q (by rw [about_eq]; simp [hq])⟩

theorem NormA.about {l : Lazy LS} (h : NormA l) (o : Nat) : ∀ q ∈ about (A 0) o l, NoPNN q.sur.ned := by
  intro q hq
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h.1
  · exact h.2 q hq

theorem NormA.yes {l : Lazy LS} (h : NormA l) {e : ForkE LS} (he : e ∈ l.fork) : NormA e.1.2 :=
  normA_of_about (o := e.1.1) fun q hq => h.2 q (mem_entries.2 (Or.inl ⟨e, he, Or.inl hq⟩))

theorem NormA.no {l : Lazy LS} (h : NormA l) {e : ForkE LS} (he : e ∈ l.fork) : NormA e.2.2 :=
  normA_of_about (o := e.2.1) fun q hq => h.2 q (mem_entries.2 (Or.inl ⟨e, he, Or.inr hq⟩))

theorem NormA.bond {l : Lazy LS} (h : NormA l) {e : Nat × Lazy LS} (he : e ∈ l.bond) : NormA e.2 :=
  normA_of_about (o := e.1) fun q hq => h.2 q (mem_entries.2 (Or.inr ⟨e, he, hq⟩))

theorem normA_mk {s : Sure LS} {fk : List (ForkE LS)} {bd : List (Nat × Lazy LS)} (hs : NoPNN s.ned)
    (hf : ∀ e ∈ fk, NormA e.1.2 ∧ NormA e.2.2) (hb : ∀ e ∈ bd, NormA e.2) : NormA (mk s fk bd) := by
  refine ⟨hs, fun q hq => ?_⟩
  rcases mem_entries.1 hq with ⟨e, he, h | h⟩ | ⟨e, he, h⟩
  · exact (hf e he).1.about _ q h
  · exact (hf e he).2.about _ q h
  · exact (hb e he).about _ q h

theorem tidy_ofSure {s : Sure LS} (hs : NoPNN s.ned) : Tidy (ofSure s) :=
  ⟨KeysOK.mk _ List.nodup_nil List.nodup_nil (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h), hs, fun q hq => by cases hq⟩

theorem consNeed_none {a b : Need} (h : consNeed a b = Need.none) : a = Need.none ∧ b = Need.none := by
  unfold consNeed at h; split at h
  · assumption
  · cases h

theorem noPNN_consNeed {a b : Need} (ha : NoPNN a) (hb : NoPNN b) : NoPNN (consNeed a b) := by
  unfold consNeed; split
  · trivial
  · rename_i h; exact ⟨h, ha, hb⟩

/-! ## 2. Tidy needs can be merged -/

/-- A need without a pair of two `%none`s meets `PairOK` with every need. -/
theorem pairOK_of_noPNN : ∀ (l r : Need), NoPNN r → PairOK l r
  | Need.pair pl ql, Need.pair pr qr, h =>
    ⟨fun hh => h.1 ⟨hh.2.1, hh.2.2.2⟩, pairOK_of_noPNN pl pr h.2.1, pairOK_of_noPNN ql qr h.2.2⟩
  | Need.both _ hl tl, Need.both _ hr tr, h => ⟨pairOK_of_noPNN hl hr h.1, pairOK_of_noPNN tl tr h.2⟩
  | Need.both _ hl tl, Need.pair p q, h => ⟨pairOK_of_noPNN hl p h.2.1, pairOK_of_noPNN tl q h.2.2⟩
  | Need.pair pl ql, Need.both _ h t, hh => ⟨pairOK_of_noPNN pl h hh.1, pairOK_of_noPNN ql t hh.2⟩
  | Need.none, r, _ => by cases r <;> simp [PairOK]
  | Need.this _, r, _ => by cases r <;> simp [PairOK]
  | Need.pair _ _, Need.none, _ => by simp [PairOK]
  | Need.pair _ _, Need.this _, _ => by simp [PairOK]
  | Need.both _ _ _, Need.none, _ => by simp [PairOK]
  | Need.both _ _ _, Need.this _, _ => by simp [PairOK]

theorem count_one_of_nodup {l : List Nat} (h : l.Nodup) {a : Nat} (ha : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 h
    rw [List.count_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.count_eq_zero.2 hb]; simp
    · rw [ih hl ha]
      have : b ≠ a := fun e => hb (e ▸ ha)
      simp [this]

/-- **Two needs that hold each block once can be merged without loss, when the second is normal.** -/
theorem mergeOK_of_keys {first : Lazy LS} (h1 : KeysOK first) :
    ∀ {second : Lazy LS}, KeysOK second → NormA second → MergeOK first second := by
  induction h1 with
  | mk l fork bond yes no bonds ihy ihn ihb =>
    intro second h2 hn
    cases h2 with
    | mk _ fork2 bond2 yes2 no2 bonds2 =>
    refine MergeOK.mk l second (pairOK_of_noPNN _ _ hn.1) ?_ ?_ ?_ ?_ ?_
    · intro e he m hm hem
      exact ⟨count_one_of_nodup fork (List.mem_map.2 ⟨e, he, rfl⟩),
        count_one_of_nodup fork2 (List.mem_map.2 ⟨m, hm, hem.symm⟩)⟩
    · intro e he m hm hem
      exact ⟨count_one_of_nodup bond (List.mem_map.2 ⟨e, he, rfl⟩),
        count_one_of_nodup bond2 (List.mem_map.2 ⟨m, hm, hem.symm⟩)⟩
    · intro e he m hm _; exact ihy e he (yes2 m hm) (hn.yes hm)
    · intro e he m hm _; exact ihn e he (no2 m hm) (hn.no hm)
    · intro e he m hm _; exact ihb e he (bonds2 m hm) (hn.bond hm)

/-! ## 3. `+copy-lazy` of tidy needs -/

/-- `+copy-need-make-ops` of two needs without a pair of two `%none`s makes none. -/
theorem copyNeed_norm : ∀ (l r : Need) (ops : List Pole) (g g' : Gen TM) (n : Need) (ops' : List Pole),
    copyNeed l r ops g = some ((n, ops'), g') → NoPNN l → NoPNN r → NoPNN n
  | Need.none, r, ops, g, g', n, ops', h, _, hr => by
    have h' : some ((r, ops), g) = some ((n, ops'), g') := by rw [← h]; cases r <;> rfl
    cases h'; exact hr
  | Need.this rl, Need.none, ops, g, g', n, ops', h, hl, _ => by
    rw [copyNeed_none] at h; cases h; exact hl
  | Need.pair p q, Need.none, ops, g, g', n, ops', h, hl, _ => by
    rw [copyNeed_none] at h; cases h; exact hl
  | Need.both x hd tl, Need.none, ops, g, g', n, ops', h, hl, _ => by
    rw [copyNeed_none] at h; cases h; exact hl
  | Need.this rl, Need.this rr, ops, g, g', n, ops', h, _, _ => by
    have h' : some ((Need.this rl, Pole.mov rl rr :: ops), g) = some ((n, ops'), g') := h
    cases h'; trivial
  | Need.this rl, Need.both x hd tl, ops, g, g', n, ops', h, _, hr => by
    have h' : some ((Need.both x hd tl, Pole.mov x rl :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact hr
  | Need.this rl, Need.pair p q, ops, g, g', n, ops', h, _, hr => by
    have h' : some ((Need.both g.re p q, Pole.mov g.re rl :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'; exact ⟨hr.2.1, hr.2.2⟩
  | Need.both x hd tl, Need.this rr, ops, g, g', n, ops', h, hl, _ => by
    have h' : some ((Need.both x hd tl, Pole.mov x rr :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact hl
  | Need.pair p q, Need.this rr, ops, g, g', n, ops', h, hl, _ => by
    have h' : some ((Need.both g.re p q, Pole.mov g.re rr :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'; exact ⟨hl.2.1, hl.2.2⟩
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', n, ops', h, Hl, Hr => by
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact ⟨copyNeed_norm hl hr _ g g1 a ops1 h1 Hl.1 Hr.1, copyNeed_norm tl tr _ g1 g' b _ h2 Hl.2 Hr.2⟩
  | Need.both rl hl tl, Need.pair p q, ops, g, g', n, ops', h, Hl, Hr => by
    obtain ⟨x, g0, h0, h⟩ := bindC_some h
    have e0 : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (x, g0) := h0
    cases e0
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl q y.2 >>= fun z => pure (Need.both g.re y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact ⟨copyNeed_norm hl p _ _ g1 a ops1 h1 Hl.1 Hr.2.1, copyNeed_norm tl q _ g1 g' b _ h2 Hl.2 Hr.2.2⟩
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', n, ops', h, Hl, Hr => by
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql qr y.2 >>= fun z => pure (consNeed y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((consNeed a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact noPNN_consNeed (copyNeed_norm pl pr _ g g1 a ops1 h1 Hl.2.1 Hr.2.1)
      (copyNeed_norm ql qr _ g1 g' b _ h2 Hl.2.2 Hr.2.2)
  | Need.pair pl ql, Need.both x hr tr, ops, g, g', n, ops', h, Hl, Hr => by
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact ⟨copyNeed_norm pl hr _ g g1 a ops1 h1 Hl.2.1 Hr.1, copyNeed_norm ql tr _ g1 g' b _ h2 Hl.2.2 Hr.2⟩

mutual
/-- **`+copy-lazy` of two tidy needs is tidy.**  The forks of the result are those of the first need, merged in
place, then the forks of the second need at blocks that the first does not hold; the same for the bonds. -/
theorem copyLazyL_tidy : ∀ (first second : Lazy LS) (o : Nat) (g g' : Gen TM) (out : Lazy LS),
    copyLazyL o first second g = some (out, g') → Tidy first → Tidy second → Tidy out
  | mk s1 f1 b1, second, o, g, g', out, h, T1, T2 => by
    rw [copyLazyL_eq] at h
    obtain ⟨⟨n, K⟩, ga, hcn, h⟩ := bindC_some h
    obtain ⟨u, gb, hao, h⟩ := bindC_some h
    obtain ⟨fork, gc, hF, h⟩ := bindC_some h
    obtain ⟨bond, gd, hB, h⟩ := bindC_some h
    obtain ⟨mf, gc', hmf, hF2⟩ := bindC_some hF
    obtain ⟨mb, gd', hmb, hB2⟩ := bindC_some hB
    obtain ⟨rfl, rfl⟩ := pureC_some hF2
    obtain ⟨rfl, rfl⟩ := pureC_some hB2
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨K1, N1⟩ := T1
    obtain ⟨K2, N2⟩ := T2
    cases K1 with
    | mk _ kf1 kb1 ky1 kn1 kbd1 =>
    cases K2 with
    | mk _ kf2 kb2 ky2 kn2 kbd2 =>
    obtain ⟨hkf, hmfT⟩ := mergeForks_tidy (index (Map := TM) (fun e : ForkE LS => e.1.1) second.fork) f1 gb gc'
      mf hmf (fun e he => ⟨⟨ky1 e he, N1.yes he⟩, ⟨kn1 e he, N1.no he⟩⟩)
      (fun k m hk => by
        obtain ⟨hm2, _⟩ := index_mem _ _ hk
        exact ⟨⟨ky2 m hm2, N2.yes hm2⟩, ⟨kn2 m hm2, N2.no hm2⟩⟩)
    obtain ⟨hkb, hmbT⟩ := mergeBonds_tidy (index (Map := TM) (fun e : Nat × Lazy LS => e.1) second.bond) b1 gc'
      gd' mb hmb (fun e he => ⟨kbd1 e he, N1.bond he⟩)
      (fun k m hk => by
        obtain ⟨hm2, _⟩ := index_mem _ _ hk
        exact ⟨kbd2 m hm2, N2.bond hm2⟩)
    have hFT : ∀ e ∈ mf ++ second.fork.filter (fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1)),
        Tidy e.1.2 ∧ Tidy e.2.2 := fun e he => by
      rcases List.mem_append.1 he with h | h
      · exact hmfT e h
      · have h2 := (List.mem_filter.1 h).1
        exact ⟨⟨ky2 e h2, N2.yes h2⟩, ⟨kn2 e h2, N2.no h2⟩⟩
    have hBT : ∀ e ∈ mb ++ second.bond.filter (fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1)),
        Tidy e.2 := fun e he => by
      rcases List.mem_append.1 he with h | h
      · exact hmbT e h
      · have h2 := (List.mem_filter.1 h).1
        exact ⟨kbd2 e h2, N2.bond h2⟩
    refine ⟨KeysOK.mk _ ?_ ?_ (fun e he => (hFT e he).1.1) (fun e he => (hFT e he).2.1) (fun e he => (hBT e he).1),
      normA_mk (copyNeed_norm _ _ _ _ _ _ _ hcn N1.1 N2.1) (fun e he => ⟨(hFT e he).1.2, (hFT e he).2.2⟩)
        (fun e he => (hBT e he).2)⟩
    · show ((mf ++ second.fork.filter _).map (fun e : ForkE LS => e.1.1)).Nodup
      rw [List.map_append, hkf]
      refine List.nodup_append.2 ⟨kf1, kf2.sublist (List.Sublist.map _ (List.filter_sublist)), ?_⟩
      intro a ha b hb hab
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      have h2 := (List.mem_filter.1 hm).2
      rw [seen_eq] at h2
      have h3 : ¬ m.1.1 ∈ f1.map (fun e : ForkE LS => e.1.1) := by
        intro hc
        rw [decide_eq_true hc] at h2
        cases h2
      exact h3 (hab ▸ ha)
    · show ((mb ++ second.bond.filter _).map (fun e : Nat × Lazy LS => e.1)).Nodup
      rw [List.map_append, hkb]
      refine List.nodup_append.2 ⟨kb1, kb2.sublist (List.Sublist.map _ (List.filter_sublist)), ?_⟩
      intro a ha b hb hab
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      have h2 := (List.mem_filter.1 hm).2
      rw [seen_eq] at h2
      have h3 : ¬ m.1 ∈ b1.map (fun e : Nat × Lazy LS => e.1) := by
        intro hc
        rw [decide_eq_true hc] at h2
        cases h2
      exact h3 (hab ▸ ha)

/-- The `spin` over the forks of the first need: the blocks stay, in order. -/
theorem mergeForks_tidy (idx : TM (ForkE LS)) : ∀ (f1 : List (ForkE LS)) (g g' : Gen TM) (out : List (ForkE LS)),
    mergeForks idx f1 g = some (out, g') → (∀ e ∈ f1, Tidy e.1.2 ∧ Tidy e.2.2) →
    (∀ k m, HoonMap.get idx k = some m → Tidy m.1.2 ∧ Tidy m.2.2) →
    out.map (fun e => e.1.1) = f1.map (fun e => e.1.1) ∧ ∀ e ∈ out, Tidy e.1.2 ∧ Tidy e.2.2
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨rfl, fun e he => by cases he⟩
  | ((oy, y), (on, n)) :: rest, g, g', out, h, H, HI => by
    unfold mergeForks at h
    obtain ⟨e, g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨hk, hT⟩ := mergeForks_tidy idx rest g1 g2 r hr (fun e he => H e (List.mem_cons_of_mem _ he)) HI
    have h0 := H ((oy, y), (on, n)) (by simp)
    cases hi : HoonMap.get idx oy with
    | none =>
      rw [hi] at he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      refine ⟨by simp [hk], fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact h0
      · exact hT e he
    | some m =>
      obtain ⟨⟨moy, my⟩, ⟨mon, mn⟩⟩ := m
      rw [hi] at he
      have hm := HI _ _ hi
      by_cases hon : on = mon
      · subst hon
        simp only [if_true] at he
        obtain ⟨y', ga, hy, he⟩ := bindC_some he
        obtain ⟨n', gb, hn, he⟩ := bindC_some he
        obtain ⟨rfl, rfl⟩ := pureC_some he
        have Ty := copyLazyL_tidy y my oy g ga y' hy h0.1 hm.1
        have Tn := copyLazyL_tidy n mn on ga gb n' hn h0.2 hm.2
        refine ⟨by simp [hk], fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨Ty, Tn⟩
        · exact hT e he
      · simp only [if_neg hon] at he
        cases he

/-- The `spin` over the bonds of the first need. -/
theorem mergeBonds_tidy (idx : TM (Nat × Lazy LS)) : ∀ (b1 : List (Nat × Lazy LS)) (g g' : Gen TM)
    (out : List (Nat × Lazy LS)),
    mergeBonds idx b1 g = some (out, g') → (∀ e ∈ b1, Tidy e.2) →
    (∀ k m, HoonMap.get idx k = some m → Tidy m.2) →
    out.map (fun e => e.1) = b1.map (fun e => e.1) ∧ ∀ e ∈ out, Tidy e.2
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨rfl, fun e he => by cases he⟩
  | (ob, l) :: rest, g, g', out, h, H, HI => by
    unfold mergeBonds at h
    obtain ⟨e, g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨hk, hT⟩ := mergeBonds_tidy idx rest g1 g2 r hr (fun e he => H e (List.mem_cons_of_mem _ he)) HI
    have h0 := H (ob, l) (by simp)
    cases hi : HoonMap.get idx ob with
    | none =>
      rw [hi] at he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      refine ⟨by simp [hk], fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact h0
      · exact hT e he
    | some m =>
      obtain ⟨mo, ml⟩ := m
      rw [hi] at he
      obtain ⟨l', ga, hl, he⟩ := bindC_some he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      have Tl := copyLazyL_tidy l ml ob g ga l' hl h0 (HI _ _ hi)
      refine ⟨by simp [hk], fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact Tl
      · exact hT e he
end

/-- `+copy` of a tidy need into a tidy `next` hands back a tidy need. -/
theorem copyL_tidy {first : NextL LS} {second : Lazy LS} {g g' : Gen TM} {nex : NextL LS}
    (h : copyL first second g = some (nex, g')) (T1 : Tidy first.laz) (T2 : Tidy second) : Tidy nex.laz := by
  unfold copyL at h
  obtain ⟨o, g1, _, h⟩ := bindC_some h
  obtain ⟨laz, g2, hc, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := pureC_some h
  exact copyLazyL_tidy _ _ _ _ _ _ hc T1 T2

/-- `+copy` of each of a list of tidy needs. -/
theorem copyAll_tidy : ∀ (bys : List (Lazy LS)) {first : NextL LS} {g g' : Gen TM} {nex : NextL LS},
    copyAll first bys g = some (nex, g') → Tidy first.laz → (∀ b ∈ bys, Tidy b) → Tidy nex.laz
  | [], first, g, g', nex, h, T1, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact T1
  | b :: rest, first, g, g', nex, h, T1, T2 => by
    unfold copyAll at h
    obtain ⟨n1, g1, hc, h⟩ := bindC_some h
    exact copyAll_tidy rest h (copyL_tidy hc T1 (T2 b (by simp))) (fun x hx => T2 x (List.mem_cons_of_mem _ hx))

/-! ## 4. The copies of `+fork` -/

theorem Shape.none_iff {a b : Need} (h : Shape a b) : a = Need.none ↔ b = Need.none := by
  cases h <;> simp

/-- A need of the shape of a need without a pair of two `%none`s has none. -/
theorem Shape.noPNN {a b : Need} (h : Shape a b) : NoPNN b → NoPNN a := by
  induction h with
  | none => exact id
  | this _ _ => exact id
  | pair hp hq ihp ihq =>
    exact fun hb => ⟨fun hh => hb.1 ⟨hp.none_iff.1 hh.1, hq.none_iff.1 hh.2⟩, ihp hb.2.1, ihq hb.2.2⟩
  | both _ _ hh ht ihh iht => exact fun hb => ⟨ihh hb.1, iht hb.2⟩

theorem oo_some {g g' : Gen TM} {o : Nat} (h : (oo : CM TM Nat) g = some (o, g')) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1 } := by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen TM)) = some (o, g') := h
  cases h'
  exact ⟨rfl, rfl⟩

theorem copyTag_bo {frm : Nat} {tos : List Nat} {g g' : Gen TM} {u : Unit}
    (h : copyTag frm tos g = some (u, g')) : g'.bo = g.bo := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  unfold copyTag at h
  cases drop with
  | true =>
    simp only [if_true, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    cases e : HoonMap.get tags frm with
    | none => rw [e] at h; cases h
    | some t =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]

theorem proxy_bo {r o p : Nat} {g g' : Gen TM} (h : proxy r o g = some (p, g')) : g'.bo = g.bo := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  unfold proxy at h
  cases drop with
  | true =>
    simp only [if_true, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    cases e : HoonMap.get tags o with
    | none => rw [e] at h; cases h
    | some t =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]

theorem emit_bo {b : Blob} {g g' : Gen TM} {o : Nat} (h : emit b g = some (o, g')) :
    o = g.bo ∧ g'.bo = g.bo + 1 := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  cases drop <;>
  · simp [emit, oo, emir, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem emir_bo {o : Nat} {b : Blob} {g g' : Gen TM} {u : Unit} (h : emir o b g = some (u, g')) :
    g'.bo = g.bo := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  cases drop <;>
  · simp [emir] at h
    rw [← h]

theorem insertHop_bo {a o1 o2 : Nat} {g g' : Gen TM} {u : Unit} (h : insertHop a o1 o2 g = some (u, g')) :
    g'.bo = g.bo := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  unfold insertHop at h
  cases drop with
  | true =>
    simp only [if_true, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    cases e : HoonMap.get blocks a with
    | none => rw [e] at h; cases h
    | some b =>
      rw [e] at h
      obtain ⟨par, body, fin⟩ := b
      simp only [Option.bind_some] at h
      cases fin with
      | hop t =>
        simp only at h
        by_cases hp : par = []
        · subst hp
          simp only [ne_eq, not_true_eq_false, if_false, Option.some.injEq, Prod.mk.injEq, true_and] at h
          rw [← h]
        · simp only [ne_eq, hp, not_false_eq_true, if_true] at h
          cases h
      | _ => cases h

/-- `+fork-sure` on any state: two needs of the shape of the need, one new block. -/
theorem forkSure_bo {sur : Sure LS} {o o0 o1 : Nat} {g g' : Gen TM} {s0 s1 : Sure LS}
    (h : forkSure sur o o0 o1 g = some ((s0, s1), g')) :
    ∃ n0 n1, s0 = ⟨n0, sur.lok⟩ ∧ s1 = ⟨n1, sur.lok⟩ ∧ Shape n0 sur.ned ∧ Shape n1 sur.ned ∧
      g'.bo = g.bo + 1 := by
  unfold forkSure at h
  obtain ⟨⟨n0, n1⟩, g1, a1, a2⟩ := bindC_some h
  have a2' : some (((⟨n0, sur.lok⟩ : Sure LS), (⟨n1, sur.lok⟩ : Sure LS)), g1) = some ((s0, s1), g') := a2
  cases a2'
  unfold forkNeed at a1
  obtain ⟨⟨m0, m1⟩, g2, b1, b2⟩ := bindC_some a1
  obtain ⟨hg2, _, sh0, sh1, _⟩ := forkNeedGo_sem _ _ _ _ _ b1
  obtain ⟨barg, g3, b3, b2⟩ := bindC_some b2
  obtain ⟨_, hb3⟩ := emit_bo b3
  obtain ⟨u1, g4, b4, b2⟩ := bindC_some b2
  obtain ⟨u2, g5, b5, b2⟩ := bindC_some b2
  obtain ⟨hp, rfl⟩ := pureC_some b2
  cases hp
  have hg : g2.bo = g.bo := by rw [hg2]
  exact ⟨n0, n1, rfl, rfl, sh0, sh1, by rw [emir_bo b5, emir_bo b4, hb3, hg]⟩

/-- A list of forks at blocks from `lo` up to `hi`, each block once, with needs that hold each block once. -/
structure ForksIn (lo hi : Nat) (r : List (ForkE LS)) : Prop where
  nd : (r.map fun e => e.1.1).Nodup
  sub : ∀ e ∈ r, lo ≤ e.1.1 ∧ e.1.1 < hi ∧ KeysOK e.1.2 ∧ KeysOK e.2.2

/-- The same for a list of bonds. -/
structure BondsIn (lo hi : Nat) (r : List (Nat × Lazy LS)) : Prop where
  nd : (r.map fun e => e.1).Nodup
  sub : ∀ e ∈ r, lo ≤ e.1 ∧ e.1 < hi ∧ KeysOK e.2

mutual
/-- **The two copies of `+fork` hold each block once, and are normal when the need is.**  The kids of the
entries are fresh labels (`+oo`), and `bo-gen` only grows. -/
theorem forkLoop_tidy (rc : Nat) : ∀ (laz : Lazy LS) (o o0 o1 : Nat) (g g' : Gen TM) (l0 l1 : Lazy LS),
    forkLoop rc laz o o0 o1 g = some ((l0, l1), g') →
    g.bo ≤ g'.bo ∧ KeysOK l0 ∧ KeysOK l1 ∧ (NormA laz → NormA l0 ∧ NormA l1)
  | mk sur fk bd, o, o0, o1, g, g', l0, l1, h => by
    unfold forkLoop at h
    obtain ⟨⟨s0, s1⟩, gm, e1, h⟩ := bindC_some h
    obtain ⟨⟨f0, f1⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨⟨b0, b1⟩, g3, e3, h⟩ := bindC_some h
    have h' : some ((mk s0 f0 b0, mk s1 f1 b1), g3) = some ((l0, l1), g') := h
    cases h'
    obtain ⟨n0, n1, rfl, rfl, sh0, sh1, hbm⟩ := forkSure_bo e1
    obtain ⟨hb2, F0, F1, FN⟩ := forkForks_tidy rc fk gm g2 f0 f1 e2
    obtain ⟨hb3, B0, B1, BN⟩ := forkBonds_tidy rc bd g2 g' b0 b1 e3
    refine ⟨by omega,
      KeysOK.mk _ F0.nd B0.nd (fun e he => (F0.sub e he).2.2.1) (fun e he => (F0.sub e he).2.2.2)
        (fun e he => (B0.sub e he).2.2),
      KeysOK.mk _ F1.nd B1.nd (fun e he => (F1.sub e he).2.2.1) (fun e he => (F1.sub e he).2.2.2)
        (fun e he => (B1.sub e he).2.2), fun hn => ?_⟩
    have hF := FN (fun e he => ⟨hn.yes he, hn.no he⟩)
    have hB := BN (fun e he => hn.bond he)
    exact ⟨normA_mk (sh0.noPNN hn.1) hF.1 hB.1, normA_mk (sh1.noPNN hn.1) hF.2 hB.2⟩

/-- The spin over the forks. -/
theorem forkForks_tidy (rc : Nat) : ∀ (fk : List (ForkE LS)) (g g' : Gen TM) (r0 r1 : List (ForkE LS)),
    forkForks rc fk g = some ((r0, r1), g') →
    g.bo ≤ g'.bo ∧ ForksIn g.bo g'.bo r0 ∧ ForksIn g.bo g'.bo r1 ∧
      ((∀ e ∈ fk, NormA e.1.2 ∧ NormA e.2.2) →
        (∀ e ∈ r0, NormA e.1.2 ∧ NormA e.2.2) ∧ ∀ e ∈ r1, NormA e.1.2 ∧ NormA e.2.2)
  | [], g, g', r0, r1, h => by
    have h' : some ((([] : List (ForkE LS)), ([] : List (ForkE LS))), g) = some ((r0, r1), g') := h
    cases h'
    exact ⟨Nat.le_refl _, ⟨List.nodup_nil, fun e he => (by cases he)⟩, ⟨List.nodup_nil, fun e he => (by cases he)⟩,
      fun _ => ⟨fun e he => (by cases he), fun e he => (by cases he)⟩⟩
  | ((oy, y), (on, n)) :: rest, g, g', R0, R1, h => by
    unfold forkForks at h
    obtain ⟨k0y, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k1y, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k0n, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k1n, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨oi2y, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨oi2n, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨u1, gA1, e, h⟩ := bindC_some h
    have c1 : gA1.bo = g.bo + 1 + 1 + 1 + 1 + 1 + 1 := copyTag_bo e
    obtain ⟨u2, gA2, e, h⟩ := bindC_some h
    have c2 := copyTag_bo e
    obtain ⟨⟨ly0, ly1⟩, gBy, ey, h⟩ := bindC_some h
    obtain ⟨⟨ln0, ln1⟩, gBn, en, h⟩ := bindC_some h
    obtain ⟨py, gP, e6, h⟩ := bindC_some h
    obtain ⟨pn, gP2, e7, h⟩ := bindC_some h
    obtain ⟨oi1y, gE, e8, h⟩ := bindC_some h
    obtain ⟨oi1n, gE2, e9, h⟩ := bindC_some h
    obtain ⟨u3, gH, e10, h⟩ := bindC_some h
    obtain ⟨u4, gC, e11, h⟩ := bindC_some h
    obtain ⟨⟨r0, r1⟩, gR, e12, h⟩ := bindC_some h
    have h' : some ((((g.bo, ly0), (g.bo + 2, ln0)) :: r0, ((g.bo + 1, ly1), (g.bo + 3, ln1)) :: r1), gR) =
        some ((R0, R1), g') := h
    cases h'
    obtain ⟨by1, Ky0, Ky1, Ny⟩ := forkLoop_tidy rc y _ _ _ _ _ _ _ ey
    obtain ⟨bn1, Kn0, Kn1, Nn⟩ := forkLoop_tidy rc n _ _ _ _ _ _ _ en
    have c6 := proxy_bo e6
    have c7 := proxy_bo e7
    obtain ⟨_, c8⟩ := emit_bo e8
    obtain ⟨_, c9⟩ := emit_bo e9
    have c10 := insertHop_bo e10
    have c11 := insertHop_bo e11
    obtain ⟨br, Q0, Q1, RN⟩ := forkForks_tidy rc rest gC g' r0 r1 e12
    have hlo : g.bo + 8 ≤ gC.bo := by omega
    refine ⟨by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hn => ?_⟩
    · exact List.nodup_cons.2 ⟨fun hm => by
        obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
        have := (Q0.sub e he).1
        have hk' : e.1.1 = g.bo := hk
        omega, Q0.nd⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨Nat.le_refl _, by show g.bo < g'.bo; omega, Ky0, Kn0⟩
      · obtain ⟨a, b, c⟩ := Q0.sub e he
        exact ⟨by omega, b, c⟩
    · exact List.nodup_cons.2 ⟨fun hm => by
        obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
        have := (Q1.sub e he).1
        have hk' : e.1.1 = g.bo + 1 := hk
        omega, Q1.nd⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨by show g.bo ≤ g.bo + 1; omega, by show g.bo + 1 < g'.bo; omega, Ky1, Kn1⟩
      · obtain ⟨a, b, c⟩ := Q1.sub e he
        exact ⟨by omega, b, c⟩
    · have h0 := hn ((oy, y), (on, n)) (by simp)
      have hy := Ny h0.1
      have hnn := Nn h0.2
      have hr := RN (fun e he => hn e (List.mem_cons_of_mem _ he))
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hy.1, hnn.1⟩
        · exact hr.1 e he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hy.2, hnn.2⟩
        · exact hr.2 e he

/-- The spin over the bonds. -/
theorem forkBonds_tidy (rc : Nat) : ∀ (bd : List (Nat × Lazy LS)) (g g' : Gen TM) (r0 r1 : List (Nat × Lazy LS)),
    forkBonds rc bd g = some ((r0, r1), g') →
    g.bo ≤ g'.bo ∧ BondsIn g.bo g'.bo r0 ∧ BondsIn g.bo g'.bo r1 ∧
      ((∀ e ∈ bd, NormA e.2) → (∀ e ∈ r0, NormA e.2) ∧ ∀ e ∈ r1, NormA e.2)
  | [], g, g', r0, r1, h => by
    have h' : some ((([] : List (Nat × Lazy LS)), ([] : List (Nat × Lazy LS))), g) = some ((r0, r1), g') := h
    cases h'
    exact ⟨Nat.le_refl _, ⟨List.nodup_nil, fun e he => (by cases he)⟩, ⟨List.nodup_nil, fun e he => (by cases he)⟩,
      fun _ => ⟨fun e he => (by cases he), fun e he => (by cases he)⟩⟩
  | (ob, lb) :: rest, g, g', R0, R1, h => by
    unfold forkBonds at h
    obtain ⟨k0, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k1, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨oi2, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨u1, gA, e, h⟩ := bindC_some h
    have c1 : gA.bo = g.bo + 1 + 1 + 1 := copyTag_bo e
    obtain ⟨⟨l0, l1⟩, gB, e5, h⟩ := bindC_some h
    obtain ⟨p, gP, e6, h⟩ := bindC_some h
    obtain ⟨oi1, gE, e7, h⟩ := bindC_some h
    obtain ⟨u2, gC, e8, h⟩ := bindC_some h
    obtain ⟨⟨r0, r1⟩, gR, e9, h⟩ := bindC_some h
    have h' : some (((g.bo, l0) :: r0, (g.bo + 1, l1) :: r1), gR) = some ((R0, R1), g') := h
    cases h'
    obtain ⟨b1, K0, K1, Nl⟩ := forkLoop_tidy rc lb _ _ _ _ _ _ _ e5
    have c6 := proxy_bo e6
    obtain ⟨_, c7⟩ := emit_bo e7
    have c8 := insertHop_bo e8
    obtain ⟨br, Q0, Q1, RN⟩ := forkBonds_tidy rc rest gC g' r0 r1 e9
    have hlo : g.bo + 4 ≤ gC.bo := by omega
    refine ⟨by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hn => ?_⟩
    · exact List.nodup_cons.2 ⟨fun hm => by
        obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
        have := (Q0.sub e he).1
        have hk' : e.1 = g.bo := hk
        omega, Q0.nd⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨Nat.le_refl _, by show g.bo < g'.bo; omega, K0⟩
      · obtain ⟨a, b, c⟩ := Q0.sub e he
        exact ⟨by omega, b, c⟩
    · exact List.nodup_cons.2 ⟨fun hm => by
        obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
        have := (Q1.sub e he).1
        have hk' : e.1 = g.bo + 1 := hk
        omega, Q1.nd⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨by show g.bo ≤ g.bo + 1; omega, by show g.bo + 1 < g'.bo; omega, K1⟩
      · obtain ⟨a, b, c⟩ := Q1.sub e he
        exact ⟨by omega, b, c⟩
    · have hl := Nl (hn (ob, lb) (by simp))
      have hr := RN (fun e he => hn e (List.mem_cons_of_mem _ he))
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact hl.1
        · exact hr.1 e he
      · rcases List.mem_cons.1 he with rfl | he
        · exact hl.2
        · exact hr.2 e he
end

/-- **`+fork` of a goal**: the two copies of the need hold each block once, and are normal when the need is. -/
theorem forkL_tidy {nex : NextL LS} {rc : Nat} {g g' : Gen TM} {g0 g1 : NextL LS}
    (h : forkL nex rc g = some ((g0, g1), g')) :
    KeysOK g0.laz ∧ KeysOK g1.laz ∧ (NormA nex.laz → NormA g0.laz ∧ NormA g1.laz) := by
  unfold forkL at h
  obtain ⟨o0, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
  obtain ⟨o1, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    obtain ⟨⟨l0, l1⟩, g2, e, h⟩ := bindC_some h
    obtain ⟨hp, rfl⟩ := pureC_some h
    cases hp
    obtain ⟨_, K0, K1, N⟩ := forkLoop_tidy rc _ _ _ _ _ _ _ _ e
    exact ⟨K0, K1, N⟩

/-! ## 5. `+past-fork` and the fork of `+sect` -/

/-- The fork that `+sect` makes of the needs of two branches is tidy when they are. -/
theorem tidy_sect {l0 l1 : Lazy LS} (o0 o1 : Nat) (T0 : Tidy l0) (T1 : Tidy l1) :
    Tidy (mk Sure.bunt [((o0, l0), (o1, l1))] []) := by
  refine ⟨KeysOK.mk _ (show ([o0] : List Nat).Nodup from List.pairwise_singleton _ _) List.nodup_nil ?_ ?_
      (fun _ h => by cases h),
    normA_mk trivial ?_ (fun _ h => by cases h)⟩
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    exact T0.1
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    exact T1.1
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    exact ⟨T0.2, T1.2⟩

/-- `+past-fork` of a tidy need is tidy: each branch's need goes into a bond at the block of the branch. -/
theorem pastFork_tidy {cod : Bell → Option Bool} {laz laz' : Lazy LS} {nom : Nomm}
    (h : pastFork cod laz nom = some laz') (T : Tidy laz) : Tidy laz' := by
  unfold pastFork at h
  cases hh : hinted cod nom with
  | none => rw [hh] at h; cases h
  | some b =>
    rw [hh] at h
    cases b with
    | false => cases h; exact T
    | true =>
      cases h
      obtain ⟨K, N⟩ := T
      cases K with
      | mk _ kf kb ky kn kbd =>
      have one : ∀ (o : Nat) (l : Lazy LS), KeysOK l → NormA l →
          Tidy (mk Sure.bunt [] [(o, l)]) := fun o l hk hn =>
        ⟨KeysOK.mk _ List.nodup_nil (show ([o] : List Nat).Nodup from List.pairwise_singleton _ _)
          (fun _ h => by cases h) (fun _ h => by cases h)
          (fun e he => by obtain rfl := List.mem_singleton.1 he; exact hk),
        normA_mk trivial (fun _ h => by cases h) (fun e he => by obtain rfl := List.mem_singleton.1 he; exact hn)⟩
      refine ⟨KeysOK.mk _ ?_ kb ?_ ?_ kbd, normA_mk N.1 ?_ (fun e he => N.bond he)⟩
      · show ((laz.fork.map _).map (fun e : ForkE LS => e.1.1)).Nodup
        rw [List.map_map]
        exact kf
      · intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact (one _ _ (ky e0 he0) (N.yes he0)).1
      · intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact (one _ _ (kn e0 he0) (N.no he0)).1
      · intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact ⟨(one _ _ (ky e0 he0) (N.yes he0)).2, (one _ _ (kn e0 he0) (N.no he0)).2⟩

end Formalization.SkaModel.RunSpec
