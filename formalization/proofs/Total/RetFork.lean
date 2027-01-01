import proofs.Total.RetSix
import proofs.Sound.Run.RunJoin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The case `%6` toward `%next`: `+fork-sure`, `+sect`, and the case where the need has no entry


`sixNextSimpleCS` (Hoon 4899 to 4940): two labels, `+fork-sure` (two needs of the shape of the sure need at fresh
registers, a join block whose parameters are the registers of the sure need, and the two labels as blocks that hop
to the join with the registers of their need), the two branches in a region of their own toward those needs,
`+sect`, the test toward `%pick`, `+copy`.

`+sect` crashes unless the two fork blocks still hop, to one block, which is still there.  The frame says it:
a block with no tag keeps the target of its hop (`Keeps.hop`), and a tag is put only at a label made by the step
(`Keeps.untag`), so the fork blocks, which are made with no tag, have none at `+sect` (`Keeps.hopU`).

* `forkNeedGo_ret`, `forkSure_ret`: the fork returns on every need; `ForkOK` is what the two needs have.
* `sectThread_ret`, `sect_ret`: `+sect` returns at fork blocks of that form.
* `six_simple`: `sixNextSimpleCS` returns, from `Fresh`, with (LOOK-0) and the normal form of the sure need.
* `LerfOK q r`: what is NEEDED of `+lerf` (`+lax-ord`, `+meet`, `+meet-lax`): it returns at a need with
  entries.  Nothing here proves it.
* `sixNext_of`: the goal `%next` of the case from `LerfOK`; `runKeeps_n6`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {mine : Rets} {lay : Nomm → Lay → Option Lay}

/-! ## A block with no tag keeps the target of its hop -/

theorem Keeps.hopU {g g' : Gen TM} (k : Keeps g g') {o : Nat} {b : Blob} {t : Jmp} (ho : o < g.bo)
    (hb : HoonMap.get g.blocks o = some b) (hf : b.fin = Termin.hop t) (hn : HoonMap.get g.tags o = none) :
    ∃ b' t', HoonMap.get g'.blocks o = some b' ∧ b'.fin = Termin.hop t' ∧ t'.there = t.there ∧
      HoonMap.get g'.tags o = none := by
  obtain ⟨b', t', hb', hf', h, -⟩ := k.hop o b t ho hb hf
  have hn' := k.untag o (Or.inl ho) hn
  refine ⟨b', t', hb', hf', h.resolve_right fun hs => ?_, hn'⟩
  rw [hn'] at hs; cases hs

/-! ## `+fork-need` -/

/-- What the two needs of a fork have: registers in `[lo, hi)`, no register twice, none in common, the shape of
the need forked. -/
structure ForkOK (lo hi : Nat) (ned n0 n1 : Need) : Prop where
  nd0 : (flattenNeed n0).Nodup
  nd1 : (flattenNeed n1).Nodup
  apart : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed n1
  rng0 : ∀ x ∈ flattenNeed n0, lo ≤ x ∧ x < hi
  rng1 : ∀ x ∈ flattenNeed n1, lo ≤ x ∧ x < hi
  none0 : n0 = Need.none ↔ ned = Need.none
  none1 : n1 = Need.none ↔ ned = Need.none
  norm : NoPNN ned → NoPNN n0 ∧ NoPNN n1

theorem fork_join {a b c : Nat} {A0 A1 B0 B1 : List Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (nA0 : A0.Nodup) (nA1 : A1.Nodup) (nB0 : B0.Nodup) (nB1 : B1.Nodup)
    (dA : ∀ x ∈ A0, x ∉ A1) (dB : ∀ x ∈ B0, x ∉ B1)
    (rA0 : ∀ x ∈ A0, a ≤ x ∧ x < b) (rA1 : ∀ x ∈ A1, a ≤ x ∧ x < b)
    (rB0 : ∀ x ∈ B0, b ≤ x ∧ x < c) (rB1 : ∀ x ∈ B1, b ≤ x ∧ x < c) :
    (A0 ++ B0).Nodup ∧ (A1 ++ B1).Nodup ∧ (∀ x ∈ A0 ++ B0, x ∉ A1 ++ B1) ∧
      (∀ x ∈ A0 ++ B0, a ≤ x ∧ x < c) ∧ (∀ x ∈ A1 ++ B1, a ≤ x ∧ x < c) := by
  refine ⟨List.nodup_append.2 ⟨nA0, nB0, fun x hx y hy e => ?_⟩,
    List.nodup_append.2 ⟨nA1, nB1, fun x hx y hy e => ?_⟩, fun x hx hx' => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := rA0 x hx; have := rB0 y hy; omega
  · have := rA1 x hx; have := rB1 y hy; omega
  · rcases List.mem_append.1 hx with h | h <;> rcases List.mem_append.1 hx' with h' | h'
    · exact dA x h h'
    · have := rA0 x h; have := rB1 x h'; omega
    · have := rB0 x h; have := rA1 x h'; omega
    · exact dB x h h'
  · rcases List.mem_append.1 hx with h | h
    · have := rA0 x h; omega
    · have := rB0 x h; omega
  · rcases List.mem_append.1 hx with h | h
    · have := rA1 x h; omega
    · have := rB1 x h; omega

theorem fork_cons {r0 r1 a : Nat} {L0 L1 : List Nat} (hne : r0 ≠ r1) (h0 : r0 < a) (h1 : r1 < a)
    (n0 : L0.Nodup) (n1 : L1.Nodup) (d : ∀ x ∈ L0, x ∉ L1) (rL0 : ∀ x ∈ L0, a ≤ x) (rL1 : ∀ x ∈ L1, a ≤ x) :
    (r0 :: L0).Nodup ∧ (r1 :: L1).Nodup ∧ ∀ x ∈ r0 :: L0, x ∉ r1 :: L1 := by
  refine ⟨List.nodup_cons.2 ⟨fun h => ?_, n0⟩, List.nodup_cons.2 ⟨fun h => ?_, n1⟩, fun x hx hx' => ?_⟩
  · have := rL0 _ h; omega
  · have := rL1 _ h; omega
  · rcases List.mem_cons.1 hx with e | h <;> rcases List.mem_cons.1 hx' with e' | h'
    · omega
    · have := rL1 x h'; omega
    · have := rL0 x h; omega
    · exact d x h h'

/-- **The loop of `+fork-need` returns** on every need. -/
theorem forkNeedGo_ret : ∀ (ned : Need) (g : Gen TM),
    Ret (forkNeedGo ned : CM TM (Need × Need)) g (fun r g' => OnlyRe g g' ∧ ForkOK g.re g'.re ned r.1 r.2) := by
  intro ned
  induction ned with
  | none =>
    intro g
    exact Ret.pure ⟨OnlyRe.refl g, ⟨List.nodup_nil, List.nodup_nil, fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h), Iff.rfl, Iff.rfl, fun _ => ⟨trivial, trivial⟩⟩⟩
  | this r =>
    intro g
    simp only [forkNeedGo]
    refine Ret.bind (re_retR g) fun r0 g1 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (re_retR _) fun r1 g2 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.pure ⟨(OnlyRe.step g).trans (OnlyRe.step _),
      (?_ : ForkOK g.re (g.re + 1 + 1) (Need.this r) (Need.this g.re) (Need.this (g.re + 1)))⟩
    refine ⟨by simp [flattenNeed], by simp [flattenNeed], fun x hx hx' => ?_, fun x hx => ?_, fun x hx => ?_,
      ⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
      fun _ => ⟨trivial, trivial⟩⟩
    · simp only [flattenNeed, List.mem_singleton] at hx hx'; omega
    · simp only [flattenNeed, List.mem_singleton] at hx; omega
    · simp only [flattenNeed, List.mem_singleton] at hx; omega
  | pair p q ihp ihq =>
    intro g
    simp only [forkNeedGo]
    refine Ret.bind (ihp g) fun r1 g1 h1 => ?_
    obtain ⟨h0, h1'⟩ := r1
    obtain ⟨o1, f1⟩ := h1
    refine Ret.bind (ihq g1) fun r2 g2 h2 => ?_
    obtain ⟨t0, t1⟩ := r2
    obtain ⟨o2, f2⟩ := h2
    obtain ⟨j0, j1, jd, jr0, jr1⟩ := fork_join o1.le o2.le f1.nd0 f1.nd1 f2.nd0 f2.nd1 f1.apart f2.apart
      f1.rng0 f1.rng1 f2.rng0 f2.rng1
    exact Ret.pure ⟨o1.trans o2, ⟨by simpa only [flattenNeed] using j0, by simpa only [flattenNeed] using j1,
      by simpa only [flattenNeed] using jd, by simpa only [flattenNeed] using jr0,
      by simpa only [flattenNeed] using jr1,
      ⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
      fun hn => ⟨⟨fun hh => hn.1 ⟨f1.none0.1 hh.1, f2.none0.1 hh.2⟩, (f1.norm hn.2.1).1, (f2.norm hn.2.2).1⟩,
        ⟨fun hh => hn.1 ⟨f1.none1.1 hh.1, f2.none1.1 hh.2⟩, (f1.norm hn.2.1).2, (f2.norm hn.2.2).2⟩⟩⟩⟩
  | both rr hh tt ihh iht =>
    intro g
    simp only [forkNeedGo]
    refine Ret.bind (re_retR g) fun r0 ga h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (re_retR _) fun r1 gb h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (ihh _) fun r1 g1 h1 => ?_
    obtain ⟨h0, h1'⟩ := r1
    obtain ⟨o1, f1⟩ := h1
    refine Ret.bind (iht g1) fun r2 g2 h2 => ?_
    obtain ⟨t0, t1⟩ := r2
    obtain ⟨o2, f2⟩ := h2
    have le1 : g.re + 2 ≤ g1.re := o1.le
    have f1' : ForkOK (g.re + 2) g1.re hh h0 h1' := f1
    obtain ⟨j0, j1, jd, jr0, jr1⟩ := fork_join le1 o2.le f1'.nd0 f1'.nd1 f2.nd0 f2.nd1 f1'.apart f2.apart
      f1'.rng0 f1'.rng1 f2.rng0 f2.rng1
    obtain ⟨c0, c1, cd⟩ := fork_cons (r0 := g.re) (r1 := g.re + 1) (a := g.re + 2) (by omega) (by omega)
      (by omega) j0 j1 jd (fun x hx => (jr0 x hx).1) (fun x hx => (jr1 x hx).1)
    have le2 := o2.le
    refine Ret.pure ⟨((OnlyRe.step g).trans (OnlyRe.step _)).trans (o1.trans o2),
      (?_ : ForkOK g.re g2.re (Need.both rr hh tt) (Need.both g.re h0 t0) (Need.both (g.re + 1) h1' t1))⟩
    refine ⟨by simpa only [flattenNeed] using c0, by simpa only [flattenNeed] using c1,
      by simpa only [flattenNeed] using cd, fun x hx => ?_, fun x hx => ?_,
      ⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
      fun hn => ⟨⟨(f1.norm hn.1).1, (f2.norm hn.2).1⟩, ⟨(f1.norm hn.1).2, (f2.norm hn.2).2⟩⟩⟩
    · simp only [flattenNeed, List.mem_cons] at hx
      rcases hx with e | h
      · omega
      · have := jr0 x h; omega
    · simp only [flattenNeed, List.mem_cons] at hx
      rcases hx with e | h
      · omega
      · have := jr1 x h; omega
  | lax gg rr hh tt ihh iht =>
    intro g
    simp only [forkNeedGo]
    refine Ret.bind (re_retR g) fun r0 ga h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (re_retR _) fun r1 gb h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (re_retR _) fun r2 gc h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (re_retR _) fun r3 gd h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (ihh _) fun r1 g1 h1 => ?_
    obtain ⟨h0, h1'⟩ := r1
    obtain ⟨o1, f1⟩ := h1
    refine Ret.bind (iht g1) fun r2 g2 h2 => ?_
    obtain ⟨t0, t1⟩ := r2
    obtain ⟨o2, f2⟩ := h2
    have le1 : g.re + 4 ≤ g1.re := o1.le
    have f1' : ForkOK (g.re + 4) g1.re hh h0 h1' := f1
    obtain ⟨j0, j1, jd, jr0, jr1⟩ := fork_join le1 o2.le f1'.nd0 f1'.nd1 f2.nd0 f2.nd1 f1'.apart f2.apart
      f1'.rng0 f1'.rng1 f2.rng0 f2.rng1
    obtain ⟨c0, c1, cd⟩ := fork_cons (r0 := g.re + 2) (r1 := g.re + 3) (a := g.re + 4) (by omega) (by omega)
      (by omega) j0 j1 jd (fun x hx => (jr0 x hx).1) (fun x hx => (jr1 x hx).1)
    obtain ⟨e0, e1, ed⟩ := fork_cons (r0 := g.re) (r1 := g.re + 1) (a := g.re + 2) (by omega) (by omega)
      (by omega) c0 c1 cd
      (fun x hx => by
        rcases List.mem_cons.1 hx with e | h
        · omega
        · have := jr0 x h; omega)
      (fun x hx => by
        rcases List.mem_cons.1 hx with e | h
        · omega
        · have := jr1 x h; omega)
    have le2 := o2.le
    refine Ret.pure ⟨((((OnlyRe.step g).trans (OnlyRe.step _)).trans (OnlyRe.step _)).trans (OnlyRe.step _)).trans
        (o1.trans o2),
      (?_ : ForkOK g.re g2.re (Need.lax gg rr hh tt) (Need.lax g.re (g.re + 2) h0 t0)
        (Need.lax (g.re + 1) (g.re + 3) h1' t1))⟩
    refine ⟨by simpa only [flattenNeed] using e0, by simpa only [flattenNeed] using e1,
      by simpa only [flattenNeed] using ed, fun x hx => ?_, fun x hx => ?_,
      ⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
      fun hn => ⟨⟨(f1.norm hn.1).1, (f2.norm hn.2).1⟩, ⟨(f1.norm hn.1).2, (f2.norm hn.2).2⟩⟩⟩
    · simp only [flattenNeed, List.mem_cons] at hx
      rcases hx with e | e | h
      · omega
      · omega
      · have := jr0 x h; omega
    · simp only [flattenNeed, List.mem_cons] at hx
      rcases hx with e | e | h
      · omega
      · omega
      · have := jr1 x h; omega

/-- Needs of one shape have as many registers. -/
theorem shape_flat {a b : Need} (h : Shape a b) : (flattenNeed a).length = (flattenNeed b).length := by
  induction h with
  | none => rfl
  | this a b => rfl
  | pair _ _ ihp ihq => simp only [flattenNeed, List.length_append, ihp, ihq]
  | both a b _ _ ihh iht => simp only [flattenNeed, List.length_cons, List.length_append, ihh, iht]
  | lax g0 r0 g r _ _ ihh iht => simp only [flattenNeed, List.length_cons, List.length_append, ihh, iht]

/-- A fork block that passes an argument passes it to a join block with a parameter. -/
theorem shape_args {a b : Need} (h : Shape a b) : (flattenNeed a).map some ≠ [] → flattenNeed b ≠ [] := by
  intro hn e
  have hl := shape_flat h
  rw [e] at hl
  exact hn (by rw [List.eq_nil_of_length_eq_zero hl]; rfl)

/-- **(TERM) through `+fork-need`**: the join block at the new label `jn` hops to the block `o`; the fork
blocks at the new labels `o0` and `o1` hop to it, with an argument only where it has a parameter. -/
theorem TermB.fork {bl : TM Blob} {bo o o0 o1 jn : Nat} (h : TermB bl bo) {par : List Nat}
    {a0 a1 : List (Option Nat)} (ho : (HoonMap.get bl o).isSome = true)
    (hj : HoonMap.get bl jn = none) (h0 : HoonMap.get bl o0 = none) (h1 : HoonMap.get bl o1 = none)
    (d0 : o0 ≠ jn) (d1 : o1 ≠ jn) (d01 : o1 ≠ o0) (pj : 0 < jn) (p0 : 0 < o0) (p1 : 0 < o1)
    (lj : jn < bo) (l0 : o0 < bo) (l1 : o1 < bo) (hp0 : a0 ≠ [] → par ≠ []) (hp1 : a1 ≠ [] → par ≠ []) :
    TermB (HoonMap.put (HoonMap.put (HoonMap.put bl jn ⟨par, [], Termin.hop (jmp0 o)⟩) o0
      ⟨[], [], Termin.hop ⟨a0, jn⟩⟩) o1 ⟨[], [], Termin.hop ⟨a1, jn⟩⟩) bo := by
  have T1 := h.put_new (b := ⟨par, [], Termin.hop (jmp0 o)⟩) hj pj lj (FinOK.hop ho rfl)
  have g1 : HoonMap.get (HoonMap.put bl jn (⟨par, [], Termin.hop (jmp0 o)⟩ : Blob)) jn =
      some ⟨par, [], Termin.hop (jmp0 o)⟩ := by rw [HoonMap.get_put, ite_eq_left rfl]
  have T2 := T1.put_new (b := ⟨[], [], Termin.hop ⟨a0, jn⟩⟩) (by rw [HoonMap.get_put, ite_eq_right d0]; exact h0)
    p0 l0 (FinOK.hopA g1 hp0)
  exact T2.put_new (by rw [HoonMap.get_put, ite_eq_right d01, HoonMap.get_put, ite_eq_right d1]; exact h1) p1 l1
    (FinOK.hopA (b' := ⟨par, [], Termin.hop (jmp0 o)⟩)
      (by rw [HoonMap.get_put, ite_eq_right (Ne.symm d0)]; exact g1) hp1)

/-- **`+fork-need` returns**: the join block at `bo-gen`, and the two labels as blocks that hop to it.  (TERM)
stays where `o` is a block and `o0`, `o1` are two labels that `+oo` gave, not yet blocks. -/
theorem forkNeed_ret (ned : Need) (o o0 o1 : Nat) (g : Gen TM) :
    Ret (forkNeed ned o o0 o1 : CM TM (Need × Need)) g (fun r g' => ForkOK g.re g'.re ned r.1 r.2 ∧
      g.re ≤ g'.re ∧ g'.bo = g.bo + 1 ∧ g'.drop = g.drop ∧ g'.tags = g.tags ∧
      (g.drop = true → g'.blocks = g.blocks) ∧
      (g.drop = false → g'.blocks = HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
        ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩) o0
        ⟨[], [], Termin.hop ⟨(flattenNeed r.1).map some, g.bo⟩⟩) o1
        ⟨[], [], Termin.hop ⟨(flattenNeed r.2).map some, g.bo⟩⟩) ∧
      (TermOK g → Blk g o → HoonMap.get g.blocks o0 = none → HoonMap.get g.blocks o1 = none → o1 ≠ o0 →
        0 < o0 → 0 < o1 → o0 < g.bo → o1 < g.bo → TermOK g')) := by
  unfold forkNeed
  refine Ret.bind ((forkNeedGo_ret ned g).of_law (Q := fun r _ => Shape r.1 ned ∧ Shape r.2 ned)
    fun r g' e => (by
      obtain ⟨n0, n1⟩ := r
      have hs := forkNeedGo_sem ned g g' n0 n1 e
      exact ⟨hs.2.2.1, hs.2.2.2.1⟩)) fun r g1 h => ?_
  obtain ⟨n0, n1⟩ := r
  obtain ⟨⟨⟨n, hn, rfl⟩, f⟩, sh0, sh1⟩ := h
  by_cases hd : g.drop = true
  · exact ⟨(n0, n1), { g with re := n, bo := g.bo + 1 },
      by simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure], f, hn, rfl, rfl, rfl,
      fun _ => rfl, fun h => (by rw [hd] at h; cases h),
      fun h _ _ _ _ _ _ _ _ => h.le (Nat.le_succ _)⟩
  · have hd' : g.drop = false := by simpa using hd
    let B : Blob := ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩
    let B0 : Blob := ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩
    let B1 : Blob := ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩
    exact ⟨(n0, n1),
      { g with re := n, bo := g.bo + 1, blocks := HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo B) o0 B0) o1 B1 },
      by simp [emit, oo, emir, hd', bind, StateT.bind, Pure.pure, StateT.pure, B, B0, B1], f, hn, rfl, rfl, rfl,
      fun h => absurd h hd, fun _ => rfl,
      fun h hbo h0 h1 d01 p0 p1 l0 l1 => (h.le (Nat.le_succ _)).fork (hbo.resolve_left hd)
        (h.fresh (Nat.le_refl _)) h0 h1 (Nat.ne_of_lt l0) (Nat.ne_of_lt l1) d01 h.loc.pos p0 p1
        (Nat.lt_succ_self _) (Nat.lt_succ_of_lt l0) (Nat.lt_succ_of_lt l1) (shape_args sh0) (shape_args sh1)⟩

/-- **`+fork-sure` returns.** -/
theorem forkSure_ret (sur : Sure LS) (o o0 o1 : Nat) (g : Gen TM) :
    Ret (forkSure sur o o0 o1 : CM TM (Sure LS × Sure LS)) g (fun r g' =>
      r.1.lok = sur.lok ∧ r.2.lok = sur.lok ∧ ForkOK g.re g'.re sur.ned r.1.ned r.2.ned ∧
      g.re ≤ g'.re ∧ g'.bo = g.bo + 1 ∧ g'.drop = g.drop ∧ g'.tags = g.tags ∧
      (g.drop = true → g'.blocks = g.blocks) ∧
      (g.drop = false → g'.blocks = HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
        ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) o0
        ⟨[], [], Termin.hop ⟨(flattenNeed r.1.ned).map some, g.bo⟩⟩) o1
        ⟨[], [], Termin.hop ⟨(flattenNeed r.2.ned).map some, g.bo⟩⟩) ∧
      (TermOK g → Blk g o → HoonMap.get g.blocks o0 = none → HoonMap.get g.blocks o1 = none → o1 ≠ o0 →
        0 < o0 → 0 < o1 → o0 < g.bo → o1 < g.bo → TermOK g')) := by
  unfold forkSure
  refine Ret.bind (forkNeed_ret sur.ned o o0 o1 g) fun r g' h => ?_
  obtain ⟨n0, n1⟩ := r
  exact Ret.pure ⟨rfl, rfl, h⟩

theorem forkHead_frame {g g' : Gen TM} (ht : g'.tags = g.tags)
    (hb : g'.blocks = g.blocks ∨ ∃ B B0 B1 : Blob, g'.blocks =
      HoonMap.put (HoonMap.put (HoonMap.put g.blocks (g.bo + 2) B) g.bo B0) (g.bo + 1) B1) :
    (∀ o b, o < g.bo → HoonMap.get g.blocks o = some b → b.par = [] →
      (∃ b', HoonMap.get g'.blocks o = some b' ∧ b'.par = []) ∨ Join g o) ∧
    (∀ o, o < g.bo → Join g' o → Join g o) :=
  Join.frame (fun x hx => Or.inl (by
    rcases hb with e | ⟨B, B0, B1, e⟩
    · rw [e]
    · rw [e, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put,
        ite_eq_right (by omega)])) (fun _ _ h => by rw [ht] at h; exact h)

/-- The frame of the head of the fork: two labels, the join block and the two fork blocks, all at or above the
old `bo-gen`. -/
theorem forkHead_keeps {g g' : Gen TM} (hre : g.re ≤ g'.re) (hbo : g'.bo = g.bo + 3) (hd : g'.drop = g.drop)
    (ht : g'.tags = g.tags)
    (hb : g'.blocks = g.blocks ∨ ∃ B B0 B1 : Blob, g'.blocks =
      HoonMap.put (HoonMap.put (HoonMap.put g.blocks (g.bo + 2) B) g.bo B0) (g.bo + 1) B1)
    (htm : TermOK g → TermOK g') : KeepsR g g' := by
  refine ⟨⟨hd, fun o h => ?_, fun o h => by rw [ht]; exact h, by omega,
    fun o b t ho hb' hf => ⟨b, t, ?_, hf, Or.inl rfl, fun _ hp => hp⟩, fun o _ h => (by rw [ht]; exact h),
    htm, (forkHead_frame ht hb).1, (forkHead_frame ht hb).2⟩, hre⟩
  · rcases hb with e | ⟨B, B0, B1, e⟩
    · rw [e]; exact h
    · rw [e, HoonMap.get_put]; split
      · rfl
      · rw [HoonMap.get_put]; split
        · rfl
        · rw [HoonMap.get_put]; split
          · rfl
          · exact h
  · rcases hb with e | ⟨B, B0, B1, e⟩
    · rw [e]; exact hb'
    · rw [e, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put,
        ite_eq_right (by omega)]
      exact hb'

/-! ## `+sect` -/

/-- What the threading of `+sect` keeps: the blocks stay, and a block that hops keeps the target of its hop. -/
structure JabKeep (g g' : Gen TM) : Prop where
  drop : g'.drop = g.drop
  tags : g'.tags = g.tags
  bo : g'.bo = g.bo
  re : g.re ≤ g'.re
  blk : ∀ o, (HoonMap.get g.blocks o).isSome = true → (HoonMap.get g'.blocks o).isSome = true
  hop : ∀ o b t, HoonMap.get g.blocks o = some b → b.fin = Termin.hop t →
    ∃ b' t', HoonMap.get g'.blocks o = some b' ∧ b'.fin = Termin.hop t' ∧ t'.there = t.there ∧
      ((HoonMap.get g.tags o).isSome = true → b.par = [] → b'.par = [])
  /-- A block with no parameter keeps having none, unless it is a join. -/
  par : ∀ o b, HoonMap.get g.blocks o = some b → b.par = [] →
    (∃ b', HoonMap.get g'.blocks o = some b' ∧ b'.par = []) ∨ Join g o
  /-- A block that hops afterwards hopped before, to the same block. -/
  back : ∀ o b' t', HoonMap.get g'.blocks o = some b' → b'.fin = Termin.hop t' →
    ∃ b t, HoonMap.get g.blocks o = some b ∧ b.fin = Termin.hop t ∧ t.there = t'.there

theorem JabKeep.low {g g' : Gen TM} (h : JabKeep g g') {o : Nat} (hj : Join g' o) : Join g o := by
  obtain ⟨k, b', t', hk, hb', hf', et, hn⟩ := hj
  obtain ⟨b, t, hb, hf, e⟩ := h.back k b' t' hb' hf'
  exact ⟨k, b, t, hk, hb, hf, e.trans et, by rw [← h.tags]; exact hn⟩

theorem JabKeep.same {g g' : Gen TM} (hd : g'.drop = g.drop) (ht : g'.tags = g.tags) (hbo : g'.bo = g.bo)
    (hre : g.re ≤ g'.re) (hb : g'.blocks = g.blocks) : JabKeep g g' :=
  ⟨hd, ht, hbo, hre, fun _ h => by rw [hb]; exact h, fun o b t h hf => ⟨b, t, by rw [hb]; exact h, hf, rfl, fun _ hp => hp⟩,
    fun o b h hp => Or.inl ⟨b, by rw [hb]; exact h, hp⟩, fun o b' t' h hf => ⟨b', t', by rw [← hb]; exact h, hf, rfl⟩⟩

theorem JabKeep.refl (g : Gen TM) : JabKeep g g := JabKeep.same rfl rfl rfl (Nat.le_refl _) rfl

theorem JabKeep.trans {g g' g'' : Gen TM} (h : JabKeep g g') (h' : JabKeep g' g'') : JabKeep g g'' :=
  ⟨h'.drop.trans h.drop, h'.tags.trans h.tags, h'.bo.trans h.bo, Nat.le_trans h.re h'.re,
    fun o hb => h'.blk o (h.blk o hb), fun o b t hb hf => by
      obtain ⟨b1, t1, hb1, hf1, e1, p1⟩ := h.hop o b t hb hf
      obtain ⟨b2, t2, hb2, hf2, e2, p2⟩ := h'.hop o b1 t1 hb1 hf1
      exact ⟨b2, t2, hb2, hf2, e2.trans e1, fun htg hp => p2 (by rw [h.tags]; exact htg) (p1 htg hp)⟩,
    fun o b hb hp => (h.par o b hb hp).elim (fun ⟨b1, hb1, hp1⟩ => (h'.par o b1 hb1 hp1).imp id h.low) Or.inr,
    fun o b'' t'' hb'' hf'' => by
      obtain ⟨b1, t1, hb1, hf1, e1⟩ := h'.back o b'' t'' hb'' hf''
      obtain ⟨b0, t0, hb0, hf0, e0⟩ := h.back o b1 t1 hb1 hf1
      exact ⟨b0, t0, hb0, hf0, e0.trans e1⟩⟩

theorem JabKeep.keepsR {g g' : Gen TM} (h : JabKeep g g') (htm : TermOK g → TermOK g') : KeepsR g g' :=
  ⟨⟨h.drop, h.blk, fun _ ht => by rw [h.tags]; exact ht, Nat.le_of_eq h.bo.symm,
    fun o b t _ hb hf => (by
      obtain ⟨b', t', hb', hf', e, hp⟩ := h.hop o b t hb hf
      exact ⟨b', t', hb', hf', Or.inl e, hp⟩),
    fun _ _ hn => (by rw [h.tags]; exact hn), htm, fun o b _ hb hp => h.par o b hb hp, fun _ _ hj => h.low hj⟩, h.re⟩

/-- The arguments of the two ends of a fork go with parameters of the join. -/
def ArgPar (acc : SectAcc TM) : Prop :=
  (acc.2.1 ≠ [] → acc.2.2.2 ≠ []) ∧ (acc.2.2.1 ≠ [] → acc.2.2.2 ≠ [])

/-- One step of a `rep` of `+sect` returns: it writes `cond` and takes a register. -/
theorem sectStep_ret (rid : Nat) (yes : Bool) (made : TM (Nat × List Nat)) (acc : SectAcc TM) (k : Nat)
    (g : Gen TM) : Ret (sectStep rid yes made acc k : CM TM (SectAcc TM)) g (fun a g' => JabKeep g g' ∧
      g'.blocks = g.blocks ∧ (acc.2.2.2 ≠ [] → a.2.2.2 ≠ []) ∧ (ArgPar acc → ArgPar a)) := by
  unfold Ret sectStep
  cases hm : HoonMap.get made k with
  | none => exact ⟨_, _, rfl, JabKeep.refl g, rfl, id, id⟩
  | some p =>
    obtain ⟨df, tag⟩ := p
    dsimp only
    split
    · exact ⟨_, _, rfl, JabKeep.refl g, rfl, id, id⟩
    · split
      · exact ⟨_, _, rfl, JabKeep.same rfl rfl rfl (Nat.le_refl _) rfl, rfl, id, id⟩
      · refine ⟨_, _, rfl, JabKeep.same rfl rfl rfl (Nat.le_succ _) rfl, rfl, ?_, ?_⟩
        · cases yes <;> simp
        · cases yes <;> simp [ArgPar]

theorem sectFold_ret (rid : Nat) (yes : Bool) (made : TM (Nat × List Nat)) :
    ∀ (keys : List Nat) (acc : SectAcc TM) (g : Gen TM),
      Ret (keys.foldlM (sectStep rid yes made) acc : CM TM (SectAcc TM)) g (fun a g' => JabKeep g g' ∧
        g'.blocks = g.blocks ∧ (acc.2.2.2 ≠ [] → a.2.2.2 ≠ []) ∧ (ArgPar acc → ArgPar a))
  | [], acc, g => by
    rw [List.foldlM_nil]; exact Ret.pure ⟨JabKeep.refl g, rfl, id, id⟩
  | k :: ks, acc, g => by
    rw [List.foldlM_cons]
    exact Ret.bind (sectStep_ret rid yes made acc k g) fun a g1 h =>
      (sectFold_ret rid yes made ks a g1).mono fun _ _ h' =>
        ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, fun x => h'.2.2.1 (h.2.2.1 x), fun x => h'.2.2.2 (h.2.2.2 x)⟩

/-- `~(jab by blocks)` returns at a block where the gate does, and keeps the target of a hop. -/
theorem jab_ret {g : Gen TM} {o : Nat} {f : Blob → Option Blob} {b b' : Blob}
    (hb : HoonMap.get g.blocks o = some b) (hf : f b = some b')
    (hfin : ∀ t, b.fin = Termin.hop t → ∃ t', b'.fin = Termin.hop t' ∧ t'.there = t.there)
    (hpar : (HoonMap.get g.tags o).isSome = true → b.par = [] → b'.par = [])
    (hpar2 : b.par = [] → b'.par = [] ∨ Join g o)
    (hback : ∀ t', b'.fin = Termin.hop t' → ∃ t, b.fin = Termin.hop t ∧ t.there = t'.there) :
    Ret (jabBlock o f : CM TM Unit) g (fun _ g' => JabKeep g g' ∧
      g'.blocks = HoonMap.put g.blocks o b') := by
  refine ⟨(), { g with blocks := HoonMap.put g.blocks o b' }, by simp [jabBlock, hb, hf], ⟨rfl, rfl, rfl,
    Nat.le_refl _, fun o' h => ?_, fun o' b0 t h0 hf0 => ?_, fun o' b0 h0 hp0 => ?_, fun o' b0 t0 h0 hf0 => ?_⟩, rfl⟩
  rotate_left 2
  · show (∃ b'', HoonMap.get (HoonMap.put g.blocks o b') o' = some b'' ∧ b''.par = []) ∨ Join g o'
    rw [HoonMap.get_put]
    by_cases e : o' = o
    · rw [ite_eq_left e]
      rw [e, hb] at h0
      cases h0
      rw [e]
      exact (hpar2 hp0).imp (fun hp => ⟨b', rfl, hp⟩) id
    · rw [ite_eq_right e]; exact Or.inl ⟨b0, h0, hp0⟩
  · have h0' : HoonMap.get (HoonMap.put g.blocks o b') o' = some b0 := h0
    rw [HoonMap.get_put] at h0'
    by_cases e : o' = o
    · rw [ite_eq_left e] at h0'
      cases h0'
      obtain ⟨t, ht, et⟩ := hback t0 hf0
      exact ⟨b, t, by rw [e]; exact hb, ht, et⟩
    · rw [ite_eq_right e] at h0'; exact ⟨b0, t0, h0', hf0, rfl⟩
  · show (HoonMap.get (HoonMap.put g.blocks o b') o').isSome = true
    rw [HoonMap.get_put]; split
    · rfl
    · exact h
  · show ∃ b'' t', HoonMap.get (HoonMap.put g.blocks o b') o' = some b'' ∧ b''.fin = Termin.hop t' ∧
      t'.there = t.there ∧ ((HoonMap.get g.tags o').isSome = true → b0.par = [] → b''.par = [])
    rw [HoonMap.get_put]
    by_cases e : o' = o
    · rw [ite_eq_left e]
      rw [e, hb] at h0
      cases h0
      obtain ⟨t', ht', e'⟩ := hfin t hf0
      exact ⟨b', t', rfl, ht', e', by rw [e]; exact hpar⟩
    · rw [ite_eq_right e]; exact ⟨b0, t, h0, hf0, rfl, fun _ hp => hp⟩

/-- **The threading of `+sect` returns** where the two fork blocks hop to one block, which is there. -/
theorem sectThread_ret {g : Gen TM} {rid o0 o1 : Nat} (cb cbt : TM (Nat × List Nat)) {b0 b1 bt : Blob}
    {t0 t1 : Jmp} (h0 : HoonMap.get g.blocks o0 = some b0) (f0 : b0.fin = Termin.hop t0)
    (h1 : HoonMap.get g.blocks o1 = some b1) (f1 : b1.fin = Termin.hop t1) (e : t0.there = t1.there)
    (ht : HoonMap.get g.blocks t0.there = some bt) (hnt : HoonMap.get g.tags t0.there = none)
    (hlt : o0 < t0.there) (hn0 : HoonMap.get g.tags o0 = none) :
    Ret (sectThread rid o0 o1 cb cbt : CM TM Unit) g (fun _ g' => JabKeep g g' ∧
      (TermOK g → TermOK g')) := by
  have key : Ret (do
      let acc ← (HoonMapKeys.keys (difM g.cond cbt)).foldlM (sectStep rid true (difM g.cond cbt))
        ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc TM)
      let acc ← (HoonMapKeys.keys (difM cbt cb)).foldlM (sectStep rid false (difM cbt cb)) acc
      jabBlock t0.there (fun b => some { b with par := acc.2.2.2 })
      jabBlock o0 (lensHop acc.2.1)
      jabBlock o1 (lensHop acc.2.2.1) : CM TM Unit) g (fun _ g' => JabKeep g g' ∧ (TermOK g → TermOK g')) := by
    refine Ret.bind (sectFold_ret rid true _ _ _ g) fun a ga ha => ?_
    obtain ⟨ka, ea, gra, apa⟩ := ha
    refine Ret.bind (sectFold_ret rid false _ _ _ ga) fun a' gb hb => ?_
    obtain ⟨kb, eb, grb, apb⟩ := hb
    have kab := ka.trans kb
    have ebl : gb.blocks = g.blocks := eb.trans ea
    have hbt2 : HoonMap.get gb.blocks t0.there = some bt := by rw [ebl]; exact ht
    refine Ret.bind (jab_ret (b' := { bt with par := a'.2.2.2 }) hbt2 rfl (fun t h => ⟨t, h, rfl⟩)
      (fun htg => by rw [kab.tags, hnt] at htg; cases htg)
      (fun _ => Or.inr ⟨o0, b0, t0, hlt, by rw [ebl]; exact h0, f0, rfl, by rw [kab.tags]; exact hn0⟩)
      (fun t h => ⟨t, h, rfl⟩)) fun _ gc hc => ?_
    obtain ⟨kc, ec⟩ := hc
    have kac := kab.trans kc
    obtain ⟨b0', t0', hb0', hf0', e0', -⟩ := kac.hop o0 b0 t0 h0 f0
    refine Ret.bind (jab_ret (b' := { b0' with fin := Termin.hop { t0' with args := a'.2.1 } }) hb0'
      (by simp [lensHop, hf0']) (fun t h => ⟨_, rfl, by rw [hf0'] at h; cases h; rfl⟩) (fun _ hp => hp)
      (fun hp => Or.inl hp) (fun t h => ⟨t0', hf0', by cases h; rfl⟩))
      fun _ gd hd => ?_
    obtain ⟨kd, ed⟩ := hd
    have kad := kac.trans kd
    obtain ⟨b1', t1', hb1', hf1', e1', -⟩ := kad.hop o1 b1 t1 h1 f1
    refine (jab_ret (b' := { b1' with fin := Termin.hop { t1' with args := a'.2.2.1 } }) hb1'
      (by simp [lensHop, hf1']) (fun t h => ⟨_, rfl, by rw [hf1'] at h; cases h; rfl⟩) (fun _ hp => hp)
      (fun hp => Or.inl hp) (fun t h => ⟨t1', hf1', by cases h; rfl⟩)).mono
      fun _ g' he => ?_
    obtain ⟨ke, ee⟩ := he
    refine ⟨kad.trans ke, fun hT => ?_⟩
    -- (TERM): the join gets parameters, then each end gets its arguments
    have hT0 : TermB gb.blocks g.bo := by rw [ebl]; exact hT
    have hap : ArgPar a' := apb (apa ⟨fun hn => (by
        obtain ⟨b', hb', hp⟩ := (hT.loc.fin o0 b0 h0).arity t0 (by rw [f0]; exact List.mem_singleton.2 rfl) hn
        rw [ht] at hb'; cases hb'; exact hp), fun hn => (by
        obtain ⟨b', hb', hp⟩ := (hT.loc.fin o1 b1 h1).arity t1 (by rw [f1]; exact List.mem_singleton.2 rfl) hn
        rw [← e, ht] at hb'; cases hb'; exact hp)⟩)
    have T1 : TermB gc.blocks g.bo := by
      rw [ec]
      exact hT0.put_old hbt2 rfl rfl (hT0.loc.fin _ _ hbt2).nolti (fun x => grb (gra x))
        (hT0.loc.fin _ _ hbt2).arity
    have gt : HoonMap.get gc.blocks t0.there = some { bt with par := a'.2.2.2 } := by
      rw [ec, HoonMap.get_put, ite_eq_left rfl]
    have T2 : TermB gd.blocks g.bo := by
      rw [ed]
      refine T1.put_old hb0' (by rw [hf0']; rfl) (by rw [hf0']; rfl) (fun _ _ _ _ e => by cases e) id
        fun j hj hn => ?_
      have ej : j = { t0' with args := a'.2.1 } := List.mem_singleton.1 hj
      subst ej
      exact ⟨_, (by rw [show ({ t0' with args := a'.2.1 } : Jmp).there = t0.there from e0']; exact gt),
        hap.1 hn⟩
    obtain ⟨bt', gt', hp'⟩ := Ext.put_old (b := { b0' with fin := Termin.hop { t0' with args := a'.2.1 } })
      hb0' id _ _ gt
    have T3 : TermB g'.blocks g.bo := by
      rw [ee]
      refine T2.put_old hb1' (by rw [hf1']; rfl) (by rw [hf1']; rfl) (fun _ _ _ _ e => by cases e) id
        fun j hj hn => ?_
      have ej : j = { t1' with args := a'.2.2.1 } := List.mem_singleton.1 hj
      subst ej
      refine ⟨bt', ?_, hp' (hap.2 hn)⟩
      rw [show ({ t1' with args := a'.2.2.1 } : Jmp).there = t0.there from e1'.trans e.symm, ed]
      exact gt'
    show TermB g'.blocks g'.bo
    rw [(kad.trans ke).bo]; exact T3
  obtain ⟨a, g', eq, hP⟩ := key
  refine ⟨a, g', ?_, hP⟩
  have hne : ¬ (t0.there ≠ t1.there) := fun h => h e
  simp only [sectThread, h0, h1, f0, f1, Option.bind_some, ite_eq_right hne, ht]
  exact eq

/-- **`+sect` returns**: the two blocks where the branches begin, with tags, and the need of the fork. -/
theorem sect_ret (nex0 nex1 : NextL LS) (o0 o1 rid : Nat) (region : List Nat) (cb cbt : TM (Nat × List Nat))
    {g : Gen TM} (ha0 : nex0.th.args = []) (ha1 : nex1.th.args = [])
    (hfork : g.drop = true ∨ ∃ b0 b1 t0 t1, HoonMap.get g.blocks o0 = some b0 ∧ b0.fin = Termin.hop t0 ∧
      HoonMap.get g.blocks o1 = some b1 ∧ b1.fin = Termin.hop t1 ∧ t0.there = t1.there ∧
      (HoonMap.get g.blocks t0.there).isSome = true ∧ o0 < g.bo ∧ o1 < g.bo ∧
      HoonMap.get g.tags o0 = none ∧ HoonMap.get g.tags o1 = none ∧ t0.there < g.bo ∧
      HoonMap.get g.tags t0.there = none ∧ o0 < t0.there) (hb0 : Blk g nex0.th.there) (hb1 : Blk g nex1.th.there) :
    Ret (sect nex0 nex1 o0 o1 (rid :: region) cb cbt : CM TM (Lazy LS × Nat × Nat)) g (fun r g' =>
      r.2.1 = g.bo ∧ r.2.2 = g.bo + 1 ∧
      r.1 = ⟨Sure.bunt, Lazy.side r.2.1 true r.2.1 nex0.laz ++ Lazy.side r.2.1 false r.2.2 nex1.laz⟩ ∧
      KeepsR g g' ∧ g'.bo = g.bo + 2 ∧ Blk g' g.bo ∧ Blk g' (g.bo + 1) ∧ PlainOK g' g.bo ∧
        PlainOK g' (g.bo + 1)) := by
  simp only [sect]
  refine Ret.bind (emit_retB _ g (FinB.hop hb0 ha0)).eqn fun o0b g1 h => ?_
  obtain ⟨⟨k1, rfl, eb1, hbo1⟩, q1⟩ := h
  refine Ret.bind (emit_retB _ g1 (FinB.hop (hb1.keep k1.keep) ha1)).eqn fun o1b g2 h => ?_
  obtain ⟨⟨k2, rfl, eb2, hbo2⟩, q2⟩ := h
  refine Ret.bind (setTag_retT (k1.trans k2) g.bo _ (Nat.le_refl _) (by omega)).eqn fun _ g3 h => ?_
  obtain ⟨⟨k3, tg3, hbo3, -, hbk3, -⟩, q3⟩ := h
  refine Ret.bind (setTag_retT k3 g1.bo _ (by omega) (by omega)).eqn fun _ g4 h => ?_
  obtain ⟨⟨k4, tg4, hbo4, -, hbk4, htg4⟩, q4⟩ := h
  have PL := plainOK_lazy2 q1 q2 q3 q4 rfl rfl rfl rfl
  refine Ret.bind (P := fun x g' => g4 = x ∧ g4 = g') ⟨g4, g4, rfl, rfl, rfl⟩ fun x g5 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  have fin : ∀ g6, JabKeep g4 g6 → (TermOK g4 → TermOK g6) → (KeepsR g g6 ∧ g6.bo = g.bo + 2 ∧ Blk g6 g.bo ∧
      Blk g6 (g.bo + 1) ∧ PlainOK g6 g.bo ∧ PlainOK g6 (g.bo + 1)) := fun g6 k6 htm =>
    ⟨k4.trans (k6.keepsR htm), by rw [k6.bo]; omega,
      (hbk4 _ (hbk3 _ (eb1.keep k2.keep))).keep (k6.keepsR htm).keep,
      (by rw [← hbo1]; exact (hbk4 _ (hbk3 _ eb2)).keep (k6.keepsR htm).keep),
      PL.1.keep (k6.keepsR htm).keep, PL.2.keep (k6.keepsR htm).keep⟩
  by_cases hd : g4.drop = true
  · rw [ite_eq_left hd, ite_eq_right (fun h => h ha0), ite_eq_right (fun h => h ha1)]
    exact Ret.pure ⟨rfl, hbo1, rfl, fin _ (JabKeep.refl _) id⟩
  · rw [ite_eq_right hd]
    have hd0 : ¬ g.drop = true := fun h => hd (k4.keep.drop.trans h)
    obtain ⟨b0, b1, t0, t1, h0, f0, h1, f1, e, ht, l0, l1, n0, n1, lt, nt, lo⟩ := hfork.resolve_left hd0
    obtain ⟨b0', t0', h0', f0', e0, -⟩ := k4.keep.hopU l0 h0 f0 n0
    obtain ⟨b1', t1', h1', f1', e1, -⟩ := k4.keep.hopU l1 h1 f1 n1
    obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp (k4.keep.blk _ ht)
    refine Ret.bind (sectThread_ret cb cbt h0' f0' h1' f1' (by rw [e0, e1]; exact e) (by rw [e0]; exact hbt)
      (by rw [e0]; exact k4.keep.untag _ (Or.inl lt) nt) (by rw [e0]; exact lo)
      (k4.keep.untag _ (Or.inl l0) n0)) fun _ g6 k6 => ?_
    rw [ite_eq_right (fun h => h ha0), ite_eq_right (fun h => h ha1)]
    exact Ret.pure ⟨rfl, hbo1, rfl, fin _ k6.1 k6.2⟩

/-! ## The case at a need with no entry -/

theorem mem_regs_ofSure {x : Nat} {sur : Sure LS} {th : Jmp}
    (h : x ∈ goalRegs (CGoalL.next (ofSure sur) th)) : x ∈ flattenNeed sur.ned := by
  simpa [goalRegs, lazRegs, ofSure, regsE] using h

/-- What the case `%6` hands back at a goal `%next`, whose entries are gone by then: every entry and every
register is new, and no soft label is retired. -/
structure SimplePost (s : GenSf TM) (r : NextL LS) (s' : GenSf TM) : Prop where
  keeps : KeepsF s s'
  fresh : Fresh s'
  need : GoalOK s' r.laz
  stay : ∀ l p, HoonMap.get s.sofp l = some p → HoonMap.get s'.sofp l = some p
  ents : ∀ e ∈ r.laz.ents, s.g.bo ≤ e.o
  regs : ∀ x ∈ lazRegs r.laz, s.g.re ≤ x
  th : ThOK s' r.th
  /-- (ENT): the block handed back is the one `+copy` has made. -/
  ent : EntN s r s'

/-- **`sixNextSimpleCS` returns** (Hoon 4899 to 4940): from `Fresh`, with (LOOK-0) and the normal form of the
sure need of the goal.  Its entries are not read. -/
theorem six_simple {env : CallEnv} {R : RunFn} {p q r : Nomm} (hp : RunKeepsR env mine R p)
    (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q)
    (hhr : Hinted env.cod r) (region : List Nat) (laz : Lazy LS) (th : Jmp)
    {s : GenSf TM} (hf : Fresh s) (hl : Look0 laz.sure) (hn : NoPNN laz.sure.ned) (hth : Blk s.g th.there) :
    Ret (sixNextSimpleCS (R p) (R q) (R r) laz th region)
      s (SimplePost s) := by
  unfold sixNextSimpleCS
  refine Ret.bind (P := fun o s' => o = s.g.bo ∧ s' = ({ s with g := { s.g with bo := s.g.bo + 1 } } : GenSf TM))
    ⟨_, _, rfl, rfl, rfl⟩ fun o0 sa h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (P := fun o s' => o = s.g.bo + 1 ∧
    s' = ({ s with g := { s.g with bo := s.g.bo + 2 } } : GenSf TM)) ⟨_, _, rfl, rfl, rfl⟩ fun o1 sb h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (Ret.liftS (forkSure_ret laz.sure th.there s.g.bo (s.g.bo + 1) _)) fun pr sc h => ?_
  obtain ⟨s0, s1⟩ := pr
  obtain ⟨⟨l0, l1, fk, hre, hbo, hdr, htg, hbd, hbn, htm⟩, hsoft, hsofp⟩ := h
  have hbo' : sc.g.bo = s.g.bo + 3 := hbo
  have hre' : s.g.re ≤ sc.g.re := hre
  have hdr' : sc.g.drop = s.g.drop := hdr
  have htg' : sc.g.tags = s.g.tags := htg
  have hbd' : s.g.drop = true → sc.g.blocks = s.g.blocks := hbd
  have hbn' : s.g.drop = false → sc.g.blocks = HoonMap.put (HoonMap.put (HoonMap.put s.g.blocks (s.g.bo + 2)
      (⟨flattenNeed laz.sure.ned, [], Termin.hop (jmp0 th.there)⟩ : Blob)) s.g.bo
      (⟨[], [], Termin.hop ⟨(flattenNeed s0.ned).map some, s.g.bo + 2⟩⟩ : Blob)) (s.g.bo + 1)
      (⟨[], [], Termin.hop ⟨(flattenNeed s1.ned).map some, s.g.bo + 2⟩⟩ : Blob) := hbn
  have fk' : ForkOK s.g.re sc.g.re laz.sure.ned s0.ned s1.ned := fk
  have hsofp' : sc.sofp = s.sofp := hsofp
  have hsoft' : sc.soft = s.soft := hsoft
  have kR : KeepsR s.g sc.g := forkHead_keeps hre' hbo' hdr' htg' (by
    by_cases hd : s.g.drop = true
    · exact Or.inl (hbd' hd)
    · exact Or.inr ⟨_, _, _, hbn' (by simpa using hd)⟩)
    (fun h => htm (h.le (Nat.le_add_right _ 2)) hth (h.fresh (Nat.le_refl _)) (h.fresh (Nat.le_succ _))
      (Nat.succ_ne_self _) h.loc.pos (Nat.succ_pos _) (by show s.g.bo < s.g.bo + 2; omega)
      (by show s.g.bo + 1 < s.g.bo + 2; omega))
  have hfk : sc.g.drop = true ∨ ∃ b0 b1 t0 t1, HoonMap.get sc.g.blocks s.g.bo = some b0 ∧
      b0.fin = Termin.hop t0 ∧ HoonMap.get sc.g.blocks (s.g.bo + 1) = some b1 ∧ b1.fin = Termin.hop t1 ∧
      t0.there = t1.there ∧ (HoonMap.get sc.g.blocks t0.there).isSome = true ∧ t0.there = s.g.bo + 2 := by
    by_cases hd : s.g.drop = true
    · exact Or.inl (hdr'.trans hd)
    · have e := hbn' (by simpa using hd)
      refine Or.inr ⟨(⟨[], [], Termin.hop ⟨(flattenNeed s0.ned).map some, s.g.bo + 2⟩⟩ : Blob),
        (⟨[], [], Termin.hop ⟨(flattenNeed s1.ned).map some, s.g.bo + 2⟩⟩ : Blob),
        ⟨(flattenNeed s0.ned).map some, s.g.bo + 2⟩, ⟨(flattenNeed s1.ned).map some, s.g.bo + 2⟩,
        ?_, rfl, ?_, rfl, rfl, ?_, rfl⟩
      · rw [e, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]
      · rw [e, HoonMap.get_put, ite_eq_left rfl]
      · show (HoonMap.get sc.g.blocks (s.g.bo + 2)).isSome = true
        rw [e, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put,
          ite_eq_left rfl]
        rfl
  have un0 : HoonMap.get sc.g.tags s.g.bo = none := by rw [htg']; exact (hf _ (Nat.le_refl _)).2.2.1
  have un1 : HoonMap.get sc.g.tags (s.g.bo + 1) = none := by rw [htg']; exact (hf _ (Nat.le_succ _)).2.2.1
  have un2 : HoonMap.get sc.g.tags (s.g.bo + 2) = none := by rw [htg']; exact (hf _ (by omega)).2.2.1
  refine Ret.bind (P := fun rid s' => s' = ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM))
    ⟨_, _, rfl, rfl⟩ fun rid sd h => ?_
  subst h
  refine Ret.bind (P := fun _ s' => s' = ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM))
    ⟨_, _, rfl, rfl⟩ fun cb sd h => ?_
  subst h
  have kD : KeepsL s ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM) :=
    ⟨kR.trans ⟨Keeps.same rfl rfl rfl (Nat.le_refl _), Nat.le_refl _⟩, hsofp', SoftHeads.of_eq hsoft'⟩
  have hfD := hf.keepM kD.keepsM
  have blk0 : Blk ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM).g s.g.bo := by
    rcases hfk with hd | ⟨b0, b1, t0, t1, h0, _, h1, _, _, _⟩
    · exact Or.inl hd
    · exact Or.inr (by show (HoonMap.get sc.g.blocks s.g.bo).isSome = true; rw [h0]; rfl)
  have blk1 : Blk ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM).g (s.g.bo + 1) := by
    rcases hfk with hd | ⟨b0, b1, t0, t1, h0, _, h1, _, _, _⟩
    · exact Or.inl hd
    · exact Or.inr (by show (HoonMap.get sc.g.blocks (s.g.bo + 1)).isSome = true; rw [h1]; rfl)
  have th1 : ThOK ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM) (jmp0 (s.g.bo + 1)) :=
    ⟨rfl, blk1, (by show HoonMap.get sc.sofp (s.g.bo + 1) = none; rw [hsofp']; exact (hf _ (Nat.le_succ _)).1),
      (by show s.g.bo + 1 < sc.g.bo; omega)⟩
  have th0 : ThOK ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM) (jmp0 s.g.bo) :=
    ⟨rfl, blk0, (by show HoonMap.get sc.sofp s.g.bo = none; rw [hsofp']; exact (hf _ (Nat.le_refl _)).1),
      (by show s.g.bo < sc.g.bo; omega)⟩
  have g1ok : GoalOK ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM) (ofSure s1) :=
    GoalOK.of_sure (by unfold Look0; rw [l1]; exact hl) ⟨fk'.nd1, fun x hx => (fk'.rng1 x hx).2⟩ (fk'.norm hn).2
  refine Ret.bind (hr hhr _ (rid :: region) _ hfD (GoalPre.next g1ok th1) (fun e => nomatch e)) fun nex1 sA P1 => ?_
  refine Ret.bind (P := fun _ s' => sA = s') ⟨_, _, rfl, rfl⟩ fun cbt sA' h => ?_
  subst h
  have rA : sc.g.re ≤ sA.g.re := P1.keeps.g.re
  have bA : sc.g.bo ≤ sA.g.bo := P1.keeps.g.keep.bo
  have g0ok : GoalOK sA (ofSure s0) :=
    GoalOK.of_sure (by unfold Look0; rw [l0]; exact hl)
      ⟨fk'.nd0, fun x hx => Nat.lt_of_lt_of_le (fk'.rng0 x hx).2 rA⟩ (fk'.norm hn).1
  refine Ret.bind (hq hhq _ (rid :: region) sA P1.fresh (GoalPre.next g0ok (th0.keepF P1.keeps)) (fun e => nomatch e))
    fun nex0 s2 P2 => ?_
  have hN1 : GoalOK s2 nex1.laz := P1.need.across P2.keeps P2.retire (fun e he g hg => by cases hg)
  have k12 : KeepsF ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM) s2 := P1.keeps.trans P2.keeps
  have b12 : sA.g.bo ≤ s2.g.bo := P2.keeps.g.keep.bo
  have r12 : sA.g.re ≤ s2.g.re := P2.keeps.g.re
  have hsect : s2.g.drop = true ∨ ∃ b0 b1 t0 t1, HoonMap.get s2.g.blocks s.g.bo = some b0 ∧
      b0.fin = Termin.hop t0 ∧ HoonMap.get s2.g.blocks (s.g.bo + 1) = some b1 ∧ b1.fin = Termin.hop t1 ∧
      t0.there = t1.there ∧ (HoonMap.get s2.g.blocks t0.there).isSome = true ∧ s.g.bo < s2.g.bo ∧
      s.g.bo + 1 < s2.g.bo ∧ HoonMap.get s2.g.tags s.g.bo = none ∧ HoonMap.get s2.g.tags (s.g.bo + 1) = none ∧
      t0.there < s2.g.bo ∧ HoonMap.get s2.g.tags t0.there = none ∧ s.g.bo < t0.there := by
    rcases hfk with hd | ⟨b0, b1, t0, t1, h0, f0, h1, f1, e, ht, et⟩
    · exact Or.inl (k12.g.keep.drop.trans hd)
    · obtain ⟨b0', t0', h0', f0', e0, n0⟩ := k12.g.keep.hopU (o := s.g.bo) (by show s.g.bo < sc.g.bo; omega)
        h0 f0 un0
      obtain ⟨b1', t1', h1', f1', e1, n1⟩ := k12.g.keep.hopU (o := s.g.bo + 1)
        (by show s.g.bo + 1 < sc.g.bo; omega) h1 f1 un1
      exact Or.inr ⟨b0', b1', t0', t1', h0', f0', h1', f1', by rw [e0, e1]; exact e,
        by rw [e0]; exact k12.g.keep.blk _ ht, by omega, by omega, n0, n1, by rw [e0, et]; omega,
        by rw [e0, et]; exact k12.g.keep.untag (s.g.bo + 2) (Or.inl (by show s.g.bo + 2 < sc.g.bo; omega)) un2,
        by rw [e0, et]; omega⟩
  refine Ret.bind (Ret.liftS (sect_ret nex0 nex1 s.g.bo (s.g.bo + 1) rid region cb cbt P2.th.args
    (P1.th.keepF P2.keeps).args hsect P2.th.blk (P1.th.keepF P2.keeps).blk)) fun pr s3 h => ?_
  obtain ⟨lazy, yes, nuh⟩ := pr
  obtain ⟨⟨ey, en, el, k3, hbo3, blkY, blkN, tagY, tagN⟩, hsoft3, hsofp3⟩ := h
  have ey' : yes = s2.g.bo := ey
  have en' : nuh = s2.g.bo + 1 := en
  have el' : lazy = ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩ := el
  subst ey' en' el'
  have k23 : KeepsL s2 s3 := ⟨k3, hsofp3, SoftHeads.of_eq hsoft3⟩
  have hbo3' : s3.g.bo = s2.g.bo + 2 := hbo3
  have hf2 : Fresh s2 := P2.fresh
  have hf3 : Fresh s3 := hf2.keepM k23.keepsM
  have npY : HoonMap.get s3.sofp s2.g.bo = none := by rw [k23.sofp]; exact (hf2 _ (Nat.le_refl _)).1
  have npN : HoonMap.get s3.sofp (s2.g.bo + 1) = none := by rw [k23.sofp]; exact (hf2 _ (Nat.le_succ _)).1
  have g0 : GoalOK s3 ⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz⟩ :=
    (P2.need.keepL k23).side _ _ npY blkY tagY (by omega) (fun e he => P2.need.old e he)
  have g1 : GoalOK s3 ⟨Sure.bunt, Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz⟩ :=
    (hN1.keepL k23).side _ _ npN blkN tagN (by omega) (fun e he => by have := hN1.old e he; omega)
  have o0 : ∀ e ∈ nex0.laz.ents, sA.g.bo ≤ e.o := fun e he =>
    (P2.originW e he).elim id fun ⟨e0, h0', _⟩ => (by cases h0')
  have o1 : ∀ e ∈ nex1.laz.ents, sc.g.bo ≤ e.o ∧ e.o < sA.g.bo := fun e he =>
    ⟨(P1.originW e he).elim id fun ⟨e0, h0', _⟩ => (by cases h0'), P1.need.old e he⟩
  have r0 : ∀ x ∈ lazRegs nex0.laz, sA.g.re ≤ x ∨ x ∈ flattenNeed s0.ned := fun x hx =>
    (P2.regOrigin x hx).imp id mem_regs_ofSure
  have r1 : ∀ x ∈ lazRegs nex1.laz, (sc.g.re ≤ x ∨ x ∈ flattenNeed s1.ned) ∧ x < sA.g.re := fun x hx =>
    ⟨(P1.regOrigin x hx).imp id mem_regs_ofSure, P1.need.regsLt x hx⟩
  have hW : GoalOK s3 ⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz⟩ :=
    g0.merge g1 (fun a ha b hb eq => by
      rcases side_o a ha with ea | ⟨a0, ha0, ea⟩ <;> rcases side_o b hb with eb | ⟨b0, hb0, eb⟩
      · omega
      · have := (o1 b0 hb0).2; omega
      · have := P2.need.old a0 ha0; omega
      · have := o0 a0 ha0; have := (o1 b0 hb0).2; omega)
      (fun x hx hx' => by
        have h1 := r1 x (side_regs x hx')
        rcases r0 x (side_regs x hx) with h | h
        · omega
        · have := (fk'.rng0 x h).2
          rcases h1.1 with h' | h'
          · omega
          · exact fk'.apart x h h')
  have hWo : ∀ e ∈ Lazy.side s2.g.bo true s2.g.bo nex0.laz ++ Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz,
      s.g.bo ≤ e.o := fun e he => by
    rcases List.mem_append.1 he with h | h
    · rcases side_o e h with eo | ⟨e0, he0, eo⟩
      · omega
      · have := o0 e0 he0; omega
    · rcases side_o e h with eo | ⟨e0, he0, eo⟩
      · omega
      · have := (o1 e0 he0).1; omega
  have hWr : ∀ x ∈ lazRegs (⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz⟩ : Lazy LS), s.g.re ≤ x := fun x hx => by
    rw [lazRegs_bunt_ents, regsE_append] at hx
    rcases List.mem_append.1 hx with h | h
    · rcases r0 x (side_regs x h) with h' | h'
      · omega
      · exact (fk'.rng0 x h').1
    · rcases (r1 x (side_regs x h)).1 with h' | h'
      · omega
      · exact (fk'.rng1 x h').1
  refine Ret.bind (hp hhp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s3 hf3
    (GoalPre.pick ⟨rfl, blkY, npY, by show s2.g.bo < s3.g.bo; omega⟩
      ⟨rfl, blkN, npN, by show s2.g.bo + 1 < s3.g.bo; omega⟩) (fun e => nomatch e)) fun nexCond s7 P7 => ?_
  have hW7 := hW.across P7.keeps P7.retire (fun e he g hg => by cases hg)
  have hs7 := SoftApart.post (es := (⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz⟩ : Lazy LS).ents) (fun e he g hg => by cases hg) hW.old
    P7.keeps P7.origin
  have ha7 := ApartT.post (g := ofSure Sure.bunt)
    ⟨fun e he x hx => (by cases hx), fun x hx hx' => (by rw [lazRegs_bunt] at hx'; cases hx')⟩ hW P7.originW
    (fun x hx => (P7.regOrigin x hx).imp id fun h => by cases h)
  refine (copyLS_keepsH P7.fresh P7.need hW7 hs7.symm ha7.symm P7.th).mono fun rr s8 P8 => ?_
  obtain ⟨⟨k8, hg8, horg8, hreg8, ht8⟩, hd8⟩ := P8
  have r23 : s2.g.re ≤ s3.g.re := k23.g.re
  have r37 : s3.g.re ≤ s7.g.re := P7.keeps.g.re
  have b37 : s3.g.bo ≤ s7.g.bo := P7.keeps.g.keep.bo
  have entsLo : ∀ e' ∈ rr.laz.ents, s.g.bo ≤ e'.o := fun e' he' => by
    obtain ⟨e, he, eo, _⟩ := horg8 e' he'
    rw [← eo]
    rcases he with he | he
    · rcases P7.originW e he with lo | ⟨e0, h0', _⟩
      · omega
      · cases h0'
    · exact hWo e he
  refine ⟨kD.keepsM.keepsF.trans (P1.keeps.trans (P2.keeps.trans (k23.keepsM.keepsF.trans
      (P7.keeps.trans k8.keepsM.keepsF)))), P7.fresh.keepM k8.keepsM, hg8, fun l p' hl => ?_, entsLo,
    fun x hx => ?_, ht8, ⟨by
      rw [hd8.1]
      exact (kD.keepsM.keepsF.trans (P1.keeps.trans (P2.keeps.trans (k23.keepsM.keepsF.trans
        P7.keeps)))).g.keep.bo, hd8.2⟩⟩
  · have h0 : HoonMap.get ({ sc with g := { sc.g with id := sc.g.id + 1 } } : GenSf TM).sofp l = some p' := by
      show HoonMap.get sc.sofp l = some p'
      rw [hsofp']; exact hl
    have h1 := (P1.retire l p' h0).resolve_right fun ⟨e, he, _⟩ => by cases he
    have h2 := (P2.retire l p' h1).resolve_right fun ⟨e, he, _⟩ => by cases he
    have h3 : HoonMap.get s3.sofp l = some p' := by rw [k23.sofp]; exact h2
    have h7 := (P7.retire l p' h3).resolve_right fun ⟨e, he, _⟩ => by cases he
    rw [k8.sofp]; exact h7
  · rcases hreg8 x hx with lo | h | h
    · omega
    · rcases P7.regOrigin x h with lo | h'
      · omega
      · cases h'
    · exact hWr x h

/-! ## The goal `%next` of the case -/

/-- **What is NEEDED of `+lerf`** (`lerfS`): at a need with an entry that asks something it returns;
where it answers `~` nothing but code was made; where it answers a need, that need has (LOOK-0) and the normal
form, the state has `Fresh`, and a soft label that is gone was the label of an entry of the goal.  Inside are
`+lazy-want`, `+lax-ord`, `+lay-of` of the two branches, `+lazy-soft-ok`, `+need-ord-alloc-regs` on a shape with
`%lax`, `+meet` with `+meet-lax` and `+insert-hop` at the block of each entry, `+copy-need`.  A theorem:
`lerfOK` (`RetLerf.lean`). -/
def LerfOK (lay : Nomm → Lay → Option Lay) (q r : Nomm) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (s : GenSf TM), Fresh s → GoalOK s laz → ThOK s th →
    noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = false →
    Ret (lerfS ⟨laz, th⟩ q r lay : CMS TM (Option (NextL LS))) s (fun res s' =>
      match res with
      | Option.none => KeepsL s s'
      | some n => KeepsF s s' ∧ Fresh s' ∧ Look0 n.laz.sure ∧ NoPNN n.laz.sure.ned ∧ Retire s s' laz.ents ∧
        Blk s'.g n.th.there)

/-- **The goal `%next` of `[%6 p q r]`**, from `LerfOK`, the statement on `+lerf` (the theorem `lerfOK`). -/
theorem sixNext_of {env : CallEnv} {R : RunFn} {p q r : Nomm} (hlerf : LerfOK lay q r)
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) : SixNext env lay R p q r := by
  intro hhp hhq hhr laz th region s hf h0
  obtain ⟨hg, ht⟩ := h0
  unfold sixNextLCS
  cases e : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) with
  | true =>
    rw [ite_eq_right (by simp)]
    exact (six_simple hp hq hr hhp hhq hhr region laz th hf hg.look hg.tidy.norm.1 ht.blk).mono fun rr s' P =>
      ⟨⟨P.keeps, P.fresh, P.need, fun l p' hl' => Or.inl (P.stay l p' hl'),
        fun e' he' _ => Or.inl (P.ents e' he'), fun e' he' => Or.inl (P.ents e' he'),
        fun x hx => Or.inl (P.regs x hx), P.th⟩, P.ent⟩
  | false =>
    rw [ite_eq_left (by simp)]
    refine Ret.bind (hlerf laz th s hf hg ht e) fun res s1 h1 => ?_
    cases res with
    | none =>
      have k1 : KeepsL s s1 := h1
      have b1 : s.g.bo ≤ s1.g.bo := k1.g.keep.bo
      have r1 : s.g.re ≤ s1.g.re := k1.g.re
      refine Ret.bind (kerfS_keeps (nex := ⟨laz, th⟩) (hf.keepM k1.keepsM) (hg.keepL k1)
        (ht.keepF k1.keepsM.keepsF)) fun pr s2 h2 => ?_
      obtain ⟨out, pro⟩ := pr
      obtain ⟨k2, hsame, hbo⟩ := h2
      have b2 : s1.g.bo ≤ s2.g.bo := k2.g.keep.bo
      have r2 : s1.g.re ≤ s2.g.re := k2.g.re
      refine (six_simple hp hq hr hhp hhq hhr region (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)
        ((hf.keepM k1.keepsM).keepM k2) (fun h => HoonSet.mem_empty 0 h) trivial hbo).mono fun rr s' P => ?_
      refine ⟨⟨k1.keepsM.keepsF.trans (k2.keepsF.trans P.keeps), P.fresh, P.need, fun l p' hl' => ?_,
        fun e' he' _ => Or.inl ?_, fun e' he' => Or.inl ?_, fun x hx => Or.inl ?_, P.th⟩,
        P.ent.mono (Nat.le_trans b1 b2)⟩
      · by_cases hx : ∃ e ∈ laz.ents, e.o = l
        · exact Or.inr hx
        · refine Or.inl (P.stay l p' ?_)
          rw [hsame l (fun e he eo => hx ⟨e, he, eo⟩), k1.sofp]; exact hl'
      · have := P.ents e' he'; omega
      · have := P.ents e' he'; omega
      · have := P.regs x hx; omega
    | some n =>
      obtain ⟨k1, f1, l1, n1, rt1, hb1⟩ := h1
      have b1 : s.g.bo ≤ s1.g.bo := k1.g.keep.bo
      have r1 : s.g.re ≤ s1.g.re := k1.g.re
      refine (six_simple hp hq hr hhp hhq hhr region n.laz n.th f1 l1 n1 hb1).mono fun rr s' P => ?_
      refine ⟨⟨k1.trans P.keeps, P.fresh, P.need, fun l p' hl' => (rt1 l p' hl').imp (P.stay l p') id,
        fun e' he' _ => Or.inl ?_, fun e' he' => Or.inl ?_, fun x hx => Or.inl ?_, P.th⟩, P.ent.mono b1⟩
      · have := P.ents e' he'; omega
      · have := P.ents e' he'; omega
      · have := P.regs x hx; omega

/-- **`[%6 p q r]`**, from `LerfOK`, the statement on `+lerf` (the theorem `lerfOK`). -/
theorem runKeeps_n6 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q r : Nomm} (hlerf : LerfOK lay q r)
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) :
    StepKeeps env snd mine lay R (Nomm.n6 p q r) :=
  runKeeps_n6_of (fun hp hq hr => sixNext_of hlerf hp hq hr) hp hq hr

/-- **`[%6 p q r]`** with (ENT): the block handed back is the one the last `+copy` has made. -/
theorem runKeepsE_n6 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q r : Nomm} (hlerf : LerfOK lay q r)
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) :
    StepKeepsE env snd mine lay R (Nomm.n6 p q r) :=
  runKeepsE_n6_of (fun hp hq hr => sixNext_of hlerf hp hq hr) hp hq hr

end Formalization.SkaModel.Total
