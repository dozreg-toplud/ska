import lemmas.Fin.FinLeaves
import lemmas.RunS.RunStepSet
import lemmas.RunS.RunSimSet

/-! # (BAKE): the law of `+bake-need` and of the `%imm` ops that load the baked registers (track FIN, 2026-12-17)

`member` of `+compile-scc-in` (Hoon 3588 to 3608) takes `ned-final`, cuts out of it what the sock of the bell knows
(`+bake-need`, Hoon 3770; the model `bakeNeed`), and puts one `%imm` op per cut register in front of the body of the
entry block.  This file proves `BakeLaw` (`Fin.lean`) at the states of a compile:

1. `bake_fill`, free of the state: on a subject that the sock fits and that has the parts of the residual need, the
   subject has the parts of `ned-final`, and the store by `ned-final` is the store by the residual need with the
   loads put on top.
2. `bake_run`: the block code with the loads in front of the entry block, from the store by the residual need, is
   the block code without them from a store that agrees with the loads put on top.
3. `bake_law`: the two at `MemberSteps`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 0. Small facts -/

/-- No `%both` of the need has two `%none` halves (`+need-ord-alloc-regs` crashes on one, Hoon 6743, as it does on
a `%pair` of two `%none`s: `NoPNN`). -/
def NoBNN : Need → Prop
  | Need.pair p q => NoBNN p ∧ NoBNN q
  | Need.both _ h t => ¬(h = Need.none ∧ t = Need.none) ∧ NoBNN h ∧ NoBNN t
  | Need.lax _ _ h t => NoBNN h ∧ NoBNN t
  | _ => True

theorem alloc_noBNN : ∀ (lo : NeedOrd) (g g' : Gen TM) (l : Need), needOrdAllocRegs lo g = some (l, g') → NoBNN l
  | NeedOrd.none, g, g', l, h => by
    have h' : some (Need.none, g) = some (l, g') := h
    cases h'; trivial
  | NeedOrd.this, g, g', l, h => by
    have h' : some (Need.this g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (l, g') := h
    cases h'; trivial
  | NeedOrd.pair p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨alloc_noBNN p g g1 hh e1, alloc_noBNN q g1 g2 tt e2⟩
  | NeedOrd.both p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨r, g0, e0, h⟩ := bindC_some h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨hc, alloc_noBNN p g0 g1 hh e1, alloc_noBNN q g1 g2 tt e2⟩
  | NeedOrd.lax p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨g0r, g0, e0, h⟩ := bindC_some h
    obtain ⟨r, g0', e0', h⟩ := bindC_some h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨alloc_noBNN p g0' g1 hh e1, alloc_noBNN q g1 g2 tt e2⟩

/-- The loads put on a store: the list is in the Hoon's order (each load was put on the FRONT of `imm`), so its
last element is put first. -/
def puts (l : List (Nat × Noun)) (m : Regs) : Regs := l.foldr (fun p m => HoonMap.put m p.1 (some p.2)) m

theorem puts_append (l1 l2 : List (Nat × Noun)) (m : Regs) : puts (l1 ++ l2) m = puts l1 (puts l2 m) := by
  simp [puts, List.foldr_append]

theorem puts_congr : ∀ (l : List (Nat × Noun)) {m m' : Regs}, (∀ x, HoonMap.get m x = HoonMap.get m' x) →
    ∀ x, HoonMap.get (puts l m) x = HoonMap.get (puts l m') x
  | [], _, _, h, x => h x
  | p :: l, m, m', h, x => by
    show HoonMap.get (HoonMap.put (puts l m) p.1 (some p.2)) x = HoonMap.get (HoonMap.put (puts l m') p.1 (some p.2)) x
    rw [HoonMap.get_put, HoonMap.get_put, puts_congr l h x]

/-- A need whose registers are not loaded is filled the same before and after the loads. -/
theorem fillNeed_puts (f : Form) (n : Need) (v : Noun) : ∀ (l : List (Nat × Noun)) (m : Regs),
    (∀ x ∈ l, x.1 ∉ flattenNeed n) → fillNeed f n v (puts l m) = (fillNeed f n v m).map (puts l)
  | [], m, _ => by
    show fillNeed f n v m = _
    cases fillNeed f n v m <;> rfl
  | p :: l, m, h => by
    show fillNeed f n v (HoonMap.put (puts l m) p.1 (some p.2)) = _
    rw [fillNeed_put f p.1 (some p.2) n v _ (h p (List.mem_cons_self ..)),
      fillNeed_puts f n v l m (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    cases fillNeed f n v m <;> rfl

/-- A need filled on two stores with the same content: both fail, or both are there with the same content. -/
theorem fillNeed_same (f : Form) (n : Need) (v : Noun) {m m' a : Regs}
    (h : ∀ x, HoonMap.get m' x = HoonMap.get m x) (ha : fillNeed f n v m = some a) :
    ∃ a', fillNeed f n v m' = some a' ∧ ∀ x, HoonMap.get a' x = HoonMap.get a x := by
  have hr := fillNeed_agreeD (D := fun _ => True) f n v (m := m) (m' := m') (fun x _ => h x)
  rw [ha] at hr
  cases e : fillNeed f n v m' with
  | none => rw [e] at hr; exact hr.elim
  | some a' => rw [e] at hr; exact ⟨a', rfl, fun x => hr x trivial⟩

theorem consNeed_pair' {a b : Need} (h : ¬(a = Need.none ∧ b = Need.none)) : consNeed a b = Need.pair a b := by
  unfold consNeed
  rw [if_neg h]

theorem bakeTest_true {fits : Noun → Option Bool} {k : Sock} (h : bakeTest fits k = some true) :
    ∃ c d, k = Sock.mk c d ∧ Ca.all c = true ∧ fits d = some true := by
  cases k with
  | void => cases h
  | mk c d =>
    simp only [bakeTest] at h
    by_cases hc : Ca.all c = true
    · rw [if_pos hc] at h; exact ⟨c, d, rfl, hc, h⟩
    · rw [if_neg hc] at h; cases h

/-- The head of a wholly known sock on a cell is wholly known. -/
theorem hed_all {c : Cape} (a b : Noun) (h : Ca.all c = true) :
    ∃ c', So.hed (Sock.mk c (Noun.cell a b)) = Sock.mk c' a ∧ Ca.all c' = true := by
  cases c with
  | yes => exact ⟨Cape.yes, rfl, rfl⟩
  | no => cases h
  | cell ch ct =>
    simp only [Ca.all, Bool.and_eq_true] at h
    exact ⟨ch, rfl, h.1⟩

theorem tel_all {c : Cape} (a b : Noun) (h : Ca.all c = true) :
    ∃ c', So.tel (Sock.mk c (Noun.cell a b)) = Sock.mk c' b ∧ Ca.all c' = true := by
  cases c with
  | yes => exact ⟨Cape.yes, rfl, rfl⟩
  | no => cases h
  | cell ch ct =>
    simp only [Ca.all, Bool.and_eq_true] at h
    exact ⟨ct, rfl, h.2⟩

/-- A sock whose head knows something fits cells only. -/
theorem cell_of_hed {k : Sock} {subj : Noun} {c : Cape} {d : Noun} (hf : SkaModel.Fits k subj)
    (hh : So.hed k = Sock.mk c d) (hc : c.isNo = false) : ∃ a b, subj = Noun.cell a b := by
  cases k with
  | void => exact absurd hf id
  | mk kc kd =>
    cases kc with
    | no => cases hh; cases hc
    | yes =>
      cases kd with
      | atom _ => cases hh; cases hc
      | cell x y => exact ⟨x, y, hf⟩
    | cell ch ct =>
      cases kd with
      | atom _ => cases hh; cases hc
      | cell x y =>
        cases hh
        simp only [SkaModel.Fits, FitsCape] at hf
        rcases hf with hno | ⟨dh, dt, nh, nt, _, hn, _, _⟩
        · simp only [Bool.and_eq_true] at hno
          rw [hno.1] at hc; cases hc
        · exact ⟨nh, nt, hn⟩

theorem cell_of_tel {k : Sock} {subj : Noun} {c : Cape} {d : Noun} (hf : SkaModel.Fits k subj)
    (hh : So.tel k = Sock.mk c d) (hc : c.isNo = false) : ∃ a b, subj = Noun.cell a b := by
  cases k with
  | void => exact absurd hf id
  | mk kc kd =>
    cases kc with
    | no => cases hh; cases hc
    | yes =>
      cases kd with
      | atom _ => cases hh; cases hc
      | cell x y => exact ⟨x, y, hf⟩
    | cell ch ct =>
      cases kd with
      | atom _ => cases hh; cases hc
      | cell x y =>
        cases hh
        simp only [SkaModel.Fits, FitsCape] at hf
        rcases hf with hno | ⟨dh, dt, nh, nt, _, hn, _, _⟩
        · simp only [Bool.and_eq_true] at hno
          rw [hno.2] at hc; cases hc
        · exact ⟨nh, nt, hn⟩

/-- `+need-fits` says yes of a pair or of a `%both` on cells only, and then of the two halves. -/
theorem needFits_pair {p q : Need} {d : Noun} (h : needFits (Need.pair p q) d = some true) :
    ∃ a b, d = Noun.cell a b ∧ needFits p a = some true ∧ needFits q b = some true := by
  cases d with
  | atom _ => cases h
  | cell a b =>
    simp only [needFits] at h
    cases e : needFits p a with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      cases x with
      | false => cases h
      | true => exact ⟨a, b, rfl, e, h⟩

theorem needFits_both {r : Nat} {p q : Need} {d : Noun} (h : needFits (Need.both r p q) d = some true) :
    ∃ a b, d = Noun.cell a b ∧ needFits p a = some true ∧ needFits q b = some true := by
  cases d with
  | atom _ => cases h
  | cell a b =>
    simp only [needFits] at h
    cases e : needFits p a with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      cases x with
      | false => cases h
      | true => exact ⟨a, b, rfl, e, h⟩

/-! ## 1. A part baked whole -/

/-- The trap `all` of `+bake-need` at a wholly known sock whose data fits the need: the data has the parts of the
need, and the store by the need is the loads put on the store. -/
theorem bakeAll_fill : ∀ (ned : Need) (c : Cape) (d : Noun) (imm i : List (Nat × Noun)),
    bakeAll ned (Sock.mk c d) imm = some i → Ca.all c = true → needFits ned d = some true →
    ∀ m0 : Regs, ∃ new mF, i = new ++ imm ∧ (∀ x ∈ new, x.1 ∈ flattenNeed ned) ∧
      fillNeed whole ned d m0 = some mF ∧ ∀ x, HoonMap.get mF x = HoonMap.get (puts new m0) x
  | Need.none, c, d, imm, i, h, _, _, m0 => by
    cases h
    exact ⟨[], m0, rfl, fun x hx => (by cases hx), fillNeed_none _ _ _, fun _ => rfl⟩
  | Need.this r, c, d, imm, i, h, _, _, m0 => by
    cases h
    exact ⟨[(r, d)], _, rfl, fun x hx => (by simp at hx; rw [hx]; simp [flattenNeed]), rfl, fun _ => rfl⟩
  | Need.lax _ _ _ _, c, d, imm, i, h, _, _, _ => by cases h
  | Need.pair p q, c, d, imm, i, h, hc, hfit, m0 => by
    obtain ⟨a, b, rfl, hfa, hfb⟩ := needFits_pair hfit
    obtain ⟨c1, e1, hc1⟩ := hed_all a b hc
    obtain ⟨c2, e2, hc2⟩ := tel_all a b hc
    simp only [bakeAll] at h
    cases hp : bakeAll p (So.hed (Sock.mk c (Noun.cell a b))) imm with
    | none => rw [hp] at h; cases h
    | some i1 =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      rw [e1] at hp; rw [e2] at h
      obtain ⟨n1, mF1, rfl, hk1, hf1, hg1⟩ := bakeAll_fill p c1 a imm i1 hp hc1 hfa m0
      obtain ⟨n2, mF2, rfl, hk2, hf2, hg2⟩ := bakeAll_fill q c2 b _ i h hc2 hfb mF1
      refine ⟨n2 ++ n1, mF2, by simp, ?_, by simp [fillNeed, hf1, hf2], fun x => ?_⟩
      · intro x hx
        simp only [flattenNeed, List.mem_append] at hx ⊢
        exact hx.elim (fun h => Or.inr (hk2 x h)) (fun h => Or.inl (hk1 x h))
      · rw [puts_append, hg2 x]; exact puts_congr n2 hg1 x
  | Need.both r p q, c, d, imm, i, h, hc, hfit, m0 => by
    obtain ⟨a, b, rfl, hfa, hfb⟩ := needFits_both hfit
    obtain ⟨c1, e1, hc1⟩ := hed_all a b hc
    obtain ⟨c2, e2, hc2⟩ := tel_all a b hc
    simp only [bakeAll, knownData, Option.bind_some] at h
    cases hp : bakeAll p (So.hed (Sock.mk c (Noun.cell a b))) ((r, Noun.cell a b) :: imm) with
    | none => rw [hp] at h; cases h
    | some i1 =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      rw [e1] at hp; rw [e2] at h
      obtain ⟨n1, mF1, rfl, hk1, hf1, hg1⟩ := bakeAll_fill p c1 a _ i1 hp hc1 hfa
        (HoonMap.put m0 r (some (Noun.cell a b)))
      obtain ⟨n2, mF2, rfl, hk2, hf2, hg2⟩ := bakeAll_fill q c2 b _ i h hc2 hfb mF1
      refine ⟨n2 ++ n1 ++ [(r, Noun.cell a b)], mF2, by simp, ?_, by simp [fillNeed, hf1, hf2], fun x => ?_⟩
      · intro x hx
        simp only [flattenNeed, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with (h | h) | h | h
        · exact Or.inr (Or.inr (hk2 x h))
        · exact Or.inr (Or.inl (hk1 x h))
        · rw [h]; exact Or.inl rfl
        · cases h
      · rw [List.append_assoc, puts_append, hg2 x]
        exact puts_congr n2 (fun y => by rw [hg1 y, puts_append]; rfl) x

/-! ## 2. What is baked to nothing was known -/

theorem known_of_hed {k : Sock} {c : Cape} {d : Noun} (hh : So.hed k = Sock.mk c d) (hc : c.isNo = false) :
    ∃ c' d', k = Sock.mk c' d' ∧ c'.isNo = false := by
  cases k with
  | void => cases hh
  | mk kc kd =>
    cases kc with
    | no => cases hh; cases hc
    | yes => exact ⟨_, _, rfl, rfl⟩
    | cell ch ct =>
      cases kd with
      | atom _ => cases hh; cases hc
      | cell x y =>
        cases hh
        exact ⟨_, _, rfl, by simp [Cape.isNo, hc]⟩

theorem known_of_tel {k : Sock} {c : Cape} {d : Noun} (hh : So.tel k = Sock.mk c d) (hc : c.isNo = false) :
    ∃ c' d', k = Sock.mk c' d' ∧ c'.isNo = false := by
  cases k with
  | void => cases hh
  | mk kc kd =>
    cases kc with
    | no => cases hh; cases hc
    | yes => exact ⟨_, _, rfl, rfl⟩
    | cell ch ct =>
      cases kd with
      | atom _ => cases hh; cases hc
      | cell x y =>
        cases hh
        exact ⟨_, _, rfl, by simp [Cape.isNo, hc]⟩

theorem bake_whole_known {fits : Noun → Option Bool} {k : Sock} (h : bakeTest fits k = some true) :
    ∃ c d, k = Sock.mk c d ∧ c.isNo = false := by
  obtain ⟨c, d, rfl, hc, _⟩ := bakeTest_true h
  exact ⟨c, d, rfl, all_isNo hc⟩

/-- A need that is not `%none`, holds no pair of two `%none`s and is baked to `%none`: the sock knows something
there. -/
theorem bake_none_known : ∀ (ned : Need) (k : Sock) (imm i : List (Nat × Noun)),
    bakeGo ned k imm = some (Need.none, i) → ned ≠ Need.none → NoPNN ned → ∃ c d, k = Sock.mk c d ∧ c.isNo = false
  | Need.none, _, _, _, _, hne, _ => absurd rfl hne
  | Need.this r, k, imm, i, h, _, _ => by
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.this r)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      cases fit with
      | true => exact bake_whole_known ht
      | false => rw [ht] at h; cases h
  | Need.lax g r hh t, k, imm, i, h, _, _ => by
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.lax g r hh t)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      cases fit with
      | true => exact bake_whole_known ht
      | false => rw [ht] at h; cases h
  | Need.pair p q, k, imm, i, h, _, hn => by
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.pair p q)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      cases fit with
      | true => exact bake_whole_known ht
      | false =>
        rw [ht] at h
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases hp : bakeGo p (So.hed k) imm with
        | none => rw [hp] at h; cases h
        | some l =>
          rw [hp] at h
          simp only [Option.bind_some] at h
          cases hq : bakeGo q (So.tel k) l.2 with
          | none => rw [hq] at h; cases h
          | some rr =>
            rw [hq] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨e1, e2⟩ := consNeed_none h.1
            obtain ⟨l1, l2⟩ := l
            obtain ⟨r1, r2⟩ := rr
            cases e1; cases e2
            by_cases hpn : p = Need.none
            · have hqn : q ≠ Need.none := fun e => hn.1 ⟨hpn, e⟩
              obtain ⟨c, d, hk, hc⟩ := bake_none_known q _ _ _ hq hqn hn.2.2
              exact known_of_tel hk hc
            · obtain ⟨c, d, hk, hc⟩ := bake_none_known p _ _ _ hp hpn hn.2.1
              exact known_of_hed hk hc
  | Need.both r hh t, k, imm, i, h, _, _ => by
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.both r hh t)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      cases fit with
      | true => exact bake_whole_known ht
      | false =>
        rw [ht] at h
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases hp : bakeGo hh (So.hed k) imm with
        | none => rw [hp] at h; cases h
        | some l =>
          rw [hp] at h
          simp only [Option.bind_some] at h
          cases hq : bakeGo t (So.tel k) l.2 with
          | none => rw [hq] at h; cases h
          | some rr =>
            rw [hq] at h
            simp only [Option.map_some, Option.some.injEq] at h
            split at h <;> cases h

/-! ## 3. The loop of `+bake-need`, one step -/

/-- One step of the loop of `+bake-need`: the part is baked whole, or the walk goes into the halves. -/
theorem bakeGo_inv {ned : Need} {k : Sock} {imm : List (Nat × Noun)} {res : Need × List (Nat × Noun)}
    (h : bakeGo ned k imm = some res) :
    (bakeTest (needFits ned) k = some true ∧ ∃ i, bakeAll ned k imm = some i ∧ res = (Need.none, i)) ∨
    (bakeTest (needFits ned) k = some false ∧
      match ned with
      | Need.none => res = (Need.none, imm)
      | Need.this r => res = (Need.this r, imm)
      | Need.lax _ _ _ _ => False
      | Need.pair p q => ∃ l rr, bakeGo p (So.hed k) imm = some l ∧ bakeGo q (So.tel k) l.2 = some rr ∧
          res = (consNeed l.1 rr.1, rr.2)
      | Need.both r hh t => ∃ l rr, bakeGo hh (So.hed k) imm = some l ∧ bakeGo t (So.tel k) l.2 = some rr ∧
          res = (if l.1 = Need.none ∧ rr.1 = Need.none then Need.this r else Need.both r l.1 rr.1, rr.2)) := by
  cases ned with
  | none =>
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits Need.none) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      rw [ht] at h
      cases fit with
      | true =>
        simp only [Option.bind_some, if_true] at h
        cases ha : bakeAll Need.none k imm with
        | none => rw [ha] at h; cases h
        | some i => rw [ha] at h; cases h; exact Or.inl ⟨rfl, i, rfl, rfl⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases h; exact Or.inr ⟨rfl, rfl⟩
  | this r =>
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.this r)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      rw [ht] at h
      cases fit with
      | true =>
        simp only [Option.bind_some, if_true] at h
        cases ha : bakeAll (Need.this r) k imm with
        | none => rw [ha] at h; cases h
        | some i => rw [ha] at h; cases h; exact Or.inl ⟨rfl, i, rfl, rfl⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases h; exact Or.inr ⟨rfl, rfl⟩
  | lax g r hh t =>
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.lax g r hh t)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      rw [ht] at h
      cases fit with
      | true =>
        simp only [Option.bind_some, if_true] at h
        cases ha : bakeAll (Need.lax g r hh t) k imm with
        | none => rw [ha] at h; cases h
        | some i => rw [ha] at h; cases h; exact Or.inl ⟨rfl, i, rfl, rfl⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases h
  | pair p q =>
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.pair p q)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      rw [ht] at h
      cases fit with
      | true =>
        simp only [Option.bind_some, if_true] at h
        cases ha : bakeAll (Need.pair p q) k imm with
        | none => rw [ha] at h; cases h
        | some i => rw [ha] at h; cases h; exact Or.inl ⟨rfl, i, rfl, rfl⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases hp : bakeGo p (So.hed k) imm with
        | none => rw [hp] at h; cases h
        | some l =>
          rw [hp] at h
          simp only [Option.bind_some] at h
          cases hq : bakeGo q (So.tel k) l.2 with
          | none => rw [hq] at h; cases h
          | some rr =>
            rw [hq] at h
            cases h
            exact Or.inr ⟨rfl, l, rr, hp, hq, rfl⟩
  | both r hh t =>
    simp only [bakeGo] at h
    cases ht : bakeTest (needFits (Need.both r hh t)) k with
    | none => rw [ht] at h; cases h
    | some fit =>
      rw [ht] at h
      cases fit with
      | true =>
        simp only [Option.bind_some, if_true] at h
        cases ha : bakeAll (Need.both r hh t) k imm with
        | none => rw [ha] at h; cases h
        | some i => rw [ha] at h; cases h; exact Or.inl ⟨rfl, i, rfl, rfl⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, if_false] at h
        cases hp : bakeGo hh (So.hed k) imm with
        | none => rw [hp] at h; cases h
        | some l =>
          rw [hp] at h
          simp only [Option.bind_some] at h
          cases hq : bakeGo t (So.tel k) l.2 with
          | none => rw [hq] at h; cases h
          | some rr =>
            rw [hq] at h
            simp only [Option.map_some, Option.some.injEq] at h
            refine Or.inr ⟨rfl, l, rr, hp, hq, ?_⟩
            rw [← h]
            by_cases hcn : l.1 = Need.none ∧ rr.1 = Need.none
            · rw [if_pos hcn, hcn.1, hcn.2]; rfl
            · rw [if_neg hcn, consNeed_pair' hcn]

/-- The residual need names no register that the need does not name. -/
theorem bake_sub : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (res : Need × List (Nat × Noun)),
    bakeGo ned k imm = some res → ∀ x ∈ flattenNeed res.1, x ∈ flattenNeed ned
  | Need.none, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · exact hx
    · cases hr; exact hx
  | Need.this r, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · cases hx
    · cases hr; exact hx
  | Need.lax _ _ _ _, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · cases hx
    · exact hr.elim
  | Need.pair p q, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · cases hx
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      have hx' : x ∈ flattenNeed (consNeed l.1 rr.1) := hx
      rw [flatten_consNeed] at hx'
      simp only [flattenNeed, List.mem_append] at hx' ⊢
      exact hx'.elim (fun e => Or.inl (bake_sub p _ _ _ hp x e)) (fun e => Or.inr (bake_sub q _ _ _ hq x e))
  | Need.both r hh t, k, imm, res, h, x, hx => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · cases hx
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      have hx' : x ∈ flattenNeed (if l.1 = Need.none ∧ rr.1 = Need.none then Need.this r else Need.both r l.1 rr.1) := hx
      by_cases hcn : l.1 = Need.none ∧ rr.1 = Need.none
      · rw [if_pos hcn] at hx'
        simp only [flattenNeed, List.mem_singleton] at hx'
        simp [flattenNeed, hx']
      · rw [if_neg hcn] at hx'
        simp only [flattenNeed, List.mem_cons, List.mem_append] at hx' ⊢
        rcases hx' with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (bake_sub hh _ _ _ hp x e))
        · exact Or.inr (Or.inr (bake_sub t _ _ _ hq x e))

/-! ## 4. `bake_fill` -/

/-- What `bake_fill` says of one walk of the loop. -/
def BakeFill (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (res : Need × List (Nat × Noun)) : Prop :=
  ∀ subj, SkaModel.Fits k subj → ∀ m0 mB : Regs, fillNeed whole res.1 subj m0 = some mB →
    ∃ new mF, res.2 = new ++ imm ∧ (∀ x ∈ new, x.1 ∈ flattenNeed ned) ∧
      fillNeed whole ned subj m0 = some mF ∧ ∀ x, HoonMap.get mF x = HoonMap.get (puts new mB) x

theorem bake_whole {ned : Need} {k : Sock} {imm i : List (Nat × Noun)}
    (ht : bakeTest (needFits ned) k = some true) (ha : bakeAll ned k imm = some i) :
    BakeFill ned k imm (Need.none, i) := by
  obtain ⟨c, d, rfl, hc, hfit⟩ := bakeTest_true ht
  intro subj hf m0 mB hm
  have hs : subj = d := all_fits hc hf
  subst hs
  have hm' : fillNeed whole Need.none subj m0 = some mB := hm
  rw [fillNeed_none] at hm'
  cases hm'
  exact bakeAll_fill ned c subj imm i ha hc hfit m0

/-- Two halves baked to `%none`, of which one was not `%none`: the subject is a cell. -/
theorem bake_cell {p q : Need} {k : Sock} {imm : List (Nat × Noun)} {l rr : Need × List (Nat × Noun)}
    (hp : bakeGo p (So.hed k) imm = some l) (hq : bakeGo q (So.tel k) l.2 = some rr)
    (h1 : l.1 = Need.none) (h2 : rr.1 = Need.none) (hne : ¬(p = Need.none ∧ q = Need.none))
    (np : NoPNN p) (nq : NoPNN q) {subj : Noun} (hf : SkaModel.Fits k subj) : ∃ a b, subj = Noun.cell a b := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := rr
  simp only at h1 h2
  subst h1; subst h2
  by_cases hpn : p = Need.none
  · obtain ⟨c, d, hk, hc⟩ := bake_none_known q _ _ _ hq (fun e => hne ⟨hpn, e⟩) nq
    exact cell_of_tel hf hk hc
  · obtain ⟨c, d, hk, hc⟩ := bake_none_known p _ _ _ hp hpn np
    exact cell_of_hed hf hk hc

/-- The two halves of a cell, from the laws of the halves. -/
theorem bake_two {p q : Need} {k : Sock} {imm : List (Nat × Noun)} {l rr : Need × List (Nat × Noun)}
    (hP : BakeFill p (So.hed k) imm l) (hQ : BakeFill q (So.tel k) l.2 rr)
    (hsub : ∀ x ∈ flattenNeed rr.1, x ∈ flattenNeed q)
    (hdis : ∀ x ∈ flattenNeed p, ∀ y ∈ flattenNeed q, x ≠ y) {a b : Noun}
    (hf : SkaModel.Fits k (Noun.cell a b))
    (M0 m1 mB : Regs) (h1 : fillNeed whole l.1 a M0 = some m1) (h2 : fillNeed whole rr.1 b m1 = some mB) :
    ∃ new mF, rr.2 = new ++ imm ∧ (∀ x ∈ new, x.1 ∈ flattenNeed p ++ flattenNeed q) ∧
      (fillNeed whole p a M0).bind (fillNeed whole q b) = some mF ∧
      ∀ x, HoonMap.get mF x = HoonMap.get (puts new mB) x := by
  obtain ⟨n1, mF1, e1, hk1, hf1, hg1⟩ := hP a (hed_fits hf) M0 m1 h1
  have h2' : fillNeed whole rr.1 b (puts n1 m1) = some (puts n1 mB) := by
    rw [fillNeed_puts whole rr.1 b n1 m1 (fun x hx hin => hdis _ (hk1 x hx) _ (hsub _ hin) rfl), h2]; rfl
  obtain ⟨n2, mF2, e2, hk2, hf2, hg2⟩ := hQ b (tel_fits hf) _ _ h2'
  obtain ⟨mF, hfF, hgF⟩ := fillNeed_same whole q b hg1 hf2
  refine ⟨n2 ++ n1, mF, by rw [e2, e1, List.append_assoc], ?_, by rw [hf1]; exact hfF, fun x => ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx ⊢
    exact hx.elim (fun e => Or.inr (hk2 x e)) (fun e => Or.inl (hk1 x e))
  · rw [hgF x, hg2 x, puts_append]

/-- **`bake_fill`**: `+bake-need` on a need whose registers are distinct and that holds no pair and no `%both` of
two `%none`s.  On a subject that the sock fits and that has the parts of the residual need: the new loads are put
on the front of `imm` and load registers of the need, the subject has the parts of the need, and the store by the
need is the store by the residual need with the new loads put on it. -/
theorem bake_fill : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (res : Need × List (Nat × Noun)),
    bakeGo ned k imm = some res → NoPNN ned → NoBNN ned → (flattenNeed ned).Nodup → BakeFill ned k imm res
  | Need.none, k, imm, res, h, _, _, _ => by
    rcases bakeGo_inv h with ⟨ht, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bake_whole ht ha
    · cases hr
      intro subj _ m0 mB hm
      exact ⟨[], mB, rfl, fun x hx => (by cases hx), hm, fun _ => rfl⟩
  | Need.this r, k, imm, res, h, _, _, _ => by
    rcases bakeGo_inv h with ⟨ht, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bake_whole ht ha
    · cases hr
      intro subj _ m0 mB hm
      exact ⟨[], mB, rfl, fun x hx => (by cases hx), hm, fun _ => rfl⟩
  | Need.lax _ _ _ _, k, imm, res, h, _, _, _ => by
    rcases bakeGo_inv h with ⟨ht, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bake_whole ht ha
    · exact hr.elim
  | Need.pair p q, k, imm, res, h, hn, hb, hd => by
    rcases bakeGo_inv h with ⟨ht, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bake_whole ht ha
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      have hd' : (flattenNeed p ++ flattenNeed q).Nodup := hd
      rw [List.nodup_append] at hd'
      have hP := bake_fill p _ _ _ hp hn.2.1 hb.1 hd'.1
      have hQ := bake_fill q _ _ _ hq hn.2.2 hb.2 hd'.2.1
      intro subj hf m0 mB hm
      have hm' : fillNeed whole (consNeed l.1 rr.1) subj m0 = some mB := hm
      have hcell : ∃ a b, subj = Noun.cell a b := by
        by_cases hcn : l.1 = Need.none ∧ rr.1 = Need.none
        · exact bake_cell hp hq hcn.1 hcn.2 hn.1 hn.2.1 hn.2.2 hf
        · rw [consNeed_pair' hcn] at hm'
          cases subj with
          | atom z => simp [fillNeed] at hm'
          | cell a b => exact ⟨a, b, rfl⟩
      obtain ⟨a, b, rfl⟩ := hcell
      rw [fillNeed_consNeed] at hm'
      cases h1 : fillNeed whole l.1 a m0 with
      | none => rw [h1] at hm'; cases hm'
      | some m1 =>
        rw [h1] at hm'
        obtain ⟨new, mF, e, hk, hfl, hg⟩ := bake_two hP hQ (bake_sub q _ _ _ hq) hd'.2.2 hf m0 m1 mB h1 hm'
        exact ⟨new, mF, e, hk, hfl, hg⟩
  | Need.both r hh t, k, imm, res, h, hn, hb, hd => by
    rcases bakeGo_inv h with ⟨ht, i, ha, rfl⟩ | ⟨_, hr⟩
    · exact bake_whole ht ha
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      have hd0 : (r :: (flattenNeed hh ++ flattenNeed t)).Nodup := hd
      rw [List.nodup_cons, List.nodup_append] at hd0
      obtain ⟨_, hd'⟩ := hd0
      have hP := bake_fill hh _ _ _ hp hn.1 hb.2.1 hd'.1
      have hQ := bake_fill t _ _ _ hq hn.2 hb.2.2 hd'.2.1
      intro subj hf m0 mB hm
      have hm' : fillNeed whole (if l.1 = Need.none ∧ rr.1 = Need.none then Need.this r else Need.both r l.1 rr.1)
          subj m0 = some mB := hm
      have key : ∃ a b m1, subj = Noun.cell a b ∧
          fillNeed whole l.1 a (HoonMap.put m0 r (some (Noun.cell a b))) = some m1 ∧
          fillNeed whole rr.1 b m1 = some mB := by
        by_cases hcn : l.1 = Need.none ∧ rr.1 = Need.none
        · obtain ⟨a, b, rfl⟩ := bake_cell hp hq hcn.1 hcn.2 hb.1 hn.1 hn.2 hf
          rw [if_pos hcn] at hm'
          refine ⟨a, b, _, rfl, by rw [hcn.1]; exact fillNeed_none _ _ _, ?_⟩
          rw [hcn.2, fillNeed_none]
          exact hm'
        · rw [if_neg hcn] at hm'
          cases subj with
          | atom z => simp [fillNeed] at hm'
          | cell a b =>
            simp only [fillNeed] at hm'
            cases h1 : fillNeed whole l.1 a (HoonMap.put m0 r (some (Noun.cell a b))) with
            | none => rw [h1] at hm'; cases hm'
            | some m1 => rw [h1] at hm'; exact ⟨a, b, m1, rfl, h1, hm'⟩
      obtain ⟨a, b, m1, rfl, h1, h2⟩ := key
      obtain ⟨new, mF, e, hk, hfl, hg⟩ := bake_two hP hQ (bake_sub t _ _ _ hq) hd'.2.2 hf _ m1 mB h1 h2
      exact ⟨new, mF, e, fun x hx => List.mem_cons_of_mem _ (hk x hx), hfl, hg⟩

end Formalization.SkaModel.RunSpec
