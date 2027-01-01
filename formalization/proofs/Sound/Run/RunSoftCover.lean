import proofs.Sound.Run.RunSoftEmitMean
import proofs.Sound.Run.RunSoftEmitFree0

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (COVER) and the open subject under a part handed on

`RunSoftWalkN.lean` (the strict cover `coverAtS`, `subj_topV`, `subj_walkV`) stands between this file and (SUBJ) as a
lemma (`RunSoftSubj.lean`), which concludes an equality of subjects by `subj_walkV`.  Nothing here reads the model of
`+soft-emit`.

1. `covers`, `pairParts`: the static relation.
2. `cut_head`, `cut_cell`, `cut_atom`, `try_root`: what `softCut` gives at the node itself.
3. Lists, pure ops, the cuts of the tops (`topsCut_mem`, `cut_parts`, `tops_own_out`).
4. `fail_agree`: the two stores on entry to the block of the bond. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. (COVER) -/

/-- The two halves of a need that is a cell: of a pair, and of a `%both`. -/
def pairParts : Need → Option (Need × Need)
  | Need.pair h t => some (h, t)
  | Need.both _ h t => some (h, t)
  | _ => Option.none

/-- **The callee's need `n` is covered by the need `t` of a part handed on**: where the callee reads a register the
part has the same one, where the callee has a cell the part has one, and where the callee needs nothing the part may
hold anything. -/
def covers : Need → Need → Bool
  | Need.none, _ => true
  | Need.this r, Need.this r' => r == r'
  | Need.this r, Need.both r' _ _ => r == r'
  | Need.both r _ _, Need.this r' => r == r'
  | Need.both r _ _, Need.both r' _ _ => r == r'
  | Need.pair h t, Need.pair h' t' => covers h h' && covers t t'
  | Need.pair h t, Need.both _ h' t' => covers h h' && covers t t'
  | _, _ => false

theorem covers_this {r : Nat} {tn : Need} (h : covers (Need.this r) tn = true) : headReg tn = some r := by
  cases tn <;> simp_all [covers, headReg]

theorem covers_both {r : Nat} {h t tn : Need} (hc : covers (Need.both r h t) tn = true) : headReg tn = some r := by
  cases tn <;> simp_all [covers, headReg]

/-! ## 2. The cut at the node itself -/

theorem pegF_2 (a : Nat) : Hoon.pegF a 2 = 2 * a := by rw [Hoon.pegF]; simp; omega

theorem pegF_3 (a : Nat) : Hoon.pegF a 3 = 2 * a + 1 := by rw [Hoon.pegF]; simp; omega

/-- The register of a `%this` or of a `%both` receives the noun whole. -/
theorem cut_head (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} {r : Nat} (ha : a ≠ 0)
    (hh : headReg tn = some r) (hc : softCut sur k tn v a 1 = some c) : (r, v) ∈ c.own := by
  cases tn with
  | none => simp [headReg] at hh
  | lax _ _ _ _ => simp [headReg] at hh
  | pair _ _ => simp [headReg] at hh
  | this r0 =>
    simp only [headReg, Option.some.injEq] at hh
    subst hh
    simp only [softCut, Option.some.injEq] at hc
    subst hc
    exact List.mem_singleton_self _
  | both r0 h t =>
    simp only [headReg, Option.some.injEq] at hh
    subst hh
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        exact List.mem_singleton_self _
      · cases hc
    | cell x y =>
      unfold softCut at hc
      simp only [softHalves_one ha] at hc
      cases hx : softCut sur k h x (2 * a) 1 with
      | none => rw [hx] at hc; cases hc
      | some cx =>
        cases hy : softCut sur k t y (2 * a + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some cy =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          exact List.mem_cons_self ..

/-- A cell against a cell of the need: the cut of the two halves, at the two nodes below. -/
theorem cut_cell (sur : NeedOrd) (k : Sock) {tn h' t' : Need} {x y : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hp : pairParts tn = some (h', t')) (hc : softCut sur k tn (Noun.cell x y) a 1 = some c) :
    ∃ cx cy, softCut sur k h' x (2 * a) 1 = some cx ∧ softCut sur k t' y (2 * a + 1) 1 = some cy ∧
      c.own = ((headReg tn).toList.map fun r => (r, Noun.cell x y)) ++ (cx.own ++ cy.own) ∧
      c.tries = cx.tries ++ cy.tries := by
  cases tn with
  | none => simp [pairParts] at hp
  | lax _ _ _ _ => simp [pairParts] at hp
  | this _ => simp [pairParts] at hp
  | pair h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    simp only [softHalves_one ha] at hc
    cases hx : softCut sur k h x (2 * a) 1 with
    | none => rw [hx] at hc; cases hc
    | some cx =>
      cases hy : softCut sur k t y (2 * a + 1) 1 with
      | none => rw [hx, hy] at hc; cases hc
      | some cy =>
        rw [hx, hy] at hc
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨cx, cy, rfl, rfl, rfl, rfl⟩
  | both r h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    simp only [softHalves_one ha] at hc
    cases hx : softCut sur k h x (2 * a) 1 with
    | none => rw [hx] at hc; cases hc
    | some cx =>
      cases hy : softCut sur k t y (2 * a + 1) 1 with
      | none => rw [hx, hy] at hc; cases hc
      | some cy =>
        rw [hx, hy] at hc
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨cx, cy, rfl, rfl, rfl, rfl⟩

/-- An atom against a cell of the need: one try, at the node, of the atom. -/
theorem cut_atom (sur : NeedOrd) (k : Sock) {tn h' t' : Need} {n : Nat} {a pre : Nat} {c : Cut}
    (hp : pairParts tn = some (h', t')) (hc : softCut sur k tn (Noun.atom n) a pre = some c) :
    c.own = ((headReg tn).toList.map fun r => (r, Noun.atom n)) ∧
      c.tries = [(a, Noun.atom n, Need.pair h' t')] := by
  cases tn with
  | none => simp [pairParts] at hp
  | lax _ _ _ _ => simp [pairParts] at hp
  | this _ => simp [pairParts] at hp
  | pair h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    split at hc
    · simp only [Option.some.injEq] at hc; subst hc; exact ⟨rfl, rfl⟩
    · cases hc
  | both r h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    split at hc
    · simp only [Option.some.injEq] at hc; subst hc; exact ⟨rfl, rfl⟩
    · cases hc

/-- A need that is no cell has no try. -/
theorem cut_flat (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a pre : Nat} {c : Cut}
    (hp : pairParts tn = Option.none) (hc : softCut sur k tn v a pre = some c) : c.tries = [] := by
  cases tn with
  | none => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
  | lax _ _ _ _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
  | this _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
  | pair _ _ => simp [pairParts] at hp
  | both _ _ _ => simp [pairParts] at hp

/-- **A try at the node of the cut itself is the try of the whole noun.** -/
theorem try_root (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hc : softCut sur k tn v a 1 = some c) {t : Nat × Noun × Need} (ht : t ∈ c.tries) (e : t.1 = a) :
    t.2.1 = v := by
  cases hp : pairParts tn with
  | none => rw [cut_flat sur k hp hc] at ht; cases ht
  | some p =>
    obtain ⟨h', t'⟩ := p
    cases v with
    | atom n =>
      rw [(cut_atom sur k hp hc).2] at ht
      rw [List.mem_singleton.1 ht]
    | cell x y =>
      obtain ⟨cx, cy, hx, hy, _, htr⟩ := cut_cell sur k ha hp hc
      rw [htr] at ht
      exfalso
      rcases List.mem_append.1 ht with h1 | h1
      · have := under_le ((softCut_nodes sur k _ _ _ _ cx hx).1 t h1).2
        omega
      · have := under_le ((softCut_nodes sur k _ _ _ _ cy hy).1 t h1).2
        omega

/-! ## 5. Lists, pure ops, the cuts of the tops -/

theorem execPole_pure (O : Oracle σ) (scry : Noun) (st : σ) (p : Pole) (m : Regs) (tr : Trace)
    (hp : pureOp p = true) : ∀ (ton : Tone) (m' : Regs) (tr' : Trace) (st' : σ),
      execPole libT O scry st p m tr = some (ton, m', tr', st') → ton = Tone.zero (A 0) := by
  intro ton m' tr' st' h
  cases p with
  | imm n d =>
    simp [execPole, localPole] at h
    exact h.1.symm
  | mov s d =>
    have h' : ((move s d m).bind fun r => some (Tone.zero (A 0), r, tr)).map
        (fun x => (x.1, x.2.1, x.2.2, st)) = some (ton, m', tr', st') := h
    cases hm : move s d m with
    | none => rw [hm] at h'; cases h'
    | some r =>
      rw [hm] at h'
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
      exact h'.1.symm
  | con hh t d =>
    have h' : ((read hh m).bind fun vh => (read t m).bind fun vt =>
        some (Tone.zero (A 0), store d (C vh vt) m, tr)).map
        (fun x => (x.1, x.2.1, x.2.2, st)) = some (ton, m', tr', st') := h
    cases h1 : read hh m with
    | none => rw [h1] at h'; cases h'
    | some vh =>
      cases h2 : read t m with
      | none => rw [h1, h2] at h'; cases h'
      | some vt =>
        rw [h1, h2] at h'
        simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
        exact h'.1.symm
  | _ => simp [pureOp] at hp

/-- **Pure ops do not crash**: where they give a result, it is a product. -/
theorem runOps_pure (O : Oracle σ) (scry : Noun) : ∀ (ops : List Pole), (∀ p ∈ ops, pureOp p = true) →
    ∀ (st : σ) (m : Regs) (tr : Trace) (t : Tone) (m' : Regs) (tr' : Trace) (st' : σ),
      runOps O scry st m tr ops = some (t, m', tr', st') → t = Tone.zero (A 0)
  | [], _, st, m, tr, t, m', tr', st', h => by
    simp only [runOps_nil, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | p :: rest, hp, st, m, tr, t, m', tr', st', h => by
    have hpp : p.partsOf = none := by
      have := hp p (List.mem_cons_self ..)
      cases p <;> first | rfl | simp [pureOp] at this
    rw [runOps_cons_plain O scry st m tr hpp] at h
    obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ton, m1, tr1, st1⟩ := x
    have e1 := execPole_pure O scry st p m tr (hp p (List.mem_cons_self ..)) ton m1 tr1 st1 hx
    subst e1
    exact runOps_pure O scry rest (fun q hq => hp q (List.mem_cons_of_mem _ hq)) st1 m1 tr1 t m' tr' st' h2

/-- The value of a key that the list has once. -/
theorem lookup_fun {β : Type} {l : List (Nat × β)} {a : Nat} {b : β} (hm : (a, b) ∈ l)
    (hf : ∀ b', (a, b') ∈ l → b' = b) : l.lookup a = some b := by
  cases h : l.lookup a with
  | none => exact absurd h (lookup_ne_none l a b hm)
  | some b' => rw [hf b' (lookup_mem l a b' h)]

theorem flatMap_nodup_mem {α β : Type} (f : α → List β) : ∀ (l : List α), (l.flatMap f).Nodup →
    ∀ a ∈ l, (f a).Nodup
  | [], _, a, ha => by cases ha
  | x :: l, hn, a, ha => by
    rw [List.flatMap_cons] at hn
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact n1
    · exact flatMap_nodup_mem f l n2 a ha'

theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | x :: l, hn, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨n1, n2⟩ := hn
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) n1
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) n1
      · exact nodup_map_inj f l n2 a ha' b hb' e

/-- The cuts of the meaning of the tops: each top has its cut, whose registers and tries are among those of the
whole; and every try of the whole is a try of the cut of a top. -/
theorem topsCut_mem (sur : NeedOrd) (k : Sock) : ∀ (tops : List (Nat × Noun × Need)) (T : Cut),
    topsCut sur k tops = some T →
    (∀ c ∈ tops, ∃ X, topCut sur k c = some X ∧ (∀ o ∈ X.own, o ∈ T.own) ∧ ∀ t ∈ X.tries, t ∈ T.tries) ∧
    ∀ t ∈ T.tries, ∃ c ∈ tops, ∃ X, topCut sur k c = some X ∧ t ∈ X.tries
  | [], T, h => by
    simp only [topsCut, Option.some.injEq] at h
    subst h
    exact ⟨fun c hc => (by cases hc), fun t ht => (by cases ht)⟩
  | c :: tops, T, h => by
    rw [topsCut] at h
    obtain ⟨X, hX, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Y, hY, e⟩ := Option.map_eq_some_iff.1 h2
    subst e
    obtain ⟨i1, i2⟩ := topsCut_mem sur k tops Y hY
    refine ⟨fun c' hc' => ?_, fun t ht => ?_⟩
    · rcases List.mem_cons.1 hc' with rfl | hc''
      · exact ⟨X, hX, fun o ho => List.mem_append_left _ ho, fun t ht => List.mem_append_left _ ht⟩
      · obtain ⟨X', hX', a1, a2⟩ := i1 c' hc''
        exact ⟨X', hX', fun o ho => List.mem_append_right _ (a1 o ho),
          fun t ht => List.mem_append_right _ (a2 t ht)⟩
    · rcases List.mem_append.1 ht with h1 | h1
      · exact ⟨c, List.mem_cons_self .., X, hX, h1⟩
      · obtain ⟨c', hc', X', hX', ht'⟩ := i2 t h1
        exact ⟨c', List.mem_cons_of_mem _ hc', X', hX', ht'⟩

/-- **The registers of the cut of a part at a node**: the register of a `%this` or a `%both` with the noun
whole, then registers of the two halves; and the registers of a try are registers of the two halves. -/
theorem cut_parts (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hc : softCut sur k tn v a 1 = some c) :
    (∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, ∃ p, pairParts tn = some p ∧ r ∈ flattenNeed (Need.pair p.1 p.2)) ∧
    ∃ rest, c.own = ((headReg tn).toList.map fun r => (r, v)) ++ rest ∧
      ∀ o ∈ rest, ∃ p, pairParts tn = some p ∧ o.1 ∈ flattenNeed (Need.pair p.1 p.2) := by
  cases hp : pairParts tn with
  | none =>
    refine ⟨fun t ht => (by rw [cut_flat sur k hp hc] at ht; cases ht), [], ?_, fun o ho => (by cases ho)⟩
    cases tn with
    | none => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
    | lax _ _ _ _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
    | this _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
    | pair _ _ => simp [pairParts] at hp
    | both _ _ _ => simp [pairParts] at hp
  | some p =>
    obtain ⟨h', t'⟩ := p
    cases v with
    | atom n =>
      obtain ⟨eo, et⟩ := cut_atom sur k hp hc
      refine ⟨fun t ht r hr => ⟨(h', t'), rfl, ?_⟩, [], by rw [eo, List.append_nil], fun o ho => (by cases ho)⟩
      rw [et] at ht
      rw [List.mem_singleton.1 ht] at hr
      exact hr
    | cell x y =>
      obtain ⟨cx, cy, hx, hy, eo, et⟩ := cut_cell sur k ha hp hc
      obtain ⟨x1, x2⟩ := softCut_regs sur k _ _ _ _ cx hx
      obtain ⟨y1, y2⟩ := softCut_regs sur k _ _ _ _ cy hy
      refine ⟨fun t ht r hr => ⟨(h', t'), rfl, ?_⟩, cx.own ++ cy.own, eo, fun o ho => ⟨(h', t'), rfl, ?_⟩⟩
      · rw [et] at ht
        show r ∈ flattenNeed (Need.pair h' t')
        simp only [flattenNeed, List.mem_append]
        rcases List.mem_append.1 ht with h1 | h1
        · exact Or.inl (x2 t h1 r hr)
        · exact Or.inr (y2 t h1 r hr)
      · show o.1 ∈ flattenNeed (Need.pair h' t')
        simp only [flattenNeed, List.mem_append]
        rcases List.mem_append.1 ho with h1 | h1
        · exact Or.inl (x1 o h1)
        · exact Or.inr (y1 o h1)

/-- The try of a top is the pair of its two halves. -/
theorem topTry_parts {c c0 : Nat × Noun × Need} (h : topTry c = some c0) :
    ∃ p, pairParts c.2.2 = some p ∧ c0.2.2 = Need.pair p.1 p.2 := by
  obtain ⟨nd, v, ned⟩ := c
  cases ned with
  | pair h' t' =>
    simp only [topTry, Option.some.injEq] at h; subst h; exact ⟨(h', t'), rfl, rfl⟩
  | both r h' t' =>
    simp only [topTry, Option.some.injEq] at h; subst h; exact ⟨(h', t'), rfl, rfl⟩
  | none => simp [topTry] at h
  | this _ => simp [topTry] at h
  | lax _ _ _ _ => simp [topTry] at h

/-- A static top with two halves has a try, of the pair of the halves. -/
theorem triesP_of_parts {tops : List (Nat × Nat × Need)} {t : Nat × Nat × Need} (ht : t ∈ tops) {p : Need × Need}
    (hp : pairParts t.2.2 = some p) : (t.1, t.2.1, Need.pair p.1 p.2) ∈ softTriesP tops := by
  unfold softTriesP
  refine List.mem_filterMap.2 ⟨t, ht, ?_⟩
  obtain ⟨q, r, ned⟩ := t
  cases ned with
  | pair h' t' => simp only [pairParts, Option.some.injEq] at hp; subst hp; rfl
  | both r h' t' => simp only [pairParts, Option.some.injEq] at hp; subst hp; rfl
  | none => simp [pairParts] at hp
  | this _ => simp [pairParts] at hp
  | lax _ _ _ _ => simp [pairParts] at hp

/-- **Outside the halves of the tops, the registers of the cuts of the meaning of the tops are the moves.** -/
theorem tops_own_out (sur : NeedOrd) (k : Sock) (y : Nat) : ∀ (tops : List (Nat × Noun × Need)) (T : Cut)
    (m : Regs), topsCut sur k tops = some T → (∀ c ∈ tops, c.1 ≠ 0) →
    (∀ c ∈ tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) →
    HoonMap.get (fillOwn T.own m) y = HoonMap.get (tops.foldl (fun m t => topMove t m) m) y
  | [], T, m, h, _, _ => by
    simp only [topsCut, Option.some.injEq] at h
    subst h
    rfl
  | c :: tops, T, m, h, hn, hy => by
    rw [topsCut] at h
    obtain ⟨X, hX, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Y, hY, e⟩ := Option.map_eq_some_iff.1 h2
    subst e
    show HoonMap.get (fillOwn (X.own ++ Y.own) m) y = HoonMap.get (tops.foldl (fun m t => topMove t m) (topMove c m)) y
    rw [fillOwn_append, ← tops_own_out sur k y tops Y (topMove c m) hY
      (fun c' hc' => hn c' (List.mem_cons_of_mem _ hc')) (fun c' hc' => hy c' (List.mem_cons_of_mem _ hc'))]
    apply fillOwn_get_congr
    obtain ⟨_, rest, eo, hrest⟩ := cut_parts sur k (hn c (List.mem_cons_self ..)) hX
    rw [eo, fillOwn_append, fillOwn_get_notin rest _ y (fun o ho e => by
      obtain ⟨p, hp, hm⟩ := hrest o ho
      exact hy c (List.mem_cons_self ..) p hp (e ▸ hm))]
    unfold topMove
    cases headReg c.2.2 <;> rfl

/-! ## 6. The first statement: the two stores on entry to the block of the bond -/

/-- **The open store and the closed store on entry to the block of the bond hold the same outside the halves of
the tops**, whether a part fits or not.  `C` is the cut per cell
of the recorded requests, `H` the cut of the ops; the closed store has the registers of `H` and the moves of
the tops. -/
theorem fail_agree (sur : NeedOrd) (k : Sock) {H : HCut} {C T : Cut} (hT : topsCut sur k H.tops = some T)
    (t1 : C.tries = T.tries) (p1 : C.own.Perm (H.own ++ T.own)) (ndC : (C.own.map (·.1)).Nodup)
    (hn : ∀ c ∈ H.tops, c.1 ≠ 0) (a : Regs) (y : Nat)
    (hy : ∀ c ∈ H.tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) :
    HoonMap.get (fillTries C.tries (fillOwn C.own a)) y =
      HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a)) y := by
  obtain ⟨tm1, tm2⟩ := topsCut_mem sur k H.tops T hT
  rw [fillTries_get_out C.tries _ y (fun t ht hm => by
    rw [t1] at ht
    obtain ⟨c, hc, X, hX, htX⟩ := tm2 t ht
    obtain ⟨p, hp, hm'⟩ := (cut_parts sur k (hn c hc) hX).1 t htX y hm
    exact hy c hc p hp hm'), fillOwn_perm p1 ndC a, fillOwn_append]
  exact tops_own_out sur k y H.tops T _ hT hn hy

/-- The store of the flag path (`closedFill`) outside the halves of the tops: the moves alone. -/
theorem closedFill_out (tops : List (Nat × Noun × Need)) (m : Regs) (y : Nat)
    (hy : ∀ c ∈ tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) :
    HoonMap.get (closedFill tops m) y = HoonMap.get (tops.foldl (fun m t => topMove t m) m) y := by
  unfold closedFill
  refine fillTries_get_out _ _ y (fun c0 hc0 hm => ?_)
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hc0
  obtain ⟨p, hp, e2⟩ := topTry_parts e
  rw [e2] at hm
  exact hy c hc p hp hm

end Formalization.SkaModel.RunSpec
