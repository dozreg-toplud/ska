import lemmas.Ska.OptKidSim

/-!
# Contradictory knowledge gives a kid (track O38)

`+remove-useless-branching` turns a test with two equal blobs into a hop (`witRub`,
`checks/Ska/KidLoopWitness.lean`).  When one side `z` was a kid through the test block `q` (`q` knows
`s = v`, `z` on the side `s = 1 - v`), the twin `o` (same blob, so bad too) has its own kid, and in the
case `witRub` shows that kid is `o` itself through `q`: `q` knows `s = 1 - v` as well.  After the pass
the edge `q → z` must be excluded, so `q` must lie below a kid.  This file proves that contradictory
knowledge gives one:

**`kid_contra`**: on an acyclic map with single assignment, if a reachable block `q` knows `s = a` and
`s = b` with `a + b = 1` (two `Src` facts in the pass form's mode `true`, over the edges of level `k`),
then some kid of some level dominates `q`.  `witRub`: `9` knows `0 = 0` (side of `0`'s test at `1`)
and `0 = 1` (side of `1`'s test at `4`); `1` lies below the first side, so `4` is a DIRECT kid.

The proof compares the two facts' SOURCE blocks (the side `L` of `Behind`, the copy block `D` of
`Src.mov`, the join `J` of `Src.meet`), which both dominate `q` and so are ordered (`kc_dom_chain`, by
the rank of `Acyclic`).  The lower source lies below the upper one's fact:
* a side `L` below: `L`'s one kept predecessor `X` knows the other value, so `L` is a DIRECT kid
  (`kc_direct`);
* a join `J` below: its one kept predecessor `E` knows both values, so (strong induction on the rank)
  a kid dominates `E`, the edge `E → J` is excluded one level up, and `J` is an ORPHAN (`kc_orphan`);
* a copy block `D` (it defines `s`, `DefOnceB`): a test of `s` lies below `D` (`kc_def_dom`), and a
  block that knows `s` is reachable from `D` (`kc_def_rank`), so `D` is never the upper source of a
  join; two copies are one (`DefOnceB`) and the induction goes on to their source registers.
Equal sources: a side and a join, or two joins, with one kept predecessor (or none: ORPHAN); two sides
of one test is no case (`kc_side_eq`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {bl : Map Blob} {ρ : Nat → Nat}

/-! ## Ranks along paths -/

/-- Along a path the rank drops: the last block has a smaller rank than every block before it. -/
theorem kc_path_rank (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    ∀ {L : List Nat}, BPath bl L → ∀ {x : Nat} {p : List Nat}, L = x :: p → ∀ y ∈ p, ρ x < ρ y
  | _, BPath.start, _, _, e, y, hy => by cases e; cases hy
  | _, BPath.step (o := o1) (p := p1) hp hb hj, x, p, e, y, hy => by
    cases e
    have h1 := hρ _ _ _ hb hj
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    · exact Nat.lt_trans h1 (kc_path_rank hρ hp rfl y hy)

/-- The blocks after `B` on a path (nearer its end) have a smaller rank than `B`. -/
theorem kc_path_rank2 (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {B : Nat} {π : List Nat} : ∀ {L : List Nat}, BPath bl L → ∀ l, L = l ++ B :: π → ∀ a ∈ l, ρ a < ρ B
  | _, BPath.start, l, e, a, ha => by
    cases l with
    | nil => cases ha
    | cons c l => simp at e
  | _, BPath.step (o := o1) (p := p1) hp hb hj, l, e, a, ha => by
    cases l with
    | nil => cases ha
    | cons c l =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have ih := kc_path_rank2 hρ hp l e
      have hob : ρ o1 ≤ ρ B := by
        cases l with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          exact Nat.le_of_eq (congrArg ρ e.1)
        | cons d l =>
          simp only [List.cons_append, List.cons.injEq] at e
          rw [e.1]; exact Nat.le_of_lt (ih d List.mem_cons_self)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.lt_of_lt_of_le (hρ _ _ _ hb hj) hob
      · exact ih a ha

/-- **Splice**: a path to `B` followed by the part of another path after `B`. -/
theorem kc_splice {B : Nat} {π : List Nat} (h2 : BPath bl (B :: π)) :
    ∀ {L : List Nat}, BPath bl L → ∀ (l post : List Nat), L = l ++ B :: post → BPath bl (l ++ B :: π)
  | _, BPath.start, l, post, e => by
    cases l with
    | nil => exact h2
    | cons c l => simp at e
  | _, BPath.step (o := o1) (p := p1) (j := j) hp hb hj, l, post, e => by
    cases l with
    | nil => exact h2
    | cons c l =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have ih := kc_splice h2 hp l post e
      have hh : ∃ rest, l ++ B :: π = o1 :: rest := by
        cases l with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          exact ⟨π, by simp [e.1]⟩
        | cons d l =>
          simp only [List.cons_append, List.cons.injEq] at e
          exact ⟨l ++ B :: π, by simp [e.1]⟩
      obtain ⟨rest, hr⟩ := hh
      show BPath bl (j.there :: (l ++ B :: π))
      rw [hr]; rw [hr] at ih; exact BPath.step ih hb hj

theorem kc_rank_reach (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {x : Nat} (h : Reach bl x) : ρ x ≤ ρ 0 := by
  induction h with
  | zero => exact Nat.le_refl _
  | jump _ hb hj ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hρ _ _ _ hb hj) ih)

/-- A dominator of a reachable block has a rank at least its own. -/
theorem kc_dom_rank (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {A x : Nat} (hd : Dom bl A x) (hR : Reach bl x) : ρ x ≤ ρ A := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hR
  rcases List.mem_cons.mp (hd π hπ) with h | h
  · exact Nat.le_of_eq (congrArg ρ h.symm)
  · exact Nat.le_of_lt (kc_path_rank hρ hπ rfl A h)

/-- **The dominators of a reachable block are a chain**: the one of larger rank dominates the other. -/
theorem kc_dom_chain (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {q A B : Nat} (hR : Reach bl q) (hA : Dom bl A q) (hB : Dom bl B q) (hle : ρ B ≤ ρ A) : Dom bl A B := by
  intro π hπ
  obtain ⟨σ, hσ⟩ := awi_reach_bpath hR
  obtain ⟨l, post, e⟩ := List.append_of_mem (hB σ hσ)
  have hsp := kc_splice hπ hσ l post e
  have hq : ∃ rest, l ++ B :: π = q :: rest := by
    cases l with
    | nil => simp only [List.nil_append, List.cons.injEq] at e; exact ⟨π, by simp [e.1]⟩
    | cons c l => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨l ++ B :: π, by simp [e.1]⟩
  obtain ⟨rest, hr⟩ := hq
  have hA' := hA rest (hr ▸ hsp)
  rw [← hr] at hA'
  rcases List.mem_append.mp hA' with h | h
  · exact absurd (kc_path_rank2 hρ hsp l rfl A h) (Nat.not_lt.mpr hle)
  · exact h

/-- No edge enters the entry from a reachable block. -/
theorem kc_ne_zero (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {X Y : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (he : j.there = Y) : Y ≠ 0 := by
  intro h0
  have h1 := hρ _ _ _ hb hj
  rw [he, h0] at h1
  exact absurd (kc_rank_reach hρ hR) (Nat.not_le.mpr h1)

/-! ## Single assignment: the definition of a tested register lies above the test -/

/-- **A definition that counts dominates every reachable jumping block whose end reads the register**
(`DefFirst` puts a definition on every path, `DefOnceB` makes it this one). -/
theorem kc_def_dom (hS : AliasSSAB bl) {st : Nat × Option Nat} {s : Nat} (hst : LiveDef bl s st)
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hs : s ∈ finRegs bX.fin) : Dom bl st.1 X := by
  have hdef : s ∈ allDefs bl := by
    obtain ⟨o, _ | i⟩ := st
    · obtain ⟨b, hb', hp⟩ := hst.2.1
      exact bdef_allDefs hb' (List.mem_append_left _ hp)
    · obtain ⟨b, op, hb', hi, he⟩ := hst.2.1
      exact bdef_allDefs hb' (List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hi, he⟩))
  intro π hπ
  rcases hS.2 X π bX hπ hb bX.body.length s (Or.inr ⟨rfl, hs⟩) hdef with hd | hd | ⟨o', ho', b2, hb2, hd⟩
  · rw [← hS.1 s _ _ (awi_par_live hR hb hd) hst]; exact List.mem_cons_self
  · rw [List.take_length] at hd
    obtain ⟨i, op, hi, he⟩ := bdef_idx hd
    rw [← hS.1 s _ _ (awi_jump_live hR hb hj hi he) hst]; exact List.mem_cons_self
  · have hR' := ssk_bpath_reach hπ o' (List.mem_cons_of_mem _ ho')
    obtain ⟨b3, j3, hb3, hj3⟩ := bdef_jumps hπ rfl o' ho'
    rw [hb2] at hb3; cases hb3
    rcases List.mem_append.mp hd with hd | hd
    · rw [← hS.1 s _ _ (awi_par_live hR' hb2 hd) hst]; exact List.mem_cons_of_mem _ ho'
    · obtain ⟨i, op, hi, he⟩ := bdef_idx hd
      rw [← hS.1 s _ _ (awi_jump_live hR' hb2 hj3 hi he) hst]; exact List.mem_cons_of_mem _ ho'

/-- A copy `%mov u s` in a reachable block is a definition of `s` that counts. -/
theorem kc_mov_live {D u s : Nat} {bD : Blob} (hR : Reach bl D) (hb : HoonMap.get bl D = some bD)
    (hm : Pole.mov u s ∈ bD.body) : ∃ i, bD.body[i]? = some (Pole.mov u s) ∧ LiveDef bl s (D, some i) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨i, hi, hR, ⟨bD, _, hb, hi, rfl⟩, fun i' hi' hf => ?_⟩
  simp only [Option.some.injEq] at hi'
  subst hi'
  obtain ⟨b, hb', -, ⟨n, hn⟩, -⟩ := hf
  rw [hb] at hb'; cases hb'
  rw [hi] at hn; cases hn

/-- **A block that knows `s` is reachable from `s`'s definition** (as ranks: no higher). -/
theorem kc_def_rank (hS : AliasSSAB bl)
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {ex : Nat → Nat → Prop} {one : Bool} {st : Nat × Option Nat} {s : Nat} (hst : LiveDef bl s st)
    {E s' w : Nat} (h : Src bl ex one false cp E s' w) : s' = s → Reach bl E → ρ E ≤ ρ st.1 := by
  induction h with
  | behind hB =>
    intro hs hRE
    subst hs
    obtain ⟨L, X, bX, hdom, -, hRX, hbX, hT⟩ := hB
    obtain ⟨⟨jL, hjL, heL⟩, hsX⟩ := kg_side_jmp hT
    have h1 := kc_dom_rank hρ (kc_def_dom hS hst hRX hbX hjL hsX) hRX
    have h2 := hρ _ _ _ hbX hjL
    rw [heL] at h2
    have h3 := kc_dom_rank hρ hdom hRE
    omega
  | mov hRD hDq hbD hm _ _ =>
    intro hs hRE
    subst hs
    obtain ⟨i, -, hl⟩ := kc_mov_live hRD hbD hm
    rw [← hS.1 _ _ _ hl hst]
    exact kc_dom_rank hρ hDq hRE
  | meet hJ0 hJq hRE0 hbE0 hj0 he0 _ _ _ ih0 _ =>
    intro hs hRE
    have h1 := ih0 hs hRE0
    have h2 := hρ _ _ _ hbE0 hj0
    rw [he0] at h2
    have h3 := kc_dom_rank hρ hJq hRE
    omega
  | param hp => cases hp
  | copy _ _ hJq hbJ hpar _ _ _ _ _ _ =>
    intro hs hRE
    subst hs
    rw [← hS.1 _ _ _ (awi_par_live (kg_dom_reach hJq hRE) hbJ (List.mem_of_getElem? hpar)) hst]
    exact kc_dom_rank hρ hJq hRE

/-! ## Small facts on the kid forms -/

theorem kc_side_true {s a L : Nat} {f : Termin} (h : TestSide false s a L f) : TestSide true s a L f := by
  cases f with
  | brn _ z o => exact h
  | brz _ z o =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨h, -⟩
    · exact Or.inl h2
    · cases h
  | _ => simp [TestSide] at h

/-- One test has a block on one side only. -/
theorem kc_side_eq {all all' : Bool} {s s' a b L : Nat} {f : Termin} (h1 : TestSide all s a L f)
    (h2 : TestSide all' s' b L f) : a = b := by
  cases f with
  | brn _ z o =>
    obtain ⟨-, h1⟩ := h1; obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, h1, h1'⟩ | ⟨rfl, h1, h1'⟩ <;> rcases h2 with ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2'⟩
    · rfl
    · exact absurd h1 h2'
    · exact absurd h2 h1'
    · rfl
  | brz _ z o =>
    obtain ⟨-, h1⟩ := h1; obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, h1, h1'⟩ | ⟨-, rfl, h1, h1'⟩ <;> rcases h2 with ⟨rfl, h2, h2'⟩ | ⟨-, rfl, h2, h2'⟩
    · rfl
    · exact absurd h1 h2'
    · exact absurd h2 h1'
    · rfl
  | _ => simp [TestSide] at h1

/-- **The levels grow**, by any amount. -/
theorem kc_exN_le {one : Bool} {k k' : Nat} (hk : k ≤ k') {P Y : Nat} (h : ExN bl one cp ge k P Y) :
    ExN bl one cp ge k' P Y := by
  induction hk with
  | refl => exact h
  | step _ ih => exact exN_succ _ _ _ ih

/-- **One level for all** (track O40): at the finitely many reachable edges the levels meet
(`redge_fin`), so a kid over the union of the levels is a kid of one level (`kidAt_sup`; the transport
through a pass can aim at the union). -/
theorem exN_sup {one : Bool} : ∃ K, ∀ P Y, REdge bl P Y → ∀ k, ExN bl one cp ge k P Y → ExN bl one cp ge K P Y := by
  obtain ⟨K, hK⟩ := redge_fin (bl := bl) (φ := fun k P Y => (∃ k', ExN bl one cp ge k' P Y) → ExN bl one cp ge k P Y)
    (fun k k' P Y hle h1 h2 => kc_exN_le hle (h1 h2)) fun P Y _ => by
      by_cases h : ∃ k', ExN bl one cp ge k' P Y
      · obtain ⟨k', hk'⟩ := h
        exact ⟨k', fun _ => hk'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  exact ⟨K, fun P Y hE k hk => hK P Y hE ⟨k, hk⟩⟩

theorem kidAt_sup {one pz : Bool} {G : Nat} (h : KidAt bl (fun P Y => ∃ k, ExN bl one cp ge k P Y) one pz cp G) :
    ∃ k, KidAt bl (ExN bl one cp ge k) one pz cp G := by
  obtain ⟨K, hK⟩ := exN_sup (bl := bl) (one := one) (cp := cp) (ge := ge)
  exact ⟨K, kidAt_mono (fun P Y hE hx => let ⟨k, hk⟩ := hx; hK P Y hE k hk) (fun h => h)
    (fun hpz => ⟨hpz, fun _ _ E u hE hn => ⟨E, u, hE, fun hx => hn ⟨K, hx⟩⟩⟩) id h⟩


/-- A DIRECT kid: `L`'s one kept predecessor `X` has `L` on its side `s = a` and knows `s = b`. -/
theorem kc_direct {k q L X a b s : Nat} {bX : Blob} (hLq : Dom bl L q)
    (hO : OnlyPred bl (ExN bl true cp ge k) L X) (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX)
    (hT : TestSide false s a L bX.fin) (hab : a + b = 1) (hs : Src bl (ExN bl true cp ge k) true false cp X s b) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  refine ⟨k, L, dom_kept hLq, Or.inl ⟨X, bX, s, b, hRX, hbX, hO, ?_, hs⟩⟩
  rw [show 1 - b = a by omega]; exact kc_side_true hT

/-- An ORPHAN join: its one kept predecessor `E` lies below a kid. -/
theorem kc_orphan {k k' q J E : Nat} (hRq : Reach bl q) (hJ0 : J ≠ 0) (hJq : Dom bl J q)
    (hu : ∀ p bp j, Reach bl p → HoonMap.get bl p = some bp → j ∈ getJmps bp.fin → j.there = J →
      ¬ ExN bl true cp ge k p J → p = E)
    (hE : KidAt bl (ExN bl true cp ge k') true false cp E) : ∃ k'', KidAt bl (ExN bl true cp ge k'') true false cp q := by
  refine ⟨max k (k' + 1), J, dom_kept hJq, Or.inr (Or.inr ⟨hJ0, kg_dom_reach hJq hRq, fun p bp j hR hb hj he => ?_⟩)⟩
  by_cases hx : ExN bl true cp ge k p J
  · exact kc_exN_le (Nat.le_max_left _ _) hx
  · have := hu p bp j hR hb hj he hx
    subst this
    exact kc_exN_le (Nat.le_max_right _ _) (Or.inl hE)

/-- A join has a kept reachable edge in, or is an ORPHAN. -/
theorem kc_kept_or {k q J : Nat} (hRq : Reach bl q) (hJ0 : J ≠ 0) (hJq : Dom bl J q) :
    (∃ p bp j, Reach bl p ∧ HoonMap.get bl p = some bp ∧ j ∈ getJmps bp.fin ∧ j.there = J ∧
      ¬ ExN bl true cp ge k p J) ∨ ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  by_cases h : ∃ p bp j, Reach bl p ∧ HoonMap.get bl p = some bp ∧ j ∈ getJmps bp.fin ∧ j.there = J ∧
      ¬ ExN bl true cp ge k p J
  · exact Or.inl h
  · exact Or.inr ⟨k, J, dom_kept hJq, Or.inr (Or.inr ⟨hJ0, kg_dom_reach hJq hRq, fun p bp j hR hb hj he =>
      Classical.byContradiction fun hn => h ⟨p, bp, j, hR, hb, hj, he, hn⟩⟩)⟩

theorem kc_dom_refl {L : Nat} : Dom bl L L := fun _ _ => List.mem_cons_self

end

/-! ## The cases, by the two facts' first steps -/

section
variable {bl : Map Blob} {ρ : Nat → Nat}

/-- The induction hypothesis: contradictory knowledge at a block of rank above `r` gives a kid. -/
def KcIH (bl : Map Blob) (ρ : Nat → Nat) (cp ge : Bool) (k r : Nat) : Prop :=
  ∀ E, Reach bl E → r < ρ E → ∀ s a b, a + b = 1 → Src bl (ExN bl true cp ge k) true false cp E s a →
    Src bl (ExN bl true cp ge k) true false cp E s b → ∃ k', KidAt bl (ExN bl true cp ge k') true false cp E

/-- Two sides. -/
theorem kc_BB (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {k q s a b : Nat} (hRq : Reach bl q) (hab : a + b = 1)
    {L1 X1 : Nat} {bX1 : Blob} (hL1 : Dom bl L1 q) (hO1 : OnlyPred bl (ExN bl true cp ge k) L1 X1) (hR1 : Reach bl X1)
    (hb1 : HoonMap.get bl X1 = some bX1) (hT1 : TestSide false s a L1 bX1.fin)
    {L2 X2 : Nat} {bX2 : Blob} (hL2 : Dom bl L2 q) (hO2 : OnlyPred bl (ExN bl true cp ge k) L2 X2) (hR2 : Reach bl X2)
    (hb2 : HoonMap.get bl X2 = some bX2) (hT2 : TestSide false s b L2 bX2.fin) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  obtain ⟨⟨j1, hj1, he1⟩, -⟩ := kg_side_jmp hT1
  obtain ⟨⟨j2, hj2, he2⟩, -⟩ := kg_side_jmp hT2
  have s1 : Src bl (ExN bl true cp ge k) true false cp L1 s a := Src.behind ⟨L1, X1, bX1, kc_dom_refl, hO1, hR1, hb1, hT1⟩
  have s2 : Src bl (ExN bl true cp ge k) true false cp L2 s b := Src.behind ⟨L2, X2, bX2, kc_dom_refl, hO2, hR2, hb2, hT2⟩
  by_cases hL : L1 = L2
  · subst hL
    rcases kc_kept_or (k := k) hRq (kc_ne_zero hρ hR1 hb1 hj1 he1) hL1 with ⟨p, bp, j, hRp, hbp, hjp, hep, hn⟩ | h
    · have e1 := hO1 p bp j hRp hbp hjp hep hn
      have e2 := hO2 p bp j hRp hbp hjp hep hn
      subst e1; cases e2
      rw [hb1] at hb2; cases hb2
      have := kc_side_eq hT1 hT2
      omega
    · exact h
  · by_cases hle : ρ L2 ≤ ρ L1
    · have hd := kg_dom_pred (kc_dom_chain hρ hRq hL1 hL2 hle) hL hb2 hj2 he2
      exact kc_direct hL2 hO2 hR2 hb2 hT2 (by omega) (src_dom s1 hd)
    · have hd := kg_dom_pred (kc_dom_chain hρ hRq hL2 hL1 (by omega)) (Ne.symm hL) hb1 hj1 he1
      exact kc_direct hL1 hO1 hR1 hb1 hT1 hab (src_dom s2 hd)

/-- A side and a definition of `s` that counts (a copy `%mov u s`, or the parameter of a join with a COPY
decision, track O50f), whose fact holds wherever the definition dominates: it dominates the test (`kc_def_dom`). -/
theorem kc_BD (hS : AliasSSAB bl) {k q s a b : Nat} (hab : a + b = 1)
    {L1 X1 : Nat} {bX1 : Blob} (hL1 : Dom bl L1 q) (hO1 : OnlyPred bl (ExN bl true cp ge k) L1 X1) (hR1 : Reach bl X1)
    (hb1 : HoonMap.get bl X1 = some bX1) (hT1 : TestSide false s a L1 bX1.fin)
    {st : Nat × Option Nat} (hl : LiveDef bl s st)
    (hsD : ∀ X, Dom bl st.1 X → Src bl (ExN bl true cp ge k) true false cp X s b) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  obtain ⟨⟨j1, hj1, -⟩, hs1⟩ := kg_side_jmp hT1
  exact kc_direct hL1 hO1 hR1 hb1 hT1 hab (hsD X1 (kc_def_dom hS hl hR1 hb1 hj1 hs1))

/-- A side and a join. -/
theorem kc_BJ (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {k r q s a b : Nat} (ih : KcIH bl ρ cp ge k r) (hr : r ≤ ρ q) (hRq : Reach bl q) (hab : a + b = 1)
    {L1 X1 : Nat} {bX1 : Blob} (hL1 : Dom bl L1 q) (hO1 : OnlyPred bl (ExN bl true cp ge k) L1 X1) (hR1 : Reach bl X1)
    (hb1 : HoonMap.get bl X1 = some bX1) (hT1 : TestSide false s a L1 bX1.fin)
    {J E0 : Nat} {bE0 : Blob} {j0 : Jmp} (hJ0 : J ≠ 0) (hJq : Dom bl J q) (hRE0 : Reach bl E0)
    (hbE0 : HoonMap.get bl E0 = some bE0) (hj0 : j0 ∈ getJmps bE0.fin) (he0 : j0.there = J)
    (hs0 : Src bl (ExN bl true cp ge k) true false cp E0 s b) (hsJ : Src bl (ExN bl true cp ge k) true false cp J s b)
    (hu : ∀ p bp j, Reach bl p → HoonMap.get bl p = some bp → j ∈ getJmps bp.fin → j.there = J →
      ¬ ExN bl true cp ge k p J → p = E0) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  obtain ⟨⟨j1, hj1, he1⟩, -⟩ := kg_side_jmp hT1
  have s1 : Src bl (ExN bl true cp ge k) true false cp L1 s a := Src.behind ⟨L1, X1, bX1, kc_dom_refl, hO1, hR1, hb1, hT1⟩
  have hE0 : ρ q < ρ E0 := by
    have h1 := hρ _ _ _ hbE0 hj0; rw [he0] at h1
    have h2 := kc_dom_rank hρ hJq hRq; omega
  by_cases hEq : L1 = J
  · subst hEq
    rcases kc_kept_or (k := k) hRq hJ0 hL1 with ⟨p, bp, j, hRp, hbp, hjp, hep, hn⟩ | h
    · have e1 := hO1 p bp j hRp hbp hjp hep hn
      have e2 := hu p bp j hRp hbp hjp hep hn
      subst e1; subst e2
      exact kc_direct hL1 hO1 hR1 hb1 hT1 hab hs0
    · exact h
  · by_cases hle : ρ J ≤ ρ L1
    · have hd := kg_dom_pred (kc_dom_chain hρ hRq hL1 hJq hle) hEq hbE0 hj0 he0
      obtain ⟨k', hk⟩ := ih E0 hRE0 (by omega) s a b hab (src_dom s1 hd) hs0
      exact kc_orphan hRq hJ0 hJq hu hk
    · have hd := kg_dom_pred (kc_dom_chain hρ hRq hJq hL1 (by omega)) (Ne.symm hEq) hb1 hj1 he1
      exact kc_direct hL1 hO1 hR1 hb1 hT1 hab (src_dom hsJ hd)

/-- A definition of `s` that counts (a copy, or a COPY decision's join, track O50f) and a join: the join lies
below the definition (then its one kept predecessor knows both values), or the predecessor knows `s` above its
definition (`kc_def_rank`). -/
theorem kc_DJ (hS : AliasSSAB bl) (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {k r q s a b : Nat} (ih : KcIH bl ρ cp ge k r) (hr : r ≤ ρ q) (hRq : Reach bl q) (hab : a + b = 1)
    {st : Nat × Option Nat} (hl : LiveDef bl s st) (hDq : Dom bl st.1 q)
    (hsD : ∀ X, Dom bl st.1 X → Src bl (ExN bl true cp ge k) true false cp X s a)
    {J E0 : Nat} {bE0 : Blob} {j0 : Jmp} (hJ0 : J ≠ 0) (hJq : Dom bl J q) (hRE0 : Reach bl E0)
    (hbE0 : HoonMap.get bl E0 = some bE0) (hj0 : j0 ∈ getJmps bE0.fin) (he0 : j0.there = J)
    (hs0 : Src bl (ExN bl true cp ge k) true false cp E0 s b)
    (hu : ∀ p bp j, Reach bl p → HoonMap.get bl p = some bp → j ∈ getJmps bp.fin → j.there = J →
      ¬ ExN bl true cp ge k p J → p = E0) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  have h1 := hρ _ _ _ hbE0 hj0; rw [he0] at h1
  have h2 := kc_dom_rank hρ hJq hRq
  by_cases hle : ρ J ≤ ρ st.1 ∧ st.1 ≠ J
  · have hd := kg_dom_pred (kc_dom_chain hρ hRq hDq hJq hle.1) hle.2 hbE0 hj0 he0
    obtain ⟨k', hk⟩ := ih E0 hRE0 (by omega) s a b hab (hsD E0 hd) hs0
    exact kc_orphan hRq hJ0 hJq hu hk
  · have h3 : ρ E0 ≤ ρ st.1 := kc_def_rank hS hρ hl hs0 rfl hRE0
    have h4 : ρ st.1 ≤ ρ J := by
      by_cases e : st.1 = J
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (Nat.lt_of_not_le fun h => hle ⟨h, e⟩)
    omega

/-- **Two COPY decisions** (track O50f): one parameter of one join (`DefOnceB`, `ParNodup`).  Every kept edge into
the join passes a register (its `~` edges are excluded) whose source knows both values, so (by the induction) a kid
dominates the source and the edge is excluded one level up: the join is an ORPHAN at the level where all its
reachable edges meet (`exN_sup`). -/
theorem kc_CC (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) (hpn : ParNodup bl)
    {k r q s a b : Nat} (ih : KcIH bl ρ cp ge k r) (hr : r ≤ ρ q) (hRq : Reach bl q) (hab : a + b = 1)
    {J k1 k2 : Nat} {bJ : Blob} (hJ0 : J ≠ 0) (hJq : Dom bl J q) (hbJ : HoonMap.get bl J = some bJ)
    (hp1 : bJ.par[k1]? = some s) (hp2 : bJ.par[k2]? = some s)
    (hn1 : ∀ E, EdgeIn bl J k1 E none → ExN bl true cp ge k E J)
    (ha1 : ∀ E u, EdgeIn bl J k1 E (some u) → ¬ ExN bl true cp ge k E J → Src bl (ExN bl true cp ge k) true false cp E u a)
    (ha2 : ∀ E u, EdgeIn bl J k2 E (some u) → ¬ ExN bl true cp ge k E J → Src bl (ExN bl true cp ge k) true false cp E u b) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  have e : k1 = k2 := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hp1
    exact (List.getElem?_inj hlt (hpn J bJ hbJ)).mp (hp1.trans hp2.symm)
  subst e
  have h2 := kc_dom_rank hρ hJq hRq
  have hall : ∀ p bp j, Reach bl p → HoonMap.get bl p = some bp → j ∈ getJmps bp.fin → j.there = J →
      ∃ k', ExN bl true cp ge k' p J := by
    intro p bp j hRp hbp hjp hep
    by_cases hx : ExN bl true cp ge k p J
    · exact ⟨k, hx⟩
    · have hE : EdgeIn bl J k1 p ((j.args[k1]?).join) := ⟨bp, j, hRp, hbp, hjp, hep, rfl⟩
      cases hu : (j.args[k1]?).join with
      | none => exact absurd (hn1 p (hu ▸ hE)) hx
      | some u =>
        have h1 := hρ _ _ _ hbp hjp; rw [hep] at h1
        obtain ⟨k', hk⟩ := ih p hRp (by omega) u a b hab (ha1 p u (hu ▸ hE) hx) (ha2 p u (hu ▸ hE) hx)
        exact ⟨k' + 1, Or.inl hk⟩
  obtain ⟨K, hK⟩ := exN_sup (bl := bl) (one := true) (cp := cp) (ge := ge)
  refine ⟨K, J, dom_kept hJq, Or.inr (Or.inr ⟨hJ0, kg_dom_reach hJq hRq, fun p bp j hR hb hj he => ?_⟩)⟩
  obtain ⟨k', hk'⟩ := hall p bp j hR hb hj he
  exact hK p J ⟨bp, j, hR, hb, hj, he⟩ k' hk'

/-- Two joins. -/
theorem kc_JJ (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {k r q s a b : Nat} (ih : KcIH bl ρ cp ge k r) (hr : r ≤ ρ q) (hRq : Reach bl q) (hab : a + b = 1)
    {J1 E1 : Nat} {bE1 : Blob} {j1 : Jmp} (hJ1 : J1 ≠ 0) (hJ1q : Dom bl J1 q) (hRE1 : Reach bl E1)
    (hbE1 : HoonMap.get bl E1 = some bE1) (hj1 : j1 ∈ getJmps bE1.fin) (he1 : j1.there = J1)
    (hs1 : Src bl (ExN bl true cp ge k) true false cp E1 s a) (hsJ1 : Src bl (ExN bl true cp ge k) true false cp J1 s a)
    (hu1 : ∀ p bp j, Reach bl p → HoonMap.get bl p = some bp → j ∈ getJmps bp.fin → j.there = J1 →
      ¬ ExN bl true cp ge k p J1 → p = E1)
    {J2 E2 : Nat} {bE2 : Blob} {j2 : Jmp} (hJ2 : J2 ≠ 0) (hJ2q : Dom bl J2 q) (hRE2 : Reach bl E2)
    (hbE2 : HoonMap.get bl E2 = some bE2) (hj2 : j2 ∈ getJmps bE2.fin) (he2 : j2.there = J2)
    (hs2 : Src bl (ExN bl true cp ge k) true false cp E2 s b) (hsJ2 : Src bl (ExN bl true cp ge k) true false cp J2 s b)
    (hu2 : ∀ p bp j, Reach bl p → HoonMap.get bl p = some bp → j ∈ getJmps bp.fin → j.there = J2 →
      ¬ ExN bl true cp ge k p J2 → p = E2) :
    ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  have r1 : ρ q < ρ E1 := by
    have h1 := hρ _ _ _ hbE1 hj1; rw [he1] at h1
    have h2 := kc_dom_rank hρ hJ1q hRq; omega
  have r2 : ρ q < ρ E2 := by
    have h1 := hρ _ _ _ hbE2 hj2; rw [he2] at h1
    have h2 := kc_dom_rank hρ hJ2q hRq; omega
  by_cases hEq : J1 = J2
  · subst hEq
    rcases kc_kept_or (k := k) hRq hJ1 hJ1q with ⟨p, bp, j, hRp, hbp, hjp, hep, hn⟩ | h
    · have e1 := hu1 p bp j hRp hbp hjp hep hn
      have e2 := hu2 p bp j hRp hbp hjp hep hn
      subst e1; subst e2
      obtain ⟨k', hk⟩ := ih p hRp (by omega) s a b hab hs1 hs2
      exact kc_orphan hRq hJ1 hJ1q hu1 hk
    · exact h
  · by_cases hle : ρ J2 ≤ ρ J1
    · have hd := kg_dom_pred (kc_dom_chain hρ hRq hJ1q hJ2q hle) hEq hbE2 hj2 he2
      obtain ⟨k', hk⟩ := ih E2 hRE2 (by omega) s a b hab (src_dom hsJ1 hd) hs2
      exact kc_orphan hRq hJ2 hJ2q hu2 hk
    · have hd := kg_dom_pred (kc_dom_chain hρ hRq hJ2q hJ1q (by omega)) (Ne.symm hEq) hbE1 hj1 he1
      obtain ⟨k', hk⟩ := ih E1 hRE1 (by omega) s a b hab hs1 (src_dom hsJ2 hd)
      exact kc_orphan hRq hJ1 hJ1q hu1 hk

/-- A COPY decision's join defines `s` (as its parameter), and its fact holds wherever the join dominates. -/
theorem kc_copy_def {ex : Nat → Nat → Prop} {one : Bool} {q s v J k E0 u0 : Nat} {bJ : Blob} (hRq : Reach bl q)
    (hc : cp = true) (hJ0 : J ≠ 0) (hJq : Dom bl J q) (hbJ : HoonMap.get bl J = some bJ) (hpar : bJ.par[k]? = some s)
    (hnone : ∀ E, EdgeIn bl J k E none → ex E J) (hE0 : EdgeIn bl J k E0 (some u0))
    (hs0 : Src bl ex one false cp E0 u0 v)
    (hall : ∀ E u, EdgeIn bl J k E (some u) → ¬ ex E J → Src bl ex one false cp E u v) :
    LiveDef bl s ((J, none) : Nat × Option Nat) ∧ ∀ X, Dom bl J X → Src bl ex one false cp X s v :=
  ⟨awi_par_live (kg_dom_reach hJq hRq) hbJ (List.mem_of_getElem? hpar),
    fun _ hX => Src.copy hc hJ0 hX hbJ hpar hnone hE0 hs0 hall⟩

/-- A copy `%mov u s` is a definition that counts, and its fact holds wherever its block dominates. -/
theorem kc_mov_def {ex : Nat → Nat → Prop} {one : Bool} {s v D u : Nat} {bD : Blob} (hRD : Reach bl D)
    (hbD : HoonMap.get bl D = some bD) (hm : Pole.mov u s ∈ bD.body) (hsD : Src bl ex one false cp D u v) :
    ∃ st : Nat × Option Nat, st.1 = D ∧ LiveDef bl s st ∧ ∀ X, Dom bl st.1 X → Src bl ex one false cp X s v := by
  obtain ⟨i, -, hl⟩ := kc_mov_live hRD hbD hm
  exact ⟨(D, some i), rfl, hl, fun _ hX => Src.mov hRD hX hbD hm hsD⟩

/-- **One induction step**: on the first fact (two copies are one copy: go on to its source register),
the other cases by the lemmas above.  Track O50f: the COPY decision (`Src.copy`) is a definition of `s` (the
join's parameter) as a copy is (`kc_BD`, `kc_DJ`); a copy and a COPY decision are two definitions (`DefOnceB`:
no case); two COPY decisions are one parameter (`kc_CC`, which asks `ParNodup`). -/
theorem kc_step (hS : AliasSSAB bl) (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    (hpn : cp = true → ParNodup bl) {k r : Nat} (ih : KcIH bl ρ cp ge k r) {q s a : Nat}
    (h1 : Src bl (ExN bl true cp ge k) true false cp q s a) :
    ∀ b, a + b = 1 → Reach bl q → r ≤ ρ q → Src bl (ExN bl true cp ge k) true false cp q s b →
      ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  induction h1 with
  | @behind q s a hB =>
    intro b hab hRq hr h2
    obtain ⟨L1, X1, bX1, hL1, hO1, hR1, hb1, hT1⟩ := hB
    cases h2 with
    | behind hB2 =>
      obtain ⟨L2, X2, bX2, hL2, hO2, hR2, hb2, hT2⟩ := hB2
      exact kc_BB hρ hRq hab hL1 hO1 hR1 hb1 hT1 hL2 hO2 hR2 hb2 hT2
    | mov hRD hDq hbD hm hsD =>
      obtain ⟨st, -, hl, hsX⟩ := kc_mov_def hRD hbD hm hsD
      exact kc_BD hS hab hL1 hO1 hR1 hb1 hT1 hl hsX
    | meet hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hall hu =>
      exact kc_BJ hρ ih hr hRq hab hL1 hO1 hR1 hb1 hT1 hJ0 hJq hRE0 hbE0 hj0 he0 hs0
        (Src.meet hJ0 kc_dom_refl hRE0 hbE0 hj0 he0 hs0 hall hu) (hu rfl)
    | param hp => cases hp
    | copy hc hJ0 hJq hbJ hpar hnone hE0 hs0 hall =>
      obtain ⟨hl, hsX⟩ := kc_copy_def hRq hc hJ0 hJq hbJ hpar hnone hE0 hs0 hall
      exact kc_BD hS hab hL1 hO1 hR1 hb1 hT1 hl hsX
  | @mov q s a D u bD hRD hDq hbD hm hsD ihD =>
    intro b hab hRq hr h2
    obtain ⟨st, hst, hl, hsX⟩ := kc_mov_def hRD hbD hm hsD
    cases h2 with
    | behind hB2 =>
      obtain ⟨L2, X2, bX2, hL2, hO2, hR2, hb2, hT2⟩ := hB2
      exact kc_BD hS (by omega) hL2 hO2 hR2 hb2 hT2 hl hsX
    | @mov _ _ _ D2 u2 bD2 hRD2 hDq2 hbD2 hm2 hsD2 =>
      obtain ⟨i1, hi1, hl1⟩ := kc_mov_live hRD hbD hm
      obtain ⟨i2, hi2, hl2⟩ := kc_mov_live hRD2 hbD2 hm2
      have e := hS.1 _ _ _ hl1 hl2
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [hbD] at hbD2; cases hbD2
      rw [hi1] at hi2; cases hi2
      have hrD : r ≤ ρ D := Nat.le_trans hr (kc_dom_rank hρ hDq hRq)
      obtain ⟨k', hk⟩ := ihD b hab hRD hrD hsD2
      exact ⟨k', kidAt_dom hk (dom_kept hDq)⟩
    | meet hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hall hu =>
      exact kc_DJ hS hρ ih hr hRq hab hl (hst ▸ hDq) hsX hJ0 hJq hRE0 hbE0 hj0 he0 hs0 (hu rfl)
    | param hp => cases hp
    | copy hc hJ0 hJq hbJ hpar hnone hE0 hs0 hall =>
      obtain ⟨hl2, -⟩ := kc_copy_def hRq hc hJ0 hJq hbJ hpar hnone hE0 hs0 hall
      obtain ⟨i1, -, hl1⟩ := kc_mov_live hRD hbD hm
      have e := congrArg Prod.snd (hS.1 _ _ _ hl1 hl2)
      simp at e
  | @meet q s a J E0 bE0 j0 hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hall hu _ _ =>
    intro b hab hRq hr h2
    have hsJ : Src bl (ExN bl true cp ge k) true false cp J s a := Src.meet hJ0 kc_dom_refl hRE0 hbE0 hj0 he0 hs0 hall hu
    cases h2 with
    | behind hB2 =>
      obtain ⟨L2, X2, bX2, hL2, hO2, hR2, hb2, hT2⟩ := hB2
      exact kc_BJ hρ ih hr hRq (by omega) hL2 hO2 hR2 hb2 hT2 hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hsJ (hu rfl)
    | @mov _ _ _ D2 u2 bD2 hRD2 hDq2 hbD2 hm2 hsD2 =>
      obtain ⟨st, hst, hl, hsX⟩ := kc_mov_def hRD2 hbD2 hm2 hsD2
      exact kc_DJ hS hρ ih hr hRq (by omega) hl (hst ▸ hDq2) hsX hJ0 hJq hRE0 hbE0 hj0 he0 hs0 (hu rfl)
    | meet hJ2 hJ2q hRE2 hbE2 hj2 he2 hs2 hall2 hu2 =>
      exact kc_JJ hρ ih hr hRq hab hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hsJ (hu rfl) hJ2 hJ2q hRE2 hbE2 hj2 he2 hs2
        (Src.meet hJ2 kc_dom_refl hRE2 hbE2 hj2 he2 hs2 hall2 hu2) (hu2 rfl)
    | param hp => cases hp
    | copy hc hJ2 hJ2q hbJ hpar hnone hE2 hs2 hall2 =>
      obtain ⟨hl, hsX⟩ := kc_copy_def hRq hc hJ2 hJ2q hbJ hpar hnone hE2 hs2 hall2
      exact kc_DJ hS hρ ih hr hRq (by omega) hl hJ2q hsX hJ0 hJq hRE0 hbE0 hj0 he0 hs0 (hu rfl)
  | param hp => cases hp
  | @copy q s a J k1 E0 u0 bJ hc hJ0 hJq hbJ hpar hnone hE0 hs0 hall _ _ =>
    intro b hab hRq hr h2
    obtain ⟨hl, hsX⟩ := kc_copy_def hRq hc hJ0 hJq hbJ hpar hnone hE0 hs0 hall
    cases h2 with
    | behind hB2 =>
      obtain ⟨L2, X2, bX2, hL2, hO2, hR2, hb2, hT2⟩ := hB2
      exact kc_BD hS (by omega) hL2 hO2 hR2 hb2 hT2 hl hsX
    | @mov _ _ _ D2 u2 bD2 hRD2 hDq2 hbD2 hm2 hsD2 =>
      obtain ⟨i2, -, hl2⟩ := kc_mov_live hRD2 hbD2 hm2
      have e := congrArg Prod.snd (hS.1 _ _ _ hl hl2)
      simp at e
    | meet hJ2 hJ2q hRE2 hbE2 hj2 he2 hs2 hall2 hu2 =>
      exact kc_DJ hS hρ ih hr hRq hab hl hJq hsX hJ2 hJ2q hRE2 hbE2 hj2 he2 hs2 (hu2 rfl)
    | param hp => cases hp
    | copy _ hJ2 hJ2q hbJ2 hpar2 hnone2 hE2 hs2 hall2 =>
      obtain ⟨hl2, -⟩ := kc_copy_def hRq hc hJ2 hJ2q hbJ2 hpar2 hnone2 hE2 hs2 hall2
      have e := congrArg Prod.fst (hS.1 _ _ _ hl hl2)
      simp only at e
      subst e
      rw [hbJ] at hbJ2; cases hbJ2
      exact kc_CC hρ (hpn hc) ih hr hRq hab hJ0 hJq hbJ hpar hpar2 hnone hall hall2

/-- The strong induction on the rank. -/
theorem kc_contra_n (hS : AliasSSAB bl)
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    (hpn : cp = true → ParNodup bl) (k : Nat) :
    ∀ n q, Reach bl q → ρ 0 - ρ q < n → ∀ s a b, a + b = 1 → Src bl (ExN bl true cp ge k) true false cp q s a →
      Src bl (ExN bl true cp ge k) true false cp q s b → ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q
  | 0, _, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, q, hRq, hn, s, a, b, hab, h1, h2 => by
    have ih : KcIH bl ρ cp ge k (ρ q) := fun E hRE hlt s a b hab x y => by
      have e1 := kc_rank_reach hρ hRE
      exact kc_contra_n hS hρ hpn k n E hRE (by omega) s a b hab x y
    exact kc_step hS hρ hpn ih h1 b hab hRq (Nat.le_refl _) h2

end

/-- **Contradictory knowledge gives a kid** (see the header): a reachable block that knows `s = a` and
`s = b`, `a + b = 1`, over the edges of levels `k1` and `k2`, is dominated by a kid of some level.  Track O50f:
at any `cp` (the facts may use COPY decisions; then `ParNodup` makes two of them one). -/
theorem kid_contra {bl : Map Blob} (hS : AliasSSAB bl) (hA : Acyclic bl) (hpn : cp = true → ParNodup bl)
    {k1 k2 q s a b : Nat}
    (hRq : Reach bl q) (hab : a + b = 1) (h1 : Src bl (ExN bl true cp ge k1) true false cp q s a)
    (h2 : Src bl (ExN bl true cp ge k2) true false cp q s b) : ∃ k', KidAt bl (ExN bl true cp ge k') true false cp q := by
  obtain ⟨ρ, hρ⟩ := hA
  have m1 := src_mono (pz' := false) (fun P Y _ h => kc_exN_le (Nat.le_max_left k1 k2) h) (fun h => h)
    (fun h => absurd h Bool.false_ne_true) id h1
  have m2 := src_mono (pz' := false) (fun P Y _ h => kc_exN_le (Nat.le_max_right k1 k2) h) (fun h => h)
    (fun h => absurd h Bool.false_ne_true) id h2
  exact kc_contra_n hS hρ hpn _ _ q hRq (Nat.lt_succ_self _) s a b hab m1 m2

#check @kid_contra
#check @kc_CC
#check @kc_DJ
#check @kc_BD
#check @kc_copy_def
#check @kc_mov_def
#check @kc_dom_chain
#check @kc_def_dom
#check @kc_def_rank
#check @kc_exN_le
#check @exN_sup
#check @kidAt_sup
#print axioms kid_contra

end Opt
end SkaModel
end Formalization
