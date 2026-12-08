import lemmas.Ska.CompGenPlaceRun

/-!
# The places at run level: the induction (track B18, 2026-12-09)

**`RunPL nm rp`**: a run from a goal whose labels are apart, below `bo = b`, each where a ghost `P`
puts it, ends with its labels apart, those below `b` where `P` puts them and the goal's
(`PostPL`), and a root fork only from the goal's or from a `%6`.  No ghost in the result: the caller
extends its ghost over each tree it meets (`placed_extend`).  The class premise: a goal with a root
fork only at a `consShape` nomm (`shapeDeep` makes it so at every `[7 p q]`).

* `binPL`: a run `m`, `+past`, a run at a tree `lp`, `+copy` (`%cons`, `%5`, `%10`, the calls).
* `halvesPL`: two halves of the goal, one parked at the first run, the other its goal, then `binPL`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The clauses -/

/-- A goal with a root fork. -/
def goalRF : CGoalL S → Bool
  | CGoalL.next laz _ => !laz.fork.isEmpty
  | _ => false

/-- A goal's labels. -/
def goalLabs : CGoalL S → List Nat
  | CGoalL.next laz _ => labsOf laz
  | _ => []

/-- **What a goal brings**: at `%next`, its labels apart, below `b`, each where `P` puts it. -/
def GoalPL (P : Nat → Place) (b : Nat) : CGoalL S → Prop
  | CGoalL.next laz _ => (labsOf laz).Nodup ∧ LabsLt laz b ∧ PlacedL P [] laz
  | _ => True

/-- **What a run owes**, from a goal at `bo = b` placed by `P`. -/
structure PostPL (P : Nat → Place) (b : Nat) (goal : CGoalL S) (nm : Nomm) (l : Lazy S) : Prop where
  nd : (labsOf l).Nodup
  pl : ∀ z ∈ placesL [] l, z.1 < b → P z.1 = z.2
  prov : ∀ x ∈ labsOf l, x < b → x ∈ goalLabs goal
  rf : l.fork ≠ [] → goalRF goal = true ∨ sixCount nm ≠ 0

/-- **The run invariant of the places.** -/
def RunPL (nm : Nomm) (rp : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ (goal : CGoalL S) (region : List Nat) (P : Nat → Place) (g g' : Gen Map) (nex : NextL S),
    (goalRF goal = true → consShape nm = true) → GoalPL P g.bo goal → rp goal region g = some (nex, g') →
    PostPL P g.bo goal nm nex.laz

theorem goalRF_next {laz : Lazy S} {th : Jmp} : goalRF (CGoalL.next laz th) = true ↔ laz.fork ≠ [] := by
  simp [goalRF, List.isEmpty_iff]

theorem labsOf_ofSure (s : Sure S) : labsOf (ofSure s) = [] := by simp [labsOf, entries_ofSure]

theorem fork_ofSure (s : Sure S) : (ofSure s).fork = [] := rfl

/-- **A result with fresh labels only** owes nothing but its labels apart. -/
theorem postPL_fresh {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} {l : Lazy S}
    (hnd : (labsOf l).Nodup) (hge : ∀ x ∈ labsOf l, b ≤ x) (hrf : l.fork ≠ [] → goalRF goal = true ∨ sixCount nm ≠ 0) :
    PostPL P b goal nm l :=
  ⟨hnd, fun z hz h => absurd h (Nat.not_lt.mpr (hge _ (mem_labsOf_of_places hz))),
    fun x hx h => absurd h (Nat.not_lt.mpr (hge x hx)), hrf⟩

/-- A result from a goal with no label has fresh labels only. -/
theorem PostPL.fresh {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} {l : Lazy S}
    (h : PostPL P b goal nm l) (hg : goalLabs goal = []) : ∀ x ∈ labsOf l, b ≤ x := fun x hx =>
  Nat.le_of_not_lt fun hl => by have := h.prov x hx hl; rw [hg] at this; exact absurd this List.not_mem_nil

theorem postPL_ofSure {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} (s : Sure S) :
    PostPL P b goal nm (ofSure s) :=
  postPL_fresh (by rw [labsOf_ofSure]; exact List.nodup_nil) (by simp [labsOf_ofSure])
    (fun h => absurd (fork_ofSure s) h)

theorem hinted_consShape (cod : Bell → Option Bool) : ∀ {nm : Nomm}, consShape nm = true → hinted cod nm = some false
  | Nomm.n0 _, _ | Nomm.n1 _, _ => rfl
  | Nomm.cons p q, h | Nomm.n7 p q, h => by
    simp only [consShape, Bool.and_eq_true] at h
    simp only [hinted, hinted_consShape cod h.1, hinted_consShape cod h.2, orB]
  | Nomm.n2 _ _ _, h | Nomm.n3 _, h | Nomm.n4 _, h | Nomm.n5 _ _, h | Nomm.n6 _ _ _, h | Nomm.n10 _ _ _, h
  | Nomm.n11s _ _ _, h | Nomm.n11d _ _ _ _, h | Nomm.n12 _ _, h | Nomm.mean _ _ _ _ _, h => by
    simp [consShape] at h

theorem labsLt_iff {l : Lazy S} {b : Nat} : LabsLt l b ↔ ∀ x ∈ labsOf l, x < b := by
  constructor
  · intro h x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact h e he
  · intro h e he; exact h e.1 (List.mem_map_of_mem he)

/-- A run from a goal with no label: its labels apart, at or above its start. -/
theorem RunPL.sure {nm : Nomm} {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : RunPL nm rp) {s : Sure S}
    {th : Jmp} {region : List Nat} {g g' : Gen Map} {nex : NextL S}
    (e : rp (CGoalL.next (ofSure s) th) region g = some (nex, g')) :
    (labsOf nex.laz).Nodup ∧ (∀ x ∈ labsOf nex.laz, g.bo ≤ x) ∧ (nex.laz.fork ≠ [] → sixCount nm ≠ 0) := by
  have R := h (CGoalL.next (ofSure s) th) region (fun _ => ([], 0, 0)) g g' nex (fun hr => by simp [goalRF, fork_ofSure] at hr)
    ⟨by rw [labsOf_ofSure]; exact List.nodup_nil, labsLt_ofSure s g.bo, placed_ofSure _ s⟩ e
  refine ⟨R.nd, R.fresh (by simp [goalLabs, labsOf_ofSure]), fun hf => ?_⟩
  rcases R.rf hf with h | h
  · simp [goalRF, fork_ofSure] at h
  · exact h

/-! ## The binary step -/

/-- **A run `m`, `+past` at `p`, the run of `p` at the tree `lp`, `+copy`**, from `bo = c` with a ghost
`P1` placing `lp`: the result's labels apart, those below `c` where `P1` puts them and from `lp` or
`m`'s result.  `m`'s result owes its labels apart, below `c` where `P1` puts them, and fresh root
forks where `p` is hinted (else `+past` would move them). -/
theorem binPL (cod : Bell → Option Bool) {m : CM Map (NextL S)} {rp : CGoalL S → List Nat → CM Map (NextL S)}
    {p : Nomm} (hp : RunPL p rp) (jp : RunJO rp) {lp : Lazy S} {region : List Nat} {P1 : Nat → Place}
    {g0 g' : Gen Map} {nex : NextL S}
    (hm : ∀ nex2 g1, m g0 = some (nex2, g1) → g0.bo ≤ g1.bo ∧ (labsOf nex2.laz).Nodup ∧ LabsLt nex2.laz g1.bo ∧
      (∀ z ∈ placesL [] nex2.laz, z.1 < g0.bo → P1 z.1 = z.2) ∧
      (hinted cod p = some true → ∀ x ∈ rfLabs nex2.laz, g0.bo ≤ x))
    (hnp : (labsOf lp).Nodup) (hltp : LabsLt lp g0.bo) (hplp : PlacedL P1 [] lp)
    (hcls : lp.fork ≠ [] → consShape p = true)
    (e : (do
      let nex2 ← m
      let nex2 ← pastL cod nex2 p region
      let nex1 ← rp (CGoalL.next lp nex2.th) region
      copyL nex1 nex2.laz : CM Map (NextL S)) g0 = some (nex, g')) :
    ∃ nex2 g1, m g0 = some (nex2, g1) ∧ (labsOf nex.laz).Nodup ∧
      (∀ z ∈ placesL [] nex.laz, z.1 < g0.bo → P1 z.1 = z.2) ∧
      (∀ x ∈ labsOf nex.laz, x < g0.bo → x ∈ labsOf lp ∨ x ∈ labsOf nex2.laz) ∧
      (nex.laz.fork ≠ [] → lp.fork ≠ [] ∨ sixCount p ≠ 0 ∨ nex2.laz.fork ≠ []) := by
  obtain ⟨nex2, g1, e1, e⟩ := bind_some e
  obtain ⟨nex2', g2, e2, e⟩ := bind_some e
  obtain ⟨nex1, g3, e3, e⟩ := bind_some e
  obtain ⟨k1, n2, lt2, pl2, rf2⟩ := hm nex2 g1 e1
  obtain ⟨k2, lt2'⟩ := (boT_pastL cod nex2 p region).app lt2 e2
  obtain ⟨n2', sub2', lab2', fk2'⟩ := pastL_place e2 n2 lt2 k1 rf2
  obtain ⟨P2, hP2, hP2e⟩ := placed_extend P1 (· < g0.bo) n2' fun z hz h => pl2 z (sub2' z hz h) h
  have hplp2 : PlacedL P2 [] lp := fun z hz => by
    rw [hP2e _ ((labsLt_iff.mp hltp) _ (mem_labsOf_of_places hz))]; exact hplp z hz
  have hltp2 : LabsLt lp g2.bo := hltp.mono (Nat.le_trans k1 k2)
  have R := hp (CGoalL.next lp nex2'.th) region P2 g2 g3 nex1 (fun h => hcls (goalRF_next.mp h))
    ⟨hnp, hltp2, hplp2⟩ e3
  obtain ⟨k3, lt1, -⟩ := (jp (CGoalL.next lp nex2'.th) region).app hltp2 e3
  obtain ⟨P3, hP3, hP3e⟩ := placed_extend P2 (· < g2.bo) R.nd R.pl
  have h2P3 : PlacedL P3 [] nex2'.laz := fun z hz => by
    rw [hP3e _ ((labsLt_iff.mp lt2') _ (mem_labsOf_of_places hz))]; exact hP2 z hz
  obtain ⟨nd, pl, lab, fk⟩ := copyL_place e hP3 h2P3 R.nd n2'
  refine ⟨nex2, g1, e1, nd, fun z hz hzc => ?_, fun x hx hxc => ?_, fun hf => ?_⟩
  · rw [← hP2e _ hzc, ← hP3e _ (Nat.lt_of_lt_of_le hzc (Nat.le_trans k1 k2))]; exact pl z hz
  · rcases lab x hx with h | h
    · exact Or.inl (by simpa [goalLabs] using R.prov x h (Nat.lt_of_lt_of_le hxc (Nat.le_trans k1 k2)))
    · rcases lab2' x h with h | h
      · exact Or.inr h
      · exact absurd (Nat.lt_of_lt_of_le hxc k1) (Nat.not_lt.mpr h)
  · by_cases h1 : nex1.laz.fork = []
    · by_cases h2 : nex2'.laz.fork = []
      · exact absurd (fk h1 h2) hf
      · rcases fk2' with h | h
        · exact absurd h h2
        · rw [h] at h2; exact Or.inr (Or.inr h2)
    · rcases R.rf h1 with h | h
      · exact Or.inl (goalRF_next.mp h)
      · exact Or.inr (Or.inl h)

/-- The facts `binPL` asks of a run at a goal with no label. -/
theorem binPL_sure (cod : Bell → Option Bool) {rq : CGoalL S → List Nat → CM Map (NextL S)} {q p : Nomm}
    (hq : RunPL q rq) (jq : RunJO rq) {s : Sure S} {th : Jmp} {region : List Nat} {P1 : Nat → Place} {g0 : Gen Map} :
    ∀ nex2 g1, rq (CGoalL.next (ofSure s) th) region g0 = some (nex2, g1) → g0.bo ≤ g1.bo ∧
      (labsOf nex2.laz).Nodup ∧ LabsLt nex2.laz g1.bo ∧
      (∀ z ∈ placesL [] nex2.laz, z.1 < g0.bo → P1 z.1 = z.2) ∧
      (hinted cod p = some true → ∀ x ∈ rfLabs nex2.laz, g0.bo ≤ x) := by
  intro nex2 g1 e
  obtain ⟨n, f, -⟩ := hq.sure e
  obtain ⟨k, lt⟩ := (jq.sureL s th region (P := fun _ => True)).app trivial e
  refine ⟨k, n, lt, fun z hz h => absurd h (Nat.not_lt.mpr (f _ (mem_labsOf_of_places hz))), fun _ x hx => ?_⟩
  apply f x
  rcases nex2 with ⟨⟨s', fk, bd⟩, th'⟩
  rw [labsOf_mk]; exact List.mem_append_right _ hx

/-- **Two halves of the goal** (`%cons` at `%next`, `%10`): the first parked at the first run `n2`, the
second its goal, then `binPL` for the second run `n1` at the parked half. -/
theorem halvesPL (cod : Bell → Option Bool) {r1 r2 : CGoalL S → List Nat → CM Map (NextL S)} {n1 n2 : Nomm}
    (h1r : RunPL n1 r1) (j1 : RunJO r1) (h2r : RunPL n2 r2) (j2 : RunJO r2) {h1 h2 : Lazy S} {o : Nat}
    {region : List Nat} {P : Nat → Place} {b : Nat} {g1 g' : Gen Map} {nex : NextL S} (hb : b ≤ g1.bo)
    (nd1 : (labsOf h1).Nodup) (nd2 : (labsOf h2).Nodup) (lt1 : LabsLt h1 b) (lt2 : LabsLt h2 b)
    (p1 : PlacedL P [] h1) (p2 : PlacedL P [] h2) (c1 : h1.fork ≠ [] → consShape n1 = true)
    (c2 : h2.fork ≠ [] → consShape n2 = true) (k1 : hinted cod n2 = some true → h1.fork = [])
    (k2 : hinted cod n1 = some true → h2.fork = [])
    (e : (do
      let nexh ← pastL cod ⟨h1, jmp0 o⟩ n2 region
      let nex2 ← r2 (CGoalL.next h2 nexh.th) region
      let nex2 ← pastL cod nex2 n1 region
      let nex1 ← r1 (CGoalL.next nexh.laz nex2.th) region
      copyL nex1 nex2.laz : CM Map (NextL S)) g1 = some (nex, g')) :
    (labsOf nex.laz).Nodup ∧ (∀ z ∈ placesL [] nex.laz, z.1 < b → P z.1 = z.2) ∧
      (∀ x ∈ labsOf nex.laz, x < b → x ∈ labsOf h1 ∨ x ∈ labsOf h2) ∧
      (nex.laz.fork ≠ [] → h1.fork ≠ [] ∨ h2.fork ≠ [] ∨ sixCount n1 ≠ 0 ∨ sixCount n2 ≠ 0) := by
  obtain ⟨nexh, g2, e2, e⟩ := bind_some e
  obtain ⟨k2', ltH⟩ := (boT_pastL cod ⟨h1, jmp0 o⟩ n2 region).app (lt1.mono hb) e2
  obtain ⟨nH, subH, labH, fkH⟩ := pastL_place (c := b) e2 nd1 (lt1.mono hb) hb
    (fun hh x hx => by have := k1 hh; simp only [rfLabs, this, forkEntries, List.map_nil] at hx; exact absurd hx List.not_mem_nil)
  obtain ⟨P1, hP1, hP1e⟩ := placed_extend P (· < b) nH (fun z hz h => p1 z (subH z hz h))
  have p2' : PlacedL P1 [] h2 := fun z hz => by
    rw [hP1e _ (labsLt_iff.mp lt2 _ (mem_labsOf_of_places hz))]; exact p2 z hz
  have lt2' : LabsLt h2 g2.bo := lt2.mono (Nat.le_trans hb k2')
  have R2 : ∀ nex2 g3, r2 (CGoalL.next h2 nexh.th) region g2 = some (nex2, g3) →
      PostPL P1 g2.bo (CGoalL.next h2 nexh.th) n2 nex2.laz := fun nex2 g3 e3 =>
    h2r _ region P1 g2 g3 nex2 (fun h => c2 (goalRF_next.mp h)) ⟨nd2, lt2', p2'⟩ e3
  have hm : ∀ nex2 g3, r2 (CGoalL.next h2 nexh.th) region g2 = some (nex2, g3) → g2.bo ≤ g3.bo ∧
      (labsOf nex2.laz).Nodup ∧ LabsLt nex2.laz g3.bo ∧ (∀ z ∈ placesL [] nex2.laz, z.1 < g2.bo → P1 z.1 = z.2) ∧
      (hinted cod n1 = some true → ∀ x ∈ rfLabs nex2.laz, g2.bo ≤ x) := by
    intro nex2 g3 e3
    have R := R2 nex2 g3 e3
    obtain ⟨k3, lt3, -⟩ := (j2 (CGoalL.next h2 nexh.th) region).app lt2' e3
    exact ⟨k3, R.nd, lt3, R.pl, fun hh => rf_fresh p2' (k2 hh) lt2' R.pl
      (fun e he h => R.prov e.1 (List.mem_map_of_mem he) h)⟩
  have cH : nexh.laz.fork ≠ [] → h1.fork ≠ [] := fun h => by
    rcases fkH with h' | h'
    · exact absurd h' h
    · rw [h'] at h; exact h
  obtain ⟨nex2, g3, e3, nd, pl, prov, rf⟩ := binPL cod h1r j1 hm nH ltH hP1 (fun h => c1 (cH h)) e
  have R := R2 nex2 g3 e3
  refine ⟨nd, fun z hz h => ?_, fun x hx h => ?_, fun hf => ?_⟩
  · rw [← hP1e _ h]; exact pl z hz (Nat.lt_of_lt_of_le h (Nat.le_trans hb k2'))
  · rcases prov x hx (Nat.lt_of_lt_of_le h (Nat.le_trans hb k2')) with h' | h'
    · rcases labH x h' with h'' | h''
      · exact Or.inl h''
      · exact absurd (Nat.lt_of_lt_of_le h hb) (Nat.not_lt.mpr h'')
    · exact Or.inr (R.prov x h' (Nat.lt_of_lt_of_le h (Nat.le_trans hb k2')))
  · rcases rf hf with h | h | h
    · exact Or.inl (cH h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases R.rf h with h | h
      · exact Or.inr (Or.inl (goalRF_next.mp h))
      · exact Or.inr (Or.inr (Or.inr h))

/-! ## The halves of a goal -/

theorem splitLoop_fork_nil : ∀ {l : Lazy S} {o : Nat} {g g' : Gen Map} {x : Lazy S × Lazy S},
    splitLoop l o g = some (x, g') → l.fork = [] → x.1.fork = [] ∧ x.2.fork = []
  | mk s f b, o, g, g', x, h, hf => by
    have hf' : f = [] := hf
    subst hf'
    rw [splitLoop] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    cases hfb : (([] : List (ForkE S)).isEmpty && b.isEmpty)
    · simp only [hfb, Bool.false_eq_true, if_false] at h
      obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [splitForks] at h2
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      simp [lazyPrune]
    · simp only [hfb, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

theorem intoLoopL_fork_nil (axe : Nat) : ∀ {l : Lazy S} {o : Nat} {g g' : Gen Map} {x : Lazy S × Lazy S},
    intoLoopL axe l o g = some (x, g') → l.fork = [] → x.1.fork = [] ∧ x.2.fork = []
  | mk s f b, o, g, g', x, h, hf => by
    have hf' : f = [] := hf
    subst hf'
    rw [intoLoopL] at h
    obtain ⟨⟨sd, sr⟩, g1, h1, h⟩ := bind_some h
    cases hfb : (([] : List (ForkE S)).isEmpty && b.isEmpty)
    · simp only [hfb, Bool.false_eq_true, if_false] at h
      obtain ⟨⟨fd, fr⟩, g2, h2, h⟩ := bind_some h
      obtain ⟨⟨bd, br⟩, g3, h3, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [intoForks] at h2
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      simp [lazyPrune]
    · simp only [hfb, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

theorem fromL_fork_nil {axe : Nat} {L L' : Lazy S} (h : fromL axe L = some L') (hf : L.fork = []) : L'.fork = [] := by
  rcases L with ⟨s, f, b⟩
  have hf' : f = [] := hf
  subst hf'
  unfold fromL at h
  split at h
  · obtain ⟨s', -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨s', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f', hf', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fromForks, Option.some.injEq] at hf'
    subst hf'; rfl

/-- **`+split` of a placed goal**: both halves placed, apart, at the goal's labels. -/
theorem splitL_place {P : Nat → Place} {nex : NextL S} {g g' : Gen Map} {hed tel : Lazy S} {o : Nat}
    (e : (splitL nex : CM Map (Lazy S × Lazy S × Nat)) g = some ((hed, tel, o), g'))
    (hP : PlacedL P [] nex.laz) (hn : (labsOf nex.laz).Nodup) :
    PlacedL P [] hed ∧ PlacedL P [] tel ∧ (labsOf hed).Nodup ∧ (labsOf tel).Nodup ∧
      (∀ y ∈ labsOf hed, y ∈ labsOf nex.laz) ∧ (∀ y ∈ labsOf tel, y ∈ labsOf nex.laz) ∧
      (nex.laz.fork = [] → hed.fork = [] ∧ tel.fork = []) := by
  have L := Raw.splitL_lab (Q := fun n => n ∈ labsOf nex.laz) e (fun e he => List.mem_map_of_mem he)
  have U := (Raw.labSteps (S := S) (Map := Map)).split (Q := fun _ => True) e (labUniq_of_nodup _ hn)
    (fun _ _ => trivial)
  unfold splitL at e
  obtain ⟨o', g1, e1, e⟩ := bind_some e
  obtain ⟨⟨h, t⟩, g2, e2, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  obtain ⟨Ph, Pt⟩ := placed_splitLoop P nex.laz o' g1 g2 (h, t) [] e2 hP
  refine ⟨Ph, Pt, entries_nodup_of_placed Ph U.1, entries_nodup_of_placed Pt U.2.1, fun y hy => ?_,
    fun y hy => ?_, splitLoop_fork_nil e2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact L.1 x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact L.2 x hx

/-- **`+into` of a placed goal**: both halves placed, apart, at the goal's labels. -/
theorem intoL_place {P : Nat → Place} {nex : NextL S} {axe : Nat} {g g' : Gen Map} {don rec : Lazy S} {o : Nat}
    (e : (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) g = some ((don, rec, o), g'))
    (hP : PlacedL P [] nex.laz) (hn : (labsOf nex.laz).Nodup) :
    PlacedL P [] don ∧ PlacedL P [] rec ∧ (labsOf don).Nodup ∧ (labsOf rec).Nodup ∧
      (∀ y ∈ labsOf don, y ∈ labsOf nex.laz) ∧ (∀ y ∈ labsOf rec, y ∈ labsOf nex.laz) ∧
      (nex.laz.fork = [] → don.fork = [] ∧ rec.fork = []) := by
  have L := Raw.intoL_lab (Q := fun n => n ∈ labsOf nex.laz) e (fun e he => List.mem_map_of_mem he)
  have U := (Raw.labSteps (S := S) (Map := Map)).into (Q := fun _ => True) e (labUniq_of_nodup _ hn)
    (fun _ _ => trivial)
  unfold intoL at e
  obtain ⟨o', g1, e1, e⟩ := bind_some e
  obtain ⟨⟨d, r⟩, g2, e2, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  obtain ⟨Pd, Pr⟩ := placed_intoLoopL P axe nex.laz o' g1 g2 (d, r) [] e2 hP
  refine ⟨Pd, Pr, entries_nodup_of_placed Pd U.1, entries_nodup_of_placed Pr U.2.1, fun y hy => ?_,
    fun y hy => ?_, intoLoopL_fork_nil axe e2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact L.1 x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact L.2 x hx

#check @halvesPL
#check @splitL_place
#check @intoL_place
#check @goalRF
#check @goalLabs
#check @GoalPL
#check @PostPL
#check @RunPL
#check @postPL_fresh
#check @binPL
#check @binPL_sure

end Comp
end SkaModel
end Formalization
