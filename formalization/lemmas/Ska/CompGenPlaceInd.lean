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

/-! ## `%6`: fresh labels -/

/-- **The two node-level facts of `%6` at a `%next` goal** the induction takes (PROVED: `placeSteps`, `CompGenPlaceSteps.lean`, track B19):
`+fork` makes the forked trees' labels fresh and apart (both trees together) and keeps a goal without
a root fork so; `+leap` keeps the places and the labels apart in its rest and its `bys` (shape-keeping
like `placed_splitLoop`) and keeps a goal without a root fork so. -/
structure PlaceSteps (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop where
  fork : ∀ {nex : NextL S} {rc : Nat} {g g' : Gen Map} {x : NextL S × NextL S},
    (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g') →
    (labsOf x.1.laz ++ labsOf x.2.laz).Nodup ∧ (∀ y ∈ labsOf x.1.laz ++ labsOf x.2.laz, g.bo ≤ y) ∧
      (nex.laz.fork = [] → x.1.laz.fork = [] ∧ x.2.laz.fork = [])
  leap : ∀ {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)}, leap laz q r = some (some (rest, bys)) →
    (∀ P : Nat → Place, PlacedL P [] laz → PlacedL P [] rest ∧ ∀ b ∈ bys, PlacedL P [] b) ∧
    ((labsOf laz).Nodup → (labsOf rest).Nodup ∧ ∀ b ∈ bys, (labsOf b).Nodup) ∧ (laz.fork = [] → rest.fork = [])

theorem bo_of {α : Type} {m : CM Map α} {g g' : Gen Map} {x : α} (h : FB (fun _ => True) m)
    (e : m g = some (x, g')) : g.bo ≤ g'.bo := (h g x g' e).bo

/-- **`+copy` of two trees apart**: labels apart, from the two. -/
theorem copyL_disjoint {first nex : NextL S} {second : Lazy S} {g g' : Gen Map}
    (e : (copyL first second : CM Map (NextL S)) g = some (nex, g')) (na : (labsOf first.laz).Nodup)
    (nb : (labsOf second).Nodup) (hd : ∀ x ∈ labsOf first.laz, x ∉ labsOf second) :
    (labsOf nex.laz).Nodup ∧ ∀ x ∈ labsOf nex.laz, x ∈ labsOf first.laz ∨ x ∈ labsOf second := by
  obtain ⟨PA, hPA, -⟩ := placed_extend (fun _ => (([] : List Nat), 0, 0)) (fun _ => False) (π := []) na
    (fun _ _ h => h.elim)
  obtain ⟨PB, hPB, hPBe⟩ := placed_extend PA (fun x => x ∈ labsOf first.laz) (π := []) nb
    (fun z hz hk => absurd (mem_labsOf_of_places hz) (hd _ hk))
  have hA : PlacedL PB [] first.laz := fun z hz => by rw [hPBe _ (mem_labsOf_of_places hz)]; exact hPA z hz
  obtain ⟨nd, -, lab, -⟩ := copyL_place e hA hPB na nb
  exact ⟨nd, lab⟩

/-- A tree's labels apart and in `[lo, hi)`. -/
def FreshIn (l : Lazy S) (lo hi : Nat) : Prop := (labsOf l).Nodup ∧ ∀ x ∈ labsOf l, lo ≤ x ∧ x < hi

theorem FreshIn.mono {l : Lazy S} {lo hi hi' : Nat} (h : FreshIn l lo hi) (k : hi ≤ hi') : FreshIn l lo hi' :=
  ⟨h.1, fun x hx => ⟨(h.2 x hx).1, Nat.lt_of_lt_of_le (h.2 x hx).2 k⟩⟩

theorem freshIn_ofSure (s : Sure S) (lo hi : Nat) : FreshIn (ofSure s) lo hi := by
  simp [FreshIn, labsOf_ofSure]

/-- `+copy` of two fresh trees apart, the second below the first's start. -/
theorem copyL_fresh {first nex : NextL S} {second : Lazy S} {g g' : Gen Map} {c m : Nat}
    (e : (copyL first second : CM Map (NextL S)) g = some (nex, g')) (ha : FreshIn first.laz m g.bo)
    (hb : FreshIn second c m) (hcm : c ≤ m) (hmg : m ≤ g.bo) : FreshIn nex.laz c g'.bo := by
  obtain ⟨nd, lab⟩ := copyL_disjoint e ha.1 hb.1 fun x hx hx' => by
    have := (ha.2 x hx).1; have := (hb.2 x hx').2; omega
  have hlt2 : LabsLt second g.bo := labsLt_iff.mpr fun x hx => Nat.lt_of_lt_of_le (hb.2 x hx).2 hmg
  have k := (boT_copyL first second).app ⟨(labsLt_iff.mpr fun x hx => (ha.2 x hx).2), hlt2⟩ e
  refine ⟨nd, fun x hx => ⟨?_, labsLt_iff.mp k.2.1 x hx⟩⟩
  rcases lab x hx with h | h
  · have := (ha.2 x h).1; omega
  · exact (hb.2 x h).1

/-- **`+sect` and a cold `+past-fork`**: the fork of the two branches, fresh and apart. -/
theorem sect_fresh {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {cod : Bell → Option Bool} {p : Nomm} {g g1 g' : Gen Map} {x : Lazy S × Nat × Nat} {lazy : Lazy S} {c : Nat}
    (e : (sect nex0 nex1 o0 o1 rb cb cw : CM Map (Lazy S × Nat × Nat)) g = some (x, g1))
    (e2 : (liftO (pastFork cod x.1 p) : CM Map (Lazy S)) g1 = some (lazy, g')) (hc : hinted cod p = some false)
    (h0 : FreshIn nex0.laz c g.bo) (h1 : FreshIn nex1.laz c g.bo) (hd : ∀ y ∈ labsOf nex0.laz, y ∉ labsOf nex1.laz)
    (hcg : c ≤ g.bo) : FreshIn lazy c g'.bo := by
  unfold liftO at e2
  obtain ⟨l', hl, h2⟩ := Option.map_eq_some_iff.mp e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  simp only [pastFork, hc, Option.some.injEq] at hl
  subst hl
  unfold sect at e
  split at e
  · cases e
  · obtain ⟨o0b, g2, e2', e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Raw.emit_lab e2'
    obtain ⟨o1b, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Raw.emit_lab e3
    obtain ⟨_, g4, e4, e⟩ := bind_some e
    obtain ⟨_, g5, e5, e⟩ := bind_some e
    obtain ⟨g6, g6', e6, e⟩ := bind_some e
    simp only [get] at e6
    obtain ⟨rfl, rfl⟩ := e6
    have k4 := ((FB.setTag' (E := fun _ => True) _ trivial) _ _ _ e4).bo
    have k5 := ((FB.setTag' (E := fun _ => True) _ trivial) _ _ _ e5).bo
    simp only [emitted_bo] at k4 k5
    dsimp only at e
    have fin : ∀ {g7 : Gen Map}, g5.bo ≤ g7.bo → FreshIn (mk Sure.bunt [((g.bo, nex0.laz),
        ((g.emitted ⟨[], [], Termin.hop nex0.th⟩).bo, nex1.laz))] []) c g7.bo := by
      intro g7 k7
      simp only [emitted_bo] at *
      refine ⟨?_, ?_⟩
      · simp only [labsOf_mk, bondEntries, forkEntries, List.map_nil, List.nil_append, List.map_append,
          List.map_cons, List.append_nil, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
          List.nodup_append]
        refine ⟨fun h => ?_, ⟨h0.1, ⟨fun h => ?_, h1.1⟩, fun a ha b hb => ?_⟩⟩
        · rcases h with h | h | h
          · have := (h0.2 _ h).2; omega
          · omega
          · have := (h1.2 _ h).2; omega
        · have := (h1.2 _ h).2; omega
        · rcases hb with rfl | hb
          · have := (h0.2 _ ha).2; omega
          · exact fun hab => hd a ha (hab ▸ hb)
      · intro y hy
        simp only [labsOf_mk, bondEntries, forkEntries, List.map_nil, List.nil_append, List.map_append,
          List.map_cons, List.append_nil, List.cons_append, List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | hy | rfl | hy
        · omega
        · have := h0.2 _ hy; omega
        · omega
        · have := h1.2 _ hy; omega
    by_cases hdr : g5.drop = true
    · rw [if_pos hdr] at e
      obtain ⟨ex, rfl⟩ := sect_tail e
      rw [ex]; exact fin (Nat.le_refl _)
    · rw [if_neg hdr] at e
      obtain ⟨u, g7, e7, e⟩ := bind_some e
      obtain ⟨ex, rfl⟩ := sect_tail e
      rw [ex]; exact fin ((fb_sectThread (E := fun _ => True)) _ _ _ e7).bo

/-- **A run from a fresh goal** (labels apart in `[c, bo)`, no root fork): its labels apart, at or
above `c`; those below its start, the goal's. -/
theorem RunPL.fresh {nm : Nomm} {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : RunPL nm rp) (j : RunJO rp)
    {goal : CGoalL S} {region : List Nat} {g g' : Gen Map} {nex : NextL S} {c : Nat}
    (hg : ∀ laz th, goal = CGoalL.next laz th → FreshIn laz c g.bo ∧ laz.fork = []) (hc : c ≤ g.bo)
    (e : rp goal region g = some (nex, g')) :
    g.bo ≤ g'.bo ∧ FreshIn nex.laz c g'.bo ∧ ∀ x ∈ labsOf nex.laz, x < g.bo → x ∈ goalLabs goal := by
  have pre : ∃ P, GoalPL P g.bo goal ∧ goalRF goal = false := by
    cases goal with
    | next laz th =>
      obtain ⟨hf, hfk⟩ := hg laz th rfl
      obtain ⟨P, hP, -⟩ := placed_extend (fun _ => (([] : List Nat), 0, 0)) (fun _ => False) (π := []) hf.1
        (fun _ _ h => h.elim)
      exact ⟨P, ⟨hf.1, labsLt_iff.mpr fun x hx => (hf.2 x hx).2, hP⟩, by simp [goalRF, hfk]⟩
    | done => exact ⟨fun _ => ([], 0, 0), trivial, rfl⟩
    | pick _ _ => exact ⟨fun _ => ([], 0, 0), trivial, rfl⟩
  obtain ⟨P, hP, hrf⟩ := pre
  have R := h goal region P g g' nex (fun h => by rw [hrf] at h; cases h) hP e
  have lt : GoalLabsLt goal g.bo := by
    cases goal with
    | next laz th => exact hP.2.1
    | done => trivial
    | pick _ _ => trivial
  obtain ⟨k, lt', -⟩ := (j goal region).app lt e
  refine ⟨k, ⟨R.nd, fun x hx => ⟨?_, labsLt_iff.mp lt' x hx⟩⟩, R.prov⟩
  by_cases hx' : x < g.bo
  · have := R.prov x hx hx'
    cases goal with
    | next laz th => exact ((hg laz th rfl).1.2 x this).1
    | done => exact absurd this List.not_mem_nil
    | pick _ _ => exact absurd this List.not_mem_nil
  · omega

theorem FreshIn.low {l : Lazy S} {lo lo' hi : Nat} (h : FreshIn l lo hi) (k : lo' ≤ lo) : FreshIn l lo' hi :=
  ⟨h.1, fun x hx => ⟨Nat.le_trans k (h.2 x hx).1, (h.2 x hx).2⟩⟩

theorem freshIn_shut {o : Nat} {l l' : Lazy S} {g g' : Gen Map} {c m : Nat}
    (e : (lazyShut o l : CM Map (Lazy S)) g = some (l', g')) (h : FreshIn l c m) : FreshIn l' c m := by
  rcases Raw.lazyShut_lab e with rfl | h'
  · exact h
  · simp [FreshIn, labsOf, h']

/-- **The end of `%6` at a `%pick` test**: `+copy`, or a hop, `+lazy-shut` and `+copy`. -/
theorem shutCopy_fresh {nexC nex : NextL S} {lazy : Lazy S} {g g' : Gen Map} {c m : Nat}
    (e : (if !(lazyBig (softLess noSoft lazy)) then copyL nexC lazy else do
        let o ← emit ⟨[], [], Termin.hop nexC.th⟩
        let lazy ← lazyShut o lazy
        copyL ⟨nexC.laz, jmp0 o⟩ lazy : CM Map (NextL S)) g = some (nex, g'))
    (ha : FreshIn nexC.laz m g.bo) (hb : FreshIn lazy c m) (hcm : c ≤ m) (hmg : m ≤ g.bo) : FreshIn nex.laz c g'.bo := by
  split at e
  · exact copyL_fresh e ha hb hcm hmg
  · obtain ⟨o, g1, e1, e⟩ := bind_some e
    obtain ⟨l', g2, e2, e⟩ := bind_some e
    have k1 := bo_of (fbT_emit _) e1
    have k2 := bo_of (fb_lazyShut trivial fun _ _ => trivial) e2
    exact copyL_fresh (first := ⟨nexC.laz, jmp0 o⟩) e (ha.mono (Nat.le_trans k1 k2)) (freshIn_shut e2 hb) hcm
      (Nat.le_trans hmg (Nat.le_trans k1 k2))

theorem freshIn_fork1 {A B : Lazy S} {c m y n hi : Nat} (s : Sure S) (ha : FreshIn A c m) (hb : FreshIn B c m)
    (hd : ∀ x ∈ labsOf A, x ∉ labsOf B) (hcm : c ≤ m) (hy : m ≤ y) (hyn : y < n) (hn : n < hi) :
    FreshIn (mk s [((y, A), (n, B))] []) c hi := by
  refine ⟨?_, ?_⟩
  · simp only [labsOf_mk, bondEntries, forkEntries, List.map_nil, List.nil_append, List.map_append,
      List.map_cons, List.append_nil, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.nodup_append]
    refine ⟨fun h => ?_, ⟨ha.1, ⟨fun h => ?_, hb.1⟩, fun a ha' b hb' => ?_⟩⟩
    · rcases h with h | h | h
      · have := (ha.2 _ h).2; omega
      · omega
      · have := (hb.2 _ h).2; omega
    · have := (hb.2 _ h).2; omega
    · rcases hb' with rfl | hb'
      · have := (ha.2 _ ha').2; omega
      · exact fun hab => hd a ha' (hab ▸ hb')
  · intro x hx
    simp only [labsOf_mk, bondEntries, forkEntries, List.map_nil, List.nil_append, List.map_append,
      List.map_cons, List.append_nil, List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    · omega
    · have := ha.2 _ hx; omega
    · omega
    · have := hb.2 _ hx; omega

section six
variable (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
  {p q r : Nomm} (hp : RunPL p rp) (jp : RunJO rp) (hq : RunPL q rq) (jq : RunJO rq) (hr : RunPL r rr)
  (jr : RunJO rr) (hc : hinted cod p = some false)
include hp jp hq jq hr jr hc

/-- **`%6` at a `%next` goal, the forked arm**: every label fresh. -/
theorem forkC_fresh (PS : PlaceSteps S Map) {laz : Lazy S} {th : Jmp} {region : List Nat} {g g' : Gen Map} {nex : NextL S}
    (hf : laz.fork = []) (e : sixNextForkC cod rp rq rr p laz th region g = some (nex, g')) :
    FreshIn nex.laz g.bo g'.bo := by
  unfold sixNextForkC at e
  obtain ⟨rc, ga, ea, e⟩ := bind_some e
  obtain ⟨⟨g0, g1⟩, gb, eb, e⟩ := bind_some e
  obtain ⟨rid, gc, ec, e⟩ := bind_some e
  obtain ⟨cb, gd, ed, e⟩ := bind_some e
  obtain ⟨nex1, ge, ee, e⟩ := bind_some e
  obtain ⟨cw, gf, ef, e⟩ := bind_some e
  obtain ⟨nex0, gh, eh, e⟩ := bind_some e
  obtain ⟨x, gi, ei, e⟩ := bind_some e
  obtain ⟨lazy2, gj, ej, e⟩ := bind_some e
  obtain ⟨o, gk, ek, e⟩ := bind_some e
  obtain ⟨lazy3, gl, el, e⟩ := bind_some e
  obtain ⟨nexC, gm, em, e⟩ := bind_some e
  have ka := bo_of FB.re' ea
  obtain ⟨kb, lt0, lt1⟩ := (boT_forkL (P := fun _ => True) (⟨laz, th⟩ : NextL S) rc).app trivial eb
  have kc := bo_of FB.idM' ec
  have kd := bo_of fb_getCond ed
  have kf := bo_of fb_getCond ef
  obtain ⟨F, Fge, Ffk⟩ := PS.fork eb
  rw [List.nodup_append] at F
  have f0 : FreshIn g0.laz ga.bo gd.bo := ⟨F.1, fun y hy =>
    ⟨Fge y (List.mem_append_left _ hy), Nat.lt_of_lt_of_le (labsLt_iff.mp lt0 y hy) (by omega)⟩⟩
  have f1 : FreshIn g1.laz ga.bo gd.bo := ⟨F.2.1, fun y hy =>
    ⟨Fge y (List.mem_append_right _ hy), Nat.lt_of_lt_of_le (labsLt_iff.mp lt1 y hy) (by omega)⟩⟩
  obtain ⟨ke, R1, P1⟩ := hr.fresh jr (goal := CGoalL.next g1.laz g1.th) (c := ga.bo)
    (fun l t h => by cases h; exact ⟨f1, (Ffk hf).2⟩) (by omega) ee
  obtain ⟨kh, R0, P0⟩ := hq.fresh jq (goal := CGoalL.next g0.laz g0.th) (c := ga.bo)
    (fun l t h => by cases h; exact ⟨f0.mono (by omega), (Ffk hf).1⟩) (by omega) eh
  have hd : ∀ y ∈ labsOf nex0.laz, y ∉ labsOf nex1.laz := fun y h0 h1 => by
    have u1 := (R1.2 y h1).2
    have i0 : y ∈ labsOf g0.laz := P0 y h0 (by omega)
    by_cases hy : y < gd.bo
    · exact F.2.2 y i0 y (P1 y h1 hy) rfl
    · have := (f0.2 y i0).2; omega
  have ki := (fb_sect (E := fun _ => True) _ _ _ ei).bo
  have L2 := sect_fresh ei ej hc (R0.mono (Nat.le_refl _)) (R1.mono (by omega)) hd (by omega)
  have kj : gj = gi := by
    unfold liftO at ej; obtain ⟨l', -, h2⟩ := Option.map_eq_some_iff.mp ej; exact (Prod.mk.inj h2).2.symm
  have kj' : gj.bo = gi.bo := by rw [kj]
  have kk := bo_of (fbT_emit _) ek
  have kl := bo_of (fb_lazyShut trivial fun _ _ => trivial) el
  have L3 : FreshIn lazy3 ga.bo gl.bo := freshIn_shut el (L2.mono (by omega))
  obtain ⟨km, RC, -⟩ := hp.fresh jp (goal := CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) (c := gl.bo)
    (fun l t h => by cases h; exact ⟨freshIn_ofSure _ _ _, rfl⟩) (Nat.le_refl _) em
  exact (copyL_fresh e RC L3 (by omega) km).low (by omega)

/-- **`%6` at a `%next` goal, the simple arm**: every label fresh. -/
theorem simpleC_fresh {laz : Lazy S} {th : Jmp} {region : List Nat} {g g' : Gen Map} {nex : NextL S}
    (e : sixNextSimpleC cod rp rq rr p laz th region g = some (nex, g')) : FreshIn nex.laz g.bo g'.bo := by
  unfold sixNextSimpleC at e
  obtain ⟨o0, ga, ea, e⟩ := bind_some e
  obtain ⟨o1, gb, eb, e⟩ := bind_some e
  obtain ⟨⟨s0, s1⟩, gc, ec, e⟩ := bind_some e
  obtain ⟨rid, gc', ec', e⟩ := bind_some e
  obtain ⟨cb, gd, ed, e⟩ := bind_some e
  obtain ⟨nex1, ge, ee, e⟩ := bind_some e
  obtain ⟨cw, gf, ef, e⟩ := bind_some e
  obtain ⟨nex0, gh, eh, e⟩ := bind_some e
  obtain ⟨x, gi, ei, e⟩ := bind_some e
  obtain ⟨lazy2, gj, ej, e⟩ := bind_some e
  obtain ⟨nexC, gm, em, e⟩ := bind_some e
  have ka := bo_of FB.oo' ea
  have kb := bo_of FB.oo' eb
  have kc := bo_of (fb_forkSure _ trivial trivial) ec
  have kc' := bo_of FB.idM' ec'
  have kd := bo_of fb_getCond ed
  have kf := bo_of fb_getCond ef
  obtain ⟨ke, R1, -⟩ := hr.fresh jr (goal := CGoalL.next (ofSure s1) (jmp0 o1)) (c := gd.bo)
    (fun l t h => by cases h; exact ⟨freshIn_ofSure _ _ _, rfl⟩) (Nat.le_refl _) ee
  obtain ⟨kh, R0, -⟩ := hq.fresh jq (goal := CGoalL.next (ofSure s0) (jmp0 o0)) (c := gf.bo)
    (fun l t h => by cases h; exact ⟨freshIn_ofSure _ _ _, rfl⟩) (Nat.le_refl _) eh
  have hd : ∀ y ∈ labsOf nex0.laz, y ∉ labsOf nex1.laz := fun y h0 h1 => by
    have := (R0.2 y h0).1; have := (R1.2 y h1).2; omega
  have L2 := sect_fresh ei ej hc ((R0.low (lo' := gd.bo) (by omega))) (R1.mono (by omega)) hd (by omega)
  have ki := (fb_sect (E := fun _ => True) _ _ _ ei).bo
  have kj : gj = gi := by
    unfold liftO at ej; obtain ⟨l', -, h2⟩ := Option.map_eq_some_iff.mp ej; exact (Prod.mk.inj h2).2.symm
  have kj' : gj.bo = gi.bo := by rw [kj]
  obtain ⟨km, RC, -⟩ := hp.fresh jp (goal := CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2)) (c := gj.bo)
    (fun l t h => by cases h) (Nat.le_refl _) em
  exact (shutCopy_fresh e RC L2 (by omega) km).low (by omega)

/-- **`%6` under `%done` or `%pick`**: every label fresh. -/
theorem sixOther_fresh {goal : CGoalL S} {region : List Nat} {g g' : Gen Map} {nex : NextL S}
    (hg : ∀ laz th, goal ≠ CGoalL.next laz th)
    (e : (do
      let nex1 ← rr goal region
      let nex0 ← rq goal region
      let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
      let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
      setTag yes region
      setTag nuh region
      if nex0.th.args ≠ [] then fun _ => Option.none else
      if nex1.th.args ≠ [] then fun _ => Option.none else
      let lazy ← liftO (pastFork cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
        let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
        let lazy ← lazyShut o lazy
        copyL ⟨nexCond.laz, jmp0 o⟩ lazy : CM Map (NextL S)) g = some (nex, g')) :
    FreshIn nex.laz g.bo g'.bo := by
  obtain ⟨nex1, ge, ee, f1⟩ := bind_some e
  obtain ⟨nex0, gh, eh, f2⟩ := bind_some f1
  obtain ⟨yes, g2, e2, f3⟩ := bind_some f2
  obtain ⟨rfl, rfl⟩ := Raw.emit_lab e2
  obtain ⟨nuh, g3, e3, f4⟩ := bind_some f3
  obtain ⟨rfl, rfl⟩ := Raw.emit_lab e3
  obtain ⟨_, g4, e4, f5⟩ := bind_some f4
  obtain ⟨_, g5, e5, e⟩ := bind_some f5
  have nn : ∀ laz th, goal = CGoalL.next laz th → FreshIn laz g.bo g.bo ∧ laz.fork = [] :=
    fun laz th h => absurd h (hg laz th)
  obtain ⟨ke, R1, -⟩ := hr.fresh jr (c := g.bo) nn (Nat.le_refl _) ee
  obtain ⟨kh, R0, -⟩ := hq.fresh jq (c := ge.bo) (fun laz th h => absurd h (hg laz th)) (Nat.le_refl _) eh
  have k4 := ((FB.setTag' (E := fun _ => True) _ trivial) _ _ _ e4).bo
  have k5 := ((FB.setTag' (E := fun _ => True) _ trivial) _ _ _ e5).bo
  simp only [emitted_bo] at k4 k5
  split at e
  · cases e
  split at e
  · cases e
  obtain ⟨lazy, g6, e6, f6⟩ := bind_some e
  obtain ⟨nexC, g7, e7, f7⟩ := bind_some f6
  unfold liftO at e6
  obtain ⟨l', hl, h6⟩ := Option.map_eq_some_iff.mp e6
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
  simp only [pastFork, hc, Option.some.injEq] at hl
  subst hl
  have hd : ∀ y ∈ labsOf nex0.laz, y ∉ labsOf nex1.laz := fun y h0 h1 => by
    have := (R0.2 y h0).1; have := (R1.2 y h1).2; omega
  have L : FreshIn (mk Sure.bunt [((gh.bo, nex0.laz), (gh.bo + 1, nex1.laz))] []) g.bo g5.bo :=
    freshIn_fork1 (m := gh.bo) Sure.bunt (R0.low (lo' := g.bo) ke) (R1.mono (hi' := gh.bo) (by omega)) hd
      (by omega) (Nat.le_refl _) (Nat.lt_succ_self _) (by omega)
  obtain ⟨k7, RC, -⟩ := hp.fresh jp (goal := CGoalL.pick (jmp0 gh.bo) (jmp0 (gh.emitted _).bo)) (c := g5.bo)
    (fun l t h => by cases h) (Nat.le_refl _) e7
  exact shutCopy_fresh f7 RC L (by omega) k7

end six

/-- **A run at a sure goal, `+past`, a run at a sure tree, `+copy`** (`%cons` at `%pick`, `%5`, the
calls): every label fresh above `b`. -/
theorem binSurePL (cod : Bell → Option Bool) {m : CM Map (NextL S)} {rp : CGoalL S → List Nat → CM Map (NextL S)}
    {p nm : Nomm} (hp : RunPL p rp) (jp : RunJO rp) {s' : Sure S} {region : List Nat} {P : Nat → Place} {b : Nat}
    {g0 g' : Gen Map} {nex : NextL S} {goal : CGoalL S} (hb : b ≤ g0.bo) (hsix : sixCount p ≠ 0 → sixCount nm ≠ 0)
    (hm : ∀ nex2 g1, m g0 = some (nex2, g1) → g0.bo ≤ g1.bo ∧ FreshIn nex2.laz g0.bo g1.bo ∧
      (nex2.laz.fork ≠ [] → sixCount nm ≠ 0))
    (e : (do
      let nex2 ← m
      let nex2 ← pastL cod nex2 p region
      let nex1 ← rp (CGoalL.next (ofSure s') nex2.th) region
      copyL nex1 nex2.laz : CM Map (NextL S)) g0 = some (nex, g')) : PostPL P b goal nm nex.laz := by
  obtain ⟨nex2, g1, e1, nd, pl, prov, rf⟩ := binPL cod hp jp (P1 := P) (lp := ofSure s') (fun nex2 g1 e1 => by
      obtain ⟨k, F, -⟩ := hm nex2 g1 e1
      refine ⟨k, F.1, labsLt_iff.mpr fun x hx => (F.2 x hx).2,
        fun z hz h => absurd h (Nat.not_lt.mpr (F.2 _ (mem_labsOf_of_places hz)).1), fun _ x hx => (F.2 x ?_).1⟩
      rcases nex2 with ⟨⟨_, _, _⟩, _⟩
      rw [labsOf_mk]; exact List.mem_append_right _ hx)
    (by rw [labsOf_ofSure]; exact List.nodup_nil) (labsLt_ofSure _ _) (placed_ofSure _ _)
    (fun h => absurd (fork_ofSure _) h) e
  obtain ⟨k1, F, rfm⟩ := hm nex2 g1 e1
  refine ⟨nd, fun z hz h => pl z hz (Nat.lt_of_lt_of_le h hb), fun x hx h => ?_, fun hf => ?_⟩
  · rcases prov x hx (Nat.lt_of_lt_of_le h hb) with h' | h'
    · rw [labsOf_ofSure] at h'; exact absurd h' List.not_mem_nil
    · have := (F.2 x h').1; omega
  · rcases rf hf with h | h | h
    · exact absurd (fork_ofSure _) h
    · exact Or.inr (hsix h)
    · exact Or.inr (rfm h)

/-- What `binSurePL` asks of a run at a sure goal. -/
theorem sureRun_hm {rq : CGoalL S → List Nat → CM Map (NextL S)} {q nm : Nomm} (hq : RunPL q rq) (jq : RunJO rq)
    (hsix : sixCount q ≠ 0 → sixCount nm ≠ 0) {s : Sure S} {th : Jmp} {region : List Nat} {g0 : Gen Map} :
    ∀ nex2 g1, rq (CGoalL.next (ofSure s) th) region g0 = some (nex2, g1) → g0.bo ≤ g1.bo ∧
      FreshIn nex2.laz g0.bo g1.bo ∧ (nex2.laz.fork ≠ [] → sixCount nm ≠ 0) := fun nex2 g1 e => by
  obtain ⟨n, f, r⟩ := hq.sure e
  obtain ⟨k, lt⟩ := (jq.sureL s th region (P := fun _ => True)).app trivial e
  exact ⟨k, ⟨n, fun x hx => ⟨f x hx, labsLt_iff.mp lt x hx⟩⟩, fun h => hsix (r h)⟩

/-- **`%6` at a `%next` goal without a root fork**, by fuel: `+leap`'s rest and `copyAll` (the `bys` at
their goal places), `+kerf`, the two arms. -/
theorem sixNextLC_PL (PS : PlaceSteps S Map) (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    {p q r : Nomm} (hp : RunPL p rp) (jp : RunJO rp) (hq : RunPL q rq) (jq : RunJO rq) (hr : RunPL r rr)
    (jr : RunJO rr) (hc : hinted cod p = some false) {nm : Nomm} (hnm : sixCount nm ≠ 0) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (P : Nat → Place) (g g' : Gen Map) (nex : NextL S),
      laz.fork = [] → GoalPL P g.bo (CGoalL.next laz th) →
      sixNextLC cod rp rq rr p q r fuel laz th region g = some (nex, g') → PostPL P g.bo (CGoalL.next laz th) nm nex.laz
  | 0, laz, th, region, P, g, g', nex, hf, hG, e => by rw [sixNextLC] at e; cases e
  | fuel + 1, laz, th, region, P, g, g', nex, hf, hG, e => by
    rw [sixNextLC] at e
    obtain ⟨hnd, hlt, hP⟩ := hG
    rcases hl : leap laz q r with _ | _ | ⟨rest, bys⟩
    · rw [hl] at e; cases e
    · rw [hl] at e
      dsimp only at e
      split at e
      · split at e
        · obtain ⟨⟨out, pro⟩, g1, e1, f1⟩ := bind_some e
          have k1 := bo_of (fb_kerf fun _ _ => trivial) e1
          have R := sixNextLC_PL PS cod hp jp hq jq hr jr hc hnm fuel _ (jmp0 out) region (fun _ => ([], 0, 0)) g1 g' nex
            (fork_ofSure _) ⟨by rw [labsOf_ofSure]; exact List.nodup_nil, labsLt_ofSure _ _, placed_ofSure _ _⟩ f1
          exact postPL_fresh R.nd (fun x hx => Nat.le_trans k1 (R.fresh (by simp [goalLabs, labsOf_ofSure]) x hx))
            (fun _ => Or.inr hnm)
        · have F := forkC_fresh cod hp jp hq jq hr jr hc PS hf e
          exact postPL_fresh F.1 (fun x hx => (F.2 x hx).1) (fun _ => Or.inr hnm)
      · have F := simpleC_fresh cod hp jp hq jq hr jr hc e
        exact postPL_fresh F.1 (fun x hx => (F.2 x hx).1) (fun _ => Or.inr hnm)
    · rw [hl] at e
      dsimp only at e
      obtain ⟨nex', g1, e1, f1⟩ := bind_some e
      obtain ⟨LP, LN, LF⟩ := PS.leap hl
      have hlab := Raw.leap_lab (Q := fun n => n ∈ labsOf laz) hl (fun e he => List.mem_map_of_mem he)
      have hlt' := Raw.leap_lab (Q := fun n => n < g.bo) hl hlt
      have R := sixNextLC_PL PS cod hp jp hq jq hr jr hc hnm fuel rest th region P g g1 nex' (LF hf)
        ⟨(LN hnd).1, hlt'.1, (LP P hP).1⟩ e1
      obtain ⟨P', hP', hP'e⟩ := placed_extend P (· < g.bo) R.nd R.pl
      have hb : ∀ b ∈ bys, PlacedL P' [] b ∧ (labsOf b).Nodup := fun b hb => ⟨fun z hz => by
        obtain ⟨e, he, he'⟩ := List.mem_map.mp (mem_labsOf_of_places hz)
        have h1 : z.1 < g.bo := he' ▸ hlt'.2 b hb e he
        rw [hP'e _ h1]; exact (LP P hP).2 b hb z hz, (LN hnd).2 b hb⟩
      obtain ⟨nd, pl, lab⟩ := copyAll_place nex' bys f1 hP' R.nd hb
      refine ⟨nd, fun z hz h => by rw [← hP'e _ h]; exact pl z hz, fun x hx h => ?_, fun _ => Or.inr hnm⟩
      rcases lab x hx with h' | ⟨b, hb', h'⟩
      · exact R.prov x h' h |> fun h'' => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp h''; exact hlab.1 e he
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h'; exact hlab.2 b hb' e he

#check @binSurePL
#check @sixNextLC_PL
#check @forkC_fresh
#check @simpleC_fresh
#check @sixOther_fresh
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
