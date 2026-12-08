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
