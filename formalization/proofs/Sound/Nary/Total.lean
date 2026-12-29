import proofs.Sound.Nary.Edges

namespace Formalization.SkaModel.Nary

open Opt
variable {Map : Type → Type} [HoonMap Map]

def JumpOK (bl : Map Blob) (j : Jmp) : Prop :=
  ∃ target, HoonMap.get bl j.there = some target ∧ j.args.length = target.par.length

def WalkOK (bl : Map Blob) (ks : List Nat) : Prop :=
  ∀ k ∈ ks, ∃ b, HoonMap.get bl k = some b ∧ ∀ j ∈ getJmps b.fin, JumpOK bl j

theorem kept_total (keep : Nat → Bool) (xs : List (Option Nat)) (ps : List Nat)
    (h : xs.length = ps.length) : ∃ ys, keptBy keep xs ps = some ys := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp_all [keptBy]
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      obtain ⟨ys, hy⟩ := ih ps (by simpa using h)
      simp [keptBy, hy]

theorem edge_total (bl : Map Blob) (s : List Nat) (j : Jmp) (hj : JumpOK bl j) :
    ∃ j', edge bl s j = some j' := by
  obtain ⟨b,hb,he⟩ := hj
  obtain ⟨ys, hy⟩ := kept_total (observed s) _ _ he
  simp [edge, hb, hy]

theorem finish_total (l : Masks) (bl : Map Blob) (s : List Nat) (f : Termin)
    (h : ∀ j ∈ getJmps f, JumpOK bl j) : ∃ f', finish l bl s f = some f' := by
  have h' := fun j hj => edge_total bl s j (h j hj)
  cases f <;> simp [getJmps] at h' <;> simp [finish]
  all_goals first
    | obtain ⟨j,hj⟩ := h'; simp [hj]
    | obtain ⟨⟨_,hz⟩,_,ho⟩ := h'; simp [hz,ho]

theorem walk_total (l : Masks) (bl : Map Blob) (ks : List Nat) (hk : WalkOK bl ks)
    (out : Map Blob) (s : List Nat) : ∃ out' t, walk l bl ks out s = some (out', t) := by
  induction ks generalizing out s with
  | nil => exact ⟨_,_,rfl⟩
  | cons k ks ih =>
    obtain ⟨x,hx,hj⟩ := hk k (by simp)
    obtain ⟨f,hf⟩ := finish_total l bl s x.fin hj
    simp only [walk, hx, hf, bind, Option.bind_some]
    exact ih (fun i hi => hk i (.tail _ hi)) _ _

theorem Raw.valid (x : Raw Map) (hk : WalkOK x.bl x.revTopo) : x.Valid :=
  fun l => walk_total l x.bl x.revTopo hk _ _

/-- Reverse edges only need to enumerate nary entries in the new batch. -/
noncomputable def callers (order : List Bell) (raw : Bell → Raw Map) (b : Bell) : List Bell :=
  open Classical in order.filter fun k => decide ((raw k).Calls b)

theorem callers_spec (order : List Bell) (raw : Bell → Raw Map) (b k : Bell) :
    k ∈ callers order raw b ↔ k ∈ order ∧ (raw k).Calls b := by
  simp [callers]

noncomputable def batch (order : List Bell) (raw : Bell → Raw Map)
    (ok : ∀ b ∈ order, WalkOK (raw b).bl (raw b).revTopo) :=
  Raw.graph order raw (callers order raw) (fun b hb => (raw b).valid (ok b hb)) (callers_spec order raw)

/-- On finite raw SSA with matching jump arities, every enumeration of
the reverse callers minus pending nary entries reaches the least live masks. -/
theorem batch_terminates (order : List Bell) (raw : Bell → Raw Map)
    (ok : ∀ b ∈ order, WalkOK (raw b).bl (raw b).revTopo)
    (base : Masks) (more : Bell → List Bell → List Bell)
    (hm : ∀ b q a, a ∈ more b q ↔ a ∈ order ∧ (raw a).Calls b ∧ a ∉ q) :
    let g := batch order raw ok
    ∃ z, g.Run more (g.start base) order z ∧
      (∀ b ∈ order, z b = (raw b).reads z) ∧
      (∀ b, b ∉ order → z b = base b) ∧
      ∀ m, g.Solution base m → Extends z m := by
  let g := batch order raw ok
  have he : ∀ b q, g.Requeue b q (more b q) := by
    intro b q a
    change a ∈ more b q ↔ a ∈ callers order raw b ∧ a ∉ q
    rw [hm, callers_spec, and_assoc]
  obtain ⟨z, hz, hs, hmin⟩ := g.least_solution base more he
  exact ⟨z, hz, hs.1, hs.2, hmin⟩

end Formalization.SkaModel.Nary
