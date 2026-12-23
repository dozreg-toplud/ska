import lemmas.Link.Drv.InlKeys

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The key set of `+inlined` does not depend on the order of the roots (track DRV, run three)

The Hoon enters `+inlined` (3323) first thing at every compile of a member (`member`, 3507), in the order in which
the classes are compiled on demand: a member of the class of the root, then the members of the classes its `+run`
asks, and so on.  The model writes `inl.cache` once, after the run: `inlWrite` over the bells that have a new
straight (`newBells`), in the order of the driver's table.  The two end maps are one map:

* **`InlReach T S I b x`**: `x` is reached from `b` by candidate steps (`inlKids` of the code nomm) through bells
  that have no entry in `I`, `b` and `x` included (an entry stops the walk, Hoon 3332);
* **`inlEnterO_char`**: where the arm returns (`inlEnterO`, no default), the map it leaves is `I` with the table's
  nomm at the bells reached from `b`;
* **`inlRoots_char`**: so for the arm entered at a list of roots, one after the other: the bells reached from one of
  the roots, each THROUGH BELLS WITH NO ENTRY IN THE START MAP `I` (not in the map the root before left);
* **`inlRoots_order`**: two lists of roots with the same members leave the same map (at any two fuels at which
  both return); **`inlWriteX_order`**: so for `inlWrite` at the instance.

## The written attempt to refute it (hand-built states), before the proof

Candidate steps `r1 → a → b`, `r2 → b` (two members whose candidate sets overlap in `b`).
1. Start map empty, order `r1, r2`: the walk of `r1` writes `b`, `a`, `r1`; `r2` stops at the entry of `b` and
   writes `r2`.  Order `r2, r1`: `b`, `r2`; then `r1` enters `a`, stops at `b`, writes `a`, `r1`.  Same keys.
2. An entry written between them, at a bell under which a bell has NO entry (a state no run of the Hoon leaves,
   since the arm writes the callees before the bell): start map `{a}`, `b` without entry.  Order `r1, r2`: `r1`
   stops at `a` and writes `r1`; `r2` writes `b`, `r2`.  Order `r2, r1`: `b`, `r2`; `r1`.  Same keys: `b` is reached
   from `r2` through no entry in both orders, and never from `r1` (the entry of `a` stops that walk in both).
3. A start entry with a WRONG value (not the table's nomm): the value of an entry is never read by the walk of the
   keys (only `has`), so the key set is as before; the map differs from the model's only if the model wrote the
   table's nomm over it, and neither side writes at a bell that has an entry.
4. The fuel: with the defaults of `inlEnter` (fuel 0 returns the map) the order DOES matter: `r → a → b → d → e`
   and `r → b` at fuel 3 from `r` writes `d` only when `b` is entered first as a kid of `r`.  So the statement is
   on `inlEnterO` (it returns only where the fuel does not run out), and `inlWrite` enters by
   `inlWriteX_faithful` (`InlKeys.lean`), at the bells where the table's `inl` is `some`.
No counterexample at a fuel that suffices; the proof below is the argument of 1 and 2: a bell reached from a later
root through no entry of the START map is either reached through no entry of the current map, or the path meets a
bell written since, and that bell was reached from an earlier root, so the rest of the path is reached from it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- `x` is reached from `b` by candidate steps of `+inlined` through bells with no entry in `I` (both ends too). -/
inductive InlReach (T : Drv.Tab) (S : Bell → List Bell × List Bell) (I : M Bell Nomm) : Bell → Bell → Prop
  | self {b : Bell} : Treap.get I b = none → InlReach T S I b b
  | step {b k x : Bell} {nm : Nomm} : Treap.get I b = none → T.code b = some nm → k ∈ inlKids T S nm →
      InlReach T S I k x → InlReach T S I b x

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell}

theorem InlReach.first {I : M Bell Nomm} {b x : Bell} (h : InlReach T S I b x) : Treap.get I b = none := by
  cases h with
  | self h0 => exact h0
  | step h0 _ _ _ => exact h0

theorem InlReach.last {I : M Bell Nomm} {b x : Bell} (h : InlReach T S I b x) : Treap.get I x = none := by
  induction h with
  | self h0 => exact h0
  | step _ _ _ _ ih => exact ih

theorem InlReach.trans {I : M Bell Nomm} {b y x : Bell} (h : InlReach T S I b y) (h' : InlReach T S I y x) :
    InlReach T S I b x := by
  induction h with
  | self _ => exact h'
  | step h0 hc hk _ ih => exact InlReach.step h0 hc hk (ih h')

/-- More entries, fewer bells reached. -/
theorem InlReach.anti {I J : M Bell Nomm} (hIJ : ∀ y, Treap.get J y = none → Treap.get I y = none) {b x : Bell}
    (h : InlReach T S J b x) : InlReach T S I b x := by
  induction h with
  | self h0 => exact InlReach.self (hIJ _ h0)
  | step h0 hc hk _ ih => exact InlReach.step (hIJ _ h0) hc hk ih

/-- A path through no entry of `I` is a path through no entry of `J`, or it meets a bell that has an entry in `J`
and none in `I`, from which the rest of the path goes on. -/
theorem InlReach.split {I : M Bell Nomm} (J : M Bell Nomm) {b x : Bell} (h : InlReach T S I b x) :
    InlReach T S J b x ∨ ∃ y, Treap.get J y ≠ none ∧ Treap.get I y = none ∧ InlReach T S I y x := by
  induction h with
  | @self b h0 =>
    by_cases hJ : Treap.get J b = none
    · exact Or.inl (InlReach.self hJ)
    · exact Or.inr ⟨b, hJ, h0, InlReach.self h0⟩
  | @step b k x nm h0 hc hk hr ih =>
    by_cases hJ : Treap.get J b = none
    · rcases ih with ih | ⟨y, h1, h2, h3⟩
      · exact Or.inl (InlReach.step hJ hc hk ih)
      · exact Or.inr ⟨y, h1, h2, h3⟩
    · exact Or.inr ⟨b, hJ, h0, InlReach.step h0 hc hk hr⟩

/-- `J` is `I` with the table's nomm at the bells of `P`. -/
def InlChar (T : Drv.Tab) (I J : M Bell Nomm) (P : Bell → Prop) : Prop :=
  ∀ x, (P x → Treap.get J x = T.inl x) ∧ (¬ P x → Treap.get J x = Treap.get I x)

theorem get_inlPut_ne (A : M Bell Nomm) {b x : Bell} (h : x ≠ b) :
    Treap.get (inlPut T A b) x = Treap.get A x := by
  unfold inlPut
  cases T.inl b with
  | none => rfl
  | some v =>
    show Treap.get (Treap.put A b v) x = Treap.get A x
    rw [Treap.get_put, if_neg h]

theorem get_inlPut_self (A : M Bell Nomm) (b : Bell)
    (h : Treap.get A b = none ∨ Treap.get A b = T.inl b) : Treap.get (inlPut T A b) b = T.inl b := by
  unfold inlPut
  cases hv : T.inl b with
  | none =>
    show Treap.get A b = none
    rcases h with h | h
    · exact h
    · rw [h, hv]
  | some v =>
    show Treap.get (Treap.put A b v) b = some v
    rw [Treap.get_put, if_pos rfl]

/-- **A fold of a step that writes what it reaches writes what the roots reach**, each root through bells with no
entry in the START map. -/
theorem foldlM_char (f : M Bell Nomm → Bell → Option (M Bell Nomm))
    (hf : ∀ I b J, f I b = some J → InlChar T I J (InlReach T S I b)) :
    ∀ (l : List Bell) (I J : M Bell Nomm), l.foldlM f I = some J →
      InlChar T I J (fun x => ∃ b, b ∈ l ∧ InlReach T S I b x)
  | [], I, J, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    intro x
    exact ⟨fun ⟨b, hb, _⟩ => (by cases hb), fun _ => rfl⟩
  | b :: bs, I, J, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨I1, h1, h2⟩ := h
    have c1 := hf I b I1 h1
    have c2 := foldlM_char f hf bs I1 J h2
    have k1 : ∀ y, Treap.get I1 y = none → Treap.get I y = none := by
      intro y hy
      by_cases hr : InlReach T S I b y
      · exact hr.last
      · rw [← (c1 y).2 hr]
        exact hy
    have k2 : ∀ y, Treap.get I1 y ≠ none → Treap.get I y = none → InlReach T S I b y := by
      intro y hy hI
      exact Classical.byContradiction fun hr => hy (((c1 y).2 hr).trans hI)
    have viaB : ∀ x, InlReach T S I b x → Treap.get J x = T.inl x := by
      intro x hr
      by_cases h3 : ∃ b', b' ∈ bs ∧ InlReach T S I1 b' x
      · exact (c2 x).1 h3
      · rw [(c2 x).2 h3]
        exact (c1 x).1 hr
    intro x
    constructor
    · rintro ⟨b', hb', hr⟩
      rcases List.mem_cons.mp hb' with e | hb'
      · rw [e] at hr
        exact viaB x hr
      · rcases hr.split I1 with h4 | ⟨y, hy1, hy2, hy3⟩
        · exact (c2 x).1 ⟨b', hb', h4⟩
        · exact viaB x ((k2 y hy1 hy2).trans hy3)
    · intro hn
      have hnb : ¬ InlReach T S I b x := fun hr => hn ⟨b, List.mem_cons_self, hr⟩
      have hn2 : ¬ ∃ b', b' ∈ bs ∧ InlReach T S I1 b' x := by
        rintro ⟨b', hb', hr⟩
        exact hn ⟨b', List.mem_cons_of_mem _ hb', hr.anti k1⟩
      rw [(c2 x).2 hn2]
      exact (c1 x).2 hnb

/-- **The map `+inlined` leaves**: the start map with the table's nomm at the bells reached from `b`. -/
theorem inlEnterO_char : ∀ (n : Nat) (I : M Bell Nomm) (b : Bell) (J : M Bell Nomm),
    inlEnterO T S n I b = some J → InlChar T I J (InlReach T S I b)
  | 0, I, b, J, h => by
    rw [inlEnterO] at h
    cases h
  | n + 1, I, b, J, h => by
    rw [inlEnterO] at h
    by_cases hb : Treap.has I b = true
    · rw [if_pos hb] at h
      cases h
      intro x
      refine ⟨fun hr => ?_, fun _ => rfl⟩
      have h0 := hr.first
      unfold Treap.has at hb
      rw [h0] at hb
      cases hb
    · rw [if_neg hb] at h
      have h0 : Treap.get I b = none := by
        unfold Treap.has at hb
        cases hg : Treap.get I b with
        | none => rfl
        | some v =>
          rw [hg] at hb
          exact absurd rfl hb
      obtain ⟨nm, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
      have cA := foldlM_char (T := T) (S := S) (inlEnterO T S n) (fun I b J h => inlEnterO_char n I b J h)
        (inlKids T S nm) I A hA
      have hbA : Treap.get A b = none ∨ Treap.get A b = T.inl b := by
        by_cases hk : ∃ k, k ∈ inlKids T S nm ∧ InlReach T S I k b
        · exact Or.inr ((cA b).1 hk)
        · exact Or.inl (((cA b).2 hk).trans h0)
      intro x
      constructor
      · intro hr
        by_cases hx : x = b
        · rw [hx]
          exact get_inlPut_self A b hbA
        · rw [get_inlPut_ne A hx]
          cases hr with
          | self _ => exact absurd rfl hx
          | step _ hc' hk hr' =>
            rw [hc] at hc'
            cases hc'
            exact (cA x).1 ⟨_, hk, hr'⟩
      · intro hn
        have hx : x ≠ b := fun e => hn (by rw [e]; exact InlReach.self h0)
        rw [get_inlPut_ne A hx]
        exact (cA x).2 (fun ⟨k, hk, hr⟩ => hn (InlReach.step h0 hc hk hr))

/-- **The map the arm leaves, entered at a list of roots.** -/
theorem inlRoots_char (n : Nat) (bs : List Bell) (I J : M Bell Nomm)
    (h : bs.foldlM (inlEnterO T S n) I = some J) :
    InlChar T I J (fun x => ∃ b, b ∈ bs ∧ InlReach T S I b x) :=
  foldlM_char (inlEnterO T S n) (fun I b J h => inlEnterO_char n I b J h) bs I J h

/-- **THE ORDER OF THE ROOTS DOES NOT MATTER**: two lists with the same members, at any two fuels at which the arm
returns, leave the same map. -/
theorem inlRoots_order {n n' : Nat} {bs bs' : List Bell} {I J J' : M Bell Nomm} (hmem : ∀ b, b ∈ bs ↔ b ∈ bs')
    (h : bs.foldlM (inlEnterO T S n) I = some J) (h' : bs'.foldlM (inlEnterO T S n') I = some J') : J = J' := by
  apply Treap.ext
  intro x
  have c := inlRoots_char n bs I J h x
  have c' := inlRoots_char n' bs' I J' h' x
  by_cases hp : ∃ b, b ∈ bs ∧ InlReach T S I b x
  · have hp' : ∃ b, b ∈ bs' ∧ InlReach T S I b x := by
      obtain ⟨b, hb, hr⟩ := hp
      exact ⟨b, (hmem b).mp hb, hr⟩
    rw [c.1 hp, c'.1 hp']
  · have hp' : ¬ ∃ b, b ∈ bs' ∧ InlReach T S I b x := fun ⟨b, hb, hr⟩ => hp ⟨b, (hmem b).mpr hb, hr⟩
    rw [c.2 hp, c'.2 hp']

/-- **At the instance**: `inlWrite` over two lists with the same members, at bells where the table's `inl` is
`some` (what `demandScc_new_inl` gives of the new bells), writes the same map. -/
theorem inlWriteX_order {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX fS L sccs scc))
    {bs bs' : List Bell} (hmem : ∀ b, b ∈ bs ↔ b ∈ bs')
    (hbs : ∀ b, b ∈ bs → ((tabX fS L j sccs scc inl).inl b).isSome = true) :
    inlWrite (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) bs inl =
      inlWrite (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) bs' inl :=
  inlRoots_order hmem (inlWriteX_faithful hi hT bs hbs)
    (inlWriteX_faithful hi hT bs' (fun b hb => hbs b ((hmem b).mpr hb)))

end Formalization.Link

#print axioms Formalization.Link.inlEnterO_char
#print axioms Formalization.Link.inlRoots_order
#print axioms Formalization.Link.inlWriteX_order
