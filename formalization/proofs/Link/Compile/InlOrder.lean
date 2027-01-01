import proofs.Link.Compile.InlKeys
import proofs.Link.Compile.RetsKeys

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The key set of `+inlined` does not depend on the order of the roots

The Hoon enters `+inlined` (3630) first thing at every compile of a member (`member`, 4158), in the order in which
the classes are compiled on demand: a member of the class of the root, then the members of the classes its `+run`
asks, and so on.  The model writes `inl.cache` once, after the run: `inlWrite` over the bells that have a new
straight (`newBells`), in the order of the driver's table.  The two end maps are one map:

* **`InlReach T S I b x`**: `x` is reached from `b` by candidate steps (`inlKids` of the code nomm) through bells
  that have no entry in `I`, `b` and `x` included (an entry stops the walk, Hoon 3639);
* **`inlEnterO_char`**: where the arm returns (`inlEnterO`, no default), the map it leaves is `I` with the table's
  nomm at the bells reached from `b`;
* **`inlRoots_char`**: so for the arm entered at a list of roots, one after the other: the bells reached from one of
  the roots, each THROUGH BELLS WITH NO ENTRY IN THE START MAP `I` (not in the map the root before left);
* **`inlRoots_order`**: two lists of roots with the same members leave the same map (at any two fuels at which
  both return).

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
    rw [Treap.get_put, ite_eq_right h]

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
    rw [Treap.get_put, ite_eq_left rfl]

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
    · rw [ite_eq_left hb] at h
      cases h
      intro x
      refine ⟨fun hr => ?_, fun _ => rfl⟩
      have h0 := hr.first
      unfold Treap.has at hb
      rw [h0] at hb
      cases hb
    · rw [ite_eq_right hb] at h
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

/-! ## What a step of the compile on demand leaves of `mono` and `inl`

`StepQ c c'` below says of `inl.cache`: it is what `+inlined` leaves when entered, in some order, at the bells that
got a straight in the step.  AN ATTEMPT TO REFUTE IT: a class `Y = {y}` whose member `y` is inlined into a caller `x`
of ANOTHER class `X`, compiled earlier in the same poke.
1. `X` first, then `Y`, both in the poke.  The Hoon: `member x` enters `+inlined x`, whose walk enters `y` (no entry)
   and writes `y`, then `x`; later `member y` enters `+inlined y`, a hit, nothing written.  `StepQ` of the step of
   `X` alone: new straights `{x}`, the arm at `x` writes `y` and `x`: the same (an entry is written at `y`, which
   has NO straight: the roots are the bells with a new straight, the keys written are what the roots reach).
   `StepQ` of the step of `Y`: new straights `{y}`, the arm at `y` is a hit on the map the step entered with: the
   same.  The two composed (`StepQ.trans`): roots `x, y`; and in the model's order `y, x` (`inlRoots_order`): `y`
   is written from its own root, `x` stops at it: the same map.
2. `Y` is never compiled in the poke (`y` only inlined): roots `{x}`, keys `y, x` on both sides.
3. `X` in an earlier poke, `Y` in this one: the start map has `y`; the root `y` is a hit on both sides (this is the
   site where the model wrote and the Hoon did not, before the repair of `inlWrite`).
4. A start map that has `x` and not `y` (no run leaves it: the arm writes the callees before the bell): `x` is a
   hit, `y` is written from its own root when `Y` is compiled, on both sides; never from `x`.
5. Inside ONE class the relation does not hold step by step: `member` enters `+inlined` at a member before the
   member has a straight (the straights of a class are written at its end), so between two members `inl` has
   grown and `nary` has not.  `StepQ` is therefore a statement about a WHOLE step of `+compile-scc-in` (what
   `NSccX` relates), and the proof of `BodyLink` carries the finer fact "`inl` = the arm at the roots entered so
   far, from the map the class entered with" (the members entered, then the bells below with a new straight).
No counterexample at the granularity of a class.  What the statement leans on: `+inlined` is entered at `member`
only (Hoon 4158; the other call, 3670, is the arm's own recursion), a member compiled gets a straight when its
class ends (the one write of `nary.cache`, Hoon 4303, in the final pass: `c(nary (~(uni by nary.c) m))`, which
keeps every key `nary.c` had, so `nary.cache` only grows), and a bell with a new straight has `T.inl`
(`demandScc_new_inl`), so its entry is written and a second entry at it is a hit. -/

/-- **The relation between the cache a step of the compile on demand enters with and the cache it leaves**, on the
fields that the driver's model does not write: `mono.cache` is as it was (no arm below `+compiled-mono` writes it);
`rets.cache` made a step of `+rets-scc` at the bells that got a straight (`RetsStep`, `RetsKeys.lean`:
`+compile-scc-in` runs it at each SCC it compiles); and `inl.cache` is what `+inlined` leaves when it is entered, in
some order, at the bells that got a straight in the step (`member`) and at those that got an entry of `rets.cache`
(`+rets-scc`).  It is the `Q` of `NSccX` / `NLeafX` (`NockSide.lean`). -/
def StepQ (T : Drv.Tab) (S : Bell → List Bell × List Bell) (N : Nat) (c c' : PokeM.Cache FinMap TM (CRX FinMap)) :
    Prop :=
  c'.mono = c.mono ∧
  RetsStep T S (fun b => Treap.get c'.nary b ≠ none ∧ Treap.get c.nary b = none) c.rest.rets c'.rest.rets ∧
  ∃ bs : List Bell,
    (∀ b, b ∈ bs ↔ ((Treap.get c'.nary b ≠ none ∧ Treap.get c.nary b = none) ∨
      (Treap.get c'.rest.rets b ≠ none ∧ Treap.get c.rest.rets b = none))) ∧
    bs.foldlM (inlEnterO T S N) c.rest.inl = some c'.rest.inl

theorem StepQ.refl (T : Drv.Tab) (S : Bell → List Bell × List Bell) (N : Nat)
    (c : PokeM.Cache FinMap TM (CRX FinMap)) : StepQ T S N c c :=
  ⟨rfl, RetsStep.refl fun _ h => absurd h.2 h.1, [], fun b => ⟨fun h => (by cases h), fun h =>
    h.elim (fun h => absurd h.2 h.1) (fun h => absurd h.2 h.1)⟩, rfl⟩

/-- A bell is new behind two steps when it is new in one of them, where the keys only grow. -/
theorem new_trans {α : Type} {m m1 m2 : FinMap Bell α} (hm1 : ∀ b, Treap.get m b ≠ none → Treap.get m1 b ≠ none)
    (hm2 : ∀ b, Treap.get m1 b ≠ none → Treap.get m2 b ≠ none) (b : Bell) :
    (Treap.get m2 b ≠ none ∧ Treap.get m b = none) ↔
      ((Treap.get m1 b ≠ none ∧ Treap.get m b = none) ∨ (Treap.get m2 b ≠ none ∧ Treap.get m1 b = none)) := by
  constructor
  · rintro ⟨h, h0⟩
    by_cases hc : Treap.get m1 b = none
    · exact Or.inr ⟨h, hc⟩
    · exact Or.inl ⟨hc, h0⟩
  · rintro (⟨h, h0⟩ | ⟨h, h0⟩)
    · exact ⟨hm2 b h, h0⟩
    · exact ⟨h, Classical.byContradiction fun hc => hm1 b hc h0⟩

/-- Every key stays in a step of `rets.cache`. -/
theorem RetsStep.keep {X : Bell → Prop} {r r' : FinMap Bell Rets} (h : RetsStep T S X r r') (b : Bell)
    (hb : Treap.get r b ≠ none) : Treap.get r' b ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hb
  rw [h.ext b v hv]
  exact fun e => by cases e

/-- Two steps one after the other, where `nary.cache` only grows. -/
theorem StepQ.trans {N : Nat} {c c1 c2 : PokeM.Cache FinMap TM (CRX FinMap)} (h1 : StepQ T S N c c1)
    (h2 : StepQ T S N c1 c2) (hm1 : ∀ b, Treap.get c.nary b ≠ none → Treap.get c1.nary b ≠ none)
    (hm2 : ∀ b, Treap.get c1.nary b ≠ none → Treap.get c2.nary b ≠ none) : StepQ T S N c c2 := by
  obtain ⟨e1, r1, bs1, hb1, f1⟩ := h1
  obtain ⟨e2, r2, bs2, hb2, f2⟩ := h2
  refine ⟨e2.trans e1, r1.trans r2 (new_trans hm1 hm2), bs1 ++ bs2, fun b => ?_, ?_⟩
  · rw [List.mem_append, hb1 b, hb2 b, new_trans hm1 hm2 b, new_trans r1.keep r2.keep b]
    exact ⟨fun h => h.elim (fun h => h.imp Or.inl Or.inl) (fun h => h.imp Or.inr Or.inr),
      fun h => h.elim (fun h => h.imp Or.inl Or.inl) (fun h => h.imp Or.inr Or.inr)⟩
  · rw [List.foldlM_append, f1]
    exact f2

end Formalization.Link
