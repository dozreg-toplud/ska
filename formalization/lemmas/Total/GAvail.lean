import lemmas.Total.PreGraph

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The clause `first` of the path clauses, without paths (track TOT, run twenty-three, task 2)

`GInv.first` (`PreOpt.lean`) speaks of every path from the entry block: a register with a definition is read only
behind a definition of it.  A step that rewrites the blocks (`+soft-emit`: ops at the end of a head block, a chain
of tries behind `last`, a fall that joins the old blocks again at `out`) changes the paths, and a proof that walks
them is long.

`AvOK G e Av` is the same clause in a LOCAL form.  `Av x r`: "the register `r` is available at the entry of block
`x`".  Three conditions, each about one block or one jump: nothing is available at the entry block; what is
available at the target of a jump is available at its source or defined by its source; a register with a
definition that a block reads is a parameter of the block, defined by an earlier op of it, or available at it.

* `first_of_av`: such an `Av` gives the clause `first`.
* `avOf G e`, `av_of_first`: the clause `first` gives one: `r` is available at `x` when every path to `x` has
  passed a block that defines `r`.
* `avOf_def`: what the canonical `Av` means at a block that a path reaches.

So a step is proved by writing the `Av` of the new blocks from the `Av` of the old ones and checking the jumps of
the blocks that changed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- **The clause `first` in a local form**: `Av x r` says that `r` is available at the entry of block `x`. -/
structure AvOK (G : BG) (e : Nat) (Av : Nat → Nat → Prop) : Prop where
  /-- nothing is available at the entry block -/
  ent : ∀ r, ¬ Av e r
  /-- what is available at the target of a jump is available at its source or defined by its source -/
  edge : ∀ x b j, GFrom G e x → G x = some b → j ∈ getJmps b.fin → ∀ r, Av j.there r → Av x r ∨ r ∈ blockDefs b
  /-- a register with a definition is read behind a definition of it in the block, or where it is available -/
  read : ∀ x b i r, GFrom G e x → G x = some b → ReadAt b i r → GDefd G r →
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ Av x r

/-- The clause `first` of `GInv`, as a proposition. -/
def GFirst (G : BG) (e : Nat) : Prop :=
  ∀ o p b, GPath G e (o :: p) → G o = some b → ∀ i r, ReadAt b i r → GDefd G r →
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ ∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b'

theorem GInv.gFirst {In : Nat → Prop} {G : BG} {e : Nat} (h : GInv In G e) : GFirst G e := h.first

/-- What is available at the last block of a path is defined by an earlier block of the path. -/
theorem av_path {G : BG} {e : Nat} {Av : Nat → Nat → Prop} (h : AvOK G e Av) {l : List Nat} (hp : GPath G e l) :
    ∀ o p, l = o :: p → ∀ r, Av o r → ∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b' := by
  induction hp with
  | start =>
    intro o p e1 r hr
    cases e1
    exact absurd hr (h.ent r)
  | @step p0 o0 b j hp0 hb hj ih =>
    intro o p e1 r hr
    cases e1
    rcases h.edge o0 b j (gPath_from hp0 o0 p0 rfl) hb hj r hr with c | c
    · obtain ⟨o', ho', b', hb', hd⟩ := ih o0 p0 rfl r c
      exact ⟨o', List.mem_cons_of_mem _ ho', b', hb', hd⟩
    · exact ⟨o0, List.mem_cons_self, b, hb, c⟩

/-- **A local `Av` gives the clause `first`.** -/
theorem first_of_av {G : BG} {e : Nat} {Av : Nat → Nat → Prop} (h : AvOK G e Av) : GFirst G e := by
  intro o p b hp hb i r hr hd
  rcases h.read o b i r (gPath_from hp o p rfl) hb hr hd with c | c | c
  · exact Or.inl c
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr (av_path h hp o p rfl r c))

/-- **The canonical `Av`**: every path to `x` has passed a block that defines `r`. -/
def avOf (G : BG) (e : Nat) (x r : Nat) : Prop :=
  ∀ p, GPath G e (x :: p) → ∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b'

/-- **The clause `first` gives a local `Av`**, the canonical one. -/
theorem av_of_first {G : BG} {e : Nat} (h : GFirst G e) : AvOK G e (avOf G e) := by
  refine ⟨fun r hr => ?_, fun x b j hx hb hj r hr => ?_, fun x b i r hx hb hr hd => ?_⟩
  · obtain ⟨o', ho', _⟩ := hr [] GPath.start
    cases ho'
  · by_cases c : r ∈ blockDefs b
    · exact Or.inr c
    · refine Or.inl fun p hp => ?_
      obtain ⟨o', ho', b', hb', hd⟩ := hr (x :: p) (GPath.step hp hb hj)
      rcases List.mem_cons.mp ho' with e1 | e1
      · rw [e1, hb] at hb'
        cases hb'
        exact absurd hd c
      · exact ⟨o', e1, b', hb', hd⟩
  · by_cases c1 : r ∈ b.par
    · exact Or.inl c1
    · by_cases c2 : r ∈ (b.body.take i).filterMap aliasDst
      · exact Or.inr (Or.inl c2)
      · refine Or.inr (Or.inr fun p hp => ?_)
        rcases h x p b hp hb i r hr hd with c | c | c
        · exact absurd c c1
        · exact absurd c c2
        · exact c

/-- A block that is reached from the last block of a path has a path. -/
theorem gFrom_path {G : BG} {e x z : Nat} (h : GFrom G x z) : ∀ p0, GPath G e (x :: p0) → ∃ p, GPath G e (z :: p) := by
  induction h with
  | refl x => exact fun p0 hp => ⟨p0, hp⟩
  | step hb hj _ ih => exact fun p0 hp => ih _ (GPath.step hp hb hj)

theorem gFrom_path0 {G : BG} {e x : Nat} (h : GFrom G e x) : ∃ p, GPath G e (x :: p) :=
  gFrom_path h [] GPath.start

/-- **What is canonically available at a reached block is defined by a reached block.** -/
theorem avOf_def {G : BG} {e x r : Nat} (hx : GFrom G e x) (h : avOf G e x r) :
    ∃ o' b', GFrom G e o' ∧ G o' = some b' ∧ r ∈ blockDefs b' := by
  obtain ⟨p, hp⟩ := gFrom_path0 hx
  obtain ⟨o', ho', b', hb', hd⟩ := h p hp
  have hsub : ∀ {l : List Nat}, GPath G e l → ∀ y ∈ l, GFrom G e y := by
    intro l hl
    induction hl with
    | start => intro y hy; cases List.mem_singleton.mp hy; exact GFrom.refl _
    | @step p0 o0 b j hp0 hb hj ih =>
      intro y hy
      rcases List.mem_cons.mp hy with e1 | e1
      · rw [e1]; exact (ih o0 List.mem_cons_self).snoc hb hj
      · exact ih y e1
  exact ⟨o', b', hsub hp o' (List.mem_cons_of_mem _ ho'), hb', hd⟩

end Formalization.SkaModel.Total
