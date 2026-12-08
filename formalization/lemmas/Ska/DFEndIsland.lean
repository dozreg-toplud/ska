import lemmas.Ska.DFEndFork

/-! # `DFG` through one island of `+fork` (track O51o)

`+fork`'s loop puts, for every lazy entry `a` of the forked tree (a hop block with no parameter), an island
`i1 (%brz py) → k0 | k1 → bj → o2` and then `+insert-hop a i1 o2`: `a` hops to `i1`, `o2` gets `a`'s old body
and end.  The kids `k0`, `k1` pass their fresh registers to the join `bj`, whose parameters `P` are the old
registers of the entry, so the entry's tree moves from `a` to the kids.  `IslAt` is that shape in the
(augmented, virtual) blocks before and after; `liveK_isl_back` reads a register live after the hop as `py` or
live before (with the old kills), `liveK_isl_fwd` the converse for a register no island block kills,
`rFrom_isl_fwd` keeps paths, `softReg_isl_back` / `softReg_isl_fwd` the soft regions, `softSese_isl` the soft
structural facts (the entry neither a soft head nor a `last`).  `dfGS_island` is the step at `DFG` over a ghost
stack `Gs` (before) and `Gs'` (after): the same targets, the same trees off `a`, at `a` the trees of `Gs'` and
`P`; the kids' registers already trees at `k0`, `k1`; `py` an orphan. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **An island in front of `a`** (track O51o): `A'` is `A` but at `a`, which hops to `i1`, and `o2`, which has
`a`'s old block; the island's blocks in `A'` (in the augmented form: `bj` pseudo-defines the keys `ks` of its
parameters); nothing of `A` outside the island jumps into it; `a` is not in it and `o2` is none of the others. -/
structure IslAt (A A' : Map Blob) (a i1 k0 k1 bj o2 py : Nat) (A0 A1 P : List Nat) (ks : Nat → List Nat) :
    Prop where
  same : ∀ k, k ≠ a → k ≠ o2 → HoonMap.get A' k = HoonMap.get A k
  at_a : HoonMap.get A' a = some ⟨[], [], Termin.hop ⟨[], i1⟩⟩
  at_o2 : HoonMap.get A' o2 = HoonMap.get A a
  bi1 : HoonMap.get A' i1 = some ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩
  bk0 : HoonMap.get A' k0 = some ⟨[], [], Termin.hop ⟨A0.map some, bj⟩⟩
  bk1 : HoonMap.get A' k1 = some ⟨[], [], Termin.hop ⟨A1.map some, bj⟩⟩
  bbj : HoonMap.get A' bj = some ⟨P, (P.flatMap ks).map pdef, Termin.hop (jmp0 o2)⟩
  bw : ∀ k b (j : Jmp), HoonMap.get A k = some b → j ∈ getJmps b.fin → PC i1 k0 k1 bj o2 j.there →
    PC i1 k0 k1 bj o2 k
  na : ¬ PC i1 k0 k1 bj o2 a
  ne : i1 ≠ o2 ∧ k0 ≠ o2 ∧ k1 ≠ o2 ∧ bj ≠ o2

theorem blockRF_hopNil {i : Nat} {z : Nat} : ¬ BlockRF (⟨[], [], Termin.hop ⟨[], i⟩⟩ : Blob) z := by
  simp [BlockRF, OpsRF, defsOf, finRegs, jmpRegs]

theorem blockRF_brz0 {py a b z : Nat} (h : BlockRF (⟨[], [], Termin.brz py (jmp0 a) (jmp0 b)⟩ : Blob) z) :
    z = py := by
  simpa [BlockRF, OpsRF, defsOf, finRegs, jmpRegs, jmp0] using h

theorem blockRF_hopArgs {A0 : List Nat} {t z : Nat}
    (h : BlockRF (⟨[], [], Termin.hop ⟨A0.map some, t⟩⟩ : Blob) z) : z ∈ A0 := by
  simpa [BlockRF, OpsRF, defsOf, finRegs, jmpRegs] using h

theorem blockRF_join {P : List Nat} {ks : Nat → List Nat} {o z : Nat} :
    ¬ BlockRF (⟨P, (P.flatMap ks).map pdef, Termin.hop (jmp0 o)⟩ : Blob) z := fun h => by
  obtain ⟨-, h⟩ := h
  rcases h with h | ⟨-, h⟩
  · exact not_opsRF_pdefs _ h
  · simp [finRegs, jmpRegs, jmp0] at h

theorem mem_blockDefs_join {P : List Nat} {ks : Nat → List Nat} {o z : Nat} :
    z ∈ blockDefs (⟨P, (P.flatMap ks).map pdef, Termin.hop (jmp0 o)⟩ : Blob) ↔ z ∈ P ∨ z ∈ P.flatMap ks := by
  simp only [blockDefs, filterMap_pdefs, List.mem_append]

theorem blockDefs_quiet {t : Termin} : blockDefs (⟨[], [], t⟩ : Blob) = [] := rfl

/-- **Back through the island**: a register live after the hop (kills `K'`) is `py` or live before (kills
`K`); at an island label, live at `a` before when `a` does not kill it after (and, at `o2`, before). -/
theorem liveK_isl_back {A A' : Map Blob} {K K' : Nat → Nat → Prop} {a i1 k0 k1 bj o2 py : Nat}
    {A0 A1 P : List Nat} {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks)
    (hK : ∀ x z, x ≠ a → (K' x z ↔ K x z))
    (hk0 : ∀ z ∈ A0, K' k0 z) (hk1 : ∀ z ∈ A1, K' k1 z)
    (hP : ∀ z, K a z → ¬ K' a z → z ∈ P ∨ z ∈ P.flatMap ks) {x z : Nat} (h : LiveK A' K' x z) :
    (¬ PC i1 k0 k1 bj o2 x → LiveK A K x z ∨ z = py) ∧
      (PC i1 k0 k1 bj o2 x → ¬ K' a z → (x = o2 → ¬ K a z) → LiveK A K a z ∨ z = py) := by
  obtain ⟨ni1, nk0, nk1, nbj⟩ := I.ne
  induction h with
  | @here x b r hb hr hk =>
    refine ⟨fun hC => ?_, fun hC hka ho => ?_⟩
    · by_cases hxa : x = a
      · subst hxa; rw [I.at_a] at hb; cases hb; exact absurd hr blockRF_hopNil
      · rw [I.same x hxa (fun e => hC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb
        exact Or.inl (LiveK.here hb hr fun e => hk ((hK x r hxa).mpr e))
    · rcases hC with (rfl | rfl | rfl | rfl) | rfl
      · rw [I.bk0] at hb; cases hb; exact absurd (hk0 r (blockRF_hopArgs hr)) hk
      · rw [I.bk1] at hb; cases hb; exact absurd (hk1 r (blockRF_hopArgs hr)) hk
      · rw [I.bbj] at hb; cases hb; exact absurd hr blockRF_join
      · rw [I.at_o2] at hb; exact Or.inl (LiveK.here hb hr (ho rfl))
      · rw [I.bi1] at hb; cases hb; exact Or.inr (blockRF_brz0 hr)
  | @next x b j r hb hj hl hd hk ih =>
    refine ⟨fun hC => ?_, fun hC hka ho => ?_⟩
    · by_cases hxa : x = a
      · subst hxa; rw [I.at_a] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inr rfl) hk (fun e => absurd e ni1)
      · rw [I.same x hxa (fun e => hC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb
        have hjC : ¬ PC i1 k0 k1 bj o2 j.there := fun e => hC (I.bw x b j hb hj e)
        rcases ih.1 hjC with h1 | h1
        · exact Or.inl (LiveK.next hb hj h1 hd fun e => hk ((hK x r hxa).mpr e))
        · exact Or.inr h1
    · rcases hC with (rfl | rfl | rfl | rfl) | rfl
      · rw [I.bk0] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) hka (fun e => absurd e nbj)
      · rw [I.bk1] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) hka (fun e => absurd e nbj)
      · rw [I.bbj] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        refine ih.2 (Or.inl (Or.inr (Or.inr (Or.inr rfl)))) hka (fun _ hKa => hd ?_)
        exact mem_blockDefs_join.mpr (hP r hKa hka)
      · rw [I.at_o2] at hb
        rcases ih.1 (fun e => I.na (I.bw _ b j hb hj e)) with h1 | h1
        · exact Or.inl (LiveK.next hb hj h1 hd (ho rfl))
        · exact Or.inr h1
      · rw [I.bi1] at hb; cases hb
        simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ih.2 (Or.inl (Or.inl rfl)) hka (fun e => absurd e nk0)
        · exact ih.2 (Or.inl (Or.inr (Or.inl rfl))) hka (fun e => absurd e nk1)

/-- The island passes a register on that none of its blocks kills or defines: live at `o2` after, live at `a`. -/
theorem liveK_isl_chain {A A' : Map Blob} {K' : Nat → Nat → Prop} {a i1 k0 k1 bj o2 py : Nat}
    {A0 A1 P : List Nat} {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {z : Nat}
    (hz : ¬ K' a z ∧ ¬ K' i1 z ∧ ¬ K' k0 z ∧ ¬ K' bj z) (hP : z ∉ P ∧ z ∉ P.flatMap ks)
    (h : LiveK A' K' o2 z) : LiveK A' K' a z := by
  obtain ⟨ha, hi, hk, hb⟩ := hz
  have l3 : LiveK A' K' bj z := LiveK.next (j := jmp0 o2) I.bbj (by simp [getJmps]) h
    (fun e => (mem_blockDefs_join.mp e).elim hP.1 hP.2) hb
  have l2 : LiveK A' K' k0 z := LiveK.next (j := ⟨A0.map some, bj⟩) I.bk0 (by simp [getJmps]) l3
    (by rw [blockDefs_quiet]; exact List.not_mem_nil) hk
  have l1 : LiveK A' K' i1 z := LiveK.next (j := jmp0 k0) I.bi1 (by simp [getJmps]) l2
    (by rw [blockDefs_quiet]; exact List.not_mem_nil) hi
  exact LiveK.next (j := ⟨[], i1⟩) I.at_a (by simp [getJmps]) l1 (by rw [blockDefs_quiet]; exact List.not_mem_nil) ha

/-- **Forward through the island**: a register live before at a label off the island (kills `K`), which no
island block kills and which `bj` defines only where `a` killed it before, is live after (kills `K'`). -/
theorem liveK_isl_fwd {A A' : Map Blob} {K K' : Nat → Nat → Prop} {a i1 k0 k1 bj o2 py : Nat}
    {A0 A1 P : List Nat} {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks)
    (hK : ∀ x z, x ≠ a → (K' x z ↔ K x z)) (hKa : ∀ z, K' a z → K a z) {x z : Nat}
    (h : LiveK A K x z) : (¬ K' i1 z ∧ ¬ K' k0 z ∧ ¬ K' bj z ∧ ¬ K' o2 z) →
      (¬ K a z → z ∉ P ∧ z ∉ P.flatMap ks) → ¬ PC i1 k0 k1 bj o2 x → LiveK A' K' x z := by
  induction h with
  | @here x b r hb' hr hk' =>
    intro hz hP hC
    by_cases hxa : x = a
    · subst hxa
      exact liveK_isl_chain I ⟨fun e => hk' (hKa _ e), hz.1, hz.2.1, hz.2.2.1⟩ (hP hk')
        (LiveK.here (by rw [I.at_o2]; exact hb') hr hz.2.2.2)
    · rw [← I.same x hxa (fun e => hC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb'
      exact LiveK.here hb' hr fun e => hk' ((hK x r hxa).mp e)
  | @next x b j r hb' hj hl hd hk' ih =>
    intro hz hP hC
    have hjC : ¬ PC i1 k0 k1 bj o2 j.there := fun e => hC (I.bw x b j hb' hj e)
    by_cases hxa : x = a
    · subst hxa
      exact liveK_isl_chain I ⟨fun e => hk' (hKa _ e), hz.1, hz.2.1, hz.2.2.1⟩ (hP hk')
        (LiveK.next (by rw [I.at_o2]; exact hb') hj (ih hz hP hjC) hd hz.2.2.2)
    · rw [← I.same x hxa (fun e => hC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb'
      exact LiveK.next hb' hj (ih hz hP hjC) hd fun e => hk' ((hK x r hxa).mp e)

/-- **Paths off the island are kept**. -/
theorem rFrom_isl_fwd {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat}
    {A0 A1 P : List Nat} {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {x y : Nat}
    (h : RFrom A x y) : ¬ PC i1 k0 k1 bj o2 x → RFrom A' x y := by
  have chain : ∀ w, RFrom A' o2 w → RFrom A' a w := fun w h3 =>
    RFrom.step (j := ⟨[], i1⟩) I.at_a (by simp [getJmps]) (RFrom.step (j := jmp0 k0) I.bi1 (by simp [getJmps])
      (RFrom.step (j := ⟨A0.map some, bj⟩) I.bk0 (by simp [getJmps])
        (RFrom.step (j := jmp0 o2) I.bbj (by simp [getJmps]) h3)))
  induction h with
  | refl => exact fun _ => RFrom.refl _
  | @step x w b j hb hj _ ih =>
    intro hC
    have hjC : ¬ PC i1 k0 k1 bj o2 j.there := fun e => hC (I.bw x b j hb hj e)
    by_cases hxa : x = a
    · subst hxa; exact chain _ (RFrom.step (by rw [I.at_o2]; exact hb) hj (ih hjC))
    · rw [← I.same x hxa (fun e => hC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb
      exact RFrom.step hb hj (ih hjC)

/-- **Paths to a label off the island are old paths** (track DF2): from a label off the island, the old path; from
an island label, an old path from `a`. -/
theorem rFrom_isl_back {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat}
    {A0 A1 P : List Nat} {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {x y : Nat}
    (h : RFrom A' x y) (hy : ¬ PC i1 k0 k1 bj o2 y) :
    (¬ PC i1 k0 k1 bj o2 x → RFrom A x y) ∧ (PC i1 k0 k1 bj o2 x → RFrom A a y) := by
  induction h with
  | refl => exact ⟨fun _ => RFrom.refl _, fun hC => absurd hC hy⟩
  | @step x w b j hb hj _ ih =>
    have ih := ih hy
    refine ⟨fun hC => ?_, fun hC => ?_⟩
    · by_cases hxa : x = a
      · subst hxa; rw [I.at_a] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inr rfl)
      · rw [I.same x hxa (fun e => hC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb
        exact RFrom.step hb hj (ih.1 fun e => hC (I.bw x b j hb hj e))
    · rcases hC with (rfl | rfl | rfl | rfl) | rfl
      · rw [I.bk0] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · rw [I.bk1] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · rw [I.bbj] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ih.2 (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · rw [I.at_o2] at hb
        exact RFrom.step hb hj (ih.1 fun e => I.na (I.bw _ b j hb hj e))
      · rw [I.bi1] at hb; cases hb
        simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ih.2 (Or.inl (Or.inl rfl))
        · exact ih.2 (Or.inl (Or.inr (Or.inl rfl)))

/-- **`DFApart` in blocks with fewer paths between the targets of the stack** (track DF2; `DFApart.blocks` asks the
paths to every label). -/
theorem DFApart.blocksTg {Γ : Type} [GMark Γ] {bl bl' : Map Blob} {Gs : List (GEl S Γ)} (h : DFApart bl Gs)
    (hr : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ∀ e' ∈ Gs, ∀ x ∈ gTgts e'.1, RFrom bl' t x → RFrom bl t x) :
    DFApart bl' Gs :=
  ⟨List.Pairwise.imp_of_mem (fun {a b} ha hb hn h1 h2 =>
    ⟨(hn h1 h2).1.mono (fun x q hq => ⟨x, q, hq⟩) (fun _ hx => hx) (fun _ ht => ht)
        (fun t ht x hx => hr b hb t ht a ha x hx),
      (hn h1 h2).2.mono (fun x q hq => ⟨x, q, hq⟩) (fun _ hx => hx) (fun _ ht => ht)
        (fun t ht x hx => hr a ha t ht b hb x hx)⟩) h.1,
    fun e he hu x hx t ht hne hrr => h.2 e he hu x hx t ht hne (hr e he t ht e he x hx hrr)⟩

/-- A soft region whose key is off the island stays off it (nothing outside jumps in). -/
theorem softReg_offIsl {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat} {A0 A1 P : List Nat} {ks : Nat → List Nat}
    (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {o las x : Nat} (ho : ¬ PC i1 k0 k1 bj o2 o)
    (h : SoftReg A o las x) : ¬ PC i1 k0 k1 bj o2 x := by
  induction h with
  | key _ => exact ho
  | @step k b j _ hb hj _ ih => exact fun e => ih (I.bw _ _ _ hb hj e)

/-- **Back through the island for soft regions**: off the island the region is the old one; an island label in
it puts `a` in the old one. -/
theorem softReg_isl_back {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat} {A0 A1 P : List Nat}
    {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {o las x : Nat}
    (ho : ¬ PC i1 k0 k1 bj o2 o) (h : SoftReg A' o las x) :
    (¬ PC i1 k0 k1 bj o2 x → SoftReg A o las x) ∧ (PC i1 k0 k1 bj o2 x → SoftReg A o las a) := by
  induction h with
  | key hn => exact ⟨fun _ => SoftReg.key hn, fun hC => absurd hC ho⟩
  | @step k b j hk hb hj hn ih =>
    by_cases hkC : PC i1 k0 k1 bj o2 k
    · have ha := ih.2 hkC
      refine ⟨fun hjC => ?_, fun _ => ha⟩
      rcases hkC with (rfl | rfl | rfl | rfl) | rfl
      · rw [I.bk0] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact absurd (by simp [PC]) hjC
      · rw [I.bk1] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact absurd (by simp [PC]) hjC
      · rw [I.bbj] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact absurd (by simp [PC, jmp0]) hjC
      · rw [I.at_o2] at hb; exact SoftReg.step ha hb hj hn
      · rw [I.bi1] at hb; cases hb
        simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> exact absurd (by simp [PC, jmp0]) hjC
    · by_cases hka : k = a
      · subst hka; rw [I.at_a] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact ⟨fun hjC => absurd (by simp [PC]) hjC, fun _ => ih.1 hkC⟩
      · rw [I.same k hka (fun e => hkC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb
        have hjC : ¬ PC i1 k0 k1 bj o2 j.there := fun e => hkC (I.bw k b j hb hj e)
        exact ⟨fun _ => SoftReg.step (ih.1 hkC) hb hj hn, fun e => absurd e hjC⟩

/-- A region holding `a` after holds the whole island (no island label is `las`). -/
theorem softReg_isl_chain {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat} {A0 A1 P : List Nat}
    {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {o las : Nat}
    (hl : ¬ PC i1 k0 k1 bj o2 las) (h : SoftReg A' o las a) : ∀ x, PC i1 k0 k1 bj o2 x → SoftReg A' o las x := by
  have ne : ∀ x, PC i1 k0 k1 bj o2 x → x ≠ las := fun x hx e => hl (e ▸ hx)
  have s1 : SoftReg A' o las i1 := SoftReg.step (j := ⟨[], i1⟩) h I.at_a (by simp [getJmps]) (ne _ (Or.inr rfl))
  have s2 : SoftReg A' o las k0 := SoftReg.step (j := jmp0 k0) s1 I.bi1 (by simp [getJmps])
    (ne _ (Or.inl (Or.inl rfl)))
  have s3 : SoftReg A' o las k1 := SoftReg.step (j := jmp0 k1) s1 I.bi1 (by simp [getJmps])
    (ne _ (Or.inl (Or.inr (Or.inl rfl))))
  have s4 : SoftReg A' o las bj := SoftReg.step (j := ⟨A0.map some, bj⟩) s2 I.bk0 (by simp [getJmps])
    (ne _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have s5 : SoftReg A' o las o2 := SoftReg.step (j := jmp0 o2) s4 I.bbj (by simp [getJmps])
    (ne _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  intro x hx
  rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> assumption

/-- **Forward through the island for soft regions** (no island label is `las`). -/
theorem softReg_isl_fwd {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat} {A0 A1 P : List Nat}
    {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {o las : Nat}
    (ho : ¬ PC i1 k0 k1 bj o2 o) (hl : ¬ PC i1 k0 k1 bj o2 las) {x : Nat} (h : SoftReg A o las x) :
    SoftReg A' o las x := by
  induction h with
  | key hn => exact SoftReg.key hn
  | @step k b j hk hb hj hn ih =>
    have hkC : ¬ PC i1 k0 k1 bj o2 k := softReg_offIsl I ho hk
    by_cases hka : k = a
    · subst hka
      exact SoftReg.step (softReg_isl_chain I hl ih o2 (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
        (by rw [I.at_o2]; exact hb) hj hn
    · rw [← I.same k hka (fun e => hkC (Or.inl (Or.inr (Or.inr (Or.inr e)))))] at hb
      exact SoftReg.step ih hb hj hn

/-- **The soft structural facts through the island**: the entry `e`, the key, `last`, `plain` and the head off
the island, the head and `last` not `a`. -/
theorem softSese_isl {A A' : Map Blob} {a i1 k0 k1 bj o2 py : Nat} {A0 A1 P : List Nat}
    {ks : Nat → List Nat} (I : IslAt A A' a i1 k0 k1 bj o2 py A0 A1 P ks) {e o : Nat} {c : SoftCall}
    (h : SoftSese A e o c) (he : ¬ PC i1 k0 k1 bj o2 e) (ho : ¬ PC i1 k0 k1 bj o2 o)
    (hl : ¬ PC i1 k0 k1 bj o2 c.last) (hp : ¬ PC i1 k0 k1 bj o2 c.plain) (hh : ¬ PC i1 k0 k1 bj o2 c.head)
    (hha : c.head ≠ a) (hla : c.last ≠ a) : SoftSese A' e o c := by
  have hR : ∀ x, ¬ PC i1 k0 k1 bj o2 x → (SoftReg A' o c.last x ↔ SoftReg A o c.last x) := fun x hx =>
    ⟨fun r => (softReg_isl_back I ho r).1 hx, fun r => softReg_isl_fwd I ho hl r⟩
  have hsame : ∀ k, k ≠ a → ¬ PC i1 k0 k1 bj o2 k → HoonMap.get A' k = HoonMap.get A k := fun k hka hkC =>
    I.same k hka (fun e => hkC (Or.inl (Or.inr (Or.inr (Or.inr e)))))
  have hl' : ∀ x, PC i1 k0 k1 bj o2 x → x ≠ c.last := fun x hx e => hl (e ▸ hx)
  have hp' : ∀ x, PC i1 k0 k1 bj o2 x → x ≠ c.plain := fun x hx e => hp (e ▸ hx)
  obtain ⟨⟨b, j, hb, ef, ej⟩, ⟨d1, d2⟩, ⟨n1, n2, n3⟩, hi, hpl⟩ := h
  refine ⟨⟨b, j, by rw [hsame _ hha hh]; exact hb, ef, ej⟩, ⟨d1, fun r => d2 ((hR _ hh).mp r)⟩,
    ⟨fun r => n1 ((hR _ he).mp r), n2, n3⟩, fun k b' j' hb' hj' r => ?_, fun k b' j' hb' hj' r => ?_⟩
  · by_cases hkC : PC i1 k0 k1 bj o2 k
    · left
      have hA : SoftReg A o c.last a := by
        rcases id hkC with (rfl | rfl | rfl | rfl) | rfl
        · rw [I.bk0] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
          rcases r with r | r
          · exact (softReg_isl_back I ho r).2 (by simp [PC])
          · exact absurd r (hl' _ (by simp [PC]))
        · rw [I.bk1] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
          rcases r with r | r
          · exact (softReg_isl_back I ho r).2 (by simp [PC])
          · exact absurd r (hl' _ (by simp [PC]))
        · rw [I.bbj] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
          rcases r with r | r
          · exact (softReg_isl_back I ho r).2 (by simp [PC, jmp0])
          · exact absurd r (hl' _ (by simp [PC, jmp0]))
        · rw [I.at_o2] at hb'
          rcases hi a b' j' hb' hj' (r.imp (fun r => (hR _ (fun e' => I.na (I.bw _ _ _ hb' hj' e'))).mp r) id) with h1 | ⟨h1, -⟩
          · exact h1
          · exact absurd h1.symm hha
        · rw [I.bi1] at hb'; cases hb'
          simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
          rcases hj' with rfl | rfl <;> rcases r with r | r
          · exact (softReg_isl_back I ho r).2 (by simp [PC, jmp0])
          · exact absurd r (hl' _ (by simp [PC, jmp0]))
          · exact (softReg_isl_back I ho r).2 (by simp [PC, jmp0])
          · exact absurd r (hl' _ (by simp [PC, jmp0]))
      exact softReg_isl_chain I hl (softReg_isl_fwd I ho hl hA) k hkC
    · by_cases hka : k = a
      · subst hka; rw [I.at_a] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
        rcases r with r | r
        · exact Or.inl (softReg_isl_fwd I ho hl ((softReg_isl_back I ho r).2 (by simp [PC])))
        · exact absurd r (hl' _ (by simp [PC]))
      · rw [hsame k hka hkC] at hb'
        have hjC : ¬ PC i1 k0 k1 bj o2 j'.there := fun e' => hkC (I.bw _ _ _ hb' hj' e')
        rcases hi k b' j' hb' hj' (r.imp (fun r => (hR _ hjC).mp r) id) with h1 | h1
        · exact Or.inl ((hR _ hkC).mpr h1)
        · exact Or.inr h1
  · by_cases hkC : PC i1 k0 k1 bj o2 k
    · rcases hkC with (rfl | rfl | rfl | rfl) | rfl
      · rw [I.bk0] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
        exact absurd r (hp' _ (by simp [PC]))
      · rw [I.bk1] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
        exact absurd r (hp' _ (by simp [PC]))
      · rw [I.bbj] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
        exact absurd r (hp' _ (by simp [PC, jmp0]))
      · rw [I.at_o2] at hb'; exact absurd (hpl a b' j' hb' hj' r).symm hla
      · rw [I.bi1] at hb'; cases hb'
        simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl <;> exact absurd r (hp' _ (by simp [PC, jmp0]))
    · by_cases hka : k = a
      · subst hka; rw [I.at_a] at hb'; cases hb'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
        exact absurd r (hp' _ (by simp [PC]))
      · rw [hsame k hka hkC] at hb'; exact hpl k b' j' hb' hj' r

/-- `+insert-hop`'s whole state (`insertHop_eq` with the other fields). -/
theorem insertHop_gen {g g' : Comp.Gen Map} {a o1 o2 : Nat} {u : Unit} (hd : g.drop = false)
    (e : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) :
    ∃ b t, HoonMap.get g.blocks a = some b ∧ b.fin = Termin.hop t ∧ b.par = [] ∧
      g' = { g with blocks := (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
        ({ b with body := [], fin := Termin.hop ⟨[], o1⟩ })) } := by
  unfold insertHop at e
  simp only [hd, Bool.false_eq_true, if_false] at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i t hf
    split at e
    · cases e
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨b, t, hb, hf, Decidable.not_not.mp hp, by rw [hd]⟩
  · cases e

/-- No virtual op at a label that is no soft head. -/
theorem vOpsL_nohead [MapKeys Map] {sf : Map SoftCall} {k : Nat}
    (h : ∀ o c, HoonMap.get sf o = some c → c.head ≠ k) : vOpsL id ((softCalls sf).map Prod.snd) k = [] := by
  unfold vOpsL vCels vImms
  have : (List.filter (fun c => decide (c.head = k)) ((softCalls sf).map Prod.snd)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun c hc => ?_
    obtain ⟨p, hp⟩ := mem_softCalls_map.mp hc
    simp only [decide_eq_true_eq]; exact h p c hp
  rw [this]; rfl

/-- **`DFG` through one island's `+insert-hop`** (track O51o): see the header.  The island's blocks are in place
(`%brz py` at `i1`, the kids `k0`, `k1` passing `A0`, `A1` to the join `bj`, whose parameters `P` are the
entry's registers, `o2` reserved), nothing else jumps into it, its labels from `B0` on; `a`, the stack's
targets and every soft label below `B0`, `a` no soft head and no `last`.  The ghost stack: `Gs'` has the
targets of `Gs` and its trees off `a`; at `a` those of `Gs` are those of `Gs'` and `P`; the kids' registers
are trees of `Gs` at `k0`, `k1`; no tree at `i1`, `bj`, `o2`; no proxy key has a kid's register as original;
`py`'s original an orphan of `Gs'`.  Track DF2: the marks of `Gs'` are those of `Gs` (`hM`) and `Gs'` is apart in
the old blocks (`hap`): a path between targets after the hop is one before (`rFrom_isl_back`). -/
theorem dfGS_island [MapKeys Map] {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s s' : GenSf Map}
    {a i1 k0 k1 bj o2 py B0 : Nat} {A0 A1 P : List Nat} {u : Unit}
    (e : liftS (insertHop a i1 o2 : CM Map Unit) s = some (u, s'))
    (D : DFG Gs s) (St : DFSide Gs s)
    (hi1 : HoonMap.get s.g.blocks i1 = some ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩)
    (hk0 : HoonMap.get s.g.blocks k0 = some ⟨[], [], Termin.hop ⟨A0.map some, bj⟩⟩)
    (hk1 : HoonMap.get s.g.blocks k1 = some ⟨[], [], Termin.hop ⟨A1.map some, bj⟩⟩)
    (hbj : HoonMap.get s.g.blocks bj = some ⟨P, [], Termin.hop (jmp0 o2)⟩)
    (ho2 : HoonMap.get s.g.blocks o2 = Option.none) (ho2L : o2 < s.g.bo)
    (hbw : ∀ k b (j : Jmp), HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin → PC i1 k0 k1 bj o2 j.there →
      PC i1 k0 k1 bj o2 k)
    (hB : ∀ x, PC i1 k0 k1 bj o2 x → B0 ≤ x) (haB : a < B0)
    (hsB : ∀ o c, HoonMap.get s.soft o = some c → o < B0 ∧ c.head < B0 ∧ c.last < B0 ∧ c.plain < B0 ∧
      c.head ≠ a ∧ c.last ≠ a)
    (htB : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < B0)
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (hv : ∀ x q, x ≠ a → (q ∈ elsV Gs' x ↔ q ∈ elsV Gs x))
    (hva : ∀ q, q ∈ elsV Gs a ↔ q ∈ elsV Gs' a ∨ q ∈ P)
    (hA0 : ∀ q ∈ A0, q ∈ elsV Gs k0) (hA1 : ∀ q ∈ A1, q ∈ elsV Gs k1)
    (hni : ∀ q, q ∉ elsV Gs i1 ∧ q ∉ elsV Gs bj ∧ q ∉ elsV Gs o2)
    (hko : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w ∉ elsV Gs k0 ∧ w ∉ elsV Gs k1)
    (hpy : unproxy s.g.cond py < s.g.re ∧ ¬ Defd (unpM s.g) (unproxy s.g.cond py) ∧
      ∀ x, unproxy s.g.cond py ∉ elsV Gs' x ∧ unproxy s.g.cond py ∉ softV s.soft x)
    (hM : MarkSub Gs Gs') (hap : DFApart s.g.blocks Gs') :
    DFG Gs' s' ∧ DFSide Gs' s' := by
  obtain ⟨e', hsf⟩ := liftS_run e
  obtain ⟨⟨bp, bb, bf⟩, t, hb, hf, hpar, hg'⟩ := insertHop_gen St.drop e'
  dsimp only at hf hpar
  subst hpar
  obtain ⟨g', sf⟩ := s'
  dsimp only at hsf hg'
  subst hsf
  have hre' : g'.re = s.g.re := by subst hg'; rfl
  have hcd' : g'.cond = s.g.cond := by subst hg'; rfl
  have hbo' : g'.bo = s.g.bo := by subst hg'; rfl
  have hdr' : g'.drop = s.g.drop := by subst hg'; rfl
  have hbl' : g'.blocks = HoonMap.put (HoonMap.put s.g.blocks o2 ⟨[], bb, bf⟩) a ⟨[], [], Termin.hop ⟨[], i1⟩⟩ := by
    subst hg'; rfl
  -- the labels
  have nC : ∀ x, x < B0 → ¬ PC i1 k0 k1 bj o2 x := fun x hx h => by have := hB x h; omega
  have nCa : ¬ PC i1 k0 k1 bj o2 a := nC a haB
  have pi1 : PC i1 k0 k1 bj o2 i1 := Or.inr rfl
  have pk0 : PC i1 k0 k1 bj o2 k0 := Or.inl (Or.inl rfl)
  have pk1 : PC i1 k0 k1 bj o2 k1 := Or.inl (Or.inr (Or.inl rfl))
  have pbj : PC i1 k0 k1 bj o2 bj := Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have po2 : PC i1 k0 k1 bj o2 o2 := Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  have nea : ∀ x, PC i1 k0 k1 bj o2 x → x ≠ a := fun x hx e => nCa (e ▸ hx)
  have neo : ∀ x b, HoonMap.get s.g.blocks x = some b → x ≠ o2 := fun x b hx e => by rw [e, ho2] at hx; cases hx
  have hao2 : a ≠ o2 := neo a _ hb
  have ga : HoonMap.get g'.blocks a = some ⟨[], [], Termin.hop ⟨[], i1⟩⟩ := by
    rw [hbl', HoonMap.get_put, if_pos rfl]
  have go2 : HoonMap.get g'.blocks o2 = some ⟨[], bb, bf⟩ := by
    rw [hbl', HoonMap.get_put, if_neg (Ne.symm hao2), HoonMap.get_put, if_pos rfl]
  have gs : ∀ k, k ≠ a → k ≠ o2 → HoonMap.get g'.blocks k = HoonMap.get s.g.blocks k := fun k h1 h2 => by
    rw [hbl', HoonMap.get_put, if_neg h1, HoonMap.get_put, if_neg h2]
  have hne : i1 ≠ o2 ∧ k0 ≠ o2 ∧ k1 ≠ o2 ∧ bj ≠ o2 := ⟨neo _ _ hi1, neo _ _ hk0, neo _ _ hk1, neo _ _ hbj⟩
  have IR : IslAt s.g.blocks g'.blocks a i1 k0 k1 bj o2 py A0 A1 P (fun _ => []) :=
    { same := gs, at_a := ga, at_o2 := by rw [go2, hb]
      bi1 := by rw [gs i1 (nea _ pi1) hne.1, hi1]
      bk0 := by rw [gs k0 (nea _ pk0) hne.2.1, hk0]
      bk1 := by rw [gs k1 (nea _ pk1) hne.2.2.1, hk1]
      bbj := by rw [gs bj (nea _ pbj) hne.2.2.2, hbj]; simp
      bw := hbw, na := nCa, ne := hne }
  -- the virtual ops: none at `a` and at the island
  have hVa : vOpsL id ((softCalls s.soft).map Prod.snd) a = [] :=
    vOpsL_nohead fun o c hc => (hsB o c hc).2.2.2.2.1
  have hVC : ∀ x, PC i1 k0 k1 bj o2 x → vOpsL id ((softCalls s.soft).map Prod.snd) x = [] := fun x hx =>
    vOpsL_nohead fun o c hc e => by have := (hsB o c hc).2.1; have := hB x hx; omega
  -- the trees
  have hsubV : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x := fun x q h => by
    by_cases hx : x = a
    · rw [hx] at h ⊢; exact (hva q).mpr (Or.inl h)
    · exact (hv x q hx).mp h
  -- definitions after are definitions before
  have ndef : ∀ y, Defd (unpM g') y → Defd (unpM s.g) y := fun y hy => by
    obtain ⟨o, b, hb1, hm⟩ := defd_iff.mp hy
    simp only [unpM, get_mapVals] at hb1
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    rw [blockDefs_renBlob] at hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [hcd']
    by_cases hoa : o = a
    · rw [hoa, ga] at hb0; cases hb0; simp [blockDefs] at hd
    by_cases hoo : o = o2
    · rw [hoo, go2] at hb0; cases hb0
      exact defd_iff.mpr ⟨a, _, by simp only [unpM, get_mapVals, hb]; rfl,
        by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hd⟩
    · rw [gs o hoa hoo] at hb0
      exact defd_iff.mpr ⟨o, _, by simp only [unpM, get_mapVals, hb0]; rfl,
        by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hd⟩
  -- the targets after are off the island
  have htC' : ∀ e ∈ Gs', ∀ t ∈ gTgts e.1, ¬ PC i1 k0 k1 bj o2 t := fun e he t ht => by
    obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    exact nC t (htB e0 he0 t ht0)
  -- the held registers (track DF4): no new definition, no new tree register
  have hH : DFHold Gs' (⟨g', s.soft⟩ : GenSf Map) := fun e he z hz => by
    obtain ⟨e0, he0, hz0⟩ := hM.held e he z hz
    obtain ⟨q1, q2, q3, q4⟩ := D.hold e0 he0 z hz0
    refine ⟨?_, ?_, fun hd => q3 (ndef z hd), fun x => ⟨fun hm => (q4 x).1 (hsubV x z hm), (q4 x).2⟩⟩
    · show z < g'.re
      rw [hre']; exact q1
    · show unproxy g'.cond z = z
      rw [hcd']; exact q2
  refine ⟨⟨⟨fun y hy => ?_, fun y hy => ?_, fun k b j c hb1 hj hc => ?_, fun e he t ht => ?_,
    fun e he t ht o c hc => ?_⟩, ?_,
    hap.blocksTg fun e he t ht e1 he1 x hx hr => (rFrom_isl_back IR hr (htC' e1 he1 x hx)).1 (htC' e he t ht),
    hM.top D.top, hH⟩, ?_⟩
  -- `defLt`
  · show y < g'.re
    rw [hre']; exact D.defLt y (ndef y hy)
  -- `unp`
  · show unproxy g'.cond y = y
    rw [hcd']
    rcases hy with hy | ⟨z, hz | hz⟩
    · exact D.unp y (Or.inl (by rw [← hre']; exact hy))
    · exact D.unp y (Or.inr ⟨z, Or.inl (hsubV z y hz)⟩)
    · exact D.unp y (Or.inr ⟨z, Or.inr hz⟩)
  -- `into`
  · change HoonMap.get (unpM g') k = some b at hb1
    change HoonMap.get s.soft j.there = some c at hc
    simp only [unpM, get_mapVals] at hb1
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    simp only [renJmp] at hc
    by_cases hka : k = a
    · rw [hka, ga] at hb0; cases hb0; simp only [getJmps, List.mem_singleton] at hj0; subst hj0
      exact absurd (hsB _ _ hc).1 (by have := hB i1 pi1; show ¬ i1 < B0; omega)
    by_cases hko : k = o2
    · rw [hko, go2] at hb0; cases hb0
      have := D.into a (renBlob (unproxy s.g.cond) ⟨[], bb, bf⟩) (renJmp (unproxy s.g.cond) j0) c
        (by simp only [unpM, get_mapVals, hb]; rfl)
        (by simp only [renBlob, getJmps_renFin, List.mem_map]; exact ⟨j0, hj0, rfl⟩) hc
      exact absurd this.symm (hsB _ _ hc).2.2.2.2.1
    · rw [gs k hka hko] at hb0
      exact D.into k (renBlob (unproxy s.g.cond) b0) (renJmp (unproxy s.g.cond) j0) c
        (by simp only [unpM, get_mapVals, hb0]; rfl)
        (by simp only [renBlob, getJmps_renFin, List.mem_map]; exact ⟨j0, hj0, rfl⟩) hc
  -- `ent`
  · obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    exact D.ent e0 he0 t ht0
  -- `sese`
  · obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    obtain ⟨ho, hh, hl, hp, hha, hla⟩ := hsB o c hc
    exact softSese_isl IR (D.sese e0 he0 t ht0 o c hc) (nC t (htB e0 he0 t ht0)) (nC o ho) (nC _ hl)
      (nC _ hp) (nC _ hh) hha hla
  -- `DFOrph`
  · intro bl' hp' e he t ht hen z hl
    dsimp only at hp' hen hl ⊢
    rw [hcd'] at hl ⊢
    rw [hre']
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    obtain ⟨e0, he0, hen0, ht0⟩ := hM.un e he t ht hen
    have htC : ¬ PC i1 k0 k1 bj o2 t := nC t (htB e0 he0 t ht0)
    have IA : IslAt (mapVals (augBlob (keysTo s.g.cond)) bl) (mapVals (augBlob (keysTo s.g.cond)) bl')
        a i1 k0 k1 bj o2 py A0 A1 P (keysTo s.g.cond) :=
      { same := fun k h1 h2 => by rw [get_mapVals, get_mapVals, hp' k, hp k, gs k h1 h2]
        at_a := by rw [get_mapVals, hp' a, ga, hVa]; rfl
        at_o2 := by rw [get_mapVals, get_mapVals, hp' o2, hp a, go2, hb, hVa, hVC o2 po2]
        bi1 := by rw [get_mapVals, hp' i1, IR.bi1, hVC i1 pi1]; rfl
        bk0 := by rw [get_mapVals, hp' k0, IR.bk0, hVC k0 pk0]; simp [augBlob, post, augOps]
        bk1 := by rw [get_mapVals, hp' k1, IR.bk1, hVC k1 pk1]; simp [augBlob, post, augOps]
        bbj := by rw [get_mapVals, hp' bj, gs bj (nea _ pbj) hne.2.2.2, hbj, hVC bj pbj]; simp [augBlob, post, augOps]
        bw := fun k b j hb1 hj hC => by
          have hfk := fin_augPost (ks := keysTo s.g.cond) hp k
          rw [hb1] at hfk
          cases hk : HoonMap.get s.g.blocks k with
          | none => rw [hk] at hfk; cases hfk
          | some b0 =>
            rw [hk] at hfk
            simp only [Option.map_some, Option.some.injEq] at hfk
            exact hbw k b0 j hk (by rw [← hfk]; exact hj) hC
        na := nCa, ne := hne }
    -- the kills
    have hK : ∀ x y, x ≠ a → ((unproxy s.g.cond y ∈ elsV Gs' x) ↔ (unproxy s.g.cond y ∈ elsV Gs x)) :=
      fun x y hx => hv x _ hx
    have hKa : ∀ y, unproxy s.g.cond y ∈ elsV Gs' a → unproxy s.g.cond y ∈ elsV Gs a :=
      fun y h => (hva _).mpr (Or.inl h)
    have hkid : ∀ (A2 : List Nat) (k : Nat), PC i1 k0 k1 bj o2 k → (∀ q ∈ A2, q ∈ elsV Gs k) →
        ∀ y ∈ A2, unproxy s.g.cond y ∈ elsV Gs' k := fun A2 k hk hA y hy => by
      rw [D.unp y (Or.inr ⟨k, Or.inl (hA y hy)⟩)]; exact (hv k y (nea k hk)).mpr (hA y hy)
    have hPb : ∀ y, unproxy s.g.cond y ∈ elsV Gs a → unproxy s.g.cond y ∉ elsV Gs' a →
        y ∈ P ∨ y ∈ P.flatMap (keysTo s.g.cond) := fun y h1 h2 => by
      have hpP : unproxy s.g.cond y ∈ P := ((hva _).mp h1).resolve_left h2
      have hpu : unproxy s.g.cond (unproxy s.g.cond y) = unproxy s.g.cond y :=
        D.unp _ (Or.inr ⟨a, Or.inl ((hva _).mpr (Or.inr hpP))⟩)
      by_cases hz : unproxy s.g.cond y = y
      · exact Or.inl (by rw [← hz]; exact hpP)
      · exact Or.inr (List.mem_flatMap.mpr ⟨_, hpP, mem_keysTo_of hpu.symm hz⟩)
    have hPf : ∀ y, unproxy s.g.cond y ∉ elsV Gs a → y ∉ P ∧ y ∉ P.flatMap (keysTo s.g.cond) := fun y h =>
      ⟨fun hy => h (by rw [D.unp y (Or.inr ⟨a, Or.inl ((hva y).mpr (Or.inr hy))⟩)]; exact (hva y).mpr (Or.inr hy)),
       fun hy => by
        obtain ⟨p, hpP, hyp⟩ := List.mem_flatMap.mp hy
        have hpa : p ∈ elsV Gs a := (hva p).mpr (Or.inr hpP)
        exact h (by rw [keysTo_sound _ p y hyp, D.unp p (Or.inr ⟨a, Or.inl hpa⟩)]; exact hpa)⟩
    rcases (liveK_isl_back IA hK (hkid A0 k0 pk0 hA0) (hkid A1 k1 pk1 hA1) hPb hl).1 htC with hl1 | rfl
    · rcases D.orph bl hp e0 he0 t ht0 hen0 z hl1 with ⟨h1, h2, h3⟩ | ⟨hu, e2, he2, t2, ht2, hn2, hr2, hl2⟩
      · exact Or.inl ⟨h1, fun hd => h2 (ndef _ hd), fun x => ⟨fun hm => (h3 x).1 (hsubV x _ hm), (h3 x).2⟩⟩
      · obtain ⟨e3, he3, hn3, ht3⟩ := hM.pe e2 he2 hn2 t2 ht2
        have hkey : unproxy s.g.cond z ∉ elsV Gs k0 := by
          cases hc : HoonMap.get s.g.cond z with
          | none => exact absurd (unproxy_none hc) hu
          | some wl =>
            have hw : unproxy s.g.cond z = wl.1 := by simp [unproxy, hc]
            rw [hw]; exact (hko z wl.1 wl.2 hc).1
        refine Or.inr ⟨hu, e3, he3, t2, ht3, hn3, rFrom_isl_fwd IR hr2 htC, ?_⟩
        exact liveK_isl_fwd IA hK hKa hl2
          ⟨fun h => (hni _).1 ((hv i1 _ (nea _ pi1)).mp h), fun h => hkey ((hv k0 _ (nea _ pk0)).mp h),
            fun h => (hni _).2.1 ((hv bj _ (nea _ pbj)).mp h), fun h => (hni _).2.2 ((hv o2 _ (nea _ po2)).mp h)⟩
          (hPf z) (nC t2 (htB e2 he2 t2 ht2))
    · exact Or.inl ⟨hpy.1, fun hd => hpy.2.1 (ndef _ hd), hpy.2.2⟩
  -- `DFSide`
  · refine ⟨?_, fun k b hb1 => ?_, fun k b j hb1 hj => ?_, fun e he t ht => ?_, fun z q hq => ?_, fun z q hz => ?_,
      fun o c hc => ?_, fun x b z hb1 hz => ?_, fun r w l hrl => ?_, fun o c hc => ?_⟩
    · show g'.drop = false; rw [hdr']; exact St.drop
    · show k < g'.bo
      rw [hbo']
      by_cases hka : k = a
      · rw [hka]; exact St.lab a _ hb
      by_cases hko : k = o2
      · rw [hko]; exact ho2L
      · change HoonMap.get g'.blocks k = some b at hb1
        rw [gs k hka hko] at hb1; exact St.lab k b hb1
    · show j.there < g'.bo
      rw [hbo']
      change HoonMap.get g'.blocks k = some b at hb1
      by_cases hka : k = a
      · rw [hka, ga] at hb1; cases hb1; simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact St.lab i1 _ hi1
      by_cases hko : k = o2
      · rw [hko, go2] at hb1; cases hb1; exact St.jmp a _ j hb hj
      · rw [gs k hka hko] at hb1; exact St.jmp k b j hb1 hj
    · show t < g'.bo
      rw [hbo']
      obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
      exact St.tgt e0 he0 t ht0
    · show q < g'.re
      rw [hre']
      rcases hq with hq | hq
      · exact St.vlt z q (Or.inl hq)
      · exact St.vlt z q (Or.inr (hsubV z q hq))
    · change g'.bo ≤ z at hz
      rw [hbo'] at hz
      exact ⟨(St.vbo z q hz).1, fun h => (St.vbo z q hz).2 (hsubV z q h)⟩
    · show o < g'.bo ∧ c.last < g'.bo ∧ c.plain < g'.bo
      rw [hbo']; exact St.soft o c hc
    · show z < g'.re
      rw [hre']
      change HoonMap.get g'.blocks x = some b at hb1
      by_cases hxa : x = a
      · rw [hxa, ga] at hb1; cases hb1
        rw [hxa, hVa] at hz
        simp [BlockRF, post, OpsRF, defsOf, finRegs, jmpRegs, blockDefs] at hz
      by_cases hxo : x = o2
      · rw [hxo, go2] at hb1; cases hb1
        rw [hxo, hVC o2 po2] at hz
        exact St.ment a _ z hb (by rw [hVa]; exact hz)
      · rw [gs x hxa hxo] at hb1; exact St.ment x b z hb1 hz
    · show w < g'.re
      rw [hre']; change HoonMap.get g'.cond r = some (w, l) at hrl; rw [hcd'] at hrl; exact St.cond r w l hrl
    · obtain ⟨b, hb2, hf2⟩ := St.head o c hc
      refine ⟨b, ?_, hf2⟩
      show HoonMap.get g'.blocks c.head = some b
      rw [gs c.head (hsB o c hc).2.2.2.2.1 (neo _ _ hb2)]; exact hb2

#check @IslAt
#check @liveK_isl_back
#check @liveK_isl_chain
#check @liveK_isl_fwd
#check @rFrom_isl_fwd
#check @rFrom_isl_back
#check @DFApart.blocksTg
#check @softReg_isl_back
#check @softReg_isl_fwd
#check @softSese_isl
#check @insertHop_gen
#check @vOpsL_nohead
#check @dfGS_island
#print axioms dfGS_island

end Raw
end SkaModel
end Formalization
