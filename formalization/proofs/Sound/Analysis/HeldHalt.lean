import proofs.Sound.Analysis.HeldGraph
import proofs.Sound.Analysis.BakeHalt
import proofs.Sound.Analysis.DatFacts

/-!
# `+held-graph` returns

The queue of `+held-graph` (`heldLoop`, `HeldGraph.lean`) returns at some fuel, on every map `baked` whose nomms
have no `%10` at the axis 0 (`heldLoop_halts`, `heldGraph_halts`).  `heldFuel` is such a fuel.

**Why.**  The arms on the way return: `+heft` and `+heft-sites` crash only in `+edit-held` at the axis 0
(`heft_some`, `heftSites_some`).  The queue ends by a measure of the map `hel`, compared in order:

1. the bells that a site of `baked` names and that have no entry in `hel` yet (`unheld`);
2. the sum, over the entries, of the `&` leaves of their two capes (`ampSum`);
3. the sum of the cells of their two capes (`cellSum`).

An entry is two capes: what every site holds, and what every site makes anew.  A site that changes `hel` gives
its callee a first entry, which lowers the first number, or cuts each cape of the entry by `+cut-held`.
`cutHeld old h` is `old` or lies strictly below it, in the count of `&` first and in the count of cells second
(`cutHeld_drop`): a `&` of `old` is replaced once by cells and `|`, and never comes back, and where `old` has no
`&` left the cut only takes cells away.  Neither cape goes up, so the entry is the same or lies below in the two
counts taken over both capes (`cut2_drop`).  So a turn of the queue that changes an entry lowers the measure
(also when only what the sites make anew moved, and the callee is not queued), and a turn that changes none
queues nothing and makes the queue shorter.

For example, on the loop `|-  ?:  =(0 n)  acc  $(n (dec n), acc [n acc])` entered from a site that holds `&`
at `acc` (a crash), the back edge holds `[| &]` there.  The entry of the loop goes from `&` to `[| |]` by the
first cut and stays: `cutHeld [| |] [| [| |]]` is `[| |]`.  With `+meet-held` in the place of `+cut-held` the
entry would be `[| &]`, then `[| [| &]]`, and so on without end.
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Held

variable {M : Type → Type → Type} [Treap M]

/-! ## The arms return -/

theorem slotHeld_some : ∀ (c : Cape) (axe : Nat), axe ≠ 0 → ∃ r, slotHeld c axe = some r
  | Cape.yes, _, _ => ⟨_, rfl⟩
  | Cape.no, _, _ => ⟨_, rfl⟩
  | Cape.cell h t, axe, h0 => by
    unfold slotHeld
    by_cases h1 : axe = 1
    · exact ⟨_, by rw [ite_eq_left h1]⟩
    · rw [ite_eq_right h1, ite_eq_right h0]
      have hm : mas axe ≠ 0 := by have := mas_pos axe (by omega); omega
      split
      · exact slotHeld_some h _ hm
      · exact slotHeld_some t _ hm

theorem editHeld_some (don : Cape) : ∀ (axe : Nat) (rec : Cape), axe ≠ 0 → ∃ r, editHeld rec axe don = some r := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro rec h0
    unfold editHeld
    by_cases h1 : axe = 1
    · exact ⟨_, by rw [dite_eq_left h1]⟩
    · rw [dite_eq_right h1, dite_eq_right h0]
      have hm : mas axe ≠ 0 := by have := mas_pos axe (by omega); omega
      have hlt : mas axe < axe := mas_lt axe (by omega)
      split
      · obtain ⟨r, hr⟩ := ih _ hlt (Ca.hed rec) hm
        exact ⟨_, by rw [hr]; rfl⟩
      · obtain ⟨r, hr⟩ := ih _ hlt (Ca.tel rec) hm
        exact ⟨_, by rw [hr]; rfl⟩

/-- **`+heft` returns** on a nomm with no `%10` at the axis 0. -/
theorem heft_some : ∀ (n : Nomm), Bake.NoAx0 n → ∀ sub, ∃ c, heft n sub = some c := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := ihp h.1 sub
    obtain ⟨b, hb⟩ := ihq h.2 sub
    exact ⟨Cape.cell a b, by simp only [heft, ha, hb, Option.bind_some, Option.map_some]⟩
  | n0 p =>
    intro _ sub
    by_cases hp : p = 0
    · exact ⟨Cape.yes, by simp only [heft, ite_eq_left hp]⟩
    · obtain ⟨r, hr⟩ := slotHeld_some sub p hp
      exact ⟨r, by simp only [heft, ite_eq_right hp, hr]⟩
  | n1 p => intro _ _; exact ⟨_, rfl⟩
  | n2 p q info => intro _ _; exact ⟨_, rfl⟩
  | n3 p => intro _ _; exact ⟨_, rfl⟩
  | n4 p => intro _ _; exact ⟨_, rfl⟩
  | n5 p q => intro _ _; exact ⟨_, rfl⟩
  | n6 p q r _ ihq ihr =>
    intro h sub
    obtain ⟨a, ha⟩ := ihq h.2.1 sub
    obtain ⟨b, hb⟩ := ihr h.2.2 sub
    exact ⟨meetHeld a b, by simp only [heft, ha, hb, Option.bind_some, Option.map_some]⟩
  | n7 p q ihp ihq =>
    intro h sub
    obtain ⟨s, hs⟩ := ihp h.1 sub
    obtain ⟨c, hc⟩ := ihq h.2 s
    exact ⟨c, by simp only [heft, hs, Option.bind_some, hc]⟩
  | n10 a v q ihv ihq =>
    intro h sub
    obtain ⟨rec, hrec⟩ := ihq h.2.2 sub
    obtain ⟨don, hdon⟩ := ihv h.2.1 sub
    obtain ⟨r, hr⟩ := editHeld_some don a rec h.1
    exact ⟨r, by simp only [heft, hrec, hdon, Option.bind_some, hr]⟩
  | n11s tag q body ihq => intro h sub; exact ihq h sub
  | n11d tag hh q body _ ihq => intro h sub; exact ihq h.2 sub
  | n12 p q => intro _ _; exact ⟨_, rfl⟩
  | mean p b q body k _ ihq => intro h sub; exact ihq h.2 sub

/-- **`+heft-sites` returns** on a nomm with no `%10` at the axis 0. -/
theorem heftSites_some : ∀ (n : Nomm), Bake.NoAx0 n → ∀ hub fub out, ∃ o, heftSites n hub fub out = some o := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2 hub fub o
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, ho']⟩
  | n0 p => intro _ _ _ out; exact ⟨out, rfl⟩
  | n1 p => intro _ _ _ out; exact ⟨out, rfl⟩
  | n2 p q info ihp ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2.1 hub fub o
    obtain ⟨c, hc⟩ := heft_some p h.1 hub
    obtain ⟨f, hf⟩ := heft_some p h.1 fub
    simp only [heftSites, ho, Option.bind_some, ho']
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, by rw [hc, hf]; rfl⟩
  | n3 p ihp => intro h hub fub out; exact ihp h hub fub out
  | n4 p ihp => intro h hub fub out; exact ihp h hub fub out
  | n5 p q ihp ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2 hub fub o
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, ho']⟩
  | n6 p q r ihp ihq ihr =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2.1 hub fub o
    obtain ⟨o'', ho''⟩ := ihr h.2.2 hub fub o'
    exact ⟨o'', by simp only [heftSites, ho, Option.bind_some, ho', ho'']⟩
  | n7 p q ihp ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨c, hc⟩ := heft_some p h.1 hub
    obtain ⟨f, hf⟩ := heft_some p h.1 fub
    obtain ⟨o', ho'⟩ := ihq h.2 c f o
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, hc, hf, ho']⟩
  | n10 a v q ihv ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihv h.2.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2.2 hub fub o
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, ho']⟩
  | n11s tag q body ihq => intro h hub fub out; exact ihq h hub fub out
  | n11d tag hh q body ihh ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihh h.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2 hub fub o
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, ho']⟩
  | n12 p q ihp ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨o', ho'⟩ := ihq h.2 hub fub o
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, ho']⟩
  | mean p b q body k ihp ihq =>
    intro h hub fub out
    obtain ⟨o, ho⟩ := ihp h.1 hub fub out
    obtain ⟨c, hc⟩ := heft_some p h.1 hub
    obtain ⟨f, hf⟩ := heft_some p h.1 fub
    obtain ⟨o', ho'⟩ := ihq h.2 hub fub ((b, c, f) :: o)
    exact ⟨o', by simp only [heftSites, ho, Option.bind_some, hc, hf, ho']⟩

/-! ## The bells of the sites -/

/-- The callees of the sites of `+heft-sites`: the direct calls and the traps of the `%mean`s. -/
def siteBells : Nomm → List Bell
  | Nomm.cons p q => siteBells p ++ siteBells q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q (some (b, _)) => b :: (siteBells p ++ siteBells q)
  | Nomm.n2 p q none => siteBells p ++ siteBells q
  | Nomm.n3 p => siteBells p
  | Nomm.n4 p => siteBells p
  | Nomm.n5 p q => siteBells p ++ siteBells q
  | Nomm.n6 p q r => siteBells p ++ (siteBells q ++ siteBells r)
  | Nomm.n7 p q => siteBells p ++ siteBells q
  | Nomm.n10 _ v q => siteBells v ++ siteBells q
  | Nomm.n11s _ q _ => siteBells q
  | Nomm.n11d _ h q _ => siteBells h ++ siteBells q
  | Nomm.n12 p q => siteBells p ++ siteBells q
  | Nomm.mean p b q _ _ => b :: (siteBells p ++ siteBells q)

/-- Every site that `+heft-sites` lists was in the list before, or names a callee of the nomm. -/
theorem heftSites_mem : ∀ (n : Nomm) (hub fub : Cape) (out o : List (Bell × Cape × Cape)),
    heftSites n hub fub out = some o → ∀ x ∈ o, x ∈ out ∨ x.1 ∈ siteBells n := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, h2⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases ihp _ _ _ _ h1 x a with b | b
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr a)
  | n0 p => intro hub fub out o h x hx; simp only [heftSites, Option.some.injEq] at h; subst h; exact Or.inl hx
  | n1 p => intro hub fub out o h x hx; simp only [heftSites, Option.some.injEq] at h; subst h; exact Or.inl hx
  | n2 p q info ihp ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    have key : x ∈ o2 → x ∈ out ∨ x.1 ∈ siteBells p ++ siteBells q := by
      intro a
      simp only [List.mem_append]
      rcases ihq _ _ _ _ h2 x a with a | a
      · rcases ihp _ _ _ _ h1 x a with b | b
        · exact Or.inl b
        · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr a)
    split at h3
    · simp only [Option.some.injEq] at h3; subst h3
      simpa only [siteBells] using key hx
    · simp only [Option.some.injEq] at h3; subst h3
      rcases List.mem_cons.mp hx with e | a
      · subst e; exact Or.inr (by simp only [siteBells]; exact List.mem_cons_self)
      · rcases key a with b | b
        · exact Or.inl b
        · exact Or.inr (by simp only [siteBells]; exact List.mem_cons_of_mem _ b)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h3
      obtain ⟨c, _, f, _, h3⟩ := h3
      subst h3
      rcases List.mem_cons.mp hx with e | a
      · subst e; exact Or.inr (by simp only [siteBells]; exact List.mem_cons_self)
      · rcases key a with b | b
        · exact Or.inl b
        · exact Or.inr (by simp only [siteBells]; exact List.mem_cons_of_mem _ b)
  | n3 p ihp => intro hub fub out o h x hx; exact ihp _ _ _ _ h x hx
  | n4 p ihp => intro hub fub out o h x hx; exact ihp _ _ _ _ h x hx
  | n5 p q ihp ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, h2⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases ihp _ _ _ _ h1 x a with b | b
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr a)
  | n6 p q r ihp ihq ihr =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, o2, h2, h3⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihr _ _ _ _ h3 x hx with a | a
    · rcases ihq _ _ _ _ h2 x a with b | b
      · rcases ihp _ _ _ _ h1 x b with c | c
        · exact Or.inl c
        · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl b))
    · exact Or.inr (Or.inr (Or.inr a))
  | n7 p q ihp ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, c, _, f, _, h2⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases ihp _ _ _ _ h1 x a with b | b
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr a)
  | n10 a v q ihv ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, h2⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases ihv _ _ _ _ h1 x a with b | b
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr a)
  | n11s tag q body ihq => intro hub fub out o h x hx; exact ihq _ _ _ _ h x hx
  | n11d tag hh q body ihh ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, h2⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases ihh _ _ _ _ h1 x a with b | b
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr a)
  | n12 p q ihp ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, h2⟩ := h
    simp only [siteBells, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases ihp _ _ _ _ h1 x a with b | b
      · exact Or.inl b
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr a)
  | mean p b q body k ihp ihq =>
    intro hub fub out o h x hx
    simp only [heftSites, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, c, _, f, _, h2⟩ := h
    simp only [siteBells, List.mem_cons, List.mem_append]
    rcases ihq _ _ _ _ h2 x hx with a | a
    · rcases List.mem_cons.mp a with e | a
      · subst e; exact Or.inr (Or.inl rfl)
      · rcases ihp _ _ _ _ h1 x a with b | b
        · exact Or.inl b
        · exact Or.inr (Or.inr (Or.inl b))
    · exact Or.inr (Or.inr (Or.inr a))

/-! ## The measure of a cape -/

/-- The `&` leaves of a cape. -/
def amps : Cape → Nat
  | Cape.yes => 1
  | Cape.no => 0
  | Cape.cell h t => amps h + amps t

/-- The cells of a cape. -/
def cells : Cape → Nat
  | Cape.cell h t => cells h + cells t + 1
  | _ => 0

theorem amps_strip : ∀ h : Cape, amps (stripHeld h) = 0
  | Cape.yes => rfl
  | Cape.no => rfl
  | Cape.cell h t => by simp only [stripHeld, amps, amps_strip h, amps_strip t]

/-- A cape lies below another: fewer `&` leaves, or as many and fewer cells. -/
def CapeLt (a b : Cape) : Prop := amps a < amps b ∨ (amps a = amps b ∧ cells a < cells b)

/-- **`+cut-held` gives `old` back or a cape strictly below it.** -/
theorem cutHeld_drop (old h : Cape) : cutHeld old h = old ∨ CapeLt (cutHeld old h) old := by
  induction old generalizing h with
  | yes =>
    cases h with
    | yes => exact Or.inl rfl
    | no => exact Or.inr (Or.inl (by simp [cutHeld, stripHeld, amps]))
    | cell a b => exact Or.inr (Or.inl (by simp only [cutHeld, amps_strip, amps]; omega))
  | no => cases h <;> exact Or.inl (by simp [cutHeld])
  | cell oh ot ih1 ih2 =>
    cases h with
    | yes => exact Or.inl (by simp [cutHeld])
    | no =>
      refine Or.inr ?_
      unfold CapeLt
      simp only [cutHeld, amps, cells]
      omega
    | cell hh ht =>
      rcases ih1 hh with e1 | l1 <;> rcases ih2 ht with e2 | l2
      · exact Or.inl (by simp only [cutHeld, e1, e2])
      · refine Or.inr ?_
        unfold CapeLt at l2 ⊢
        simp only [cutHeld, amps, cells, e1]
        omega
      · refine Or.inr ?_
        unfold CapeLt at l1 ⊢
        simp only [cutHeld, amps, cells, e2]
        omega
      · refine Or.inr ?_
        unfold CapeLt at l1 l2 ⊢
        simp only [cutHeld, amps, cells]
        omega

/-! ## The measure of an entry: two capes -/

/-- The `&` leaves of the two capes of an entry. -/
def amps2 (e : Cape × Cape) : Nat := amps e.1 + amps e.2

/-- The cells of the two capes of an entry. -/
def cells2 (e : Cape × Cape) : Nat := cells e.1 + cells e.2

/-- An entry lies below another: fewer `&` leaves in all, or as many and fewer cells. -/
def PairLt (a b : Cape × Cape) : Prop := amps2 a < amps2 b ∨ (amps2 a = amps2 b ∧ cells2 a < cells2 b)

/-- **The cut of an entry by a site gives the entry back or one strictly below it**: each cape is cut by its
own, and neither goes up. -/
theorem cut2_drop (o : Cape × Cape) (h f : Cape) :
    (cutHeld o.1 h, cutHeld o.2 f) = o ∨ PairLt (cutHeld o.1 h, cutHeld o.2 f) o := by
  obtain ⟨o1, o2⟩ := o
  rcases cutHeld_drop o1 h with e1 | l1 <;> rcases cutHeld_drop o2 f with e2 | l2
  · exact Or.inl (by simp only [e1, e2])
  · refine Or.inr ?_
    unfold CapeLt at l2
    unfold PairLt amps2 cells2
    simp only [e1]
    omega
  · refine Or.inr ?_
    unfold CapeLt at l1
    unfold PairLt amps2 cells2
    simp only [e2]
    omega
  · refine Or.inr ?_
    unfold CapeLt at l1 l2
    unfold PairLt amps2 cells2
    simp only
    omega

/-! ## The measure of the map -/

/-- The bells of `U` with no entry. -/
def unheld (U : List Bell) (hel : M Bell (Cape × Cape)) : Nat := (U.filter fun c => (Treap.get hel c).isNone).length

/-- The `&` leaves of the entries of the bells of `U`. -/
def ampSum (U : List Bell) (hel : M Bell (Cape × Cape)) : Nat :=
  (U.map fun c => match Treap.get hel c with
    | some s => amps2 s
    | none => 0).sum

/-- The cells of the entries of the bells of `U`. -/
def cellSum (U : List Bell) (hel : M Bell (Cape × Cape)) : Nat :=
  (U.map fun c => match Treap.get hel c with
    | some s => cells2 s
    | none => 0).sum

/-- **The measure of the map of `+held-graph`.** -/
def m3 (U : List Bell) (hel : M Bell (Cape × Cape)) : Nat × Nat × Nat := (unheld U hel, ampSum U hel, cellSum U hel)

/-- The lexicographic order of the measure, as a disjunction. -/
def Lt3 (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

theorem lt3_trans {a b c : Nat × Nat × Nat} (h1 : Lt3 a b) (h2 : Lt3 b c) : Lt3 a c := by
  unfold Lt3 at *
  omega

theorem lt3_lex {a b : Nat × Nat × Nat} (h : Lt3 a b) : Bake.LexLt a b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold Lt3 at h
  simp only at h
  rcases h with h | ⟨e, h | ⟨e', h⟩⟩
  · exact Prod.Lex.left _ _ h
  · subst e; exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
  · subst e; subst e'; exact Prod.Lex.right _ (Prod.Lex.right _ h)

/-- **A new entry for one callee lowers the measure**: a bell of `U` that had no entry gets one, or its entry
goes to a cape below it. -/
theorem put_drop {U : List Bell} {hel : M Bell (Cape × Cape)} {c : Bell} {s : Cape × Cape} (hc : c ∈ U)
    (hcase : Treap.get hel c = none ∨ ∃ o, Treap.get hel c = some o ∧ PairLt s o) :
    Lt3 (m3 U (Treap.put hel c s)) (m3 U hel) := by
  have hget : ∀ c', Treap.get (Treap.put hel c s) c' = if c' = c then some s else Treap.get hel c' := by
    intro c'; rw [Treap.get_put]
  rcases hcase with hn | ⟨o, ho, hlt⟩
  · refine Or.inl ?_
    show unheld U (Treap.put hel c s) < unheld U hel
    unfold unheld
    refine Bake.filter_len_lt_of (fun c' _ h => ?_) hc (by simp [hn]) (by simp [hget])
    rw [hget] at h
    split at h
    · simp at h
    · exact h
  · have hu : unheld U (Treap.put hel c s) = unheld U hel := by
      unfold unheld
      congr 1
      refine List.filter_congr fun c' _ => ?_
      rw [hget]
      split
      · rename_i e; subst e; simp [ho]
      · rfl
    refine Or.inr ⟨hu, ?_⟩
    show ampSum U (Treap.put hel c s) < ampSum U hel ∨
      (ampSum U (Treap.put hel c s) = ampSum U hel ∧ cellSum U (Treap.put hel c s) < cellSum U hel)
    rcases hlt with ha | ⟨ha, hcl⟩
    · refine Or.inl ?_
      unfold ampSum
      refine Bake.sum_lt_of (fun c' _ => ?_) hc ?_
      · by_cases e : c' = c
        · subst e; simp only [hget, ite_true, ho]; omega
        · simp only [hget, ite_eq_right e]; exact Nat.le_refl _
      · simp only [hget, ite_true, ho]; exact ha
    · refine Or.inr ⟨?_, ?_⟩
      · unfold ampSum
        congr 1
        refine List.map_congr_left fun c' _ => ?_
        by_cases e : c' = c
        · subst e; simp only [hget, ite_true, ho]; exact ha
        · simp only [hget, ite_eq_right e]
      · unfold cellSum
        refine Bake.sum_lt_of (fun c' _ => ?_) hc ?_
        · by_cases e : c' = c
          · subst e; simp only [hget, ite_true, ho]; omega
          · simp only [hget, ite_eq_right e]; exact Nat.le_refl _
        · simp only [hget, ite_true, ho]; exact hcl

/-- **One site**: the gate of the `roll` leaves its state as it is, or lowers the measure of the map. -/
theorem heldStep_drop {U : List Bell} {root : Bell} (acc : List Bell × M Bell (Cape × Cape)) (s : Bell × Cape × Cape)
    (hs : s.1 = root ∨ s.1 ∈ U) :
    heldStep root acc s = acc ∨ Lt3 (m3 U (heldStep root acc s).2) (m3 U acc.2) := by
  by_cases hr : s.1 = root
  · exact Or.inl (by simp only [heldStep, ite_eq_left hr])
  · have hU := hs.resolve_left hr
    cases ho : Treap.get acc.2 s.1 with
    | none =>
      refine Or.inr ?_
      have e : heldStep root acc s = (s.1 :: acc.1, Treap.put acc.2 s.1 s.2) := by
        simp [heldStep, hr, ho]
      rw [e]
      exact put_drop hU (Or.inl ho)
    | some o =>
      by_cases he : (cutHeld o.1 s.2.1, cutHeld o.2 s.2.2) = o
      · exact Or.inl (by simp [heldStep, hr, ho, he])
      · refine Or.inr ?_
        have hl : PairLt (cutHeld o.1 s.2.1, cutHeld o.2 s.2.2) o := by
          rcases cut2_drop o s.2.1 s.2.2 with e' | l
          · exact absurd e' he
          · exact l
        have e : (heldStep root acc s).2 = Treap.put acc.2 s.1 (cutHeld o.1 s.2.1, cutHeld o.2 s.2.2) := by
          simp only [heldStep, ite_eq_right hr, ho, Option.some.injEq, ite_eq_right he]
          split <;> rfl
        rw [e]
        exact put_drop hU (Or.inr ⟨o, ho, hl⟩)

/-- **The sites of one function**: the `roll` leaves its state as it is, or lowers the measure of the map. -/
theorem heldFold_drop {U : List Bell} {root : Bell} : ∀ (sites : List (Bell × Cape × Cape))
    (acc : List Bell × M Bell (Cape × Cape)),
    (∀ s ∈ sites, s.1 = root ∨ s.1 ∈ U) →
    sites.foldl (heldStep root) acc = acc ∨ Lt3 (m3 U (sites.foldl (heldStep root) acc).2) (m3 U acc.2)
  | [], _, _ => Or.inl rfl
  | s :: l, acc, h => by
    simp only [List.foldl_cons]
    have h1 := heldStep_drop (U := U) (root := root) acc s (h s List.mem_cons_self)
    have h2 := heldFold_drop (U := U) (root := root) l (heldStep root acc s)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h2 with e2 | l2
    · rw [e2]; exact h1
    · refine Or.inr ?_
      rcases h1 with e1 | l1
      · rw [e1] at l2 ⊢; exact l2
      · exact lt3_trans l2 l1

/-! ## The queue -/

/-- **The queue of `+held-graph` returns**, from every queue and every map, when no nomm of `baked` has a `%10`
at the axis 0. -/
theorem heldLoop_halts (root : Bell) (baked : M Bell (Bake.VarEntry M))
    (hax : ∀ b e, Treap.get baked b = some e → Bake.NoAx0 e.nomm) :
    ∀ q hel, ∃ n hel', heldLoop root baked n q hel = some hel' := by
  let U : List Bell := (Treap.tap baked).flatMap fun e => siteBells e.2.nomm
  suffices H : ∀ (m : Nat × Nat × Nat) (k : Nat) (q : List Bell) (hel : M Bell (Cape × Cape)), m3 U hel = m → q.length = k →
      ∃ n hel', heldLoop root baked n q hel = some hel' from fun q hel => H _ _ q hel rfl rfl
  intro m
  induction m using Bake.lexLt_wf.induction with
  | _ m ihm =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro q hel hm hk
      cases q with
      | nil => exact ⟨1, hel, rfl⟩
      | cons i t =>
        have hlen : t.length < k := by rw [← hk]; simp
        cases hb : Treap.get baked i with
        | none =>
          obtain ⟨n, hel', h⟩ := ihk t.length hlen t hel hm rfl
          exact ⟨n + 1, hel', by simp only [heldLoop, hb]; exact h⟩
        | some ent =>
          obtain ⟨sites, hs⟩ := heftSites_some ent.nomm (hax i ent hb) (Treap.gut hel i (Cape.no, Cape.no)).1 Cape.no []
          have hmem : ∀ s ∈ sites, s.1 = root ∨ s.1 ∈ U := by
            intro s hs'
            refine Or.inr ?_
            rcases heftSites_mem _ _ _ _ _ hs s hs' with h | h
            · simp at h
            · exact List.mem_flatMap.mpr ⟨(i, ent), (Treap.mem_tap baked i ent).mpr hb, h⟩
          rcases heldFold_drop (U := U) (root := root) sites ([], hel) hmem with e | l
          · obtain ⟨n, hel', h⟩ := ihk t.length hlen (t ++ []) hel hm (by simp)
            refine ⟨n + 1, hel', ?_⟩
            simp only [heldLoop, hb, hs, Option.bind_some, e]
            exact h
          · obtain ⟨n, hel', h⟩ := ihm _ (hm ▸ lt3_lex l) _ (t ++ (sites.foldl (heldStep root) ([], hel)).1)
              (sites.foldl (heldStep root) ([], hel)).2 rfl rfl
            exact ⟨n + 1, hel', by simp only [heldLoop, hb, hs, Option.bind_some]; exact h⟩

/-- **`+held-graph` returns.** -/
theorem heldGraph_halts (root : Bell) (baked : M Bell (Bake.VarEntry M))
    (hax : ∀ b e, Treap.get baked b = some e → Bake.NoAx0 e.nomm) :
    ∃ n hel, heldGraph root baked n = some hel :=
  heldLoop_halts root baked hax _ _

/-- **The fuel of `+held-graph`**: a fuel at which it returns, when there is one (as `bakeFuel` for the worklist
of `+bake-graph`). -/
noncomputable def heldFuel (root : Bell) (baked : M Bell (Bake.VarEntry M)) : Nat := by
  classical
  exact if h : ∃ n hel, heldGraph root baked n = some hel then Classical.choose h else 0

theorem heldFuel_spec (root : Bell) (baked : M Bell (Bake.VarEntry M))
    (hax : ∀ b e, Treap.get baked b = some e → Bake.NoAx0 e.nomm) :
    ∃ hel, heldGraph root baked (heldFuel root baked) = some hel := by
  unfold heldFuel
  rw [dite_eq_left (heldGraph_halts root baked hax)]
  exact Classical.choose_spec (heldGraph_halts root baked hax)

end Held

end SkaModel
end Formalization
