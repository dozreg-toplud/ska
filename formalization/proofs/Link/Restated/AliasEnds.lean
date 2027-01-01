import proofs.Link.Restated.AliasBody

/-!
# `+alias`: the end of a block and its start on the restated function against the model

* **`aliasFinB_rel`**: the end.  From related `old`, `info-local`, `rev` the restated function's `aliasFinB` and the
  model's `aliasFin` crash together or return THE SAME end, related `rev` and the same `folded`.  The slack of `is-loob`
  is met twice: `%clq` reads `|(is-loob ?=([~ @] has-imm))` (`RegOf.clqTest`), `%brn` reads `is-loob` only
  where `has-imm` is `~` (`RegOf.isLoob`).  `+del:ju` against the model's `erase` needs the model's lists
  without duplicates (`RevNodup`, an invariant of the model's walk).
* **`aliasStartT_rel`**: the facts at the start, on THE SAME list of predecessors.  The join is `JoinLaw.rel`;
  the refinement after a one-predecessor `%brz` reads `is-loob` of the test register, the same on both sides
  by the `%brz` invariant of the model's walk (`BrzInv`, `brzInv_loob`).
* `aliasStartImmsT_rel`, `entryInfoT_rel`.
* **`aliasParsB_rel`**: the parameter loop on the same edges (`paramInfoT_rel`: `param-info`).

The order of the predecessors (the restated function reads `tap:in`, the model its list) is proved in the block
(`proofs/Link/Restated/AliasEq.lean`), by the permutation lemmas of `proofs/Sound/Optimizer/OptAliasPerm.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

variable {Map : Type → Type} [HoonMap Map] {M : Type → Type → Type} [Treap M] [TKey Nat] [TKey Noun]

/-! ## Options and lists -/

/-- `OptRel.bind` with the two equations. -/
theorem OptRel.bindE {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option δ} (h : OptRel R x y)
    (hf : ∀ a b, x = some a → y = some b → R a b → OptRel Q (f a) (g b)) : OptRel Q (x.bind f) (y.bind g) := by
  cases x <;> cases y <;> simp [OptRel] at h ⊢
  exact hf _ _ rfl rfl h

theorem OptRel.mapL {α β γ : Type} {R : α → β → Prop} {Q : γ → β → Prop} {x : Option α} {y : Option β}
    {f : α → γ} (h : OptRel R x y) (hf : ∀ a b, R a b → Q (f a) b) : OptRel Q (x.map f) y := by
  cases x <;> cases y <;> simp [OptRel] at h ⊢
  exact hf _ _ h

/-- Two lists related member by member. -/
def ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: l' => R a b ∧ ListRel R l l'
  | _, _ => False

theorem ListRel.length {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, ListRel R l l' →
    l.length = l'.length
  | [], [], _ => rfl
  | _ :: l, _ :: l', h => by
    have h2 : ListRel R l l' := (And.right h : ListRel R l l')
    simp [ListRel.length h2]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem mapM_rel {α β γ : Type} {R : α → β → Prop} {f : γ → Option α} {g : γ → Option β}
    (h : ∀ x, OptRel R (f x) (g x)) : ∀ l : List γ, OptRel (ListRel R) (l.mapM f) (l.mapM g)
  | [] => by simp [OptRel, ListRel]
  | x :: l => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    exact (h x).bind fun a b hab => (mapM_rel h l).bind fun as bs habs => And.intro hab habs

/-! ## The end -/

/-- The same end, related `rev`, the same `folded`. -/
def FinR (r : Termin × M Nat (M Nat Unit) × Bool) (r' : Termin × (Nat → List Nat) × Bool) : Prop :=
  r.1 = r'.1 ∧ JugOf r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2

theorem aliasFoldT_rel {rev : M Nat (M Nat Unit)} {rev' : Nat → List Nat} (h : JugOf rev rev')
    (hn : RevNodup rev') (o go cut : Nat) : FinR (aliasFoldT rev o go cut) (aliasFold rev' o go cut) := by
  unfold aliasFoldT aliasFold
  by_cases e : go = cut
  · rw [ite_eq_left e, ite_eq_left e]; exact ⟨rfl, h, rfl⟩
  · rw [ite_eq_right e, ite_eq_right e]; exact ⟨rfl, h.del hn cut o, rfl⟩

/-- **The end on the restated function against the model.** -/
theorem aliasFinB_rel {old : Map Nat} {old' : Nat → Nat} {loc : Map (InfoRegT M)} {loc' : AInfo}
    {rev : M Nat (M Nat Unit)} {rev' : Nat → List Nat} (ho : OldOf old old') (hl : InfoOf loc loc')
    (hr : JugOf rev rev') (hn : RevNodup rev') {f f' : Bool} (hf : f = f') (o : Nat) (fin : Termin) :
    OptRel FinR (aliasFinB old loc rev f o fin) (aliasFin old' loc' rev' f' o fin) := by
  subst hf
  cases fin with
  | clq s z o' =>
    simp only [aliasFinB, aliasFin, ho.fn]
    by_cases hc : z.args ≠ [] ∨ o'.args ≠ []
    · rw [ite_eq_left hc, ite_eq_left hc]; trivial
    · rw [ite_eq_right hc, ite_eq_right hc]
      refine OptRel.map (hl _) fun ic ic' hic => ?_
      rw [hic.cell, hic.cellImm, hic.clqTest]
      by_cases h1 : (ic'.isCell || ic'.cellImm) = true
      · rw [ite_eq_left h1, ite_eq_left h1]; exact aliasFoldT_rel hr hn _ _ _
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : (ic'.isLoob || ic'.atomImm) = true
        · rw [ite_eq_left h2, ite_eq_left h2]; exact aliasFoldT_rel hr hn _ _ _
        · rw [ite_eq_right h2, ite_eq_right h2]; exact ⟨rfl, hr, rfl⟩
  | eqq l r z o' =>
    simp only [aliasFinB, aliasFin, ho.fn]
    by_cases hc : z.args ≠ [] ∨ o'.args ≠ []
    · rw [ite_eq_left hc, ite_eq_left hc]; trivial
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases h1 : old' l ≠ old' r
      · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨rfl, hr, rfl⟩
      · rw [ite_eq_right h1, ite_eq_right h1]; exact aliasFoldT_rel hr hn _ _ _
  | brn s z o' =>
    simp only [aliasFinB, aliasFin, ho.fn]
    by_cases hc : z.args ≠ [] ∨ o'.args ≠ []
    · rw [ite_eq_left hc, ite_eq_left hc]; trivial
    · rw [ite_eq_right hc, ite_eq_right hc]
      refine OptRel.map (hl _) fun ic ic' hic => ?_
      rw [hic.hasImm]
      cases hi : ic'.hasImm with
      | none =>
        have hlb : ic'.loobImm = false := by unfold InfoReg.loobImm; rw [hi]
        rw [hic.isLoob hlb]
        by_cases h1 : ic'.isLoob = true
        · simp only [h1, ite_true]; exact ⟨rfl, hr, rfl⟩
        · simp only [h1]; exact ⟨rfl, hr, rfl⟩
      | some v =>
        rcases v with n | ⟨p, q⟩
        · rcases n with _ | _ | n
          · exact aliasFoldT_rel hr hn _ _ _
          · exact aliasFoldT_rel hr hn _ _ _
          · exact ⟨rfl, (hr.del hn _ _).del (revNodup_delJu hn _ _) _ _, rfl⟩
        · exact ⟨rfl, (hr.del hn _ _).del (revNodup_delJu hn _ _) _ _, rfl⟩
  | brz s z o' =>
    simp only [aliasFinB, aliasFin, ho.fn]
    by_cases hc : z.args ≠ [] ∨ o'.args ≠ []
    · rw [ite_eq_left hc, ite_eq_left hc]; trivial
    · rw [ite_eq_right hc, ite_eq_right hc]
      refine OptRel.map (hl _) fun ic ic' hic => ?_
      rw [hic.hasImm, hic.cell]
      cases ic'.hasImm with
      | some v =>
        by_cases hv : v = Noun.atom 0
        · dsimp only
          rw [decide_eq_true hv]; exact aliasFoldT_rel hr hn _ _ _
        · dsimp only
          rw [decide_eq_false hv]; exact aliasFoldT_rel hr hn _ _ _
      | none =>
        by_cases h1 : ic'.isCell = true
        · rw [ite_eq_left h1]; exact aliasFoldT_rel hr hn _ _ _
        · rw [ite_eq_right h1]; exact ⟨rfl, hr, rfl⟩
  | hop t =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | jmp a v =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | jmf a v n =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | jsp a s =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | jsf a s n =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | don s =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | dox v n =>
    simp only [aliasFinB, aliasFin, ho.fn]
    exact ⟨rfl, hr, rfl⟩
  | bom b => exact ⟨rfl, hr, rfl⟩
  | lti n s z o' => exact ⟨rfl, hr, rfl⟩

/-! ## The start of a block -/

/-- **The facts at the start of a block**, on the same list of predecessors. -/
theorem aliasStartT_rel {ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M)} (hji : JoinLaw ji)
    {info : Map (Map (InfoRegT M))} {g : AGen Map} (hi : MapFn InfoOf info g.info) (hb : BrzInv g) (o : Nat)
    (pre : List Nat) : OptRel InfoOf (aliasStartT ji info g.new o pre) (aliasStart g o pre) := by
  cases pre with
  | nil => simp only [aliasStartT, aliasStart]; trivial
  | cons p t =>
    simp only [aliasStartT, aliasStart]
    refine OptRel.bindE (hi p) fun i0 i0' _ hgi h0 => ?_
    cases t with
    | cons q t' =>
      refine OptRel.bind (foldlM_rel (fun a b x hab => OptRel.map (hi x) fun i1 i1' h1 => hji.rel hab h1)
        (q :: t') i0 i0' h0) fun inf inf' hinf => ?_
      rw [ite_eq_left (List.cons_ne_nil _ _), ite_eq_left (List.cons_ne_nil _ _)]
      exact hinf
    | nil =>
      simp only [List.foldlM_nil, Option.pure_def, Option.bind_some, ne_eq, not_true_eq_false, ite_false]
      cases hpb : HoonMap.get g.new p with
      | none => trivial
      | some pb =>
        simp only [Option.bind_some]
        cases hfin : pb.fin with
        | brn s z o' =>
          dsimp only
          by_cases c1 : z.there = o ∧ o'.there ≠ o
          · rw [ite_eq_left c1, ite_eq_left c1]
            exact InfoOf.jab h0 s fun x y hxy => hxy.setImm 0 (Or.inl rfl)
          · rw [ite_eq_right c1, ite_eq_right c1]
            by_cases c2 : o'.there = o ∧ z.there ≠ o
            · rw [ite_eq_left c2, ite_eq_left c2]
              exact InfoOf.jab h0 s fun x y hxy => hxy.setImm 1 (Or.inr rfl)
            · rw [ite_eq_right c2, ite_eq_right c2]
              by_cases c3 : z.there = o'.there ∧ z.there = o
              · rw [ite_eq_left c3, ite_eq_left c3]
                exact InfoOf.jab h0 s fun x y hxy => hxy.setIsLoob
              · rw [ite_eq_right c3, ite_eq_right c3]; trivial
        | brz s z o' =>
          dsimp only
          by_cases c1 : z.there = o ∧ o'.there ≠ o
          · rw [ite_eq_left c1, ite_eq_left c1]
            exact InfoOf.jab h0 s fun x y hxy => hxy.setImm 0 (Or.inl rfl)
          · rw [ite_eq_right c1, ite_eq_right c1]
            by_cases c2 : o'.there = o ∧ z.there ≠ o
            · rw [ite_eq_left c2, ite_eq_left c2]
              obtain ⟨si0, hs0, hl0⟩ := brzInv_loob hb hpb hfin hgi
              refine OptRel.bindE (h0 s) fun si si' _ hsi' hsi => ?_
              have e : si' = si0 := by rw [hs0] at hsi'; exact (Option.some.inj hsi').symm
              subst e
              rw [hsi.isLoob hl0]
              by_cases c3 : si'.isLoob = true
              · rw [ite_eq_left c3, ite_eq_left c3]
                exact InfoOf.jab h0 s fun x y hxy => hxy.setImm 1 (Or.inr rfl)
              · rw [ite_eq_right c3, ite_eq_right c3]; exact h0
            · rw [ite_eq_right c2, ite_eq_right c2]; exact h0
        | clq s z o' =>
          dsimp only
          by_cases c1 : z.there = o ∧ o'.there ≠ o
          · rw [ite_eq_left c1, ite_eq_left c1]
            exact InfoOf.jab h0 s fun x y hxy => hxy.setIsCell
          · rw [ite_eq_right c1, ite_eq_right c1]
            by_cases c2 : o'.there = o
            · rw [ite_eq_left c2, ite_eq_left c2]; exact h0
            · rw [ite_eq_right c2, ite_eq_right c2]; trivial
        | eqq l r z o' => exact h0
        | hop t => exact h0
        | jmp a v => exact h0
        | jmf a v n => exact h0
        | jsp a s => exact h0
        | jsf a s n => exact h0
        | don s => exact h0
        | dox v n => exact h0
        | bom b => exact h0
        | lti n s z o' => exact h0

/-- **The immediates at the start of a block**, on the same list of predecessors. -/
theorem aliasStartImmsT_rel {jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit)}
    (hjm : JoinImmsLaw jm) {imms : Map (M Noun (M Nat Unit))} {g : AGen Map} (hi : MapFn JugOf imms g.imms)
    (pre : List Nat) : OptRel JugOf (aliasStartImmsT jm imms pre) (aliasStartImms g pre) := by
  cases pre with
  | nil => exact JugOf.empty
  | cons p t =>
    simp only [aliasStartImmsT, aliasStartImms]
    exact OptRel.bind (hi p) fun m0 m0' h0 =>
      foldlM_rel (fun a b x hab => OptRel.map (hi x) fun m1 m1' h1 => hjm.rel hab h1) t m0 m0' h0

theorem get_entryFold (k : Nat) : ∀ (L : List Nat) (a : Map (InfoRegT M)),
    HoonMap.get (L.foldl (fun m r => HoonMap.put m r InfoRegT.bunt) a) k
      = if k ∈ L then some InfoRegT.bunt else HoonMap.get a k
  | [], a => by simp
  | x :: L, a => by
    rw [List.foldl_cons, get_entryFold k L, HoonMap.get_put]
    by_cases e : k = x
    · subst e; simp
    · by_cases m : k ∈ L <;> simp [e, m]

/-- The facts of the entry block. -/
theorem entryInfoT_rel (nargs : Nat) : InfoOf (entryInfoT nargs : Map (InfoRegT M)) (entryInfo nargs) := by
  intro k
  unfold entryInfoT entryInfo
  rw [get_entryFold, HoonMap.get_empty]
  by_cases h : k < nargs
  · rw [ite_eq_left (List.mem_range.2 h), ite_eq_left h]; exact RegOf.bunt
  · rw [ite_eq_right (fun c => h (List.mem_range.1 c)), ite_eq_right h]; trivial

/-! ## The parameter loop -/

theorem aliasInT_rel {info : Map (Map (InfoRegT M))} {g : AGen Map} (hi : MapFn InfoOf info g.info)
    (e : Nat × List (Option Nat)) : OptRel (OptRel RegOf) (aliasInT info e) (aliasIn g e) := by
  obtain ⟨p, l⟩ := e
  rcases l with _ | ⟨(_ | u), l⟩
  · simp [aliasInT, aliasIn, OptRel]
  · simp [aliasInT, aliasIn, OptRel]
  · simp only [aliasInT, aliasIn]
    exact OptRel.map (Q := OptRel RegOf) (OptRel.bind (hi p) fun ip ip' hip => hip u) fun x y hxy => hxy

theorem filterMap_rel : ∀ {ins : List (Option (InfoRegT M))} {ins' : List (Option InfoReg)},
    ListRel (OptRel RegOf) ins ins' → ListRel RegOf (ins.filterMap id) (ins'.filterMap id)
  | [], [], _ => trivial
  | none :: l, none :: l', h => by
    have h2 : ListRel (OptRel RegOf) l l' := (And.right h : _)
    simpa using filterMap_rel h2
  | some a :: l, some b :: l', h => by
    have h1 : RegOf a b := (And.left h : _)
    have h2 : ListRel (OptRel RegOf) l l' := (And.right h : _)
    have ih := filterMap_rel h2
    simp only [List.filterMap_cons, id]
    exact And.intro h1 ih
  | none :: l, some b :: l', h => False.elim (And.left h : _)
  | some a :: l, none :: l', h => False.elim (And.left h : _)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem foldl_join_rel : ∀ {t : List (InfoRegT M)} {t' : List InfoReg}, ListRel RegOf t t' →
    ∀ {x : InfoRegT M} {x' : InfoReg}, RegOf x x' →
      RegOf (t.foldl (fun b a => joinRegT a b) x) (t'.foldl (fun b a => joinReg a b) x')
  | [], [], _, _, _, h => h
  | a :: t, a' :: t', h, _, _, hx =>
    foldl_join_rel (And.right h : ListRel RegOf t t') (RegOf.join (And.left h : RegOf a a') hx)
  | [], _ :: _, h, _, _, _ => False.elim h
  | _ :: _, [], h, _, _, _ => False.elim h

/-- **`param-info`** on the restated function against the model's. -/
theorem paramInfoT_rel {ins : List (Option (InfoRegT M))} {ins' : List (Option InfoReg)}
    (h : ListRel (OptRel RegOf) ins ins') : RegOf (paramInfoT ins) (paramInfo ins') := by
  have hf := filterMap_rel h
  have hl := ListRel.length h
  have hfl := ListRel.length hf
  unfold paramInfoT paramInfo
  generalize List.filterMap id ins = F at hf hfl ⊢
  generalize List.filterMap id ins' = F' at hf hfl ⊢
  rcases F with _ | ⟨x, t⟩ <;> rcases F' with _ | ⟨x', t'⟩
  · exact RegOf.bunt
  · exact False.elim hf
  · exact False.elim hf
  · dsimp only
    have hj : RegOf (t.foldl (fun b a => joinRegT a b) x) (t'.foldl (fun b a => joinReg a b) x') :=
      foldl_join_rel (And.right hf : ListRel RegOf t t') (And.left hf : RegOf x x')
    by_cases c : (x :: t).length = ins.length
    · have c' : (x' :: t').length = ins'.length := by rw [← hfl, c, hl]
      rw [ite_eq_left c, ite_eq_left c']; exact hj
    · have c' : ¬ (x' :: t').length = ins'.length := fun c' => c (by rw [hfl, c', hl])
      rw [ite_eq_right c, ite_eq_right c']
      exact ⟨hj.cell, hj.loob, NSetOf.empty, NSetOf.empty, rfl, rfl, rfl, hj.hasImm⟩

/-- **The parameter loop** on the same edges: the parameters as they are, and related facts. -/
theorem aliasParsB_rel {info : Map (Map (InfoRegT M))} {g : AGen Map} (hi : MapFn InfoOf info g.info) :
    ∀ (ps out : List Nat) (edges : List (Nat × List (Option Nat))) {loc : Map (InfoRegT M)} {loc' : AInfo},
      InfoOf loc loc' →
      OptRel (fun (r : List Nat × Map (InfoRegT M)) (l' : AInfo) => r.1 = out.reverse ++ ps ∧ InfoOf r.2 l')
        (aliasParsB info out ps edges loc) (aliasPars g ps edges loc')
  | [], out, edges, loc, loc', h => by
    simp only [aliasParsB, aliasPars]
    exact ⟨by simp, h⟩
  | x :: ps, out, edges, loc, loc', h => by
    simp only [aliasParsB, aliasPars]
    refine OptRel.bind (mapM_rel (aliasInT_rel hi) edges) fun ins ins' hins => ?_
    have ih := aliasParsB_rel hi ps (x :: out) (edges.map fun e => (e.1, e.2.tail))
      (MapFn.put h x (paramInfoT_rel hins))
    refine ih.mono fun r l' hr => ⟨?_, hr.2⟩
    rw [hr.1]; simp

end Link
end Formalization
