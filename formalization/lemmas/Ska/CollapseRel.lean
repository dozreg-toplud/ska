import lemmas.Ska.ShapeDone
import lemmas.Compiler.CompNoNN
import lemmas.Ska.ShapeColAlgN
import lemmas.Ska.CompFlatCopy

/-! # The relation between the lazy need of `+run` and the `laze` of `+run-shape` (track M3)

`CollapseAgree` (`Ska/ShapeDone.lean`) asks `+shape-collapse` of the lazy need of `runLCS2` to be
`+laze-collapse` of the `laze` of `runShape`.  The two traversals build the same tree once the
registers are erased, but they name its forks and bonds differently: `+run` by the lazy BLOCK
(`@uwoo`, from `bo-gen`), `+run-shape` by an IDENTIFIER (`@uxid`, from `id-gen`), and `+copy-lazy` /
`+laze-copy` MERGE the forks and bonds of two needs that carry the same name.  So the relation
carries a correspondence `ρ` of blocks and identifiers:

**`LzRel ρ a b`**: at every node the sure need of `b` is the shape of the sure need of `a`
(`needToOrd`), the looks are the same set, the forks and the bonds correspond one by one with
`ρ block identifier`, and the sure need of `a` has no cell and no `%both` of two `%none`
(`Compiler.NN`: without it `+copy-need-make-ops` and `+uni-need-ord` differ, see `copyNeed_ord`).

Here: the relation, its list form (`fkRel_iff`, `bdRel_iff` over `Forall2`), monotonicity in
`ρ`, and what does not read the names: `+lazy-to-inter1` (`l2i_rel`, so the two collapses agree:
`shapeCol_rel`), `+none-equivalent`, `+lazy-empty`, `+lazy-prune`, `+lazy-size` of `+soft-less` (`size_rel`,
`lazyBig_rel`: a block that `ρ` names is soft exactly when its identifier is). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S]

/-! ## The monads -/

/-- A bind of `StateT σ Option` that answers. -/
theorem st_bind {σ α β : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  simp only [bind, StateT.bind] at h
  cases e : x s with
  | none => rw [e] at h; cases h
  | some p => obtain ⟨a, s'⟩ := p; rw [e] at h; exact ⟨a, s', rfl, h⟩

/-- A `pure` of `StateT σ Option` that answers. -/
theorem st_pure {σ α : Type} {a : α} {s : σ} {r : α × σ} (h : (pure a : StateT σ Option α) s = some r) :
    r = (a, s) := by
  simp only [pure, StateT.pure, Option.some.injEq] at h
  exact h.symm

/-! ## Lists related one by one -/

theorem forall2_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) : ∀ {l : List α} {l' : List β}, Forall2 R l l' →
    Forall2 R (l.filter p) (l'.filter q)
  | _, _, Forall2.nil => Forall2.nil
  | _, _, Forall2.cons (a := a) (b := b) h t => by
    simp only [List.filter_cons, ← hpq a b h]
    cases p a
    · exact forall2_filter hpq t
    · exact Forall2.cons h (forall2_filter hpq t)

theorem forall2_append {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β} {m : List α} {m' : List β},
    Forall2 R l l' → Forall2 R m m' → Forall2 R (l ++ m) (l' ++ m')
  | _, _, _, _, Forall2.nil, hm => hm
  | _, _, _, _, Forall2.cons h t, hm => Forall2.cons h (forall2_append t hm)

theorem forall2_isEmpty {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : Forall2 R l l') :
    l.isEmpty = l'.isEmpty := by
  cases h <;> rfl

theorem forall2_any {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) : ∀ {l : List α} {l' : List β}, Forall2 R l l' → l.any p = l'.any q
  | _, _, Forall2.nil => rfl
  | _, _, Forall2.cons (a := a) (b := b) h t => by
    simp only [List.any_cons, hpq a b h, forall2_any hpq t]

theorem forall2_mono {α β : Type} {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {l : List α} {l' : List β}, Forall2 R l l' → Forall2 R' l l'
  | _, _, Forall2.nil => Forall2.nil
  | _, _, Forall2.cons h t => Forall2.cons (hR _ _ h) (forall2_mono hR t)

theorem forall2_map {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → γ} {g : β → δ}
    (hfg : ∀ a b, R a b → R' (f a) (g b)) : ∀ {l : List α} {l' : List β}, Forall2 R l l' →
    Forall2 R' (l.map f) (l'.map g)
  | _, _, Forall2.nil => Forall2.nil
  | _, _, Forall2.cons h t => Forall2.cons (hfg _ _ h) (forall2_map hfg t)

/-- The last entries of two related lists are related. -/
theorem forall2_getLast {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Forall2 R l l' →
    (l.getLast? = Option.none ∧ l'.getLast? = Option.none) ∨
      ∃ a b, l.getLast? = some a ∧ l'.getLast? = some b ∧ R a b
  | _, _, Forall2.nil => Or.inl ⟨rfl, rfl⟩
  | _, _, Forall2.cons (a := a) (b := b) (as := l) (bs := l') h t => by
    rcases forall2_getLast t with ⟨e1, e2⟩ | ⟨x, y, e1, e2, hxy⟩
    · rw [List.getLast?_eq_none_iff] at e1 e2
      subst e1; subst e2
      exact Or.inr ⟨a, b, rfl, rfl, h⟩
    · refine Or.inr ⟨x, y, ?_, ?_, hxy⟩
      · cases l with
        | nil => cases e1
        | cons c r => rw [List.getLast?_cons_cons]; exact e1
      · cases l' with
        | nil => cases e2
        | cons c r => rw [List.getLast?_cons_cons]; exact e2

/-! ## The relation -/

mutual
/-- **The relation**: the `laze` is the lazy need with its registers erased, its forks and bonds
named through `ρ`. -/
def LzRel (ρ : Nat → Nat → Prop) : Lazy S → Laze S → Prop
  | Lazy.mk s f b, l =>
    NN s.ned ∧ l.sure.ned = needToOrd s.ned ∧ l.sure.lok = s.lok ∧ FkRel ρ f l.fork ∧ BdRel ρ b l.bond
/-- Its forks. -/
def FkRel (ρ : Nat → Nat → Prop) :
    List ((Nat × Lazy S) × (Nat × Lazy S)) → List ((Nat × Laze S) × (Nat × Laze S)) → Prop
  | [], f' => f' = []
  | ((oy, y), (on, n)) :: r, f' => ∃ iy y' jn n' r', f' = ((iy, y'), (jn, n')) :: r' ∧
      ρ oy iy ∧ ρ on jn ∧ LzRel ρ y y' ∧ LzRel ρ n n' ∧ FkRel ρ r r'
/-- Its bonds. -/
def BdRel (ρ : Nat → Nat → Prop) : List (Nat × Lazy S) → List (Nat × Laze S) → Prop
  | [], b' => b' = []
  | (o, l) :: r, b' => ∃ i l' r', b' = (i, l') :: r' ∧ ρ o i ∧ LzRel ρ l l' ∧ BdRel ρ r r'
end

/-- Two forks correspond. -/
def FkE (ρ : Nat → Nat → Prop) (e : (Nat × Lazy S) × (Nat × Lazy S)) (e' : (Nat × Laze S) × (Nat × Laze S)) : Prop :=
  ρ e.1.1 e'.1.1 ∧ ρ e.2.1 e'.2.1 ∧ LzRel ρ e.1.2 e'.1.2 ∧ LzRel ρ e.2.2 e'.2.2

/-- Two bonds correspond. -/
def BdE (ρ : Nat → Nat → Prop) (e : Nat × Lazy S) (e' : Nat × Laze S) : Prop := ρ e.1 e'.1 ∧ LzRel ρ e.2 e'.2

theorem lzRel_mk {ρ : Nat → Nat → Prop} {s : Sure S} {f b} {s' : SureO S} {f' b'} :
    LzRel ρ (Lazy.mk s f b) (Laze.mk s' f' b') ↔
      NN s.ned ∧ s'.ned = needToOrd s.ned ∧ s'.lok = s.lok ∧ FkRel ρ f f' ∧ BdRel ρ b b' := by
  simp only [LzRel, Laze.sure, Laze.fork, Laze.bond]

theorem fkRel_iff {ρ : Nat → Nat → Prop} : ∀ {f : List ((Nat × Lazy S) × (Nat × Lazy S))}
    {f' : List ((Nat × Laze S) × (Nat × Laze S))}, FkRel ρ f f' ↔ Forall2 (FkE ρ) f f'
  | [], f' => by
    simp only [FkRel]
    exact ⟨fun h => h ▸ Forall2.nil, fun h => by cases h; rfl⟩
  | ((oy, y), (on, n)) :: r, f' => by
    simp only [FkRel]
    constructor
    · rintro ⟨iy, y', jn, n', r', rfl, h1, h2, hy, hn, hr⟩
      exact Forall2.cons ⟨h1, h2, hy, hn⟩ (fkRel_iff.1 hr)
    · intro h
      cases h with
      | cons h t =>
        rename_i e' r'
        obtain ⟨⟨iy, y'⟩, ⟨jn, n'⟩⟩ := e'
        exact ⟨iy, y', jn, n', r', rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, fkRel_iff.2 t⟩

theorem bdRel_iff {ρ : Nat → Nat → Prop} : ∀ {b : List (Nat × Lazy S)} {b' : List (Nat × Laze S)},
    BdRel ρ b b' ↔ Forall2 (BdE ρ) b b'
  | [], b' => by
    simp only [BdRel]
    exact ⟨fun h => h ▸ Forall2.nil, fun h => by cases h; rfl⟩
  | (o, l) :: r, b' => by
    simp only [BdRel]
    constructor
    · rintro ⟨i, l', r', rfl, h1, hl, hr⟩
      exact Forall2.cons ⟨h1, hl⟩ (bdRel_iff.1 hr)
    · intro h
      cases h with
      | cons h t =>
        rename_i e' r'
        obtain ⟨i, l'⟩ := e'
        exact ⟨i, l', r', rfl, h.1, h.2, bdRel_iff.2 t⟩

mutual
/-- The relation grows with the correspondence. -/
theorem LzRel.mono {ρ ρ' : Nat → Nat → Prop} (hρ : ∀ o i, ρ o i → ρ' o i) :
    ∀ (a : Lazy S) (b : Laze S), LzRel ρ a b → LzRel ρ' a b
  | Lazy.mk s f b, l, h => by
    simp only [LzRel] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, FkRel.mono hρ f _ h.2.2.2.1, BdRel.mono hρ b _ h.2.2.2.2⟩
theorem FkRel.mono {ρ ρ' : Nat → Nat → Prop} (hρ : ∀ o i, ρ o i → ρ' o i) :
    ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S))) (f' : List ((Nat × Laze S) × (Nat × Laze S))),
      FkRel ρ f f' → FkRel ρ' f f'
  | [], f', h => by simp only [FkRel] at h ⊢; exact h
  | ((oy, y), (on, n)) :: r, f', h => by
    simp only [FkRel] at h ⊢
    obtain ⟨iy, y', jn, n', r', rfl, h1, h2, hy, hn, hr⟩ := h
    exact ⟨iy, y', jn, n', r', rfl, hρ _ _ h1, hρ _ _ h2, LzRel.mono hρ y y' hy, LzRel.mono hρ n n' hn,
      FkRel.mono hρ r r' hr⟩
theorem BdRel.mono {ρ ρ' : Nat → Nat → Prop} (hρ : ∀ o i, ρ o i → ρ' o i) :
    ∀ (b : List (Nat × Lazy S)) (b' : List (Nat × Laze S)), BdRel ρ b b' → BdRel ρ' b b'
  | [], b', h => by simp only [BdRel] at h ⊢; exact h
  | (o, l) :: r, b', h => by
    simp only [BdRel] at h ⊢
    obtain ⟨i, l', r', rfl, h1, hl, hr⟩ := h
    exact ⟨i, l', r', rfl, hρ _ _ h1, LzRel.mono hρ l l' hl, BdRel.mono hρ r r' hr⟩
end

/-! ## `+lazy-to-inter1` does not read the names -/

mutual
/-- **`+laze-to-inter1` of the `laze` is `+lazy-to-inter1` of the lazy need.** -/
theorem l2i_rel {ρ : Nat → Nat → Prop} : ∀ (a : Lazy S) (b : Laze S), LzRel ρ a b → lazeToI1 b = l2i a
  | Lazy.mk s f b, Laze.mk s' f' b', h => by
    obtain ⟨-, e1, e2, hf, hb⟩ := lzRel_mk.1 h
    simp only [lazeToI1, l2i, e1, e2, l2iF_rel f f' hf, l2iB_rel b b' hb]
theorem l2iF_rel {ρ : Nat → Nat → Prop} : ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S)))
    (f' : List ((Nat × Laze S) × (Nat × Laze S))), FkRel ρ f f' → lazeToI1F f' = l2iForks f
  | [], f', h => by simp only [FkRel] at h; subst h; rfl
  | ((oy, y), (on, n)) :: r, f', h => by
    simp only [FkRel] at h
    obtain ⟨iy, y', jn, n', r', rfl, -, -, hy, hn, hr⟩ := h
    simp only [lazeToI1F, l2iForks, l2i_rel y y' hy, l2i_rel n n' hn, l2iF_rel r r' hr]
theorem l2iB_rel {ρ : Nat → Nat → Prop} : ∀ (b : List (Nat × Lazy S)) (b' : List (Nat × Laze S)),
    BdRel ρ b b' → ∀ ned lok fk, lazeToI1B b' ned lok fk = l2iBonds b ned lok fk
  | [], b', h => by simp only [BdRel] at h; subst h; intro ned lok fk; rfl
  | (o, l) :: r, b', h => by
    simp only [BdRel] at h
    obtain ⟨i, l', r', rfl, -, hl, hr⟩ := h
    intro ned lok fk
    simp only [lazeToI1B, l2iBonds, l2i_rel l l' hl, l2iB_rel r r' hr]
end

/-- **The two collapses agree on related needs.** -/
theorem shapeCol_rel {ρ : Nat → Nat → Prop} {a : Lazy S} {b : Laze S} (h : LzRel ρ a b) (fuel : Nat) (less : Cape) :
    shapeCol fuel a less = lazeCollapse fuel b less := by
  simp only [shapeCol, lazeCollapse, l2i_rel a b h]

/-! ## The tests that do not read the names -/

mutual
/-- `+none-equivalent` is `+laze-none-equivalent`. -/
theorem noneEq_rel {ρ : Nat → Nat → Prop} : ∀ (a : Lazy S) (b : Laze S), LzRel ρ a b →
    Lazy.noneEquivalentL a = noneEq b
  | Lazy.mk s f b, Laze.mk s' f' b', h => by
    obtain ⟨-, e1, e2, hf, hb⟩ := lzRel_mk.1 h
    simp only [Lazy.noneEquivalentL, noneEq, e1, e2, noneEqF_rel f f' hf, noneEqB_rel b b' hb, needToOrd_eq_none]
theorem noneEqF_rel {ρ : Nat → Nat → Prop} : ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S)))
    (f' : List ((Nat × Laze S) × (Nat × Laze S))), FkRel ρ f f' → Lazy.noneForks f = noneEqF f'
  | [], f', h => by simp only [FkRel] at h; subst h; rfl
  | ((oy, y), (on, n)) :: r, f', h => by
    simp only [FkRel] at h
    obtain ⟨iy, y', jn, n', r', rfl, -, -, hy, hn, hr⟩ := h
    simp only [Lazy.noneForks, noneEqF, noneEq_rel y y' hy, noneEq_rel n n' hn, noneEqF_rel r r' hr]
theorem noneEqB_rel {ρ : Nat → Nat → Prop} : ∀ (b : List (Nat × Lazy S)) (b' : List (Nat × Laze S)),
    BdRel ρ b b' → Lazy.noneBonds b = noneEqB b'
  | [], b', h => by simp only [BdRel] at h; subst h; rfl
  | (o, l) :: r, b', h => by
    simp only [BdRel] at h
    obtain ⟨i, l', r', rfl, -, hl, hr⟩ := h
    simp only [Lazy.noneBonds, noneEqB, noneEq_rel l l' hl, noneEqB_rel r r' hr]
end

/-- `+soft-less` on a node: the forks and the bonds (the test `=(~ fork) & =(~ bond)` of line 5020
changes nothing). -/
theorem softLess_mk (sf : Nat → Bool) (s : Sure S) (f : List ((Nat × Lazy S) × (Nat × Lazy S)))
    (b : List (Nat × Lazy S)) :
    Lazy.softLess sf (Lazy.mk s f b) = Lazy.mk s (Lazy.softForks sf f) (Lazy.softBonds sf b) := by
  unfold Lazy.softLess
  split
  · rename_i h
    cases f with
    | nil =>
      cases b with
      | nil => simp only [Lazy.softForks, Lazy.softBonds]
      | cons _ _ => simp at h
    | cons _ _ => simp at h
  · rfl

mutual
/-- **`+lazy-size` of `+soft-less` is the count of `+laze-big`**, where a block that `ρ` names is in
`soft.gen` (`sf`) exactly when its identifier is in `sofs` (`so`). -/
theorem size_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i) :
    ∀ (a : Lazy S) (b : Laze S), LzRel ρ a b → ∀ c, Lazy.lazySizeGo c (Lazy.softLess sf a) = cntGo so c b
  | Lazy.mk s f bd, Laze.mk s' f' b', h, c => by
    obtain ⟨-, -, -, hf, hb⟩ := lzRel_mk.1 h
    rw [softLess_mk]
    simp only [Lazy.lazySizeGo, cntGo]
    split
    · rfl
    · rw [sizeF_rel hss f f' hf, sizeB_rel hss bd b' hb]
theorem sizeF_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i) :
    ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S))) (f' : List ((Nat × Laze S) × (Nat × Laze S))), FkRel ρ f f' →
      ∀ c, Lazy.sizeForks c (Lazy.softForks sf f) = cntF so c f'
  | [], f', h, c => by simp only [FkRel] at h; subst h; rfl
  | ((oy, y), (on, n)) :: r, f', h, c => by
    simp only [FkRel] at h
    obtain ⟨iy, y', jn, n', r', rfl, -, -, hy, hn, hr⟩ := h
    simp only [Lazy.softForks, Lazy.sizeForks, cntF, size_rel hss y y' hy, size_rel hss n n' hn, sizeF_rel hss r r' hr]
theorem sizeB_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i) :
    ∀ (b : List (Nat × Lazy S)) (b' : List (Nat × Laze S)), BdRel ρ b b' →
      ∀ c, Lazy.sizeBonds c (Lazy.softBonds sf b) = cntB so c b'
  | [], b', h, c => by simp only [BdRel] at h; subst h; rfl
  | (o, l) :: r, b', h, c => by
    simp only [BdRel] at h
    obtain ⟨i, l', r', rfl, h1, hl, hr⟩ := h
    simp only [Lazy.softBonds, cntB, ← hss o i h1]
    split
    · exact sizeB_rel hss r r' hr c
    · simp only [Lazy.sizeBonds, size_rel hss l l' hl, sizeB_rel hss r r' hr]
end

/-- **`+lazy-big` of `+soft-less` is `+laze-big`**, where a block that `ρ` names is soft exactly
when its identifier is. -/
theorem lazyBig_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i) {a : Lazy S}
    {b : Laze S} (h : LzRel ρ a b) : Lazy.lazyBig (Lazy.softLess sf a) = lazeBig so b := by
  simp only [Lazy.lazyBig, Lazy.lazySize, lazeBig, size_rel hss a b h]

theorem fkRel_isEmpty {ρ : Nat → Nat → Prop} {f : List ((Nat × Lazy S) × (Nat × Lazy S))}
    {f' : List ((Nat × Laze S) × (Nat × Laze S))} (h : FkRel ρ f f') : f.isEmpty = f'.isEmpty :=
  forall2_isEmpty (fkRel_iff.1 h)

theorem bdRel_isEmpty {ρ : Nat → Nat → Prop} {b : List (Nat × Lazy S)} {b' : List (Nat × Laze S)}
    (h : BdRel ρ b b') : b.isEmpty = b'.isEmpty :=
  forall2_isEmpty (bdRel_iff.1 h)

/-- `+lazy-empty` is `+laze-empty`. -/
theorem lazyEmpty_rel {ρ : Nat → Nat → Prop} {a : Lazy S} {b : Laze S} (h : LzRel ρ a b) :
    Lazy.lazyEmpty a = lazeEmpty b := by
  cases a with
  | mk s f bd =>
    cases b with
    | mk s' f' b' =>
      obtain ⟨-, e1, e2, hf, hb⟩ := lzRel_mk.1 h
      simp only [Lazy.lazyEmpty, lazeEmpty, Lazy.sure_mk, Lazy.fork_mk, Lazy.bond_mk, Laze.sure, Laze.fork, Laze.bond,
        e2, fkRel_isEmpty hf, bdRel_isEmpty hb]
      congr 3
      exact decide_eq_decide.2 ⟨fun h0 => e1.trans (needToOrd_eq_none.2 h0), fun h0 => needToOrd_eq_none.1 (e1.symm.trans h0)⟩

/-- `+lazy-prune` and `+laze-prune` keep the relation. -/
theorem lazyPrune_rel {ρ : Nat → Nat → Prop} {a : Lazy S} {b : Laze S} (h : LzRel ρ a b) :
    LzRel ρ (Lazy.lazyPrune a) (lazePrune b) := by
  cases a with
  | mk s f bd =>
    cases b with
    | mk s' f' b' =>
      obtain ⟨hn, e1, e2, hf, hb⟩ := lzRel_mk.1 h
      simp only [Lazy.lazyPrune, lazePrune, Lazy.sure_mk, Lazy.fork_mk, Lazy.bond_mk]
      refine lzRel_mk.2 ⟨hn, e1, e2, fkRel_iff.2 (forall2_filter ?_ (fkRel_iff.1 hf)),
        bdRel_iff.2 (forall2_filter ?_ (bdRel_iff.1 hb))⟩
      · intro e e' he
        rw [lazyEmpty_rel he.2.2.1, lazyEmpty_rel he.2.2.2]
      · intro e e' he
        rw [lazyEmpty_rel he.2]

/-! ## The tests of `%6` under `%next` that do not read the names (track M4) -/

mutual
/-- `+this-only` is `+laze-this-only`. -/
theorem thisOnly_rel {ρ : Nat → Nat → Prop} : ∀ (a : Lazy S) (b : Laze S), LzRel ρ a b → thisOnly a = thisOnlyS b
  | Lazy.mk ⟨ned, lok⟩ f bd, Laze.mk ⟨ned', lok'⟩ f' b', h => by
    obtain ⟨-, e1, e2, hf, hb⟩ := lzRel_mk.1 h
    have e1' : ned' = needToOrd ned := e1
    have e2' : lok' = lok := e2
    subst e1'
    subst e2'
    cases ned <;> simp only [thisOnly, thisOnlyS, needToOrd, thisOnlyF_rel f f' hf, thisOnlyB_rel bd b' hb]
theorem thisOnlyF_rel {ρ : Nat → Nat → Prop} : ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S)))
    (f' : List ((Nat × Laze S) × (Nat × Laze S))), FkRel ρ f f' → thisOnlyForks f = thisOnlyF f'
  | [], f', h => by simp only [FkRel] at h; subst h; rfl
  | ((oy, y), (on, n)) :: r, f', h => by
    simp only [FkRel] at h
    obtain ⟨iy, y', jn, n', r', rfl, -, -, hy, hn, hr⟩ := h
    simp only [thisOnlyForks, thisOnlyF, thisOnly_rel y y' hy, thisOnly_rel n n' hn, thisOnlyF_rel r r' hr]
theorem thisOnlyB_rel {ρ : Nat → Nat → Prop} : ∀ (b : List (Nat × Lazy S)) (b' : List (Nat × Laze S)),
    BdRel ρ b b' → thisOnlyBonds b = thisOnlyB b'
  | [], b', h => by simp only [BdRel] at h; subst h; rfl
  | (o, l) :: r, b', h => by
    simp only [BdRel] at h
    obtain ⟨i, l', r', rfl, -, hl, hr⟩ := h
    simp only [thisOnlyBonds, thisOnlyB, thisOnly_rel l l' hl, thisOnlyB_rel r r' hr]
end

mutual
/-- `+soft-fork` is `|` where no block is soft. -/
theorem softFork_noSoft (uns : Need → Bool) : ∀ (l : Lazy S), softFork Lazy.noSoft uns l = false
  | Lazy.mk s f b => by
    simp only [softFork, softForkBonds_noSoft uns b, softForkForks_noSoft uns f, Bool.or_false]
theorem softForkBonds_noSoft (uns : Need → Bool) : ∀ (b : List (Nat × Lazy S)),
    softForkBonds Lazy.noSoft uns b = false
  | [] => rfl
  | (o, l) :: rest => by
    simp only [softForkBonds, Lazy.noSoft, Bool.false_and, softFork_noSoft uns l, softForkBonds_noSoft uns rest,
      Bool.or_false]
theorem softForkForks_noSoft (uns : Need → Bool) : ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S))),
    softForkForks Lazy.noSoft uns f = false
  | [] => rfl
  | ((_, a), (_, b)) :: rest => by
    simp only [softForkForks, softFork_noSoft uns a, softFork_noSoft uns b, softForkForks_noSoft uns rest,
      Bool.or_false]
end

mutual
/-- `+laze-soft-fork` is `|` where no identifier is soft. -/
theorem softForkS_noSoft (uns : NeedOrd → Option Bool) : ∀ (l : Laze S), softForkS Lazy.noSoft uns l = some false
  | Laze.mk s f b => by
    simp only [softForkS, softForkSB_noSoft uns b, softForkSF_noSoft uns f]
    rfl
theorem softForkSB_noSoft (uns : NeedOrd → Option Bool) : ∀ (b : List (Nat × Laze S)),
    softForkSB Lazy.noSoft uns b = some false
  | [] => rfl
  | (o, l) :: rest => by
    simp only [softForkSB, Lazy.noSoft, Bool.false_eq_true, if_false, softForkS_noSoft uns l,
      softForkSB_noSoft uns rest]
    rfl
theorem softForkSF_noSoft (uns : NeedOrd → Option Bool) : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))),
    softForkSF Lazy.noSoft uns f = some false
  | [] => rfl
  | ((_, a), (_, b)) :: rest => by
    simp only [softForkSF, softForkS_noSoft uns a, softForkS_noSoft uns b, softForkSF_noSoft uns rest]
    rfl
end

/-- `orB` against `||`, where the left answers as `x` and the right as `y` when they are read. -/
theorem orB_rel {x y : Bool} {x' y' : Option Bool} {v : Bool} (h : orB x' y' = some v)
    (hx : ∀ a, x' = some a → x = a) (hy : ∀ b, y' = some b → y = b) : (x || y) = v := by
  cases x' with
  | none => cases h
  | some a =>
    cases a with
    | false =>
      simp only [orB] at h
      rw [hx false rfl, hy v h]
      rfl
    | true =>
      simp only [orB, Option.some.injEq] at h
      subst h
      rw [hx true rfl]
      rfl

mutual
/-- **`+soft-fork` against `+laze-soft-fork`, with soft blocks** (track M7; `softFork_noSoft` and
`softForkS_noSoft` are the case with none): where the test of `+run-shape` answers, the two agree,
the soft tests read through `ρ` (`hss`) and `uns'` agreeing with `uns` where it answers (`hu`). -/
theorem softFork_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i)
    {uns : Need → Bool} {uns' : NeedOrd → Option Bool} (hu : ∀ n v, uns' (needToOrd n) = some v → uns n = v) :
    ∀ (a : Lazy S) (b : Laze S), LzRel ρ a b → ∀ v, softForkS so uns' b = some v → softFork sf uns a = v
  | Lazy.mk s f bd, Laze.mk s' f' b', h, v, hv => by
    obtain ⟨-, -, -, hf, hb⟩ := lzRel_mk.1 h
    simp only [softForkS] at hv
    simp only [softFork]
    exact orB_rel hv (softForkB_rel hss hu bd b' hb) (softForkF_rel hss hu f f' hf)
theorem softForkB_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i)
    {uns : Need → Bool} {uns' : NeedOrd → Option Bool} (hu : ∀ n v, uns' (needToOrd n) = some v → uns n = v) :
    ∀ (b : List (Nat × Lazy S)) (b' : List (Nat × Laze S)), BdRel ρ b b' →
      ∀ v, softForkSB so uns' b' = some v → softForkBonds sf uns b = v
  | [], b', h, v, hv => by
    simp only [BdRel] at h
    subst h
    simp only [softForkSB, Option.some.injEq] at hv
    subst hv
    rfl
  | (o, l) :: r, b', h, v, hv => by
    simp only [BdRel] at h
    obtain ⟨i, l', r', rfl, hoi, hl, hr⟩ := h
    simp only [softForkSB] at hv
    simp only [softForkBonds]
    refine orB_rel hv (fun a ha => orB_rel ha (fun c hc => ?_) (softFork_rel hss hu l l' hl))
      (softForkB_rel hss hu r r' hr)
    rw [hss o i hoi]
    cases e : so i with
    | false =>
      simp only [e, Bool.false_eq_true, if_false, Option.some.injEq] at hc
      simp [← hc]
    | true =>
      simp only [e, if_true] at hc
      cases l with
      | mk ls lf lb =>
      cases l' with
      | mk ls' lf' lb' =>
      obtain ⟨-, e1, -, -, -⟩ := lzRel_mk.1 hl
      simp only [Laze.sure, Lazy.sure] at hc ⊢
      rw [e1] at hc
      simp [hu _ _ hc]
theorem softForkF_rel {ρ : Nat → Nat → Prop} {sf so : Nat → Bool} (hss : ∀ o i, ρ o i → sf o = so i)
    {uns : Need → Bool} {uns' : NeedOrd → Option Bool} (hu : ∀ n v, uns' (needToOrd n) = some v → uns n = v) :
    ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S))) (f' : List ((Nat × Laze S) × (Nat × Laze S))), FkRel ρ f f' →
      ∀ v, softForkSF so uns' f' = some v → softForkForks sf uns f = v
  | [], f', h, v, hv => by
    simp only [FkRel] at h
    subst h
    simp only [softForkSF, Option.some.injEq] at hv
    subst hv
    rfl
  | ((oy, y), (on, n)) :: r, f', h, v, hv => by
    simp only [FkRel] at h
    obtain ⟨iy, y', jn, n', r', rfl, -, -, hy, hn, hr⟩ := h
    simp only [softForkSF] at hv
    simp only [softForkForks]
    exact orB_rel hv (fun a ha => orB_rel ha (softFork_rel hss hu y y' hy) (softFork_rel hss hu n n' hn))
      (softForkF_rel hss hu r r' hr)
end

end Comp
end SkaModel
end Formalization
