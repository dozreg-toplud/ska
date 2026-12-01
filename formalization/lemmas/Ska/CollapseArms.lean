import lemmas.Ska.CollapseRel

/-! # The arms of `+run` and of `+run-shape` keep the relation (track M3)

One lemma per pair of arms, against the ONE relation `LzRel` of `Ska/CollapseRel.lean`: where the
arm of `+run` answers on a lazy need, the arm of `+run-shape` answers on a related `laze`, and the
results are related.  Each lemma also says the arm of `+run` does not lower `bo-gen` (the blocks
`ρ` names stay below it).

* the sure need: `must_ord`, `splitNeed_ord`, `splitSure_ord`, `fromPath_ord`, `fromSure_ord`,
  `copyNeed_ord` (`+copy-need-make-ops` against `+uni-need-ord`: this is where `NN` is used);
* `+split` / `+laze-split`: `splitLoop_rel`, `splitL_rel`;
* `+from` / `+laze-from`: `fromL_rel`;
* `+past` / `+laze-past`: `pastL_rel` (a new bond: `ρ` gains the pair of the new block and the new
  identifier);
* `+copy` / `+laze-copy`: `copyLazyL_rel`, `copyL_rel` (needs `ρ` one to one: the two arms merge
  the forks and bonds that carry the same name). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler Hoon Pill

/-! ## The correspondence of blocks and identifiers -/

/-- `ρ` is one to one, its blocks are below `B` and its identifiers below `I`. -/
structure Inv (ρ : Nat → Nat → Prop) (B I : Nat) : Prop where
  bnd : ∀ o i, ρ o i → o < B ∧ i < I
  fn : ∀ o i i', ρ o i → ρ o i' → i = i'
  inj : ∀ o o' i, ρ o i → ρ o' i → o = o'

theorem Inv.mono {ρ : Nat → Nat → Prop} {B I B' I' : Nat} (h : Inv ρ B I) (hB : B ≤ B') (hI : I ≤ I') :
    Inv ρ B' I' :=
  ⟨fun o i hoi => ⟨Nat.lt_of_lt_of_le (h.bnd o i hoi).1 hB, Nat.lt_of_lt_of_le (h.bnd o i hoi).2 hI⟩, h.fn, h.inj⟩

/-- `ρ` with one more pair. -/
def ext1 (ρ : Nat → Nat → Prop) (o i : Nat) : Nat → Nat → Prop := fun o' i' => ρ o' i' ∨ (o' = o ∧ i' = i)

theorem ext1_le (ρ : Nat → Nat → Prop) (o i : Nat) : ∀ o' i', ρ o' i' → ext1 ρ o i o' i' := fun _ _ h => Or.inl h

theorem ext1_new (ρ : Nat → Nat → Prop) (o i : Nat) : ext1 ρ o i o i := Or.inr ⟨rfl, rfl⟩

/-- A new block and a new identifier extend the correspondence. -/
theorem Inv.ext {ρ : Nat → Nat → Prop} {B I o i : Nat} (h : Inv ρ B I) (ho : B ≤ o) (hi : I ≤ i) :
    Inv (ext1 ρ o i) (o + 1) (i + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro o' i' (h1 | ⟨rfl, rfl⟩)
    · have := h.bnd o' i' h1; omega
    · omega
  · rintro o' i1 i2 (h1 | ⟨rfl, rfl⟩) (h2 | ⟨e, rfl⟩)
    · exact h.fn _ _ _ h1 h2
    · have := h.bnd _ _ h1; omega
    · have := h.bnd _ _ h2; omega
    · rfl
  · rintro o1 o2 i' (h1 | ⟨rfl, rfl⟩) (h2 | ⟨rfl, e⟩)
    · exact h.inj _ _ _ h1 h2
    · have := h.bnd _ _ h1; omega
    · have := h.bnd _ _ h2; omega
    · rfl

/-! ## The steps of `CM` and `bo-gen` -/

section Steps
variable {Map : Type → Type} [HoonMap Map]

theorem re_bo {g g' : Gen Map} {r : Nat} (h : (re : CM Map Nat) g = some (r, g')) : g'.bo = g.bo := by
  cases h; rfl

theorem oo_bo {g g' : Gen Map} {o : Nat} (h : (oo : CM Map Nat) g = some (o, g')) : o = g.bo ∧ g'.bo = g.bo + 1 := by
  cases h; exact ⟨rfl, rfl⟩

theorem emir_bo {g g' : Gen Map} {o : Nat} {b : Blob} {u : Unit} (h : emir o b g = some (u, g')) : g'.bo = g.bo := by
  simp only [emir, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]; split <;> rfl

theorem emit_bo {g g' : Gen Map} {o : Nat} {b : Blob} (h : emit b g = some (o, g')) : o = g.bo ∧ g'.bo = g.bo + 1 := by
  unfold emit at h
  obtain ⟨o1, g1, e1, h⟩ := st_bind h
  obtain ⟨u, g2, e2, h⟩ := st_bind h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (st_pure h)
  obtain ⟨rfl, e1'⟩ := oo_bo e1
  exact ⟨rfl, by rw [emir_bo e2, e1']⟩

theorem setTag_bo {g g' : Gen Map} {o : Nat} {region : List Nat} {u : Unit} (h : setTag o region g = some (u, g')) :
    g'.bo = g.bo := by
  simp only [setTag, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]; split <;> rfl

theorem addOps_bo {g g' : Gen Map} {o : Nat} {ops : List Pole} {u : Unit} (h : addOps o ops g = some (u, g')) :
    g'.bo = g.bo := by
  unfold addOps at h
  split at h
  · cases h; rfl
  · obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 h
    cases hb; rfl

theorem liftS_some {α : Type} {m : CM Map α} {s s' : GenSf Map} {a : α} (h : liftS m s = some (a, s')) :
    ∃ g', m s.g = some (a, g') ∧ s' = ⟨g', s.soft⟩ := by
  unfold liftS at h
  obtain ⟨⟨a', g'⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨g', e, rfl⟩

/-! ## The sure need -/

/-- `+must` is `+laze-must` on the shape. -/
theorem must_ord {ned : Need} {g g' : Gen Map} {r : Nat} {n' : Need} (h : must ned g = some ((r, n'), g')) :
    needToOrd n' = lazeMust (needToOrd ned) ∧ g'.bo = g.bo := by
  cases ned with
  | none =>
    simp [must, re, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | this x =>
    simp [must, pure, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | pair p q =>
    simp [must, re, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | both x hh t =>
    simp [must, pure, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- `+split-need` is the halves of `+laze-split` on the shape. -/
theorem splitNeed_ord {ned : Need} {o : Nat} {g g' : Gen Map} {nh nt : Need}
    (h : splitNeed ned o g = some ((nh, nt), g')) :
    needToOrd nh = (splitNed (needToOrd ned)).1 ∧ needToOrd nt = (splitNed (needToOrd ned)).2 ∧ g'.bo = g.bo := by
  cases ned with
  | none =>
    simp [splitNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | pair p q =>
    simp [splitNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | this x =>
    simp only [splitNeed] at h
    obtain ⟨a, g1, e1, h⟩ := st_bind h
    obtain ⟨b, g2, e2, h⟩ := st_bind h
    obtain ⟨u, g3, e3, h⟩ := st_bind h
    obtain ⟨e, rfl⟩ := Prod.mk.inj (st_pure h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by rw [addOps_bo e3, re_bo e2, re_bo e1]⟩
  | both x hh t =>
    simp only [splitNeed] at h
    obtain ⟨⟨r1, n1⟩, g1, e1, h⟩ := st_bind h
    obtain ⟨⟨r2, n2⟩, g2, e2, h⟩ := st_bind h
    obtain ⟨u, g3, e3, h⟩ := st_bind h
    obtain ⟨e, rfl⟩ := Prod.mk.inj (st_pure h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨(must_ord e1).1, (must_ord e2).1, by rw [addOps_bo e3, (must_ord e2).2, (must_ord e1).2]⟩

/-- The trap of `+from-sure` is the trap of `+laze-from` on the shape. -/
theorem fromPath_ord (ned : Need) : ∀ axe, axe ≠ 0 → fromOrd axe (needToOrd ned) = some (needToOrd (fromPath ned axe)) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h0
    rw [fromOrd.eq_def, fromPath.eq_def]
    by_cases h1 : axe = 1
    · subst h1; simp
    · have h2 : ¬ axe ≤ 1 := by omega
      have hm : mas axe ≠ 0 := by have := mas_pos axe (by omega); omega
      rw [if_neg h1, if_neg h0, dif_neg h2]
      split <;> simp [ih (mas axe) (mas_lt axe (by omega)) hm, needToOrd]

end Steps

/-- `+split-sure` is the sure part of `+laze-split`. -/
theorem splitSure_ord {sur sh st : Sure CSet} {o : Nat} {g g' : Gen (TreapMap mugF)}
    (h : splitSure sur o g = some ((sh, st), g')) (hn : NN sur.ned) :
    splitLokS sur.lok = some (sh.lok, st.lok) ∧ needToOrd sh.ned = (splitNed (needToOrd sur.ned)).1 ∧
      needToOrd st.ned = (splitNed (needToOrd sur.ned)).2 ∧ NN sh.ned ∧ NN st.ned ∧ g'.bo = g.bo := by
  unfold splitSure at h
  obtain ⟨⟨lh, lt⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨e1, e2, e3⟩ := splitNeed_ord hs
  obtain ⟨n1, n2⟩ := nn_splitNeed hs hn
  exact ⟨hl, e1, e2, n1, n2, e3⟩

/-- `+from-sure` is the sure part of `+laze-from`. -/
theorem fromSure_ord {axe : Nat} {s s1 : Sure CSet} (h : fromSure axe s = some s1) (hn : NN s.ned) :
    axe ≠ 0 ∧ fromSureS axe ⟨needToOrd s.ned, s.lok⟩ = some ⟨needToOrd s1.ned, s1.lok⟩ ∧ NN s1.ned := by
  unfold fromSure at h
  by_cases h0 : axe = 0
  · rw [if_pos h0] at h; cases h
  · rw [if_neg h0] at h
    refine ⟨h0, ?_⟩
    unfold fromSureS
    by_cases hnone : s.ned = Need.none
    · rw [if_pos hnone] at h
      rw [if_pos (needToOrd_eq_none.2 hnone)]
      by_cases h1 : axe = 1
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h ⊢
        cases h
        exact ⟨rfl, trivial⟩
    · rw [if_neg hnone] at h
      rw [if_neg (fun e => hnone (needToOrd_eq_none.1 e))]
      cases h
      exact ⟨by simp only [fromPath_ord s.ned axe h0, Option.map_some], (nn_fromPath s.ned hn hnone axe).1⟩

/-! ## `+split` -/

theorem fkRel_nil {ρ : Nat → Nat → Prop} : FkRel (S := CSet) ρ [] [] := by simp only [FkRel]
theorem bdRel_nil {ρ : Nat → Nat → Prop} : BdRel (S := CSet) ρ [] [] := by simp only [BdRel]

/-- A lazy need with no fork and no bond against a `laze` with none. -/
theorem lzRel_ofSure {ρ : Nat → Nat → Prop} {s : Sure CSet} {s' : SureO CSet} (hn : NN s.ned)
    (e1 : s'.ned = needToOrd s.ned) (e2 : s'.lok = s.lok) : LzRel ρ (Lazy.ofSure s) (Laze.mk s' [] []) :=
  lzRel_mk.2 ⟨hn, e1, e2, fkRel_nil, bdRel_nil⟩

mutual
/-- **`+split` against `+laze-split`**, the loop. -/
theorem splitLoop_rel {ρ : Nat → Nat → Prop} : ∀ (a : Lazy CSet) (b : Laze CSet) (o : Nat) (g g' : Gen (TreapMap mugF))
    (h t : Lazy CSet), LzRel ρ a b → Lazy.splitLoop a o g = some ((h, t), g') →
    ∃ h' t', lazeSplit b = some (h', t') ∧ LzRel ρ h h' ∧ LzRel ρ t t' ∧ g'.bo = g.bo
  | Lazy.mk s f bd, Laze.mk s' f' b', o, g, g', h, t, hr, hs => by
    obtain ⟨hn, e1, e2, hf, hb⟩ := lzRel_mk.1 hr
    simp only [Lazy.splitLoop] at hs
    obtain ⟨⟨sh, st⟩, g1, hss, hs⟩ := st_bind hs
    obtain ⟨hl, eh, et, nh, nt, bo1⟩ := splitSure_ord hss hn
    simp only [lazeSplit, e2, hl, Option.bind_some, e1, ← fkRel_isEmpty hf, ← bdRel_isEmpty hb]
    by_cases hemp : (f.isEmpty && bd.isEmpty) = true
    · simp only [hemp, if_true] at hs ⊢
      cases st_pure hs
      exact ⟨_, _, rfl, lzRel_ofSure nh eh.symm rfl, lzRel_ofSure nt et.symm rfl, bo1⟩
    · simp only [hemp, if_false, Bool.false_eq_true] at hs ⊢
      obtain ⟨⟨fh, ft⟩, g2, hsf, hs⟩ := st_bind hs
      obtain ⟨⟨bh, bt⟩, g3, hsb, hs⟩ := st_bind hs
      cases st_pure hs
      obtain ⟨fs, ef, rfh, rft, bo2⟩ := splitForks_rel f f' _ _ fh ft hf hsf
      obtain ⟨bs, eb, rbh, rbt, bo3⟩ := splitBonds_rel bd b' _ _ bh bt hb hsb
      simp only [ef, eb, Option.bind_some, Option.map_some]
      exact ⟨_, _, rfl, lazyPrune_rel (lzRel_mk.2 ⟨nh, eh.symm, rfl, rfh, rbh⟩),
        lazyPrune_rel (lzRel_mk.2 ⟨nt, et.symm, rfl, rft, rbt⟩), by rw [bo3, bo2, bo1]⟩
theorem splitForks_rel {ρ : Nat → Nat → Prop} : ∀ (f : List (Lazy.ForkE CSet)) (f' : List ((Nat × Laze CSet) × (Nat × Laze CSet)))
    (g g' : Gen (TreapMap mugF)) (fh ft : List (Lazy.ForkE CSet)), FkRel ρ f f' →
    Lazy.splitForks f g = some ((fh, ft), g') →
    ∃ fs, splitF f' = some fs ∧ FkRel ρ fh (fs.map Prod.fst) ∧ FkRel ρ ft (fs.map Prod.snd) ∧ g'.bo = g.bo
  | [], f', g, g', fh, ft, hf, hs => by
    simp only [FkRel] at hf; subst hf
    simp only [Lazy.splitForks] at hs
    cases st_pure hs
    exact ⟨[], rfl, fkRel_nil, fkRel_nil, rfl⟩
  | ((oy, y), (on, n)) :: r, f', g, g', fh, ft, hf, hs => by
    simp only [FkRel] at hf
    obtain ⟨iy, y', jn, n', r', rfl, h1, h2, hy, hn, hr⟩ := hf
    simp only [Lazy.splitForks] at hs
    obtain ⟨⟨yh, yt⟩, g1, hsy, hs⟩ := st_bind hs
    obtain ⟨⟨nh, nt⟩, g2, hsn, hs⟩ := st_bind hs
    obtain ⟨⟨rh, rt⟩, g3, hsr, hs⟩ := st_bind hs
    cases st_pure hs
    obtain ⟨yh', yt', ey, ryh, ryt, bo1⟩ := splitLoop_rel y y' oy _ _ yh yt hy hsy
    obtain ⟨nh', nt', en, rnh, rnt, bo2⟩ := splitLoop_rel n n' on _ _ nh nt hn hsn
    obtain ⟨fs, ef, rfh, rft, bo3⟩ := splitForks_rel r r' _ _ rh rt hr hsr
    simp only [splitF, ey, en, ef, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_, ?_, by rw [bo3, bo2, bo1]⟩
    · simp only [List.map_cons, FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, ryh, rnh, rfh⟩
    · simp only [List.map_cons, FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, ryt, rnt, rft⟩
theorem splitBonds_rel {ρ : Nat → Nat → Prop} : ∀ (bd : List (Nat × Lazy CSet)) (b' : List (Nat × Laze CSet))
    (g g' : Gen (TreapMap mugF)) (bh bt : List (Nat × Lazy CSet)), BdRel ρ bd b' →
    Lazy.splitBonds bd g = some ((bh, bt), g') →
    ∃ bs, splitB b' = some bs ∧ BdRel ρ bh (bs.map Prod.fst) ∧ BdRel ρ bt (bs.map Prod.snd) ∧ g'.bo = g.bo
  | [], b', g, g', bh, bt, hb, hs => by
    simp only [BdRel] at hb; subst hb
    simp only [Lazy.splitBonds] at hs
    cases st_pure hs
    exact ⟨[], rfl, bdRel_nil, bdRel_nil, rfl⟩
  | (o, l) :: r, b', g, g', bh, bt, hb, hs => by
    simp only [BdRel] at hb
    obtain ⟨i, l', r', rfl, h1, hl, hr⟩ := hb
    simp only [Lazy.splitBonds] at hs
    obtain ⟨⟨lh, lt⟩, g1, hsl, hs⟩ := st_bind hs
    obtain ⟨⟨rh, rt⟩, g2, hsr, hs⟩ := st_bind hs
    cases st_pure hs
    obtain ⟨lh', lt', el, rlh, rlt, bo1⟩ := splitLoop_rel l l' o _ _ lh lt hl hsl
    obtain ⟨bs, eb, rbh, rbt, bo2⟩ := splitBonds_rel r r' _ _ rh rt hr hsr
    simp only [splitB, el, eb, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_, ?_, by rw [bo2, bo1]⟩
    · simp only [List.map_cons, BdRel]
      exact ⟨_, _, _, rfl, h1, rlh, rbh⟩
    · simp only [List.map_cons, BdRel]
      exact ⟨_, _, _, rfl, h1, rlt, rbt⟩
end

/-- **`+split` against `+laze-split`.** -/
theorem splitL_rel {ρ : Nat → Nat → Prop} {nex : NextL CSet} {b : Laze CSet} {g g' : Gen (TreapMap mugF)}
    {h t : Lazy CSet} {o : Nat} (hr : LzRel ρ nex.laz b) (hs : splitL nex g = some ((h, t, o), g')) :
    ∃ h' t', lazeSplit b = some (h', t') ∧ LzRel ρ h h' ∧ LzRel ρ t t' ∧ g.bo ≤ g'.bo := by
  unfold splitL at hs
  obtain ⟨o1, g1, e1, hs⟩ := st_bind hs
  obtain ⟨⟨h1, t1⟩, g2, e2, hs⟩ := st_bind hs
  cases st_pure hs
  obtain ⟨h', t', el, rh, rt, bo⟩ := splitLoop_rel _ _ _ _ _ _ _ hr e2
  exact ⟨h', t', el, rh, rt, by rw [bo, (emit_bo e1).2]; omega⟩

end Comp
end SkaModel
end Formalization
