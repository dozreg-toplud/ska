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
  identifier; it keeps `SfRel`, the correspondence of the soft blocks and the soft identifiers);
* `+past-fork` / `+laze-past-fork`: `pastFork_rel` (the bonds carry the names of the branches);
* `+copy` / `+laze-copy`: `copyLazyL_rel`, `copyL_rel` (needs `ρ` one to one: the two arms merge
  the forks and bonds that carry the same name);
* `+into` / `+laze-into`: `intoLoop_ord`, `intoLok_ord`, `intoSure_ord`, `intoLoopL_rel`, `intoL_rel`;
* `+leap` / `+laze-leaps` (track M4): `needCut_ord`, `nn_needCut`, `needFrom_ord`, `lazyLeap_rel`, `leapLoop_rel`,
  `leap_rel` (`LeapRel`: both `~`, or the rests and the parts related one by one). -/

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

/-- The pairs of `ext1 ρ o i` are those of `ρ` or have a block from `B` on, if `o` is. -/
theorem ext1_from (ρ : Nat → Nat → Prop) {B o i : Nat} (ho : B ≤ o) :
    ∀ o' i', ext1 ρ o i o' i' → ρ o' i' ∨ B ≤ o' :=
  fun _ _ h => h.elim Or.inl (fun e => Or.inr (e.1 ▸ ho))

/-- A block from `B` on is named by no identifier. -/
theorem Inv.unnamed {ρ : Nat → Nat → Prop} {B I o : Nat} (h : Inv ρ B I) (ho : B ≤ o) : ∀ j, ¬ ρ o j :=
  fun j hj => by have := (h.bnd o j hj).1; omega

/-- An unnamed block below `B'` and a new identifier extend the correspondence: a new block
(`B' = o + 1`, `Inv.unnamed`), or the middle block of a soft call, made before the run of the
formula of the call (track M6). -/
theorem Inv.ext {ρ : Nat → Nat → Prop} {B I B' o i : Nat} (h : Inv ρ B I) (ho : ∀ j, ¬ ρ o j) (hoB : o < B')
    (hB : B ≤ B') (hi : I ≤ i) : Inv (ext1 ρ o i) B' (i + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro o' i' (h1 | ⟨rfl, rfl⟩)
    · have := h.bnd o' i' h1; omega
    · omega
  · rintro o' i1 i2 (h1 | ⟨rfl, rfl⟩) (h2 | ⟨e, rfl⟩)
    · exact h.fn _ _ _ h1 h2
    · exact absurd (e ▸ h1) (ho _)
    · exact absurd h2 (ho _)
    · rfl
  · rintro o1 o2 i' (h1 | ⟨rfl, rfl⟩) (h2 | ⟨rfl, e⟩)
    · exact h.inj _ _ _ h1 h2
    · have := h.bnd _ _ h1; omega
    · have := h.bnd _ _ h2; omega
    · rfl

/-- **The soft blocks of `+run` and the soft identifiers of `+run-shape`** (tracks M4, M5): `sf` is
`~(has by soft.gen)` and `so` is `~(has in sofs.gen)`.  A block that `ρ` names is in `soft.gen`
exactly when its identifier is in `sofs`; every soft block is below `bo-gen` (`B`) and every soft
identifier below `id-gen` (`I`), so that a new block and a new identifier are soft on neither
side. -/
structure SfRel (ρ : Nat → Nat → Prop) (B I : Nat) (sf so : Nat → Bool) : Prop where
  eq : ∀ o i, ρ o i → sf o = so i
  blk : ∀ o, sf o = true → o < B
  idn : ∀ i, so i = true → i < I

theorem SfRel.mono {ρ : Nat → Nat → Prop} {B I B' I' : Nat} {sf so : Nat → Bool} (h : SfRel ρ B I sf so)
    (hB : B ≤ B') (hI : I ≤ I') : SfRel ρ B' I' sf so :=
  ⟨h.eq, fun o ho => Nat.lt_of_lt_of_le (h.blk o ho) hB, fun i hi => Nat.lt_of_lt_of_le (h.idn i hi) hI⟩

/-- A new block and a new identifier, soft on neither side. -/
theorem SfRel.ext {ρ : Nat → Nat → Prop} {B I o i : Nat} {sf so : Nat → Bool} (h : SfRel ρ B I sf so)
    (ho : B ≤ o) (hi : I ≤ i) : SfRel (ext1 ρ o i) (o + 1) (i + 1) sf so := by
  refine ⟨?_, fun o' ho' => by have := h.blk o' ho'; omega, fun i' hi' => by have := h.idn i' hi'; omega⟩
  rintro o' i' (h1 | ⟨rfl, rfl⟩)
  · exact h.eq _ _ h1
  · have e1 : sf o' = false := by
      cases e : sf o' with
      | false => rfl
      | true => have := h.blk o' e; omega
    have e2 : so i' = false := by
      cases e : so i' with
      | false => rfl
      | true => have := h.idn i' e; omega
    rw [e1, e2]

/-- **A soft block and its new soft identifier** (`+soft-bond` against the identifier that
`+run-shape` puts in `sofs`): `sf'` is `sf` with the block `o`, `so'` is `so` with `i`; the block is
unnamed and below `B'` (track M6: the middle block of `+soft-bond`, soft since before the run of the
formula of the call, so `sf' = sf`). -/
theorem SfRel.soft {ρ : Nat → Nat → Prop} {B I B' o i : Nat} {sf so sf' so' : Nat → Bool} (h : SfRel ρ B I sf so)
    (hρ : Inv ρ B I) (ho : ∀ j, ¬ ρ o j) (hoB : o < B') (hB : B ≤ B') (hi : I ≤ i)
    (hsf : ∀ o', sf' o' = (decide (o' = o) || sf o'))
    (hso : ∀ i', so' i' = (decide (i' = i) || so i')) : SfRel (ext1 ρ o i) B' (i + 1) sf' so' := by
  refine ⟨?_, fun o' ho' => ?_, fun i' hi' => ?_⟩
  · rintro o' i' (h1 | ⟨rfl, rfl⟩)
    · have hb := hρ.bnd _ _ h1
      have hne : o' ≠ o := fun e => ho _ (e ▸ h1)
      rw [hsf, hso, decide_eq_false hne, decide_eq_false (by omega), Bool.false_or, Bool.false_or]
      exact h.eq _ _ h1
    · rw [hsf, hso, decide_eq_true rfl, decide_eq_true rfl]
      rfl
  · rw [hsf] at ho'
    by_cases e : o' = o
    · omega
    · rw [decide_eq_false e, Bool.false_or] at ho'
      have := h.blk o' ho'; omega
  · rw [hso] at hi'
    by_cases e : i' = i
    · omega
    · rw [decide_eq_false e, Bool.false_or] at hi'
      have := h.idn i' hi'; omega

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

/-! ## `+from` -/

theorem sureO_eq {s : Sure CSet} {s' : SureO CSet} (e1 : s'.ned = needToOrd s.ned) (e2 : s'.lok = s.lok) :
    s' = ⟨needToOrd s.ned, s.lok⟩ := by
  cases s' with
  | mk n l => cases e1; cases e2; rfl

mutual
/-- **`+from` against `+laze-from`.** -/
theorem fromL_rel {ρ : Nat → Nat → Prop} {axe : Nat} : ∀ (a : Lazy CSet) (b : Laze CSet) (a1 : Lazy CSet),
    LzRel ρ a b → Lazy.fromL axe a = some a1 → ∃ b1, lazeFrom axe b = some b1 ∧ LzRel ρ a1 b1
  | Lazy.mk s f bd, Laze.mk s' f' b', a1, hr, hf => by
    obtain ⟨hn, e1, e2, rf, rb⟩ := lzRel_mk.1 hr
    have es' := sureO_eq e1 e2
    simp only [Lazy.fromL] at hf
    by_cases hemp : (f.isEmpty && bd.isEmpty) = true
    · simp only [hemp, if_true] at hf
      obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.1 hf
      obtain ⟨h0, es, n1⟩ := fromSure_ord hs1 hn
      simp only [lazeFrom, if_neg h0, es', es, Option.bind_some, ← fkRel_isEmpty rf, ← bdRel_isEmpty rb, hemp, if_true]
      exact ⟨_, rfl, lzRel_ofSure n1 rfl rfl⟩
    · simp only [hemp, if_false, Bool.false_eq_true] at hf
      obtain ⟨s1, hs1, hf⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨f1, hf1, hf⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.1 hf
      obtain ⟨h0, es, n1⟩ := fromSure_ord hs1 hn
      obtain ⟨f1', ef, rf1⟩ := fromForks_rel f f' f1 rf hf1
      obtain ⟨b1', eb, rb1⟩ := fromBonds_rel bd b' b1 rb hb1
      simp only [lazeFrom, if_neg h0, es', es, Option.bind_some, ← fkRel_isEmpty rf, ← bdRel_isEmpty rb, hemp, if_false,
        Bool.false_eq_true, ef, eb, Option.map_some]
      exact ⟨_, rfl, lzRel_mk.2 ⟨n1, rfl, rfl, rf1, rb1⟩⟩
theorem fromForks_rel {ρ : Nat → Nat → Prop} {axe : Nat} : ∀ (f : List (Lazy.ForkE CSet))
    (f' : List ((Nat × Laze CSet) × (Nat × Laze CSet))) (f1 : List (Lazy.ForkE CSet)), FkRel ρ f f' →
    Lazy.fromForks axe f = some f1 → ∃ f1', fromF axe f' = some f1' ∧ FkRel ρ f1 f1'
  | [], f', f1, hf, hs => by
    simp only [FkRel] at hf; subst hf
    simp only [Lazy.fromForks] at hs; cases hs
    exact ⟨[], rfl, fkRel_nil⟩
  | ((oy, y), (on, n)) :: r, f', f1, hf, hs => by
    simp only [FkRel] at hf
    obtain ⟨iy, y', jn, n', r', rfl, h1, h2, hy, hn, hr⟩ := hf
    simp only [Lazy.fromForks] at hs
    obtain ⟨y1, hy1, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨n1, hn1, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨r1, hr1, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨y1', ey, ry⟩ := fromL_rel y y' y1 hy hy1
    obtain ⟨n1', en, rn⟩ := fromL_rel n n' n1 hn hn1
    obtain ⟨r1', er, rr⟩ := fromForks_rel r r' r1 hr hr1
    simp only [fromF, ey, en, er, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    simp only [FkRel]
    exact ⟨_, _, _, _, _, rfl, h1, h2, ry, rn, rr⟩
theorem fromBonds_rel {ρ : Nat → Nat → Prop} {axe : Nat} : ∀ (bd : List (Nat × Lazy CSet)) (b' : List (Nat × Laze CSet))
    (b1 : List (Nat × Lazy CSet)), BdRel ρ bd b' → Lazy.fromBonds axe bd = some b1 →
    ∃ b1', fromB axe b' = some b1' ∧ BdRel ρ b1 b1'
  | [], b', b1, hb, hs => by
    simp only [BdRel] at hb; subst hb
    simp only [Lazy.fromBonds] at hs; cases hs
    exact ⟨[], rfl, bdRel_nil⟩
  | (o, l) :: r, b', b1, hb, hs => by
    simp only [BdRel] at hb
    obtain ⟨i, l', r', rfl, h1, hl, hr⟩ := hb
    simp only [Lazy.fromBonds] at hs
    obtain ⟨l1, hl1, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨r1, hr1, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨l1', el, rl⟩ := fromL_rel l l' l1 hl hl1
    obtain ⟨r1', er, rr⟩ := fromBonds_rel r r' r1 hr hr1
    simp only [fromB, el, er, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    simp only [BdRel]
    exact ⟨_, _, _, rfl, h1, rl, rr⟩
end

/-! ## `+past` -/

theorem shLift_some {S : Type} [HoonSet S] {α : Type} {o : Option α} {st st' : RSt S} {a : α}
    (h : (shLiftS o : SM S α) st = some (a, st')) : o = some a ∧ st' = st := by
  simp only [shLiftS] at h
  obtain ⟨a', e, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨e, rfl⟩

/-- **`+past` against `+laze-past`**: where the nomm is hinted the need goes behind a new bond, at
a new block on one side and a new identifier on the other. -/
theorem pastL_rel {ρ : Nat → Nat → Prop} {cod : Bell → Option Bool} {nex nex' : NextL CSet} {nom : Nomm}
    {region : List Nat} {g g' : Gen (TreapMap mugF)} {env : ShapeEnv} {l l' : Laze CSet} {st st' : RSt CSet}
    {sf : Nat → Bool} (hc : env.pure = cod) (hr : LzRel ρ nex.laz l) (hi : Inv ρ g.bo st.idg)
    (hsf : SfRel ρ g.bo st.idg sf (sofsHas st.sofs))
    (hp : pastL cod nex nom region g = some (nex', g')) (hs : lazePast env l nom st = some (l', st')) :
    ∃ ρ', (∀ o i, ρ o i → ρ' o i) ∧ (∀ o i, ρ' o i → ρ o i ∨ g.bo ≤ o) ∧ g.bo ≤ g'.bo ∧
      Inv ρ' g'.bo st'.idg ∧ SfRel ρ' g'.bo st'.idg sf (sofsHas st'.sofs) ∧ LzRel ρ' nex'.laz l' := by
  obtain ⟨laz, th⟩ := nex
  cases laz with
  | mk s f bd =>
  cases l with
  | mk s' f' b' =>
  obtain ⟨hn, e1, e2, rf, rb⟩ := lzRel_mk.1 hr
  unfold pastL at hp
  unfold lazePast at hs
  have hC : (decide (s'.ned = NeedOrd.none) && HoonSet.small s'.lok && f'.isEmpty) = true ↔
      (s.ned = Need.none ∧ HoonSet.small s.lok = true ∧ f.isEmpty = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e2, needToOrd_eq_none, fkRel_isEmpty rf, and_assoc]
  split at hp
  · rename_i C
    have C0 : s.ned = Need.none ∧ HoonSet.small s.lok = true ∧ f.isEmpty = true := C
    split at hs
    · cases st_pure hp
      cases st_pure hs
      exact ⟨ρ, fun _ _ h => h, fun _ _ h => Or.inl h, Nat.le_refl _, hi, hsf, hr⟩
    · rename_i C'
      exact absurd (hC.2 C0) C'
  · rename_i C
    have C0 : ¬ (s.ned = Need.none ∧ HoonSet.small s.lok = true ∧ f.isEmpty = true) := C
    split at hs
    · rename_i C'
      exact absurd (hC.1 C') C0
    obtain ⟨hh, st1, eh, hs⟩ := st_bind hs
    obtain ⟨eh2, rfl⟩ := shLift_some eh
    rw [hc] at eh2
    rw [eh2] at hp
    cases hh with
    | false =>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] at hp hs
      cases st_pure hp
      cases st_pure hs
      exact ⟨ρ, fun _ _ h => h, fun _ _ h => Or.inl h, Nat.le_refl _, hi, hsf, hr⟩
    | true =>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] at hp hs
      obtain ⟨o, g1, eo, hp⟩ := st_bind hp
      obtain ⟨u, g2, et, hp⟩ := st_bind hp
      cases st_pure hp
      obtain ⟨i, st2, ei, hs⟩ := st_bind hs
      cases ei
      cases st_pure hs
      obtain ⟨rfl, bo1⟩ := emit_bo eo
      have bo2 := setTag_bo et
      refine ⟨ext1 ρ g.bo st1.idg, ext1_le ρ _ _, ext1_from ρ (Nat.le_refl _), by rw [bo2, bo1]; omega, ?_, ?_, ?_⟩
      · have := hi.ext (hi.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl _)
        rw [bo2, bo1]; exact this
      · have := hsf.ext (Nat.le_refl _) (Nat.le_refl _)
        rw [bo2, bo1]; exact this
      · refine lzRel_mk.2 ⟨trivial, rfl, rfl, fkRel_nil, ?_⟩
        simp only [BdRel]
        exact ⟨_, _, _, rfl, ext1_new ρ _ _,
          lzRel_mk.2 ⟨hn, e1, e2, FkRel.mono (ext1_le ρ _ _) _ _ rf, bdRel_nil⟩, BdRel.mono (ext1_le ρ _ _) _ _ rb⟩

/-- **`+past-fork` against `+laze-past-fork`**: where the test is hinted, each branch goes behind a
bond that carries the name of the branch (no new name). -/
theorem pastFork_rel {ρ : Nat → Nat → Prop} {cod : Bell → Option Bool} {env : ShapeEnv} {a a1 : Lazy CSet}
    {b : Laze CSet} {nom : Nomm} (hc : env.pure = cod) (h : LzRel ρ a b)
    (hp : Lazy.pastFork cod a nom = some a1) : ∃ b1, lazePastFork env b nom = some b1 ∧ LzRel ρ a1 b1 := by
  cases a with
  | mk s f bd =>
  cases b with
  | mk s' f' b' =>
  obtain ⟨hn, e1, e2, rf, rb⟩ := lzRel_mk.1 h
  unfold Lazy.pastFork at hp
  unfold lazePastFork
  rw [hc]
  cases hh : hinted cod nom with
  | none => rw [hh] at hp; cases hp
  | some v =>
    rw [hh] at hp
    cases v with
    | false =>
      have hp' : some (Lazy.mk s f bd) = some a1 := hp
      cases hp'
      exact ⟨_, rfl, h⟩
    | true =>
      have hp' : some (Lazy.mk s (f.map fun e => ((e.1.1, Lazy.mk Sure.bunt [] [(e.1.1, e.1.2)]),
          (e.2.1, Lazy.mk Sure.bunt [] [(e.2.1, e.2.2)]))) bd) = some a1 := hp
      cases hp'
      refine ⟨_, rfl, lzRel_mk.2 ⟨hn, e1, e2, fkRel_iff.2 (forall2_map ?_ (fkRel_iff.1 rf)), rb⟩⟩
      intro e e' he
      have hb1 : ∀ (o i : Nat) (y : Lazy CSet) (y' : Laze CSet), ρ o i → LzRel ρ y y' →
          LzRel ρ (Lazy.mk Sure.bunt [] [(o, y)]) (Laze.mk SureO.bunt [] [(i, y')]) := by
        intro o i y y' h1 h2
        refine (lzRel_mk (ρ := ρ)).2 ⟨trivial, rfl, rfl, fkRel_nil (ρ := ρ), ?_⟩
        simp only [BdRel]
        exact ⟨_, _, _, rfl, h1, h2, bdRel_nil (ρ := ρ)⟩
      exact ⟨he.1, he.2.1, hb1 _ _ _ _ he.1 he.2.2.1, hb1 _ _ _ _ he.2.1 he.2.2.2⟩

/-! ## `+copy` -/

theorem uniBoth_ne {x y : NeedOrd} (h : ¬ (x = NeedOrd.none ∧ y = NeedOrd.none)) : uniBoth x y = NeedOrd.both x y := by
  simp [uniBoth, consOrd, h]

/-- **`+copy-need-make-ops` gives the shape of `+uni-need-ord`**, on needs with no cell and no
`%both` of two `%none` (on `[[%none ~] [%none ~]]` against `[%both r [%none ~] [%none ~]]` the
first gives a `%both`, the second `[%this ~]`). -/
theorem copyNeed_ord : ∀ (a b : Need) (ops : List Pole) (g g' : Gen (TreapMap mugF)) (c : Need) (ops' : List Pole),
    copyNeed a b ops g = some ((c, ops'), g') → NN a → NN b →
    needToOrd c = uniOrd (needToOrd a) (needToOrd b) ∧ g'.bo = g.bo
  | Need.none, b, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact ⟨(uniOrd_none_left _).symm, rfl⟩
  | Need.this x, Need.none, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact ⟨(uniOrd_none_right _).symm, rfl⟩
  | Need.pair p q, Need.none, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact ⟨(uniOrd_none_right _).symm, rfl⟩
  | Need.both x p q, Need.none, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact ⟨(uniOrd_none_right _).symm, rfl⟩
  | Need.this x, Need.this y, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact ⟨(uniOrd_self _).symm, rfl⟩
  | Need.this x, Need.both y p q, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [needToOrd]; rw [uniOrd]; simp
  | Need.this x, Need.pair p q, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, re, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [needToOrd]; rw [uniOrd]; simp
  | Need.both y p q, Need.this x, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [needToOrd]; rw [uniOrd]; simp
  | Need.pair p q, Need.this x, ops, g, g', c, ops', h, ha, hb => by
    simp [copyNeed, re, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [needToOrd]; rw [uniOrd]; simp
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', c, ops', h, ha, hb => by
    simp only [copyNeed, cra_bind] at h
    obtain ⟨⟨a1, o1⟩, g1, e1, ⟨b1, o2⟩, g2, e2, h⟩ := h
    simp [pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    obtain ⟨i1, bo1⟩ := copyNeed_ord hl hr _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨i2, bo2⟩ := copyNeed_ord tl tr _ _ _ _ _ e2 ha.2.1 hb.2.1
    obtain ⟨-, z1⟩ := nn_copyNeed hl hr _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨-, z2⟩ := nn_copyNeed tl tr _ _ _ _ _ e2 ha.2.1 hb.2.1
    refine ⟨?_, by rw [bo2, bo1]⟩
    simp only [needToOrd]
    rw [uniOrd_bb]
    by_cases heq : NeedOrd.both (needToOrd hl) (needToOrd tl) = NeedOrd.both (needToOrd hr) (needToOrd tr)
    · rw [if_pos heq]
      injection heq with q1 q2
      rw [i1, i2, ← q1, ← q2, uniOrd_self, uniOrd_self]
    · rw [if_neg heq, ← i1, ← i2, uniBoth_ne]
      exact fun ⟨c1, c2⟩ => ha.2.2 ⟨(z1 (needToOrd_eq_none.1 c1)).1, (z2 (needToOrd_eq_none.1 c2)).1⟩
  | Need.both rl hl tl, Need.pair p q, ops, g, g', c, ops', h, ha, hb => by
    simp only [copyNeed, cra_bind] at h
    obtain ⟨x, g0, ex, ⟨a1, o1⟩, g1, e1, ⟨b1, o2⟩, g2, e2, h⟩ := h
    simp [pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    obtain ⟨i1, bo1⟩ := copyNeed_ord hl p _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨i2, bo2⟩ := copyNeed_ord tl q _ _ _ _ _ e2 ha.2.1 hb.2.1
    obtain ⟨-, z1⟩ := nn_copyNeed hl p _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨-, z2⟩ := nn_copyNeed tl q _ _ _ _ _ e2 ha.2.1 hb.2.1
    refine ⟨?_, by rw [bo2, bo1, re_bo ex]⟩
    simp only [needToOrd]
    rw [uniOrd_bp, ← i1, ← i2, uniBoth_ne]
    exact fun ⟨c1, c2⟩ => ha.2.2 ⟨(z1 (needToOrd_eq_none.1 c1)).1, (z2 (needToOrd_eq_none.1 c2)).1⟩
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', c, ops', h, ha, hb => by
    simp only [copyNeed, cra_bind] at h
    obtain ⟨⟨a1, o1⟩, g1, e1, ⟨b1, o2⟩, g2, e2, h⟩ := h
    simp [pure, StateT.pure] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    obtain ⟨i1, bo1⟩ := copyNeed_ord pl pr _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨i2, bo2⟩ := copyNeed_ord ql qr _ _ _ _ _ e2 ha.2.1 hb.2.1
    refine ⟨?_, by rw [bo2, bo1]⟩
    rw [needToOrd_consNeed]
    show consOrd _ _ = _
    simp only [needToOrd]
    rw [uniOrd_pp, i1, i2]
    by_cases heq : NeedOrd.pair (needToOrd pl) (needToOrd ql) = NeedOrd.pair (needToOrd pr) (needToOrd qr)
    · rw [if_pos heq]
      injection heq with q1 q2
      rw [← q1, ← q2, uniOrd_self, uniOrd_self]
      unfold consOrd
      rw [if_neg]
      exact fun ⟨c1, c2⟩ => ha.2.2 ⟨needToOrd_eq_none.1 c1, needToOrd_eq_none.1 c2⟩
    · rw [if_neg heq]
  | Need.pair pl ql, Need.both x h t, ops, g, g', c, ops', hc, ha, hb => by
    simp only [copyNeed, cra_bind] at hc
    obtain ⟨⟨a1, o1⟩, g1, e1, ⟨b1, o2⟩, g2, e2, hc⟩ := hc
    simp [pure, StateT.pure] at hc
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hc
    obtain ⟨i1, bo1⟩ := copyNeed_ord pl h _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨i2, bo2⟩ := copyNeed_ord ql t _ _ _ _ _ e2 ha.2.1 hb.2.1
    obtain ⟨-, z1⟩ := nn_copyNeed pl h _ _ _ _ _ e1 ha.1 hb.1
    obtain ⟨-, z2⟩ := nn_copyNeed ql t _ _ _ _ _ e2 ha.2.1 hb.2.1
    refine ⟨?_, by rw [bo2, bo1]⟩
    simp only [needToOrd]
    rw [uniOrd_pb, ← i1, ← i2, uniBoth_ne]
    exact fun ⟨c1, c2⟩ => ha.2.2 ⟨(z1 (needToOrd_eq_none.1 c1)).1, (z2 (needToOrd_eq_none.1 c2)).1⟩

/-- What `index` finds under a key: the last entry of the list with that key. -/
theorem get_foldl_put_last {α : Type} (key : α → Nat) (k : Nat) : ∀ (l : List α) (m : TreapMap mugF α),
    HoonMap.get (l.foldl (fun m e => HoonMap.put m (key e) e) m) k =
      ((l.filter fun e => key e == k).getLast?).or (HoonMap.get m k)
  | [], m => by simp
  | e :: r, m => by
    rw [List.foldl_cons, get_foldl_put_last key k r, HoonMap.get_put, List.filter_cons]
    by_cases hk : key e = k
    · have hk' : (key e == k) = true := by simp [hk]
      rw [hk', if_pos rfl, if_pos hk.symm, List.getLast?_cons]
      cases (List.filter (fun e => key e == k) r).getLast? <;> rfl
    · have hk' : (key e == k) = false := by simp [hk]
      rw [hk', if_neg (fun e' => hk e'.symm)]
      rfl

theorem index_last {α : Type} (key : α → Nat) (l : List α) (k : Nat) :
    HoonMap.get (Lazy.index (Map := TreapMap mugF) key l) k = (l.filter fun e => key e == k).getLast? := by
  unfold Lazy.index
  rw [get_foldl_put_last, HoonMap.get_empty, Option.or_none]

theorem seen_any {α : Type} (key : α → Nat) (l : List α) (k : Nat) :
    Lazy.seen (S := CSet) key l k = l.any fun x => key x == k := by
  rw [Bool.eq_iff_iff, seen_iff, List.any_eq_true]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, hk⟩
    exact List.mem_map.2 ⟨x, hx, by simpa using hk⟩

/-- Two blocks are the same exactly when their identifiers are. -/
theorem key_eq {ρ : Nat → Nat → Prop} {B I : Nat} (hi : Inv ρ B I) {o o' i i' : Nat} (h1 : ρ o i) (h2 : ρ o' i') :
    (o == o') = (i == i') := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => hi.fn _ _ _ h1 (e ▸ h2), fun e => hi.inj _ _ _ h1 (e ▸ h2)⟩

mutual
/-- **`+copy-lazy` against `+laze-copy`.**  The correspondence is one to one, so the two arms merge
the same forks and bonds. -/
theorem copyLazyL_rel {ρ : Nat → Nat → Prop} {B I : Nat} (hi : Inv ρ B I) : ∀ (a b : Lazy CSet) (a' b' : Laze CSet)
    (o : Nat) (g g' : Gen (TreapMap mugF)) (c : Lazy CSet), LzRel ρ a a' → LzRel ρ b b' →
    Lazy.copyLazyL o a b g = some (c, g') → ∃ c', lazeCopy a' b' = some c' ∧ LzRel ρ c c' ∧ g'.bo = g.bo
  | Lazy.mk s1 f1 b1, Lazy.mk s2 f2 b2, Laze.mk s1' f1' b1', Laze.mk s2' f2' b2', o, g, g', c, ha, hb, hc => by
    obtain ⟨n1, e1, l1, rf1, rb1⟩ := lzRel_mk.1 ha
    obtain ⟨n2, e2, l2, rf2, rb2⟩ := lzRel_mk.1 hb
    simp only [Lazy.copyLazyL] at hc
    obtain ⟨⟨ned, ops⟩, g1, hcn, hc⟩ := st_bind hc
    obtain ⟨u, g2, hao, hc⟩ := st_bind hc
    obtain ⟨fork, g3, hfk, hc⟩ := st_bind hc
    obtain ⟨bond, g4, hbd, hc⟩ := st_bind hc
    cases st_pure hc
    obtain ⟨eo, bo1⟩ := copyNeed_ord _ _ _ _ _ _ _ hcn n1 n2
    have nn := (nn_copyNeed _ _ _ _ _ _ _ hcn n1 n2).1
    have bo2 := addOps_bo hao
    have hfk' : ∃ fk', (if f2'.isEmpty then some f1' else if f1'.isEmpty then some f2' else
        (copyF f1' f2').map fun m => m ++ f2'.filter fun e => !(f1'.any fun x => x.1.1 == e.1.1)) = some fk' ∧
        FkRel ρ fork fk' ∧ g3.bo = g2.bo := by
      rw [← fkRel_isEmpty rf2, ← fkRel_isEmpty rf1]
      split at hfk
      · rename_i h2
        have h2' : f2.isEmpty = true := h2
        rw [if_pos h2']; cases st_pure hfk; exact ⟨_, rfl, rf1, rfl⟩
      · rename_i h2
        have h2' : ¬ (f2.isEmpty = true) := h2
        rw [if_neg h2']
        split at hfk
        · rename_i h1
          have h1' : f1.isEmpty = true := h1
          rw [if_pos h1']; cases st_pure hfk; exact ⟨_, rfl, rf2, rfl⟩
        · rename_i h1
          have h1' : ¬ (f1.isEmpty = true) := h1
          rw [if_neg h1']
          obtain ⟨merged, g5, hm, hfk⟩ := st_bind hfk
          cases st_pure hfk
          obtain ⟨m', em, rm, bo⟩ := mergeForks_rel hi f1 f2 f1' f2' _ _ merged rf1 rf2 hm
          rw [em]
          refine ⟨_, rfl, fkRel_iff.2 (forall2_append (fkRel_iff.1 rm) (forall2_filter ?_ (fkRel_iff.1 rf2))), bo⟩
          intro e e' he
          rw [seen_any]
          congr 1
          exact forall2_any (fun x x' hx => key_eq hi hx.1 he.1) (fkRel_iff.1 rf1)
    obtain ⟨fk', efk, rfk, bo3⟩ := hfk'
    have hbd' : ∃ bd', (if b2'.isEmpty then some b1' else if b1'.isEmpty then some b2' else
        (copyB b1' b2').map fun m => m ++ b2'.filter fun e => !(b1'.any fun x => x.1 == e.1)) = some bd' ∧
        BdRel ρ bond bd' ∧ g'.bo = g3.bo := by
      rw [← bdRel_isEmpty rb2, ← bdRel_isEmpty rb1]
      split at hbd
      · rename_i h2
        have h2' : b2.isEmpty = true := h2
        rw [if_pos h2']; cases st_pure hbd; exact ⟨_, rfl, rb1, rfl⟩
      · rename_i h2
        have h2' : ¬ (b2.isEmpty = true) := h2
        rw [if_neg h2']
        split at hbd
        · rename_i h1
          have h1' : b1.isEmpty = true := h1
          rw [if_pos h1']; cases st_pure hbd; exact ⟨_, rfl, rb2, rfl⟩
        · rename_i h1
          have h1' : ¬ (b1.isEmpty = true) := h1
          rw [if_neg h1']
          obtain ⟨merged, g5, hm, hbd⟩ := st_bind hbd
          cases st_pure hbd
          obtain ⟨m', em, rm, bo⟩ := mergeBonds_rel hi b1 b2 b1' b2' _ _ merged rb1 rb2 hm
          rw [em]
          refine ⟨_, rfl, bdRel_iff.2 (forall2_append (bdRel_iff.1 rm) (forall2_filter ?_ (bdRel_iff.1 rb2))), bo⟩
          intro e e' he
          rw [seen_any]
          congr 1
          exact forall2_any (fun x x' hx => key_eq hi hx.1 he.1) (bdRel_iff.1 rb1)
    obtain ⟨bd', ebd, rbd, bo4⟩ := hbd'
    simp only [lazeCopy, efk, ebd, Option.bind_some, Option.map_some]
    exact ⟨_, rfl, lzRel_mk.2 ⟨nn,
      (by rw [e1, e2] : uniOrd s1'.ned s2'.ned = uniOrd (needToOrd s1.ned) (needToOrd s2.ned)).trans eo.symm,
      (by rw [l1, l2] : HoonSet.uni s1'.lok s2'.lok = HoonSet.uni s1.lok s2.lok), rfk, rbd⟩, by rw [bo4, bo3, bo2, bo1]⟩
theorem mergeForks_rel {ρ : Nat → Nat → Prop} {B I : Nat} (hi : Inv ρ B I) : ∀ (f1 f2 : List (Lazy.ForkE CSet))
    (f1' f2' : List ((Nat × Laze CSet) × (Nat × Laze CSet))) (g g' : Gen (TreapMap mugF)) (m : List (Lazy.ForkE CSet)),
    FkRel ρ f1 f1' → FkRel ρ f2 f2' →
    Lazy.mergeForks (Lazy.index (Map := TreapMap mugF) (fun e : Lazy.ForkE CSet => e.1.1) f2) f1 g = some (m, g') →
    ∃ m', copyF f1' f2' = some m' ∧ FkRel ρ m m' ∧ g'.bo = g.bo
  | [], f2, f1', f2', g, g', m, r1, r2, hm => by
    simp only [FkRel] at r1; subst r1
    simp only [Lazy.mergeForks] at hm
    cases st_pure hm
    exact ⟨[], rfl, fkRel_nil, rfl⟩
  | ((oy, y), (on, n)) :: rest, f2, f1', f2', g, g', m, r1, r2, hm => by
    simp only [FkRel] at r1
    obtain ⟨iy, y', jn, n', rest', rfl, h1, h2, hy, hn, hr⟩ := r1
    simp only [Lazy.mergeForks] at hm
    obtain ⟨e, g1, he, hm⟩ := st_bind hm
    obtain ⟨r, g2, hrm, hm⟩ := st_bind hm
    cases st_pure hm
    obtain ⟨r', er, rr, bo2⟩ := mergeForks_rel hi rest f2 rest' f2' _ _ r hr r2 hrm
    rw [index_last] at he
    have hlast := forall2_getLast (forall2_filter (p := fun e : Lazy.ForkE CSet => e.1.1 == oy)
      (q := fun e : (Nat × Laze CSet) × (Nat × Laze CSet) => e.1.1 == iy)
      (fun x x' hx => key_eq hi hx.1 h1) (fkRel_iff.1 r2))
    rcases hlast with ⟨q1, q2⟩ | ⟨x, x', q1, q2, hx⟩
    · rw [q1] at he
      cases st_pure he
      simp only [copyF, lastF, q2, er, Option.map_some]
      refine ⟨_, rfl, ?_, bo2⟩
      simp only [FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, hy, hn, rr⟩
    · obtain ⟨⟨ox, my⟩, ⟨mon, mn⟩⟩ := x
      obtain ⟨⟨ix, my'⟩, ⟨mon', mn'⟩⟩ := x'
      rw [q1] at he
      simp only at he
      by_cases hon : on = mon
      · subst hon
        rw [if_pos rfl] at he
        obtain ⟨y1, g3, hy1, he⟩ := st_bind he
        obtain ⟨n1, g4, hn1, he⟩ := st_bind he
        cases st_pure he
        obtain ⟨y1', ey, ry, bo3⟩ := copyLazyL_rel hi y my y' my' oy _ _ y1 hy hx.2.2.1 hy1
        obtain ⟨n1', en, rn, bo4⟩ := copyLazyL_rel hi n mn n' mn' on _ _ n1 hn hx.2.2.2 hn1
        have hj : jn = mon' := hi.fn _ _ _ h2 hx.2.1
        simp only [copyF, lastF, q2, er, Option.map_some, hj, ne_eq, not_true_eq_false, if_false, ey, en,
          Option.bind_some]
        refine ⟨_, rfl, ?_, by rw [bo2, bo4, bo3]⟩
        simp only [FkRel]
        exact ⟨_, _, _, _, _, rfl, h1, hj ▸ h2, ry, rn, rr⟩
      · rw [if_neg hon] at he
        cases he
theorem mergeBonds_rel {ρ : Nat → Nat → Prop} {B I : Nat} (hi : Inv ρ B I) : ∀ (b1 b2 : List (Nat × Lazy CSet))
    (b1' b2' : List (Nat × Laze CSet)) (g g' : Gen (TreapMap mugF)) (m : List (Nat × Lazy CSet)),
    BdRel ρ b1 b1' → BdRel ρ b2 b2' →
    Lazy.mergeBonds (Lazy.index (Map := TreapMap mugF) (fun e : Nat × Lazy CSet => e.1) b2) b1 g = some (m, g') →
    ∃ m', copyB b1' b2' = some m' ∧ BdRel ρ m m' ∧ g'.bo = g.bo
  | [], b2, b1', b2', g, g', m, r1, r2, hm => by
    simp only [BdRel] at r1; subst r1
    simp only [Lazy.mergeBonds] at hm
    cases st_pure hm
    exact ⟨[], rfl, bdRel_nil, rfl⟩
  | (ob, l) :: rest, b2, b1', b2', g, g', m, r1, r2, hm => by
    simp only [BdRel] at r1
    obtain ⟨i, l', rest', rfl, h1, hl, hr⟩ := r1
    simp only [Lazy.mergeBonds] at hm
    obtain ⟨e, g1, he, hm⟩ := st_bind hm
    obtain ⟨r, g2, hrm, hm⟩ := st_bind hm
    cases st_pure hm
    obtain ⟨r', er, rr, bo2⟩ := mergeBonds_rel hi rest b2 rest' b2' _ _ r hr r2 hrm
    rw [index_last] at he
    have hlast := forall2_getLast (forall2_filter (p := fun e : Nat × Lazy CSet => e.1 == ob)
      (q := fun e : Nat × Laze CSet => e.1 == i)
      (fun x x' hx => key_eq hi hx.1 h1) (bdRel_iff.1 r2))
    rcases hlast with ⟨q1, q2⟩ | ⟨x, x', q1, q2, hx⟩
    · rw [q1] at he
      cases st_pure he
      simp only [copyB, lastB, q2, er, Option.map_some]
      refine ⟨_, rfl, ?_, bo2⟩
      simp only [BdRel]
      exact ⟨_, _, _, rfl, h1, hl, rr⟩
    · obtain ⟨ox, ml⟩ := x
      obtain ⟨ix, ml'⟩ := x'
      rw [q1] at he
      simp only at he
      obtain ⟨l1, g3, hl1, he⟩ := st_bind he
      cases st_pure he
      obtain ⟨l1', el, rl, bo3⟩ := copyLazyL_rel hi l ml l' ml' ob _ _ l1 hl hx.2 hl1
      simp only [copyB, lastB, q2, er, Option.map_some, el, Option.bind_some]
      refine ⟨_, rfl, ?_, by rw [bo2, bo3]⟩
      simp only [BdRel]
      exact ⟨_, _, _, rfl, h1, rl, rr⟩
end

/-- **`+copy` against `+laze-copy`.** -/
theorem copyL_rel {ρ : Nat → Nat → Prop} {B I : Nat} (hi : Inv ρ B I) {first nex : NextL CSet} {second : Lazy CSet}
    {a' b' : Laze CSet} {g g' : Gen (TreapMap mugF)} (ha : LzRel ρ first.laz a') (hb : LzRel ρ second b')
    (hc : copyL first second g = some (nex, g')) :
    ∃ c', lazeCopy a' b' = some c' ∧ LzRel ρ nex.laz c' ∧ g.bo ≤ g'.bo := by
  unfold copyL at hc
  obtain ⟨o, g1, eo, hc⟩ := st_bind hc
  obtain ⟨laz, g2, el, hc⟩ := st_bind hc
  cases st_pure hc
  obtain ⟨c', ec, rc, bo⟩ := copyLazyL_rel hi _ _ _ _ _ _ _ _ ha hb el
  exact ⟨c', ec, rc, by rw [bo, (emit_bo eo).2]; omega⟩

/-! ## `+into` -/

/-- The `roll` at the end of `+into-need` on the shapes. -/
theorem rollTack_ord : ∀ (tack : List (Bool × Need)) (acc : Need),
    needToOrd (tack.foldl (fun acc e => side e.1 acc e.2) acc) =
      (tack.map fun e => (e.1, needToOrd e.2)).foldl
        (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc) (needToOrd acc)
  | [], acc => rfl
  | e :: rest, acc => by
    rw [List.foldl_cons, rollTack_ord rest, List.map_cons, List.foldl_cons]
    congr 1
    unfold side
    cases e.1
    · simp only [Bool.false_eq_true, if_false]; exact needToOrd_consNeed _ _
    · simp only [if_true]; exact needToOrd_consNeed _ _

/-- **The loop of `+into-need` is the trap of `+laze-into` on the shape.** -/
theorem intoLoop_ord (o : Nat) : ∀ (axe : Nat), axe ≠ 0 → ∀ (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g g' : Gen (TreapMap mugF)) (d r : Need), intoLoop o axe ned tack ops g = some ((d, r), g') →
    intoGo axe (needToOrd ned) (tack.map fun e => (e.1, needToOrd e.2)) = some (needToOrd d, needToOrd r) ∧
      g'.bo = g.bo := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h0 ned tack ops g g' d r h
    rw [intoLoop.eq_def] at h
    rw [intoGo.eq_def]
    by_cases h1 : axe = 1
    · have h1' : axe ≤ 1 := by omega
      rw [dif_pos h1'] at h
      obtain ⟨u, g1, e1, h⟩ := st_bind h
      cases st_pure h
      rw [if_pos h1]
      exact ⟨by rw [rollTack, rollTack_ord]; rfl, addOps_bo e1⟩
    · have h1' : ¬ axe ≤ 1 := by omega
      have hm := mas_lt axe (by omega)
      have hm0 : mas axe ≠ 0 := by have := mas_pos axe (by omega); omega
      rw [dif_neg h1'] at h
      rw [if_neg h1, if_neg h0]
      cases ned with
      | none =>
        obtain ⟨i1, i2⟩ := ih _ hm hm0 _ _ _ _ _ _ _ h
        exact ⟨i1, i2⟩
      | this x =>
        dsimp only at h
        obtain ⟨l, g1, e1, h⟩ := st_bind h
        obtain ⟨r', g2, e2, h⟩ := st_bind h
        obtain ⟨i1, i2⟩ := ih _ hm hm0 _ _ _ _ _ _ _ h
        exact ⟨i1, by rw [i2, re_bo e2, re_bo e1]⟩
      | pair p q =>
        dsimp only at h
        obtain ⟨i1, i2⟩ := ih _ hm hm0 _ _ _ _ _ _ _ h
        refine ⟨?_, i2⟩
        by_cases hc : cap axe = 2
        · simpa [hc, needToOrd] using i1
        · simpa [hc, needToOrd] using i1
      | both x hh t =>
        dsimp only at h
        obtain ⟨⟨r1, n1⟩, g1, e1, h⟩ := st_bind h
        obtain ⟨⟨r2, n2⟩, g2, e2, h⟩ := st_bind h
        obtain ⟨i1, i2⟩ := ih _ hm hm0 _ _ _ _ _ _ _ h
        refine ⟨?_, by rw [i2, (must_ord e2).2, (must_ord e1).2]⟩
        by_cases hc : cap axe = 2
        · simpa [hc, needToOrd, (must_ord e1).1, (must_ord e2).1] using i1
        · simpa [hc, needToOrd, (must_ord e1).1, (must_ord e2).1] using i1

/-- The `rep` of `+into-sure` over the looks is that of `+laze-into`. -/
theorem intoLok_ord {axe : Nat} (h0 : axe ≠ 0) {lok ld lr : CSet} (h : intoLok axe lok = some (ld, lr)) :
    intoLokS axe lok = some (ld, if axe = 1 then lr else HoonSet.put lr axe) := by
  unfold intoLok at h
  unfold intoLokS
  have key : ∀ (l : List Nat) (init : Option (CSet × CSet)) (F : Option (CSet × CSet) → Nat → Option (CSet × CSet)),
      (∀ acc a, F acc a = intoStep axe acc a) → l.foldl F init = l.foldl (intoStep axe) init := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a r ih => intro init F hF; rw [List.foldl_cons, List.foldl_cons, hF, ih _ F hF]
  rw [key]
  · rw [h]; rfl
  · intro acc l
    unfold intoStep
    cases acc with
    | none => rfl
    | some pr =>
      obtain ⟨d, r⟩ := pr
      simp only [Option.bind_some, if_neg h0]
      cases gep axe l with
      | none => rfl
      | some u =>
        cases u with
        | none => rfl
        | some v =>
          simp only [Option.map_some]
          split <;> rfl

/-- `+into-sure` is the sure part of `+laze-into`. -/
theorem intoSure_ord {axe : Nat} {sur sd sr : Sure CSet} {o : Nat} {g g' : Gen (TreapMap mugF)}
    (h : intoSure axe sur o g = some ((sd, sr), g')) (hn : NN sur.ned) :
    axe ≠ 0 ∧ intoLokS axe sur.lok = some (sd.lok, sr.lok) ∧
      intoNed axe (needToOrd sur.ned) = some (needToOrd sd.ned, needToOrd sr.ned) ∧ NN sd.ned ∧ NN sr.ned ∧
      g'.bo = g.bo := by
  unfold intoSure at h
  obtain ⟨⟨ld, lr⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨⟨nd, nr⟩, g1⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  unfold intoNeed at hs
  by_cases h0 : axe = 0
  · rw [if_pos h0] at hs; cases hs
  · rw [if_neg h0] at hs
    refine ⟨h0, intoLok_ord h0 hl, ?_⟩
    unfold intoNed
    by_cases h1 : axe = 1
    · rw [if_pos h1] at hs ⊢
      cases st_pure hs
      exact ⟨rfl, hn, trivial, rfl⟩
    · rw [if_neg h1] at hs ⊢
      obtain ⟨i1, i2⟩ := intoLoop_ord o axe h0 _ _ _ _ _ _ _ hs
      obtain ⟨n1, n2⟩ := nn_intoLoop o axe _ _ _ _ _ _ _ hs hn (fun e he => by cases he)
      exact ⟨i1, n1, n2, i2⟩

mutual
/-- **`+into` against `+laze-into`**, the loop. -/
theorem intoLoopL_rel {ρ : Nat → Nat → Prop} {axe : Nat} : ∀ (a : Lazy CSet) (b : Laze CSet) (o : Nat)
    (g g' : Gen (TreapMap mugF)) (d r : Lazy CSet), LzRel ρ a b → Lazy.intoLoopL axe a o g = some ((d, r), g') →
    ∃ d' r', lazeInto axe b = some (d', r') ∧ LzRel ρ d d' ∧ LzRel ρ r r' ∧ g'.bo = g.bo
  | Lazy.mk s f bd, Laze.mk s' f' b', o, g, g', d, r, hr, hs => by
    obtain ⟨hn, e1, e2, hf, hb⟩ := lzRel_mk.1 hr
    simp only [Lazy.intoLoopL] at hs
    obtain ⟨⟨sd, sr⟩, g1, hss, hs⟩ := st_bind hs
    obtain ⟨h0, hl, en, nd, nr, bo1⟩ := intoSure_ord hss hn
    simp only [lazeInto, if_neg h0, e2, hl, Option.bind_some, e1, en, ← fkRel_isEmpty hf, ← bdRel_isEmpty hb]
    by_cases hemp : (f.isEmpty && bd.isEmpty) = true
    · simp only [hemp, if_true] at hs ⊢
      cases st_pure hs
      exact ⟨_, _, rfl, lzRel_ofSure nd rfl rfl, lzRel_ofSure nr rfl rfl, bo1⟩
    · simp only [hemp, if_false, Bool.false_eq_true] at hs ⊢
      obtain ⟨⟨fd, fr⟩, g2, hsf, hs⟩ := st_bind hs
      obtain ⟨⟨bdd, bdr⟩, g3, hsb, hs⟩ := st_bind hs
      cases st_pure hs
      obtain ⟨fs, ef, rfd, rfr, bo2⟩ := intoForks_rel f f' _ _ fd fr hf hsf
      obtain ⟨bs, eb, rbd, rbr, bo3⟩ := intoBonds_rel bd b' _ _ bdd bdr hb hsb
      simp only [ef, eb, Option.bind_some, Option.map_some]
      exact ⟨_, _, rfl, lazyPrune_rel (lzRel_mk.2 ⟨nd, rfl, rfl, rfd, rbd⟩),
        lazyPrune_rel (lzRel_mk.2 ⟨nr, rfl, rfl, rfr, rbr⟩), by rw [bo3, bo2, bo1]⟩
theorem intoForks_rel {ρ : Nat → Nat → Prop} {axe : Nat} : ∀ (f : List (Lazy.ForkE CSet))
    (f' : List ((Nat × Laze CSet) × (Nat × Laze CSet))) (g g' : Gen (TreapMap mugF)) (fd fr : List (Lazy.ForkE CSet)),
    FkRel ρ f f' → Lazy.intoForks axe f g = some ((fd, fr), g') →
    ∃ fs, intoF axe f' = some fs ∧ FkRel ρ fd (fs.map Prod.fst) ∧ FkRel ρ fr (fs.map Prod.snd) ∧ g'.bo = g.bo
  | [], f', g, g', fd, fr, hf, hs => by
    simp only [FkRel] at hf; subst hf
    simp only [Lazy.intoForks] at hs
    cases st_pure hs
    exact ⟨[], rfl, fkRel_nil, fkRel_nil, rfl⟩
  | ((oy, y), (on, n)) :: r, f', g, g', fd, fr, hf, hs => by
    simp only [FkRel] at hf
    obtain ⟨iy, y', jn, n', r', rfl, h1, h2, hy, hn, hr⟩ := hf
    simp only [Lazy.intoForks] at hs
    obtain ⟨⟨yd, yr⟩, g1, hsy, hs⟩ := st_bind hs
    obtain ⟨⟨nd, nr⟩, g2, hsn, hs⟩ := st_bind hs
    obtain ⟨⟨rd, rr⟩, g3, hsr, hs⟩ := st_bind hs
    cases st_pure hs
    obtain ⟨yd', yr', ey, ryd, ryr, bo1⟩ := intoLoopL_rel y y' oy _ _ yd yr hy hsy
    obtain ⟨nd', nr', en, rnd, rnr, bo2⟩ := intoLoopL_rel n n' on _ _ nd nr hn hsn
    obtain ⟨fs, ef, rfd, rfr, bo3⟩ := intoForks_rel r r' _ _ rd rr hr hsr
    simp only [intoF, ey, en, ef, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_, ?_, by rw [bo3, bo2, bo1]⟩
    · simp only [List.map_cons, FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, ryd, rnd, rfd⟩
    · simp only [List.map_cons, FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, ryr, rnr, rfr⟩
theorem intoBonds_rel {ρ : Nat → Nat → Prop} {axe : Nat} : ∀ (bd : List (Nat × Lazy CSet)) (b' : List (Nat × Laze CSet))
    (g g' : Gen (TreapMap mugF)) (bdd bdr : List (Nat × Lazy CSet)), BdRel ρ bd b' →
    Lazy.intoBonds axe bd g = some ((bdd, bdr), g') →
    ∃ bs, intoB axe b' = some bs ∧ BdRel ρ bdd (bs.map Prod.fst) ∧ BdRel ρ bdr (bs.map Prod.snd) ∧ g'.bo = g.bo
  | [], b', g, g', bdd, bdr, hb, hs => by
    simp only [BdRel] at hb; subst hb
    simp only [Lazy.intoBonds] at hs
    cases st_pure hs
    exact ⟨[], rfl, bdRel_nil, bdRel_nil, rfl⟩
  | (o, l) :: r, b', g, g', bdd, bdr, hb, hs => by
    simp only [BdRel] at hb
    obtain ⟨i, l', r', rfl, h1, hl, hr⟩ := hb
    simp only [Lazy.intoBonds] at hs
    obtain ⟨⟨ld, lr⟩, g1, hsl, hs⟩ := st_bind hs
    obtain ⟨⟨rd, rr⟩, g2, hsr, hs⟩ := st_bind hs
    cases st_pure hs
    obtain ⟨ld', lr', el, rld, rlr, bo1⟩ := intoLoopL_rel l l' o _ _ ld lr hl hsl
    obtain ⟨bs, eb, rbd, rbr, bo2⟩ := intoBonds_rel r r' _ _ rd rr hr hsr
    simp only [intoB, el, eb, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_, ?_, by rw [bo2, bo1]⟩
    · simp only [List.map_cons, BdRel]
      exact ⟨_, _, _, rfl, h1, rld, rbd⟩
    · simp only [List.map_cons, BdRel]
      exact ⟨_, _, _, rfl, h1, rlr, rbr⟩
end

/-- **`+into` against `+laze-into`.** -/
theorem intoL_rel {ρ : Nat → Nat → Prop} {nex : NextL CSet} {b : Laze CSet} {axe : Nat} {g g' : Gen (TreapMap mugF)}
    {d r : Lazy CSet} {o : Nat} (hr : LzRel ρ nex.laz b) (hs : intoL nex axe g = some ((d, r, o), g')) :
    ∃ d' r', lazeInto axe b = some (d', r') ∧ LzRel ρ d d' ∧ LzRel ρ r r' ∧ g.bo ≤ g'.bo := by
  unfold intoL at hs
  obtain ⟨o1, g1, e1, hs⟩ := st_bind hs
  obtain ⟨⟨d1, r1⟩, g2, e2, hs⟩ := st_bind hs
  cases st_pure hs
  obtain ⟨d', r', el, rd, rr, bo⟩ := intoLoopL_rel _ _ _ _ _ _ _ hr e2
  exact ⟨d', r', el, rd, rr, by rw [bo, (emit_bo e1).2]; omega⟩

/-! ## `+leap` -/

/-- `+need-cut` is `+need-ord-cut` on the shape. -/
theorem needCut_ord : ∀ (ned : Need) (axe : Nat), needOrdCut axe (needToOrd ned) =
    (needCut axe ned).map fun k => k.map fun e => (needToOrd e.1, needToOrd e.2)
  | Need.none, axe => by
    rw [needOrdCut.eq_def]
    by_cases h1 : axe = 1 <;> simp [needCut, needToOrd, h1]
  | Need.this r, axe => by
    rw [needOrdCut.eq_def]
    by_cases h1 : axe = 1 <;> simp [needCut, needToOrd, h1]
  | Need.both r h t, axe => by
    rw [needOrdCut.eq_def]
    by_cases h1 : axe = 1 <;> simp [needCut, needToOrd, h1]
  | Need.pair p q, axe => by
    rw [needOrdCut.eq_def]
    by_cases h1 : axe = 1
    · simp [needCut, needToOrd, h1]
    · by_cases h0 : axe = 0
      · simp [needCut, needToOrd, h1, h0]
      · by_cases hc : cap axe = 2
        · simp only [needCut, needToOrd, h1, h0, hc, if_true, if_false]
          rw [needCut_ord p (mas axe)]
          cases needCut (mas axe) p with
          | none => rfl
          | some k =>
            cases k with
            | none => rfl
            | some e => simp [needToOrd_consNeed, consOrd, consOrdB, needToOrd]
        · simp only [needCut, needToOrd, h1, h0, hc, if_true, if_false]
          rw [needCut_ord q (mas axe)]
          cases needCut (mas axe) q with
          | none => rfl
          | some k =>
            cases k with
            | none => rfl
            | some e => simp [needToOrd_consNeed, consOrd, consOrdB, needToOrd]

/-- The two needs of `+need-cut` are `NN`. -/
theorem nn_needCut : ∀ (ned : Need) (axe : Nat) (don rec : Need), NN ned →
    needCut axe ned = some (some (don, rec)) → NN don ∧ NN rec
  | Need.none, axe, don, rec, hn, h => by
    simp only [needCut, ite_self] at h
    cases h
    exact ⟨trivial, trivial⟩
  | Need.this r, axe, don, rec, hn, h => by
    simp only [needCut] at h
    split at h
    · cases h; exact ⟨trivial, trivial⟩
    · cases h
  | Need.both r hh t, axe, don, rec, hn, h => by
    simp only [needCut] at h
    split at h
    · cases h; exact ⟨hn, trivial⟩
    · cases h
  | Need.pair p q, axe, don, rec, hn, h => by
    simp only [needCut] at h
    split at h
    · cases h; exact ⟨hn, trivial⟩
    · split at h
      · cases h
      · split at h
        · obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h
          cases k with
          | none => cases e
          | some e' =>
            cases e
            obtain ⟨n1, n2⟩ := nn_needCut p (mas axe) e'.1 e'.2 hn.1 (by rw [hk])
            exact ⟨n1, nn_consNeed n2 hn.2.1⟩
        · obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h
          cases k with
          | none => cases e
          | some e' =>
            cases e
            obtain ⟨n1, n2⟩ := nn_needCut q (mas axe) e'.1 e'.2 hn.2.1 (by rw [hk])
            exact ⟨n1, nn_consNeed hn.1 n2⟩

/-- `+need-from` is `+need-ord-from` on the shape. -/
theorem needFrom_ord {s : Nat} {don nf : Need} (hn : NN don) (h : needFrom s don = some nf) :
    needOrdFrom s (needToOrd don) = some (needToOrd nf) ∧ NN nf := by
  unfold needFrom at h
  unfold needOrdFrom
  by_cases h0 : don = Need.none
  · rw [if_pos h0] at h
    cases h
    rw [if_pos (needToOrd_eq_none.2 h0)]
    exact ⟨rfl, hn⟩
  · rw [if_neg h0] at h
    rw [if_neg (fun e => h0 (needToOrd_eq_none.1 e))]
    by_cases hs : s = 0
    · rw [if_pos hs] at h; cases h
    · rw [if_neg hs] at h
      cases h
      exact ⟨fromPath_ord don s hs, (nn_fromPath don hn h0 s).1⟩

mutual
/-- **`+lazy-leap` against `+laze-leap`.** -/
theorem lazyLeap_rel {ρ : Nat → Nat → Prop} {p s : Nat} : ∀ (a : Lazy CSet) (b : Laze CSet) (ab ar : Lazy CSet),
    LzRel ρ a b → lazyLeap p s a = some (ab, ar) →
    ∃ b' r', lazeLeap p s b = some (b', r') ∧ LzRel ρ ab b' ∧ LzRel ρ ar r'
  | Lazy.mk sur fk bd, Laze.mk sur' fk' bd', ab, ar, hr, hs => by
    obtain ⟨hn, e1, e2, hf, hb⟩ := lzRel_mk.1 hr
    simp only [lazyLeap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨cut, hcut, ⟨sb, sr⟩, hsur, fs, hfs, bs, hbs, e⟩ := hs
    cases e
    obtain ⟨fs', ef, rfb, rfr⟩ := leapForks_rel fk fk' fs hf hfs
    obtain ⟨bs', eb, rbb, rbr⟩ := leapBonds_rel bd bd' bs hb hbs
    have hcut' : needOrdCut p sur'.ned = some (cut.map fun e => (needToOrd e.1, needToOrd e.2)) := by
      rw [e1, needCut_ord, hcut]; rfl
    cases cut with
    | none =>
      cases hsur
      refine ⟨lazePrune (Laze.mk SureO.bunt (fs'.map Prod.fst) (bs'.map Prod.fst)),
        lazePrune (Laze.mk sur' (fs'.map Prod.snd) (bs'.map Prod.snd)), ?_,
        lazyPrune_rel ((lzRel_mk (ρ := ρ)).2 ⟨trivial, rfl, rfl, rfb, rbb⟩),
        lazyPrune_rel ((lzRel_mk (ρ := ρ)).2 ⟨hn, e1, e2, rfr, rbr⟩)⟩
      simp only [lazeLeap, Option.bind_eq_bind, Option.pure_def, hcut', Option.map_none, Option.bind_some, ef, eb]
    | some dr =>
      obtain ⟨don, rec⟩ := dr
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsur
      obtain ⟨⟨lb, lr⟩, hlok, nf, hnf, e⟩ := hsur
      cases e
      obtain ⟨nd, nr⟩ := nn_needCut _ _ _ _ hn hcut
      obtain ⟨enf, nnf⟩ := needFrom_ord nd hnf
      refine ⟨lazePrune (Laze.mk ⟨needToOrd nf, lb⟩ (fs'.map Prod.fst) (bs'.map Prod.fst)),
        lazePrune (Laze.mk ⟨needToOrd rec, lr⟩ (fs'.map Prod.snd) (bs'.map Prod.snd)), ?_,
        lazyPrune_rel ((lzRel_mk (ρ := ρ)).2 ⟨nnf, rfl, rfl, rfb, rbb⟩),
        lazyPrune_rel ((lzRel_mk (ρ := ρ)).2 ⟨nr, rfl, rfl, rfr, rbr⟩)⟩
      simp only [lazeLeap, Option.bind_eq_bind, Option.pure_def, hcut', Option.map_some, Option.bind_some, e2, hlok,
        enf, ef, eb]
theorem leapForks_rel {ρ : Nat → Nat → Prop} {p s : Nat} : ∀ (f : List ((Nat × Lazy CSet) × (Nat × Lazy CSet)))
    (f' : List ((Nat × Laze CSet) × (Nat × Laze CSet)))
    (fs : List (((Nat × Lazy CSet) × (Nat × Lazy CSet)) × ((Nat × Lazy CSet) × (Nat × Lazy CSet)))),
    FkRel ρ f f' → leapForks p s f = some fs →
    ∃ fs', leapSF p s f' = some fs' ∧ FkRel ρ (fs.map Prod.fst) (fs'.map Prod.fst) ∧
      FkRel ρ (fs.map Prod.snd) (fs'.map Prod.snd)
  | [], f', fs, hf, hs => by
    simp only [FkRel] at hf; subst hf
    simp only [leapForks] at hs
    cases hs
    exact ⟨[], rfl, fkRel_nil, fkRel_nil⟩
  | ((oy, y), (on, n)) :: r, f', fs, hf, hs => by
    simp only [FkRel] at hf
    obtain ⟨iy, y', jn, n', r', rfl, h1, h2, hy, hn, hr⟩ := hf
    simp only [leapForks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨⟨yb, yr⟩, hsy, ⟨nb, nr⟩, hsn, rs, hsr, e⟩ := hs
    cases e
    obtain ⟨yb', yr', ey, ryb, ryr⟩ := lazyLeap_rel y y' yb yr hy hsy
    obtain ⟨nb', nr', en, rnb, rnr⟩ := lazyLeap_rel n n' nb nr hn hsn
    obtain ⟨fs', ef, rfb, rfr⟩ := leapForks_rel r r' rs hr hsr
    simp only [leapSF, ey, en, ef, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [List.map_cons, FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, ryb, rnb, rfb⟩
    · simp only [List.map_cons, FkRel]
      exact ⟨_, _, _, _, _, rfl, h1, h2, ryr, rnr, rfr⟩
theorem leapBonds_rel {ρ : Nat → Nat → Prop} {p s : Nat} : ∀ (bd : List (Nat × Lazy CSet)) (b' : List (Nat × Laze CSet))
    (bs : List ((Nat × Lazy CSet) × (Nat × Lazy CSet))), BdRel ρ bd b' → leapBonds p s bd = some bs →
    ∃ bs', leapSB p s b' = some bs' ∧ BdRel ρ (bs.map Prod.fst) (bs'.map Prod.fst) ∧
      BdRel ρ (bs.map Prod.snd) (bs'.map Prod.snd)
  | [], b', bs, hb, hs => by
    simp only [BdRel] at hb; subst hb
    simp only [leapBonds] at hs
    cases hs
    exact ⟨[], rfl, bdRel_nil, bdRel_nil⟩
  | (o, l) :: r, b', bs, hb, hs => by
    simp only [BdRel] at hb
    obtain ⟨i, l', r', rfl, h1, hl, hr⟩ := hb
    simp only [leapBonds, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨⟨lb, lr⟩, hsl, rs, hsr, e⟩ := hs
    cases e
    obtain ⟨lb', lr', el, rlb, rlr⟩ := lazyLeap_rel l l' lb lr hl hsl
    obtain ⟨bs', eb, rbb, rbr⟩ := leapBonds_rel r r' rs hr hsr
    simp only [leapSB, el, eb, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [List.map_cons, BdRel]
      exact ⟨_, _, _, rfl, h1, rlb, rbb⟩
    · simp only [List.map_cons, BdRel]
      exact ⟨_, _, _, rfl, h1, rlr, rbr⟩
end

/-- The results of `+leap` and of `+laze-leaps` correspond: both `~`, or the rests and the parts. -/
def LeapRel (ρ : Nat → Nat → Prop) (res : Option (Lazy CSet × List (Lazy CSet)))
    (res' : Option (Laze CSet × List (Laze CSet))) : Prop :=
  (res = Option.none ∧ res' = Option.none) ∨
    ∃ rest bs rest' bs', res = some (rest, bs) ∧ res' = some (rest', bs') ∧ LzRel ρ rest rest' ∧
      Forall2 (LzRel ρ) bs bs'

/-- The loop of `+leap` over the parts. -/
theorem leapLoop_rel {ρ : Nat → Nat → Prop} {sur : Sure CSet} {sur' : SureO CSet} (hn : NN sur.ned)
    (e1 : sur'.ned = needToOrd sur.ned) (e2 : sur'.lok = sur.lok) : ∀ (pas : List (Nat × Nat)) (lab : Lazy CSet)
    (lab' : Laze CSet) (bys : List (Lazy CSet)) (bys' : List (Laze CSet)), LzRel ρ lab lab' →
    Forall2 (LzRel ρ) bys bys' → ∀ res, leapLoop sur pas lab bys = some res →
    ∃ res', leapsLoop sur' pas lab' bys' = some res' ∧ LeapRel ρ res res'
  | [], lab, lab', bys, bys', hl, hb, res, h => by
    simp only [leapLoop] at h
    simp only [leapsLoop, ← forall2_isEmpty hb]
    split at h
    · rename_i he
      cases h
      rw [if_pos he]
      exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i he
      cases h
      rw [if_neg he]
      cases lab with
      | mk s0 f0 b0 =>
      cases lab' with
      | mk s0' f0' b0' =>
      obtain ⟨-, -, -, hf, hbd⟩ := lzRel_mk.1 hl
      exact ⟨_, rfl, Or.inr ⟨_, _, _, _, rfl, rfl, lzRel_mk.2 ⟨hn, e1, e2, hf, hbd⟩, hb⟩⟩
  | (p, s) :: rest, lab, lab', bys, bys', hl, hb, res, h => by
    simp only [leapLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, r⟩, hlp, h⟩ := h
    obtain ⟨b', r', el, rb, rr⟩ := lazyLeap_rel lab lab' b r hl hlp
    simp only [leapsLoop, el, Option.bind_some, ← lazyEmpty_rel rb]
    split at h
    · rename_i he
      rw [if_pos he]
      exact leapLoop_rel hn e1 e2 rest lab lab' bys bys' hl hb res h
    · rename_i he
      rw [if_neg he]
      exact leapLoop_rel hn e1 e2 rest r r' (b :: bys) (b' :: bys') rr (Forall2.cons rb hb) res h

/-- **`+leap` against `+laze-leaps`.** -/
theorem leap_rel {ρ : Nat → Nat → Prop} {a : Lazy CSet} {b : Laze CSet} {q r : Nomm} (h : LzRel ρ a b)
    {res : Option (Lazy CSet × List (Lazy CSet))} (hl : leap a q r = some res) :
    ∃ res', lazeLeaps b q r = some res' ∧ LeapRel ρ res res' := by
  cases a with
  | mk s f bd =>
  cases b with
  | mk s' f' b' =>
  obtain ⟨hn, e1, e2, hf, hb⟩ := lzRel_mk.1 h
  unfold leap at hl
  have hl0 : (if (f.isEmpty && bd.isEmpty) = true then some Option.none else
      (passBoth q r).bind fun pas => leapLoop s pas (Lazy.mk Sure.bunt f bd) []) = some res := hl
  have hemp : (f'.isEmpty && b'.isEmpty) = (f.isEmpty && bd.isEmpty) := by
    rw [fkRel_isEmpty hf, bdRel_isEmpty hb]
  show ∃ res', (if (f'.isEmpty && b'.isEmpty) = true then some Option.none else
      (passBoth q r).bind fun pas => leapsLoop s' pas (Laze.mk SureO.bunt f' b') []) = some res' ∧ LeapRel ρ res res'
  by_cases he : (f.isEmpty && bd.isEmpty) = true
  · rw [if_pos he] at hl0
    cases hl0
    rw [if_pos (hemp.trans he)]
    exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rw [if_neg he] at hl0
    rw [if_neg (fun h' => he (hemp.symm.trans h'))]
    obtain ⟨pas, hp, hl1⟩ := Option.bind_eq_some_iff.1 hl0
    rw [hp, Option.bind_some]
    have hlab : LzRel ρ (Lazy.mk Sure.bunt f bd) (Laze.mk SureO.bunt f' b') :=
      lzRel_mk.2 ⟨trivial, rfl, rfl, hf, hb⟩
    exact leapLoop_rel hn e1 e2 pas _ _ [] [] hlab Forall2.nil res hl1

/-- **`+copy` of every part of `+leap`** (`copyAll`) against the fold of `+laze-copy`. -/
theorem copyAll_rel {ρ : Nat → Nat → Prop} {B I : Nat} (hi : Inv ρ B I) : ∀ {bys : List (Lazy CSet)}
    {bys' : List (Laze CSet)}, Forall2 (LzRel ρ) bys bys' → ∀ (nex nex1 : NextL CSet) (l : Laze CSet)
    (g g' : Gen (TreapMap mugF)), LzRel ρ nex.laz l → copyAll nex bys g = some (nex1, g') →
    ∃ l1, bys'.foldlM (fun acc by_ => lazeCopy acc by_) l = some l1 ∧ LzRel ρ nex1.laz l1 ∧ g.bo ≤ g'.bo
  | _, _, Forall2.nil, nex, nex1, l, g, g', hl, h => by
    simp only [copyAll] at h
    cases st_pure h
    exact ⟨l, rfl, hl, Nat.le_refl _⟩
  | _, _, Forall2.cons hb ht, nex, nex1, l, g, g', hl, h => by
    simp only [copyAll] at h
    obtain ⟨nx, g1, e1, h⟩ := st_bind h
    obtain ⟨c', ec, rc, bo1⟩ := copyL_rel hi hl hb e1
    obtain ⟨l1, el, r1, bo2⟩ := copyAll_rel hi ht nx nex1 c' g1 g' rc h
    refine ⟨l1, ?_, r1, Nat.le_trans bo1 bo2⟩
    simp only [List.foldlM_cons, ec, Option.bind_eq_bind, Option.bind_some]
    exact el

end Comp
end SkaModel
end Formalization
