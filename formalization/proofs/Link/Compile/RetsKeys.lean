import proofs.Link.Compile.Closing
import proofs.Total.InstanceX
import proofs.Total.PokeGlue

/-!
# `rets.cache` in a step of the compile on demand, with no order of the SCCs

The Hoon runs `+rets-scc` in front of the sweeps of each SCC it compiles, in the order in which the SCCs are compiled
on demand, each time from the `rets.cache` it has.  The model of the arm writes the table once, behind the run:
`retsBack`, `+rets-scc` at the SCCs of the bells compiled.  The two end tables are one map, since `+rets-scc`

* keeps every entry it finds, and an entry is a function of the tables of the compiler alone (`retsGood_agree`);
* writes the members of its SCC and what is needed under them and nothing else: every set of bells that is closed
  under "member of the SCC" and "callee" (`KClosed`) and has the keys of the start and the members has the keys of the
  end (`retsScc_min`).

**`RetsStep T S X r r'`** says this of the step from the table `r` to the table `r'` at the bells `X`; it composes
(`RetsStep.trans`) and two steps from one table at bells that generate the same set end in one table
(`RetsStep.unique`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-- A set of bells closed under "member of the SCC" and "callee that `+rets-scc` takes". -/
structure KClosed (kids S : Bell → List Bell) (K : Bell → Prop) : Prop where
  mem : ∀ b, K b → ∀ m ∈ S b, K m
  kid : ∀ b, K b → ∀ c ∈ kids b, K c

theorem has_append {a b : RTbl} {x : Bell} (h : RetsHas (a ++ b) x) : (∃ v, (x, v) ∈ a) ∨ RetsHas b x := by
  induction a with
  | nil => exact Or.inr h
  | cons p a ih =>
    obtain ⟨k, v⟩ := p
    unfold RetsHas at h
    rw [List.cons_append, rget] at h
    by_cases e : k = x
    · subst e
      exact Or.inl ⟨v, List.mem_cons_self⟩
    · rw [ite_eq_right e] at h
      rcases ih h with ⟨w, hw⟩ | h
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw⟩
      · exact Or.inr h

/-- **`+rets-scc` writes nothing outside a closed set** that has the keys of the start and the members. -/
theorem retsScc_min {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids S : Bell → List Bell} {K : Bell → Prop}
    (hK : KClosed kids S K) : ∀ (fuel : Nat) (scc : List Bell) (r r' : RTbl), (∀ m ∈ scc, K m) →
      (∀ b, RetsHas r b → K b) → retsScc inl hot kids S fuel scc r = some r' → ∀ b, RetsHas r' b → K b := by
  intro fuel
  induction fuel with
  | zero => intro scc r r' _ _ h; simp [retsScc] at h
  | succ fuel ih =>
    intro scc r r' hm hr h
    unfold retsScc at h
    split at h
    · cases h
      exact hr
    · obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hr1 : ∀ b, RetsHas r1 b → K b := by
        refine rfold_inv (I := fun z => ∀ b, RetsHas z b → K b) scc (fun z m z' hms hz hz' => ?_) r r1 hr h1
        obtain ⟨nm, -, hz'⟩ := Option.bind_eq_some_iff.mp hz'
        refine rfold_inv (I := fun z => ∀ b, RetsHas z b → K b) (kids m) (fun y c y' hc hy hy' => ?_) z z' hz hz'
        split at hy'
        · cases hy'
          exact hy
        · exact ih (S c) y y' (hK.mem c (hK.kid m (hm m hms) c hc)) hy hy'
      unfold retsFix at h2
      obtain ⟨loc, -, rfl⟩ := Option.map_eq_some_iff.mp h2
      intro b hb
      rcases has_append hb with ⟨v, hv⟩ | hb
      · obtain ⟨a, ha, e⟩ := List.mem_map.mp hv
        cases e
        exact hm _ ha
      · exact hr1 b hb

variable (T : Drv.Tab) (S : Bell → List Bell × List Bell)

/-- `rets.cache` of a state, as the table `+rets-scc` of the model reads. -/
noncomputable def rtab (m : FinMap Bell Rets) : RTbl := Treap.tap m

theorem rget_rtab (m : FinMap Bell Rets) (b : Bell) : rget (rtab m) b = Treap.get m b := by
  rw [rget_eq_get]
  exact get_tap m b

/-- What holds of `rets.cache` (`RetsGood`), on the tables of the driver; a key is a bell with code. -/
def RGood (r : RTbl) : Prop :=
  RetsGood T.inl (fun b => (T.hot b).isSome) (fun b => (T.code b).isSome = true) (retsKids T) (fun b => (S b).1) r

/-- **What `+rets-scc` needs of the tables of the driver**: the rank of the callees. -/
def RRank : Prop :=
  ∃ rk : Bell → Nat, KidRank (fun b => (T.code b).isSome = true) (retsKids T) (fun b => (S b).1) rk

/-- **The table `R` the driver compiles with**: good, with an entry at every bell with code. -/
structure RTable (R : RTbl) : Prop where
  rank : RRank T S
  good : RGood T S R
  all : ∀ b, (T.code b).isSome = true → RetsHas R b

/-- **A step of `rets.cache` at the bells `X`** (those compiled in it): what is good stays good, every entry
stays, the bells `X` have entries, and nothing is written that is not needed under `X`. -/
structure RetsStep (X : Bell → Prop) (r r' : FinMap Bell Rets) : Prop where
  good : RGood T S (rtab r) → RGood T S (rtab r')
  ext : ∀ b v, Treap.get r b = some v → Treap.get r' b = some v
  has : ∀ b, X b → Treap.get r' b ≠ none
  least : ∀ K : Bell → Prop, KClosed (retsKids T) (fun b => (S b).1) K → (∀ b, Treap.get r b ≠ none → K b) →
    (∀ b, X b → K b) → ∀ b, Treap.get r' b ≠ none → K b

variable {T S}

theorem hasR_iff (m : FinMap Bell Rets) (b : Bell) : RetsHas (rtab m) b ↔ Treap.get m b ≠ none := by
  unfold RetsHas
  rw [rget_rtab]
  cases Treap.get m b with
  | none => exact ⟨fun h => (by cases h), fun h => absurd rfl h⟩
  | some v => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

theorem RetsStep.refl {X : Bell → Prop} {r : FinMap Bell Rets} (h : ∀ b, X b → Treap.get r b ≠ none) :
    RetsStep T S X r r :=
  ⟨id, fun _ _ h => h, h, fun _ _ h _ => h⟩

/-- Two steps, one after the other. -/
theorem RetsStep.trans {X Y Z : Bell → Prop} {r r1 r2 : FinMap Bell Rets} (h1 : RetsStep T S X r r1)
    (h2 : RetsStep T S Y r1 r2) (hZ : ∀ b, Z b ↔ X b ∨ Y b) : RetsStep T S Z r r2 where
  good := fun h => h2.good (h1.good h)
  ext := fun b v h => h2.ext b v (h1.ext b v h)
  has := fun b hb => by
    rcases (hZ b).mp hb with h | h
    · cases e : Treap.get r1 b with
      | none => exact absurd e (h1.has b h)
      | some v =>
        rw [h2.ext b v e]
        exact fun e => by cases e
    · exact h2.has b h
  least := fun K hK hr hX => h2.least K hK (h1.least K hK hr fun b hb => hX b ((hZ b).mpr (Or.inl hb)))
    fun b hb => hX b ((hZ b).mpr (Or.inr hb))

theorem RetsStep.congr {X Y : Bell → Prop} {r r1 : FinMap Bell Rets} (h : RetsStep T S X r r1)
    (hXY : ∀ b, X b ↔ Y b) : RetsStep T S Y r r1 where
  good := h.good
  ext := h.ext
  has := fun b hb => h.has b ((hXY b).mpr hb)
  least := fun K hK hr hX => h.least K hK hr fun b hb => hX b ((hXY b).mp hb)

/-- The entries of a step's end are those of the table the driver compiles with. -/
theorem RTable.agree {R : RTbl} (hR : RTable T S R) {r : FinMap Bell Rets} (hg : RGood T S (rtab r)) {b : Bell}
    (hb : Treap.get r b ≠ none) : Drv.get R b = Treap.get r b := by
  obtain ⟨rk, hK⟩ := hR.rank
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hb
  have hv' : rget (rtab r) b = some v := by rw [rget_rtab]; exact hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hR.all b (hg.dom b ((hasR_iff r b).mpr hb)))
  rw [← rget_eq_get, hw, hv, retsGood_agree hK (fun _ _ hm _ hc => retsKids_inl hm hc) hR.good hg (rk b) b w v
    (Nat.le_refl _) hw hv']

/-- The keys of a good table are a closed set. -/
theorem RGood.closed {r : RTbl} (h : RGood T S r) : KClosed (retsKids T) (fun b => (S b).1) (RetsHas r) :=
  ⟨RetsGood.whole h, RetsGood.closed h⟩

/-- **Two steps from one table at the same bells end in one table.** -/
theorem RetsStep.unique (hK : RRank T S) {X : Bell → Prop} {r r1 r2 : FinMap Bell Rets}
    (hg : RGood T S (rtab r)) (h1 : RetsStep T S X r r1) (h2 : RetsStep T S X r r2) : r1 = r2 := by
  obtain ⟨rk, hK⟩ := hK
  have g1 := h1.good hg
  have g2 := h2.good hg
  have sub : ∀ {a b : FinMap Bell Rets}, RetsStep T S X r a → RetsStep T S X r b → ∀ k,
      Treap.get a k ≠ none → Treap.get b k ≠ none := fun {a b} ha hb k hk =>
    (hasR_iff b k).mp (ha.least _ (hb.good hg).closed
      (fun k hk => (hasR_iff b k).mpr (by
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hk
        rw [hb.ext k v hv]
        exact fun e => by cases e))
      (fun k hk => (hasR_iff b k).mpr (hb.has k hk)) k hk)
  refine Treap.ext _ _ fun k => ?_
  cases e1 : Treap.get r1 k with
  | none =>
    cases e2 : Treap.get r2 k with
    | none => rfl
    | some v => exact absurd e1 (sub h2 h1 k (by rw [e2]; exact fun e => by cases e))
  | some v =>
    obtain ⟨w, e2⟩ := Option.ne_none_iff_exists'.mp (sub h1 h2 k (by rw [e1]; exact fun e => by cases e))
    rw [e2, retsGood_agree hK (fun _ _ hm _ hc => retsKids_inl hm hc) g1 g2 (rk k) k v w (Nat.le_refl _)
      (by rw [rget_rtab]; exact e1) (by rw [rget_rtab]; exact e2)]

/-- **`+rets-scc` at SCCs, one after the other, is a step at their members**, for a map that reads as the table
it leaves. -/
theorem retsStep_of_tab (hK : RRank T S) {n : Nat} {l : List (List Bell)} {r r' : FinMap Bell Rets} {rs : RTbl}
    (hcl : ∀ X ∈ l, ∀ m ∈ X, (T.code m).isSome = true ∧ (S m).1 = X) (hg : RGood T S (rtab r))
    (h : retsTab T S n l (rtab r) = some rs) (hrs : ∀ b, Treap.get r' b = rget rs b) :
    RetsStep T S (fun b => ∃ X ∈ l, b ∈ X) r r' := by
  obtain ⟨rk, hK⟩ := hK
  obtain ⟨h1, h2, h3⟩ := retsTab_good hK hcl hg h
  have ers : ∀ b, rget (rtab r') b = rget rs b := fun b => (rget_rtab r' b).trans (hrs b)
  have ehas : ∀ b, RetsHas (rtab r') b ↔ RetsHas rs b := fun b => by unfold RetsHas; rw [ers]
  have ef : rget (rtab r') = rget rs := funext ers
  refine ⟨fun _ => ⟨fun b hb => h1.dom b ((ehas b).mp hb), fun b hb m hm => (ehas m).mpr (h1.whole b ((ehas b).mp hb) m hm),
    fun b hb c hc => (ehas c).mpr (h1.closed b ((ehas b).mp hb) c hc), fun b v hv => ?_⟩,
    fun b v hv => ?_, fun b hb => ?_, fun K hKc hr hX b hb => ?_⟩
  · rw [ef] at hv ⊢
    exact h1.fixed b v hv
  · rw [hrs b]
    exact h2 b v (by rw [rget_rtab]; exact hv)
  · obtain ⟨X, hX, hb⟩ := hb
    exact (hasR_iff r' b).mp ((ehas b).mpr (h3 X hX b hb).1)
  · refine rfold_inv (I := fun z => ∀ b, RetsHas z b → K b) l (fun z X z' hXl hz hz' =>
      retsScc_min hKc n X z z' (fun m hm => hX m ⟨X, hXl, hm⟩) hz hz') (rtab r) rs
      (fun b hb => hr b ((hasR_iff r b).mp hb)) h b ((ehas b).mp ((hasR_iff r' b).mpr hb))

end Formalization.Link
