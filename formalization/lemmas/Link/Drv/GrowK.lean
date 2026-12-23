import lemmas.Link.Drv.Grow

/-!
# `Grow` for a part whose state changes its type, and along a fold (track DRV, run two)

`Grow.lean` states the model's side of a door arm for a walk `ε → StateT σ Option α`.  The passes of
`+compile-scc-in` above the door (`member`, the `%may` roll, the sweep loop, `final`) are folds in `Option` whose
state is not one type (`map-local` and the running sure needs; then the ticks beside them; then the straights
made).  `GrowK M g t B r` is `Grow` for `M : ε → σ → Option ρ`: it returns `r` under the environment `t` and
nowhere under an environment of `B`.  A `Grow` IS a `GrowK` (`Grow.toK`, by unfolding `StateT`).

* `GrowK.bind`: the step over a Kleisli composition, with the monotony of the front part and nothing else.
* `GrowK.map`, `GrowK.comap` (an environment read through a function, `Drv.envOf T scc ml top` at the walk),
  `GrowK.pre`, `GrowK.congr`.
* `ArmGrowK`, `armGrowK_const`, `armGrowK_bind`, `ArmGrowK.map`, `ArmGrowK.run`.
* **`armGrowK_foldlM`**: a fold whose every step is an `ArmGrowK` is one.  The steps are taken where the fold
  under a DRIVING environment `V` returns (the model's run under the plan's cache: the member steps return the
  same under every environment between the Nock's own and `V`), and the Nock's side is a loop invariant `I`.
* `armGrowK_congr`, `armGrow_congr`: two parts that agree under every environment above the cache at the entry
  have the same arm's theorem (a branch condition on a field that does not change with the cache).
* `GrowLaws.and`: the laws with a conjunct on the asks (`asks ⊆ asksOf T so`, the clause NAMED of `Dem.miss`).

Everything here is about functions and options: no model of the compiler is opened.
-/

namespace Formalization.Link

open Formalization.SkaModel.Total (SLe)

variable {ε ε' σ σ' ρ ρ' τ α β κ ι : Type}

/-- **`Grow` for a part `ε → σ → Option ρ`**: it returns `r` under `t`, and nowhere under an environment of `B`. -/
def GrowK (M : ε → σ → Option ρ) (g : σ) (t : ε) (B : ε → Prop) (r : ρ) : Prop :=
  M t g = some r ∧ ∀ e2, B e2 → M e2 g = Option.none

/-- A `Grow` is a `GrowK`. -/
theorem Grow.toK {M : ε → StateT σ Option α} {g : σ} {t : ε} {B : ε → Prop} {r : α × σ} (h : Grow M g t B r) :
    GrowK (fun e s => M e s) g t B r := h

/-- The monotony of a part: where it returns under an environment, it returns the same under a larger one. -/
def MonoK (Le : ε → ε → Prop) (p : ε → σ → Option ρ) : Prop :=
  ∀ e e', Le e e' → ∀ g r, p e g = some r → p e' g = some r

theorem MonoK.ofSLe {Le : ε → ε → Prop} {p : ε → StateT σ Option α} (h : ∀ e e', Le e e' → SLe (p e) (p e')) :
    MonoK Le (fun e s => p e s) := fun e e' hl g r hr => h e e' hl g r hr

theorem GrowK.congr {M M' : ε → σ → Option ρ} {g : σ} {t : ε} {B : ε → Prop} {r : ρ} (h : GrowK M g t B r)
    (he : ∀ e, M' e g = M e g) : GrowK M' g t B r :=
  ⟨(he t).trans h.1, fun e2 h2 => (he e2).trans (h.2 e2 h2)⟩

theorem GrowK.weaken {M : ε → σ → Option ρ} {g : σ} {t : ε} {B B' : ε → Prop} {r : ρ} (h : GrowK M g t B r)
    (hB : ∀ e2, B' e2 → B e2) : GrowK M g t B' r :=
  ⟨h.1, fun e2 h2 => h.2 e2 (hB e2 h2)⟩

/-- A part that does not read the environment. -/
theorem GrowK.const {m : σ → Option ρ} {g : σ} {r : ρ} (h : m g = some r) (t : ε) :
    GrowK (fun _ => m) g t (fun _ => False) r :=
  ⟨h, fun _ hf => hf.elim⟩

/-- **The step over a Kleisli composition.** -/
theorem GrowK.bind (Le : ε → ε → Prop) {p : ε → σ → Option ρ} {q : ε → ρ → Option ρ'} {g : σ} {x : ρ}
    {t1 t : ε} {B1 B2 : ε → Prop} {r : ρ'}
    (hp : GrowK p g t1 B1 x) (hq : GrowK q x t B2 r) (hm : MonoK Le p) (ht : Le t1 t)
    (hB : ∀ e2, B2 e2 → Le t1 e2) :
    GrowK (fun e s => (p e s).bind (q e)) g t (fun e2 => B1 e2 ∨ B2 e2) r := by
  refine ⟨?_, fun e2 h => ?_⟩
  · show (p t g).bind (q t) = some r
    rw [hm t1 t ht g x hp.1]
    exact hq.1
  · show (p e2 g).bind (q e2) = Option.none
    rcases h with h | h
    · rw [hp.2 e2 h]
      rfl
    · rw [hm t1 e2 (hB e2 h) g x hp.1]
      exact hq.2 e2 h

/-- A function of the product. -/
theorem GrowK.map {M : ε → σ → Option ρ} {g : σ} {t : ε} {B : ε → Prop} {r : ρ} (h : GrowK M g t B r)
    (k : ρ → ρ') : GrowK (fun e s => (M e s).map k) g t B (k r) := by
  refine ⟨?_, fun e2 h2 => ?_⟩
  · show (M t g).map k = some (k r)
    rw [h.1]
    rfl
  · show (M e2 g).map k = Option.none
    rw [h.2 e2 h2]
    rfl

/-- A function of the state in front. -/
theorem GrowK.pre {M : ε → σ → Option ρ} {g : σ'} {t : ε} {B : ε → Prop} {r : ρ} (k : σ' → σ)
    (h : GrowK M (k g) t B r) : GrowK (fun e s => M e (k s)) g t B r := h

/-- **The environment read through a function** (`Drv.envOf T scc ml top` of the cache, at the walk). -/
theorem GrowK.comap {M : ε → σ → Option ρ} {g : σ} (φ : ε' → ε) {t : ε'} {B : ε → Prop} {r : ρ}
    (h : GrowK M g (φ t) B r) : GrowK (fun e s => M (φ e) s) g t (fun e2 => B (φ e2)) r :=
  ⟨h.1, fun e2 h2 => h.2 (φ e2) h2⟩

/-! ## The form of an arm's theorem -/

/-- **The conclusion of an arm's theorem, for a part `ε → σ → Option ρ`.** -/
def ArmGrowK (R : κ → List ι → κ → Prop) (P : κ → Prop) (E : κ → ε) (B : List ι → κ → ε → Prop)
    (M : ε → σ → Option ρ) (g : σ) (c : κ) (r : ρ) (run : κ → Prop) : Prop :=
  ∃ c' asks, R c asks c' ∧ P c' ∧ GrowK M g (E c') (B asks c') r ∧ run c'

/-- An `ArmGrow` is an `ArmGrowK`. -/
theorem ArmGrow.toK {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → StateT σ Option α} {g : σ} {c : κ} {r : α × σ} {run : κ → Prop} (h : ArmGrow R P E B M g c r run) :
    ArmGrowK R P E B (fun e s => M e s) g c r run := h

theorem ArmGrowK.congr {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M M' : ε → σ → Option ρ} {g : σ} {c : κ} {r : ρ} {run : κ → Prop} (h : ArmGrowK R P E B M g c r run)
    (he : ∀ e, M' e g = M e g) : ArmGrowK R P E B M' g c r run := by
  obtain ⟨c', a, hR, hP, hG, hr⟩ := h
  exact ⟨c', a, hR, hP, hG.congr he, hr⟩

/-- A weaker statement of the Nock's side. -/
theorem ArmGrowK.run {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → σ → Option ρ} {g : σ} {c : κ} {r : ρ} {run run' : κ → Prop} (h : ArmGrowK R P E B M g c r run)
    (hr : ∀ c', P c' → run c' → run' c') : ArmGrowK R P E B M g c r run' := by
  obtain ⟨c', a, hR, hP, hG, h1⟩ := h
  exact ⟨c', a, hR, hP, hG, hr c' hP h1⟩

/-- A function of the product. -/
theorem ArmGrowK.map {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → σ → Option ρ} {g : σ} {c : κ} {r : ρ} {run : κ → Prop} (h : ArmGrowK R P E B M g c r run)
    (k : ρ → ρ') : ArmGrowK R P E B (fun e s => (M e s).map k) g c (k r) run := by
  obtain ⟨c', a, hR, hP, hG, h1⟩ := h
  exact ⟨c', a, hR, hP, hG.map k, h1⟩

/-- A function of the state in front. -/
theorem ArmGrowK.pre {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    {M : ε → σ → Option ρ} {g : σ'} {c : κ} {r : ρ} {run : κ → Prop} (k : σ' → σ)
    (h : ArmGrowK R P E B M (k g) c r run) : ArmGrowK R P E B (fun e s => M e (k s)) g c r run := h

/-- **The environment read through a function**: an arm's theorem at the environment `φ (E c)` of the walk is
one at the environment `E c` of the driver, with the excluded environments read through `φ` too. -/
theorem ArmGrowK.comap {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε'} {B : List ι → κ → ε → Prop}
    {M : ε → σ → Option ρ} {g : σ} {c : κ} {r : ρ} {run : κ → Prop} (φ : ε' → ε)
    (h : ArmGrowK R P (fun c => φ (E c)) B M g c r run) :
    ArmGrowK R P E (fun a c' e2 => B a c' (φ e2)) (fun e s => M (φ e) s) g c r run := by
  obtain ⟨c', a, hR, hP, hG, h1⟩ := h
  exact ⟨c', a, hR, hP, hG.comap φ, h1⟩

/-- A part that does not read the environment and keeps the cache. -/
theorem armGrowK_const {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {m : σ → Option ρ} {g : σ} {c : κ} {r : ρ}
    {run : κ → Prop} (hP : P c) (h : m g = some r) (hr : run c) : ArmGrowK R P E B (fun _ => m) g c r run :=
  ⟨c, [], L.nil c, hP, (GrowK.const h (E c)).weaken fun e2 h2 => L.none c e2 h2, hr⟩

/-- **The step of an arm over a Kleisli composition**: the front part from `c`, the rest from the cache the
front part left. -/
theorem armGrowK_bind {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {p : ε → σ → Option ρ} {q : ε → ρ → Option ρ'}
    (hm : MonoK Le p) {g : σ} {c : κ} {x : ρ} {r : ρ'} {run1 run : κ → Prop}
    (hp : ArmGrowK R P E B p g c x run1)
    (hq : ∀ c1, P c1 → run1 c1 → ArmGrowK R P E B q x c1 r run) :
    ArmGrowK R P E B (fun e s => (p e s).bind (q e)) g c r run := by
  obtain ⟨c1, a1, hR1, hP1, hG1, hr1⟩ := hp
  obtain ⟨c', a2, hR2, hP2, hG2, hr2⟩ := hq c1 hP1 hr1
  refine ⟨c', a1 ++ a2, L.app c a1 c1 a2 c' hR1 hR2, hP2, ?_, hr2⟩
  refine (GrowK.bind Le hG1 hG2 hm (L.leE c1 a2 c' hR2) (fun e2 h2 => L.leB c1 a2 c' e2 hR2 h2)).weaken ?_
  intro e2 h2
  rcases L.split a1 a2 c' e2 h2 with h | h
  · exact Or.inl (L.back c1 a2 c' a1 e2 hR2 h)
  · exact Or.inr h

/-- **A fold whose every step is an arm's theorem is one.**  `V` is the driving environment: the steps are taken
where the fold under `V` returns.  `I` is the Nock's side between two steps. -/
theorem armGrowK_foldlM {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) (step : ε → τ → β → Option τ) (V : ε)
    (I : τ → κ → Prop) :
    ∀ (l : List β),
      (∀ b ∈ l, MonoK Le (fun e x => step e x b)) →
      (∀ b ∈ l, ∀ x y c, step V x b = some y → P c → I x c →
        ArmGrowK R P E B (fun e x => step e x b) x c y (I y)) →
      ∀ (x y : τ) (c : κ), l.foldlM (step V) x = some y → P c → I x c →
        ArmGrowK R P E B (fun e x => l.foldlM (step e) x) x c y (I y)
  | [], _, _, x, y, c, h, hP, hI => by
    cases h
    exact armGrowK_const L hP rfl hI
  | b :: l, hm, hs, x, y, c, h, hP, hI => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp h
    have h1 := hs b List.mem_cons_self x z c hz hP hI
    have h2 := armGrowK_bind L (hm b List.mem_cons_self) h1 (fun c1 hP1 hI1 =>
      armGrowK_foldlM L step V I l (fun b hb => hm b (List.mem_cons_of_mem _ hb))
        (fun b hb => hs b (List.mem_cons_of_mem _ hb)) z y c1 hy hP1 hI1)
    refine h2.congr fun e => ?_
    simp only [List.foldlM_cons, Option.bind_eq_bind]

/-- **A congruence on the environments at or above the cache at the entry**: two parts that agree, at the state
`g`, under every environment above `E c` (a branch condition that reads a field of the environment which does not
change with the cache: the flags, the rings) have the same arm's theorem.  The environment of the end and the
excluded ones are all above `E c` (`leE`, `leB`). -/
theorem armGrowK_congr {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {M M' : ε → σ → Option ρ} {g : σ} {c : κ} {r : ρ}
    {run : κ → Prop} (h : ArmGrowK R P E B M g c r run) (he : ∀ e, Le (E c) e → M' e g = M e g) :
    ArmGrowK R P E B M' g c r run := by
  obtain ⟨c', a, hR, hP, hG, hr⟩ := h
  exact ⟨c', a, hR, hP, ⟨(he _ (L.leE c a c' hR)).trans hG.1,
    fun e2 h2 => (he e2 (L.leB c a c' e2 hR h2)).trans (hG.2 e2 h2)⟩, hr⟩

/-- The same for a walk (`ArmGrow`). -/
theorem armGrow_congr {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {M M' : ε → StateT σ Option α} {g : σ} {c : κ}
    {r : α × σ} {run : κ → Prop} (h : ArmGrow R P E B M g c r run) (he : ∀ e, Le (E c) e → M' e g = M e g) :
    ArmGrow R P E B M' g c r run :=
  armGrowK_congr L (M := fun e s => M e s) (M' := fun e s => M' e s) h he

/-- The monotony of a fold of monotone steps. -/
theorem monoK_foldlM {Le : ε → ε → Prop} (step : ε → τ → β → Option τ) :
    ∀ (l : List β), (∀ b ∈ l, MonoK Le (fun e x => step e x b)) → MonoK Le (fun e x => l.foldlM (step e) x)
  | [], _, _, _, _, _, _, h => h
  | b :: l, hm, e, e', hl, x, y, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h ⊢
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp h
    have hz' : step e' x b = some z := hm b List.mem_cons_self e e' hl x z hz
    rw [hz']
    exact monoK_foldlM step l (fun b hb => hm b (List.mem_cons_of_mem _ hb)) e e' hl z y hy

/-- The monotony of a Kleisli composition. -/
theorem MonoK.bind {Le : ε → ε → Prop} {p : ε → σ → Option ρ} {q : ε → ρ → Option ρ'} (hp : MonoK Le p)
    (hq : MonoK Le q) : MonoK Le (fun e s => (p e s).bind (q e)) := by
  intro e e' hl g r h
  obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp h
  show (p e' g).bind (q e') = some r
  rw [hp e e' hl g z hz]
  exact hq e e' hl z r hy

/-! ## The laws with a conjunct on the asks -/

/-- **The laws with a property of the asks beside `R`** that holds of no ask and of two lists one after the
other (`∀ k ∈ asks, k ∈ asksOf T so`: the clause NAMED of `Dem.miss`). -/
theorem GrowLaws.and {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}
    (L : GrowLaws Le R E B) (Q : List ι → Prop) (h0 : Q []) (happ : ∀ a b, Q a → Q b → Q (a ++ b)) :
    GrowLaws Le (fun c a c' => R c a c' ∧ Q a) E B where
  nil := fun c => ⟨L.nil c, h0⟩
  app := fun c a c1 b c' h1 h2 => ⟨L.app c a c1 b c' h1.1 h2.1, happ a b h1.2 h2.2⟩
  leE := fun c1 a c' h => L.leE c1 a c' h.1
  leB := fun c1 a c' e2 h hB => L.leB c1 a c' e2 h.1 hB
  split := L.split
  back := fun c1 b c' a e2 h hB => L.back c1 b c' a e2 h.1 hB
  none := L.none

end Formalization.Link

#print axioms Formalization.Link.GrowK.bind
#print axioms Formalization.Link.armGrowK_bind
#print axioms Formalization.Link.armGrowK_foldlM
#print axioms Formalization.Link.armGrow_congr
#print axioms Formalization.Link.monoK_foldlM
#print axioms Formalization.Link.GrowLaws.and
