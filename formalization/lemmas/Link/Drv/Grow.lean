import lemmas.Total.WalkAsk

/-!
# The compile on demand, seen from the model's walk: `Grow` (track DRV, run one)

A door arm through which `cache.gen` grows (`+callee-compiled`, `+callee-need`, `+run`, `+run-shape`) is linked
to a model `M : ε → StateT σ Option α` that READS an environment `e : ε` (the needs of the callees) and never
writes it.  The Nock compiles a callee on demand where the model reads a need; the link says of the model's side,
beside the product:

* TIGHT: the model returns the same under the environment `t` of the Nock's own end cache;
* ASKED: under an environment of the set `B` (it lacks the need of a bell that the Nock compiled directly from
  this part, and is above the rest) the model returns nowhere.

`Grow M g t B r` is the two together.  It composes along a bind by `Grow.bind`, with the monotony of the front
part (`SLe (p e) (p e')` for `Le e e'`: `runLCS2_le`, `runLCHR_le`, `runShape_le` of `lemmas/Total/WalkMono.lean`
for the walks) and nothing else.  At the top of a class the two halves are the last two premises of TOT's
`Dem.miss` (`lemmas/Total/DemBridge.lean`): the compile under the cache with all the asks returns, and under no
cache above it without the straight of an ask.

`ArmGrow` is the conclusion of an arm's theorem in this form (the text track PIL's script writes), `GrowLaws` what
the binders `R`, `E`, `B` must satisfy, `armGrow_bind` the step over a bind.

WHERE THE TIGHT HALF BITES (attempt to refute it, on paper, by a walk with a hit, a miss and a call at a cell key,
Hoon 4003): the driving environment must be that of `U*`, the plan's cache with the RUNNING sure needs of the class
in compile, per member step (with the final ones the sure read of a member differs under the end cache); and it
rests on three fields of TOT's `CallLe`: the equal table fields (`pure`, `ring`, `cod`, `konst`), `sure` (the sure
needs agree where the smaller environment has a need) and `sofThis` / `sofThis'` (the sure need read at a cell key,
which the end cache need not have, goes only into `sof .. this`, false in both).

Everything here is about functions and options: no model of the compiler is opened.
-/

namespace Formalization.Link

open Formalization.SkaModel.Total (SLe stBind_eq)

variable {ε σ α β κ ι : Type}

/-- **The model's side of a part through which the cache grows**: it returns `r` under the environment `t`, and
nowhere under an environment of `B`. -/
def Grow (M : ε → StateT σ Option α) (g : σ) (t : ε) (B : ε → Prop) (r : α × σ) : Prop :=
  M t g = some r ∧ ∀ e2, B e2 → M e2 g = Option.none

/-- A part that does not read the environment. -/
theorem Grow.const {m : StateT σ Option α} {g : σ} {r : α × σ} (h : m g = some r) (t : ε) :
    Grow (fun _ => m) g t (fun _ => False) r :=
  ⟨h, fun _ hf => hf.elim⟩

/-- Fewer environments to exclude. -/
theorem Grow.weaken {M : ε → StateT σ Option α} {g : σ} {t : ε} {B B' : ε → Prop} {r : α × σ}
    (h : Grow M g t B r) (hB : ∀ e2, B' e2 → B e2) : Grow M g t B' r :=
  ⟨h.1, fun e2 h2 => h.2 e2 (hB e2 h2)⟩

/-- The return under a larger environment, by the monotony of the part. -/
theorem Grow.front (Le : ε → ε → Prop) {M : ε → StateT σ Option α} {g : σ} {t : ε} {B : ε → Prop} {r : α × σ}
    (h : Grow M g t B r) (hm : ∀ e e', Le e e' → SLe (M e) (M e')) {e2 : ε} (hl : Le t e2) : M e2 g = some r :=
  hm t e2 hl g r h.1

/-- A larger environment of the end. -/
theorem Grow.lift (Le : ε → ε → Prop) {M : ε → StateT σ Option α} {g : σ} {t t' : ε} {B : ε → Prop} {r : α × σ}
    (h : Grow M g t B r) (hm : ∀ e e', Le e e' → SLe (M e) (M e')) (hl : Le t t') : Grow M g t' B r :=
  ⟨h.front Le hm hl, h.2⟩

/-- **The step over a bind.**  The front part `p` ends under `t1`, the rest under `t` above it; an environment
excluded for the rest is above `t1`, so the front part returns the same under it. -/
theorem Grow.bind (Le : ε → ε → Prop) {p : ε → StateT σ Option α} {q : ε → α → StateT σ Option β} {g g1 : σ}
    {t1 t : ε} {B1 B2 : ε → Prop} {x : α} {r : β × σ}
    (hp : Grow p g t1 B1 (x, g1)) (hq : Grow (fun e => q e x) g1 t B2 r)
    (hm : ∀ e e', Le e e' → SLe (p e) (p e')) (ht : Le t1 t) (hB : ∀ e2, B2 e2 → Le t1 e2) :
    Grow (fun e => p e >>= q e) g t (fun e2 => B1 e2 ∨ B2 e2) r := by
  refine ⟨?_, fun e2 h => ?_⟩
  · show (p t >>= q t) g = some r
    rw [stBind_eq, hm t1 t ht g _ hp.1]
    exact hq.1
  · show (p e2 >>= q e2) g = Option.none
    rw [stBind_eq]
    rcases h with h | h
    · rw [hp.2 e2 h]
      rfl
    · rw [hm t1 e2 (hB e2 h) g _ hp.1]
      exact hq.2 e2 h

/-- **The leaf**: a read of the environment that is lifted into the walk; the environment of the end has the
value, the excluded ones do not. -/
theorem Grow.leaf (f : ε → Option α) (g : σ) {t : ε} {a : α} (ht : f t = some a) {B : ε → Prop}
    (hB : ∀ e2, B e2 → f e2 = Option.none) :
    Grow (fun e => (fun s => (f e).map fun v => (v, s) : StateT σ Option α)) g t B (a, g) := by
  refine ⟨?_, fun e2 h => ?_⟩
  · show (f t).map (fun v => (v, g)) = some (a, g)
    rw [ht]
    rfl
  · show (f e2).map (fun v => (v, g)) = Option.none
    rw [hB e2 h]
    rfl

/-! ## The form of an arm's theorem -/

/-- **What the binders of an arm's theorem satisfy.**  `R c asks c'`: the cache grew from `c` to `c'`, the bells
`asks` compiled directly, in this order; `E c`: the model's environment of the cache `c`; `B asks c' e2`: the
environment `e2` lacks the need of one of `asks` and is above the rest of a cache behind `c'`. -/
structure GrowLaws (Le : ε → ε → Prop) (R : κ → List ι → κ → Prop) (E : κ → ε) (B : List ι → κ → ε → Prop) :
    Prop where
  nil : ∀ c, R c [] c
  app : ∀ c a c1 b c', R c a c1 → R c1 b c' → R c (a ++ b) c'
  leE : ∀ c1 a c', R c1 a c' → Le (E c1) (E c')
  leB : ∀ c1 a c' e2, R c1 a c' → B a c' e2 → Le (E c1) e2
  split : ∀ a b c' e2, B (a ++ b) c' e2 → B a c' e2 ∨ B b c' e2
  back : ∀ c1 b c' a e2, R c1 b c' → B a c' e2 → B a c1 e2
  none : ∀ c e2, ¬ B [] c e2

/-- **The conclusion of an arm's theorem**: a cache `c'` behind the call and the direct asks, with the model's
side (`Grow`) and the Nock's side (`run c'`: the product with the cache `c'` in its frame). -/
def ArmGrow (R : κ → List ι → κ → Prop) (P : κ → Prop) (E : κ → ε) (B : List ι → κ → ε → Prop)
    (M : ε → StateT σ Option α) (g : σ) (c : κ) (r : α × σ) (run : κ → Prop) : Prop :=
  ∃ c' asks, R c asks c' ∧ P c' ∧ Grow M g (E c') (B asks c') r ∧ run c'

/-- An arm that does not read the environment and keeps the cache. -/
theorem armGrow_const {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {m : StateT σ Option α} {g : σ} {c : κ} {r : α × σ}
    {run : κ → Prop} (hP : P c) (h : m g = some r) (hr : run c) : ArmGrow R P E B (fun _ => m) g c r run :=
  ⟨c, [], L.nil c, hP, (Grow.const h (E c)).weaken fun e2 h2 => L.none c e2 h2, hr⟩

/-- **The step of an arm over a bind**: the front part from `c`, the rest from the cache the front part left.
The asks are those of the front part, then those of the rest. -/
theorem armGrow_bind {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {p : ε → StateT σ Option α}
    {q : ε → α → StateT σ Option β} (hm : ∀ e e', Le e e' → SLe (p e) (p e')) {g g1 : σ} {c : κ} {x : α}
    {r : β × σ} {run1 run : κ → Prop} (hp : ArmGrow R P E B p g c (x, g1) run1)
    (hq : ∀ c1, P c1 → run1 c1 → ArmGrow R P E B (fun e => q e x) g1 c1 r run) :
    ArmGrow R P E B (fun e => p e >>= q e) g c r run := by
  obtain ⟨c1, a1, hR1, hP1, hG1, hr1⟩ := hp
  obtain ⟨c', a2, hR2, hP2, hG2, hr2⟩ := hq c1 hP1 hr1
  refine ⟨c', a1 ++ a2, L.app c a1 c1 a2 c' hR1 hR2, hP2, ?_, hr2⟩
  refine (Grow.bind Le hG1 hG2 hm (L.leE c1 a2 c' hR2) (fun e2 h2 => L.leB c1 a2 c' e2 hR2 h2)).weaken ?_
  intro e2 h2
  rcases L.split a1 a2 c' e2 h2 with h | h
  · exact Or.inl (L.back c1 a2 c' a1 e2 hR2 h)
  · exact Or.inr h

end Formalization.Link

#print axioms Formalization.Link.Grow.bind
#print axioms Formalization.Link.Grow.leaf
#print axioms Formalization.Link.armGrow_const
#print axioms Formalization.Link.armGrow_bind
