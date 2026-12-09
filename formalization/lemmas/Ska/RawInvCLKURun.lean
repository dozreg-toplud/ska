import lemmas.Ska.RawInvCLKUBase
import lemmas.Ska.RawInvCLKUCopy

/-!
# The mid-run count with no state: the induction on `PlainN`

README Gaps 14 (b), track D.  `kuRun_plainOf`: every run of `runLC` on
`PlainN` meets `KURun` (`RawInvCLKUBase.lean`: from an `LG` goal an `LG`
result, `re` and `bo` grow, and the count from `sarG goal` to the result's
tree), from the local steps `KUSteps`, with no precondition on the state.
The skeleton is that of `labRun_plainOf` (`RawInvCLLabRun.lean`) with the
triple `kurT` in place of `HT`.

* `kurT P ri m Q ro`: from a state meeting `P`, a run of `m` grows `re` and
  `bo`, has the count from `ri` to `ro x`, and ends in `Q x`; `kur_bind`,
  `kur_pure`, `kur_ku`, `kur_rb`, `kur_conseq`, `kur_frame`, `kur_fail`,
  `kur_ite`; `kurR rp` (`KURun` as a triple, `kur_ofR`, `kur_toR`).
* The steps: `kur_simpleNextL`, `kur_bombL`, `kur_splitL`, `kur_intoL`,
  `kur_pastL`, `kur_copyL`, `kur_tail` (a block, then a sub-run for an
  `ofSure` goal), `kur_bin` (run q, `+past`, run p, `+copy`), `kur_callL`.
* **`kuRun_plainOf`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The triple -/

/-- **The registers of a list are distinct and below `r`** (`GXL`, `RawInvCLKIMidU.lean`, is the
instance at a tree's registers). -/
def GXl (r : Nat) (l : List Nat) : Prop := l.Nodup ∧ ∀ y ∈ l, y < r

/-- **The count keeps distinctness and the bound.** -/
theorem gx_of_count {r r' : Nat} {ri ro : List Nat} (hn : ri.Nodup) (hb : ∀ y ∈ ri, y < r) (hr : r ≤ r')
    (hc : ∀ y, ro.count y ≤ ri.count y + fr r r' y) : ro.Nodup ∧ ∀ y ∈ ro, y < r' := by
  have c1 := count_le_one_of_nodup hn
  refine ⟨nodup_of_count fun y => ?_, fun y hy => ?_⟩
  · have := hc y
    by_cases hy : y ∈ ri
    · have : fr r r' y = 0 := by
        have := hb y hy; unfold fr; split <;> omega
      have := c1 y; omega
    · have := List.count_eq_zero.mpr hy; have := fr_le_one r r' y; omega
  · have h0 := List.count_pos_iff.mpr hy
    have := hc y
    by_cases hi : y ∈ ri
    · exact Nat.lt_of_lt_of_le (hb y hi) hr
    · have := List.count_eq_zero.mpr hi
      exact (fr_pos (a := r) (b := r') (by omega)).2

theorem gxl_of_count {r r' : Nat} {ri ro : List Nat} (h : GXl r ri) (hr : r ≤ r')
    (hc : ∀ y, ro.count y ≤ ri.count y + fr r r' y) : GXl r' ro :=
  gx_of_count h.1 h.2 hr hc

theorem gxl_sub {r : Nat} {ri ro : List Nat} (h : GXl r ri) (hc : ∀ y, ro.count y ≤ ri.count y) : GXl r ro :=
  gxl_of_count h (Nat.le_refl r) fun y => by have := hc y; unfold fr; split <;> omega

theorem gxl_nil (r : Nat) : GXl r [] := ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

/-! ## The count over a state measure (track O34)

The count of a step is read against a measure `D g y` of the state (how often the state holds `y`):
`D (after) y + (registers out).count y ≤ D (before) y + (registers in).count y + fr re re' y`, that is
the potential `D g y + l.count y + [re ≤ y]` does not grow.  `noD` (no measure) is the count of the
registers alone (`KUC`'s); the definitions of the blocks (`SCR`'s `sarDc`, `RawInvCLSARunBase.lean`;
`defD`, `RawInvCLKUDefs.lean`) are the measure of `DefUniq`.  The potential at most one is `GXD`
(`GXD noD g l ↔ GXl g.re l`: `gxl_of_gxd`, `gxd_of_gxl`); the count keeps it (`gxd_of_count`). -/

/-- **No measure**: the count of the registers alone. -/
def noD : Comp.Gen Map → Nat → Nat := fun _ _ => 0

@[simp] theorem noD_apply (g : Comp.Gen Map) (y : Nat) : noD g y = 0 := rfl

/-- **The potential at most one**: every register is in the state's measure, in `l`, or at or above
`re`, at most once in all. -/
def GXD (D : Comp.Gen Map → Nat → Nat) (g : Comp.Gen Map) (l : List Nat) : Prop :=
  ∀ y, D g y + l.count y + (if g.re ≤ y then 1 else 0) ≤ 1

/-- **The measure with registers held outside added** (track C9x): `D` plus the count of `e`.  `GXD (addD D e) g l`
is `GXD D g (e ++ l)` (`gxd_addD`): a run at `addD D e` reads the registers `e` its callers hold (`kur_frameX`);
`addD D []` is `D` itself. -/
def addD (D : Comp.Gen Map → Nat → Nat) (e : List Nat) : Comp.Gen Map → Nat → Nat := fun g y => D g y + e.count y

theorem addD_nil (D : Comp.Gen Map → Nat → Nat) : addD D [] = D := rfl

theorem addD_append (D : Comp.Gen Map → Nat → Nat) (a b : List Nat) : addD (addD D a) b = addD D (a ++ b) :=
  funext fun g => funext fun y => by simp only [addD, List.count_append]; omega

theorem gxd_addD {D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {e l : List Nat} :
    GXD (addD D e) g l ↔ GXD D g (e ++ l) := by
  constructor <;> intro h y <;> have := h y <;> simp only [addD, List.count_append] at * <;> omega

theorem gxl_of_gxd {D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {l : List Nat} (h : GXD D g l) :
    GXl g.re l := by
  refine ⟨nodup_of_count fun y => by have := h y; omega, fun y hy => ?_⟩
  have h0 := List.count_pos_iff.mpr hy
  have := h y
  split at this <;> omega

theorem gxd_of_gxl {g : Comp.Gen Map} {l : List Nat} (h : GXl g.re l) : GXD noD g l := fun y => by
  have c1 := count_le_one_of_nodup h.1 y
  rw [noD_apply]
  split
  · have : y ∉ l := fun hy => by have := h.2 y hy; omega
    have := List.count_eq_zero.mpr this; omega
  · omega

theorem gxd_sub {D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {ri ro : List Nat} (h : GXD D g ri)
    (hc : ∀ y, ro.count y ≤ ri.count y) : GXD D g ro := fun y => by
  have := h y; have := hc y; omega

/-- **The potential at a floor of the measure and fewer registers** (track CU6, CALC-START). -/
theorem gxd_floor {f D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {l l' : List Nat} (hle : ∀ g y, f g y ≤ D g y)
    (h : GXD D g l) (hc : ∀ y, l'.count y ≤ l.count y) : GXD f g l' := fun y =>
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (hle g y) (hc y)) _) (h y)

/-- **The count keeps the potential at most one.** -/
theorem gxd_of_count {D : Comp.Gen Map → Nat → Nat} {g g' : Comp.Gen Map} {ri ro : List Nat} (h : GXD D g ri)
    (hr : g.re ≤ g'.re) (hc : ∀ y, D g' y + ro.count y ≤ D g y + ri.count y + fr g.re g'.re y) : GXD D g' ro := by
  intro y
  have h1 := h y; have h2 := hc y
  unfold fr at h2
  split at h1 <;> split at h2 <;> split <;> omega

/-- The count at `noD` from the count of the registers. -/
theorem cnt_noD {g g' : Comp.Gen Map} {ri ro : List Nat} {f : Nat → Nat} (h : ∀ y, ro.count y ≤ ri.count y + f y) :
    ∀ y, noD g' y + ([] : List Nat).count y + ro.count y ≤ noD g y + ([] : List Nat).count y + ri.count y + f y :=
  fun y => by
  have := h y; rw [noD_apply, noD_apply, List.count_nil]; omega

/-- The count of the registers from the count at `noD`. -/
theorem cnt_ofNoD {g g' : Comp.Gen Map} {ri ro : List Nat} {f : Nat → Nat}
    (h : ∀ y, noD g' y + ([] : List Nat).count y + ro.count y ≤ noD g y + ([] : List Nat).count y + ri.count y + f y) :
    ∀ y, ro.count y ≤ ri.count y + f y := fun y => by
  have := h y; rw [noD_apply, noD_apply, List.count_nil] at this; omega

/-- **A step with the count, a post-condition and a state invariant**, over any `StateT σ Option`
whose state projects to a `Gen` by `π` (as `Trip`): from a state meeting `P`, a run of `m` grows `re`
and `bo` of the projection, has the count from `ri` to `ro x` over the measure `D` (track O34; by
default `noD`, the count of the registers alone), ends in `Q x`, and keeps `I` of the state when the
potential of `ri` is at most one at the start (`GXD`; at `noD`: the registers `ri` distinct and below
`re`) (track O26: `I` is `fun _ => True` for the count alone, `AB` of the `Gen` part for the parameters
of the blocks; track O32: `I` reads the whole state, the soft map included, for the req fact).  The
runs of `CM` are the instance `π = id`; the soft run (`CMS`) is `π = (·.g)` (`RawInvCLKURunS.lean`).
Track G1: the invariant at the end is `J x` (a post-invariant, by default `I` again), so that `kur_bind`
composes an invariant indexed by the product (the goal stack of `kurRG`). -/
def kurT {σ α : Type} (π : σ → Comp.Gen Map) (I : σ → Prop) (P : σ → Prop) (ri : List Nat)
    (m : StateT σ Option α) (Q : α → σ → Prop) (ro : α → List Nat) (D : Comp.Gen Map → Nat → Nat := noD)
    (X : σ → List Nat := fun _ => []) (J : α → σ → Prop := fun _ => I) : Prop :=
  ∀ (s : σ) x s', P s → m s = some (x, s') → (π s).re ≤ (π s').re ∧ (π s).bo ≤ (π s').bo ∧
    (∀ y, D (π s') y + (X s').count y + (ro x).count y ≤ D (π s) y + (X s).count y + ri.count y +
      fr (π s).re (π s').re y) ∧ Q x s' ∧
    (I s → GXD D (π s) (X s ++ ri) → J x s')

/-- **`I` is kept** by a run of `m` from `P`, the potential of `ri` at most one (at `noD`: the
registers `ri` distinct and below `re`): the last clause of `kurT` alone, with its post-invariant `J`. -/
def KeepI {σ α : Type} (π : σ → Comp.Gen Map) (I : σ → Prop) (P : σ → Prop) (ri : List Nat)
    (m : StateT σ Option α) (D : Comp.Gen Map → Nat → Nat := noD) (X : σ → List Nat := fun _ => [])
    (J : α → σ → Prop := fun _ => I) : Prop :=
  ∀ (s : σ) x s', P s → m s = some (x, s') → I s → GXD D (π s) (X s ++ ri) → J x s'

/-- **A frame predicate** (track C9x): a predicate of the ghost with a ghost `w` that meets it (so a family
`A ∨ IG` can enter a sub-run from `A`, `GFam.or`). -/
structure FrP (Γ : Type) where
  F : Γ → Prop
  w : Γ
  hw : F w

/-- **A fact under a frame predicate** (track C9x): `X` alone at the default `none` (so a field stated with it
is the old field), `F γ ∧ X` at `some F` (`GFam.enter` gives it at the sub-run's ghost, `GFam.leave` asks it). -/
@[reducible] def FrAnd {Γ : Type} : Option (FrP Γ) → Γ → Prop → Prop
  | none, _, X => X
  | some F, γ, X => F.F γ ∧ X

theorem FrAnd.elim {Γ : Type} {Fr : Option (FrP Γ)} {γ : Γ} {X : Prop} (h : FrAnd Fr γ X) : X := by
  cases Fr with
  | none => exact h
  | some _ => exact h.2

theorem FrAnd.imp {Γ : Type} {Fr : Option (FrP Γ)} {γ : Γ} {X Y : Prop} (f : X → Y) (h : FrAnd Fr γ X) :
    FrAnd Fr γ Y := by
  cases Fr with
  | none => exact f h
  | some _ => exact ⟨h.1, f h.2⟩

theorem FrAnd.or {Γ : Type} {Fr : Option (FrP Γ)} {γ : Γ} {X Y : Prop} (h : FrAnd Fr γ (X ∨ Y)) :
    X ∨ FrAnd Fr γ Y := by
  cases Fr with
  | none => exact h
  | some _ => exact h.2.imp id fun y => ⟨h.1, y⟩

theorem frAnd_inh {Γ : Type} {Fr : Option (FrP Γ)} (γ0 : Γ) {X : Γ → Prop} (x : ∀ γ, X γ) :
    ∃ γ, FrAnd Fr γ (X γ) := by
  cases Fr with
  | none => exact ⟨γ0, x γ0⟩
  | some F => exact ⟨F.w, F.hw, x F.w⟩

/-- **The frame law** (track C15, C10 aim 3, HT2 7.1 (iii)): a relation `r γ0 γ` between the caller's ghost `γ0` and a
sub-run's ghost `γ`, which `GFam.enter` establishes and `GFam.leave` asks; the run keeps a sub-run's ghost from its
start to its end, so `kurRG_frame` carries it.  `X` alone at the default `none` (the laws stated with it are the old
ones).  At the level family of the trace bracket (HT2: `leave` must not lose the caller's level) it is equality.  The
frame predicate `Fr` is its instance `fun _ γ => F.F γ` (kept beside it for its witness, `frAnd_inh`, `GFam.or`). -/
@[reducible] def FlAnd {Γ : Type} : Option (Γ → Γ → Prop) → Γ → Γ → Prop → Prop
  | none, _, _, X => X
  | some r, γ0, γ, X => r γ0 γ ∧ X

theorem FlAnd.elim {Γ : Type} {Fl : Option (Γ → Γ → Prop)} {γ0 γ : Γ} {X : Prop} (h : FlAnd Fl γ0 γ X) : X := by
  cases Fl with
  | none => exact h
  | some _ => exact h.2

theorem FlAnd.imp {Γ : Type} {Fl : Option (Γ → Γ → Prop)} {γ0 γ : Γ} {X Y : Prop} (f : X → Y) (h : FlAnd Fl γ0 γ X) :
    FlAnd Fl γ0 γ Y := by
  cases Fl with
  | none => exact f h
  | some _ => exact ⟨h.1, f h.2⟩

/-- `FlAnd` from the relation at every `some` (track C15). -/
theorem flAnd_of {Γ : Type} {Fl : Option (Γ → Γ → Prop)} {γ0 γ : Γ} {X : Prop} (hr : ∀ r, Fl = some r → r γ0 γ) (h : X) :
    FlAnd Fl γ0 γ X := by
  cases Fl with
  | none => exact h
  | some r => exact ⟨hr r rfl, h⟩
section Gen
variable {σ : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}

/-- **The count with the potential `X` keeps the potential at most one** (track O46). -/
theorem gxd_of_countX {g g' : Comp.Gen Map} {Xs Xs' ri ro : List Nat} (h : GXD D g (Xs ++ ri))
    (hr : g.re ≤ g'.re) (hc : ∀ y, D g' y + Xs'.count y + ro.count y ≤ D g y + Xs.count y + ri.count y + fr g.re g'.re y) :
    GXD D g' (Xs' ++ ro) :=
  gxd_of_count h hr fun y => by have := hc y; simp only [List.count_append]; omega

theorem gxd_right {g : Comp.Gen Map} {Xs ri : List Nat} (h : GXD D g (Xs ++ ri)) : GXD D g ri :=
  gxd_sub h fun y => by simp only [List.count_append]; omega

theorem gxd_appSub {g : Comp.Gen Map} {Xs ri ri' : List Nat} (h : GXD D g (Xs ++ ri'))
    (hc : ∀ y, ri.count y ≤ ri'.count y) : GXD D g (Xs ++ ri) :=
  gxd_sub h fun y => by have := hc y; simp only [List.count_append]; omega

theorem keepI_true {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} :
    KeepI π (fun _ => True) P ri m D X := fun _ _ _ _ _ _ _ => trivial

/-- `KeepI` from no register (the most) to any pre and registers. -/
theorem keepI_nil {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {J : α → σ → Prop}
    (h : KeepI π I (fun _ => True) [] m D X J) : KeepI π I P ri m D X J :=
  fun s x s' _ e i gx => h s x s' trivial e i (gxd_appSub gx fun y => by simp)

/-- `KeepI` from a stronger pre (track C9e). -/
theorem keepI_pre {α : Type} {P P' : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {J : α → σ → Prop}
    (h : KeepI π I P' ri m D X J) (hp : ∀ s, P s → P' s) : KeepI π I P ri m D X J :=
  fun s x s' p e => h s x s' (hp s p) e

/-- **`KeepI` at `noD` from the registers distinct and below `re`.** -/
theorem keepI_ofGXl {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {J : α → σ → Prop}
    (h : ∀ (s : σ) x s', P s → m s = some (x, s') → I s → GXl (π s).re ri → J x s') : KeepI π I P ri m noD X J :=
  fun s x s' p e i gx => h s x s' p e i (gxl_of_gxd (gxd_right gx))

theorem kur_keepI {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) : KeepI π I P ri m D X J :=
  fun s x s' p e => (h s x s' p e).2.2.2.2

/-- **The count with `I` from the count alone and `KeepI`.** -/
theorem kur_addI {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π (fun _ => True) P ri m Q ro D X) (hi : KeepI π I P ri m D X J) :
    kurT π I P ri m Q ro D X J :=
  fun s x s' p e => by
    obtain ⟨l, b, c, q, -⟩ := h s x s' p e
    exact ⟨l, b, c, q, hi s x s' p e⟩

/-- **The count alone** (`I` forgotten). -/
theorem kur_dropI {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) : kurT π (fun _ => True) P ri m Q ro D X :=
  fun s x s' p e => by
    obtain ⟨l, b, c, q, -⟩ := h s x s' p e
    exact ⟨l, b, c, q, fun _ _ => trivial⟩

/-- **A count with the post-condition of another triple of the same step** (at any measures; track
O37): the count of one proof, the post-condition of another. -/
theorem kur_qOf {α : Type} {P : σ → Prop} {ri ri' : List Nat} {m : StateT σ Option α} {Q Q' : α → σ → Prop}
    {ro ro' : α → List Nat} {D' : Comp.Gen Map → Nat → Nat} {X' : σ → List Nat} {J : α → σ → Prop}
    (h : kurT π I P ri m Q' ro D X J) (hq : kurT π (fun _ => True) P ri' m Q ro' D' X') : kurT π I P ri m Q ro D X J :=
  fun s x s' p e => let ⟨l, b, c, _, i⟩ := h s x s' p e; ⟨l, b, c, (hq s x s' p e).2.2.2.1, i⟩

/-- **The bind** (track G1: the invariant after `m` is `J₁ a`, the one `f a` starts from). -/
theorem kur_bind {α β : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α}
    {R : α → σ → Prop} {r1 : α → List Nat} {f : α → StateT σ Option β} {Q : β → σ → Prop}
    {ro : β → List Nat} {J₁ : α → σ → Prop} {J₂ : β → σ → Prop} (hm : kurT π I P ri m R r1 D X J₁)
    (hf : ∀ a, kurT π (J₁ a) (R a) (r1 a) (f a) Q ro D X J₂) :
    kurT π I P ri (m >>= f) Q ro D X J₂ := by
  intro g x g' p h
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l1, b1, c1, q1, i1⟩ := hm g a g1 p h1
  obtain ⟨l2, b2, c2, q2, i2⟩ := hf a g1 x g' q1 h2
  refine ⟨Nat.le_trans l1 l2, Nat.le_trans b1 b2, fun y => ?_, q2,
    fun i x1 => i2 (i1 i x1) (gxd_of_countX x1 l1 c1)⟩
  have := c1 y; have := c2 y; have := fr_add l1 l2 y
  omega

/-- **`pure`** (track G1: the post-invariant `J a` from `I`, by default the same). -/
theorem kur_pure {α : Type} {P : σ → Prop} {ri : List Nat} {Q : α → σ → Prop}
    {ro : α → List Nat} {a : α} {J : α → σ → Prop} (hq : ∀ g, P g → Q a g) (hc : ∀ y, (ro a).count y ≤ ri.count y)
    (hj : ∀ g, P g → I g → J a g := by exact fun _ _ i => i) :
    kurT π I P ri (pure a : StateT σ Option α) Q ro D X J := by
  intro g x g' p e
  cases e
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun y => by have := hc y; omega, hq g p, fun i _ => hj g p i⟩

theorem kur_conseq {α : Type} {P P' : σ → Prop} {ri ri' : List Nat} {m : StateT σ Option α}
    {Q Q' : α → σ → Prop} {ro ro' : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) (hp : ∀ g, P' g → P g)
    (hq : ∀ x g, Q x g → Q' x g) (hi : ∀ y, ri.count y ≤ ri'.count y) (ho : ∀ x y, (ro' x).count y ≤ (ro x).count y) :
    kurT π I P' ri' m Q' ro' D X J := by
  intro g x g' p e
  obtain ⟨l, b, c, q, i⟩ := h g x g' (hp g p) e
  exact ⟨l, b, fun y => by have := c y; have := hi y; have := ho x y; omega, hq x g' q,
    fun a x1 => i a (gxd_appSub x1 hi)⟩

/-- **A triple at a measure with registers held outside added** (track C9x): its `I` clause reads more. -/
theorem kur_addD {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) (e : List Nat) :
    kurT π I P ri m Q ro (addD D e) X J := by
  intro g x g' p ex
  obtain ⟨l, b, c, q, i⟩ := h g x g' p ex
  refine ⟨l, b, fun y => ?_, q, fun a x1 => i a ?_⟩
  · have := c y; simp only [addD]; omega
  · intro y; have := x1 y; simp only [addD] at this; omega

/-- **A frame whose registers the framed triple reads** (track C9x, C9w 7.2's `kur_frameX`): the registers `extra`
on both sides of a triple at the measure `addD D E` with `E` among them (a sub-run at `E := extra` reads the
registers its caller holds, so a `+sect` inside counts the whole stack), and a fact `F` that every growth of `re`
and `bo` keeps.  At `E := []` it is the plain frame (`kur_frameG`). -/
theorem kur_frameX {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} {E : List Nat} (h : kurT π I P ri m Q ro (addD D E) X J) (extra : List Nat)
    (hE : ∀ y, E.count y ≤ extra.count y) {F : σ → Prop}
    (hF : ∀ g g', (π g).re ≤ (π g').re → (π g).bo ≤ (π g').bo → F g → F g') :
    kurT π I (fun g => P g ∧ F g) (ri ++ extra) m (fun x g => Q x g ∧ F g) (fun x => ro x ++ extra) D X J := by
  intro g x g' p e
  obtain ⟨l, b, c, q, i⟩ := h g x g' p.1 e
  refine ⟨l, b, fun y => ?_, ⟨q, hF g g' l b p.2⟩, fun a x1 => i a ?_⟩
  · have := c y; simp only [addD, List.count_append] at this ⊢; omega
  · intro y; have := x1 y; have := hE y; simp only [addD, List.count_append] at *; omega

/-- **A frame**: the registers `extra` on both sides, and a fact `F` that every growth of `re` and
`bo` keeps.  `kur_frame` (`F` read on `bo` alone) is the instance most callers use. -/
theorem kur_frameG {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) (extra : List Nat) {F : σ → Prop}
    (hF : ∀ g g', (π g).re ≤ (π g').re → (π g).bo ≤ (π g').bo → F g → F g') :
    kurT π I (fun g => P g ∧ F g) (ri ++ extra) m (fun x g => Q x g ∧ F g) (fun x => ro x ++ extra) D X J :=
  kur_frameX (E := []) h extra (fun _ => Nat.zero_le _) hF

theorem kur_frame {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) (extra : List Nat) {F : σ → Prop}
    (hF : ∀ g g', (π g).bo ≤ (π g').bo → F g → F g') :
    kurT π I (fun g => P g ∧ F g) (ri ++ extra) m (fun x g => Q x g ∧ F g) (fun x => ro x ++ extra) D X J :=
  kur_frameG h extra fun g g' _ k => hF g g' k

/-- **A fact that every growth of `re` and `bo` keeps rides along** (track C9e: `kur_frameG` with no
extra register). -/
theorem kur_frameR {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) {F : σ → Prop}
    (hF : ∀ g g', (π g).re ≤ (π g').re → (π g).bo ≤ (π g').bo → F g → F g') :
    kurT π I (fun g => P g ∧ F g) ri m (fun x g => Q x g ∧ F g) ro D X J :=
  kur_conseq (kur_frameG h [] hF) (fun _ h => h) (fun _ _ h => h) (fun y => by simp) (fun _ y => by simp)

/-- **The registers of a step that outputs none, as a precondition** (track O32): `GXl` of `ri` at the
start is all its `I` clause reads of them (at `noD`: a measure counts `ri` in). -/
theorem kur_toPre {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {J : α → σ → Prop} (h : kurT π I P ri m Q (fun _ => []) noD (fun _ => []) J) :
    kurT π I (fun s => P s ∧ GXl (π s).re ri) [] m Q (fun _ => []) noD (fun _ => []) J :=
  fun g x g' p e => by
    obtain ⟨l, b, -, q, i⟩ := h g x g' p.1 e
    exact ⟨l, b, fun y => by simp, q, fun a _ => i a (gxd_of_gxl p.2)⟩

theorem kur_fail {α : Type} {P : σ → Prop} {ri : List Nat} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} : kurT π I P ri (fun _ => Option.none : StateT σ Option α) Q ro D X J :=
  fun _ _ _ _ e => by cases e

theorem kur_ite {α : Type} {P : σ → Prop} {ri : List Nat} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : kurT π I P ri a Q ro D X J)
    (hb : kurT π I P ri b Q ro D X J) : kurT π I P ri (if c then a else b) Q ro D X J := by
  split
  · exact ha
  · exact hb
/-- **A post fact of the step's result and end state, read off the step** (track C9s; `kur_postE` is its instance
at a fact of the result alone). -/
theorem kur_stepPost {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {E : α → σ → Prop} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J)
    (he : ∀ s x s', P s → m s = some (x, s') → E x s') : kurT π I P ri m (fun x s => Q x s ∧ E x s) ro D X J :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e; ⟨l, b, c, ⟨q, he s x s' p e⟩, i⟩

/-- **A fact of the product alone rides into the post-condition** (track O42). -/
theorem kur_postE {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {E : α → Prop} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J)
    (he : ∀ s x s', P s → m s = some (x, s') → E x) : kurT π I P ri m (fun x s => Q x s ∧ E x) ro D X J :=
  kur_stepPost (E := fun x _ => E x) h he

/-- **A stronger invariant at the start** (track G1: a goal-indexed `I` switched by `GFam.perm`). -/
theorem kur_preI {α : Type} {I' : σ → Prop} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I' P ri m Q ro D X J) (hi : ∀ s, P s → I s → I' s) :
    kurT π I P ri m Q ro D X J :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e; ⟨l, b, c, q, fun a gx => i (hi s p a) gx⟩

/-- **A weaker post-invariant** (track G1d; the dual of `kur_preI`: `GFam.leave` after a sub-run). -/
theorem kur_postI {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J J' : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) (hj : ∀ x s, Q x s → J x s → J' x s) :
    kurT π I P ri m Q ro D X J' :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e; ⟨l, b, c, q, fun a gx => hj x s' q (i a gx)⟩

/-- **A constant and the step's run ride along the invariant** (track C9j): from a start where the constant
`C` and `H` of the state hold, the post-invariant also has `C` and the run of `m` from a state with `H` (so a
composite hands a later step the facts of its start and the runs between, as `+sect` reads them).  Track C9t:
the run's start also records its pre and its potential (`GXD` of `ri`: at `noD`, the registers `ri` distinct and
below `re`), so that `+sect` reads the count at branch 0's start (U8's ask).  Track CU1: and the invariant `I` at the
run's start (so that `+sect` reads the family at each branch start, `SectB`). -/
theorem kur_rideRead {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (C : Prop) (H : σ → Prop)
    (h : kurT π (fun s => I s ∧ H s) P ri m Q ro D X J) :
    kurT π (fun s => I s ∧ C ∧ H s) P ri m Q ro D X
      (fun x s' => J x s' ∧ C ∧ ∃ s, H s ∧ m s = some (x, s') ∧ P s ∧ GXD D (π s) (X s ++ ri) ∧ I s) :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e
    ⟨l, b, c, q, fun a gx => ⟨i ⟨a.1, a.2.2⟩ gx, a.2.1, s, a.2.2, e, p, gx, a.1⟩⟩

theorem kur_ride {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (C : Prop) (H : σ → Prop) (h : kurT π I P ri m Q ro D X J) :
    kurT π (fun s => I s ∧ C ∧ H s) P ri m Q ro D X
      (fun x s' => J x s' ∧ C ∧ ∃ s, H s ∧ m s = some (x, s') ∧ P s ∧ GXD D (π s) (X s ++ ri) ∧ I s) :=
  kur_rideRead C H fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e; ⟨l, b, c, q, fun a gx => i a.1 gx⟩

/-- **A step's start rides along from any fact** (track CU5, CALC-COL): the count of a step holds whatever the
invariant, so from a start with `A` the post-invariant records the start, `A` there, the pre, the potential and the
step's equation (what a composite field of a later step reads: `+collapse-lazy-atom` rides to the block that takes its
atom). -/
theorem kur_rideA {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (A : σ → Prop) (h : kurT π I P ri m Q ro D X J) :
    kurT π A P ri m Q ro D X (fun x s' => ∃ s, A s ∧ P s ∧ GXD D (π s) (X s ++ ri) ∧ m s = some (x, s')) :=
  fun s x s' p e => let ⟨l, b, c, q, _⟩ := h s x s' p e; ⟨l, b, c, q, fun a gx => ⟨s, a, p, gx, e⟩⟩

/-- **A run's start rides along** (track CU5, CALC-JOIN; track CU6, CALC-JOIN2: the start itself, not only a state
the run is past): from a start with a fact `H` the post-invariant records the start, `H` and the invariant there, the
run's equation, and the one relation between two states every step's count carries: `bo` and `re` of the start are at
most the end's (`+hop-join` of `%6` reads the state its goal was parked at and the two branch runs). -/
theorem kur_past {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (H : σ → Prop) (h : kurT π I P ri m Q ro D X J) :
    kurT π (fun s => I s ∧ H s) P ri m Q ro D X
      (fun x s' => J x s' ∧ ∃ s, H s ∧ I s ∧ m s = some (x, s') ∧ (π s).bo ≤ (π s').bo ∧ (π s).re ≤ (π s').re) :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e
    ⟨l, b, c, q, fun a gx => ⟨i a.1 gx, s, a.2, a.1, e, b, l⟩⟩

/-- **The start pinned** (track C9j): a triple from each start `s0`, with `I` and the pre at `s0` riding as a
constant and the start recorded, is a triple (`kur_ride` carries both to a later step). -/
theorem kur_pinI {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop}
    (h : ∀ s0, kurT π (fun s => I s ∧ (I s0 ∧ P s0) ∧ s = s0) P ri m Q ro D X J) : kurT π I P ri m Q ro D X J :=
  fun s x s' p e => let ⟨l, b, c, q, _⟩ := h s s x s' p e; ⟨l, b, c, q, fun a gx => (h s s x s' p e).2.2.2.2 ⟨a, ⟨a, p⟩, rfl⟩ gx⟩

/-- **A stronger invariant at the start, under a rider** (track C9j: `kur_preI` with `A` riding along). -/
theorem kur_preIA {α : Type} {I' A : σ → Prop} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π (fun s => I' s ∧ A s) P ri m Q ro D X J)
    (hi : ∀ s, P s → A s → I s → I' s) : kurT π (fun s => I s ∧ A s) P ri m Q ro D X J :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e; ⟨l, b, c, q, fun a gx => i ⟨hi s p a.2 a.1, a.2⟩ gx⟩

/-- **A ghost quantified out** (track G1d): a triple at every ghost `γ` is a triple from some ghost to
some ghost.  The count does not read the ghost; `γ₀` gives it (the `∀ γ` alone is vacuous at an empty
`Γ`). -/
theorem kur_exI {Γ α : Type} {Ig : Γ → σ → Prop} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α}
    {Q : α → σ → Prop} {ro : α → List Nat} {Jg : Γ → α → σ → Prop} (γ₀ : Γ)
    (h : ∀ γ, kurT π (Ig γ) P ri m Q ro D X (Jg γ)) :
    kurT π (fun s => ∃ γ, Ig γ s) P ri m Q ro D X (fun x s => ∃ γ, Jg γ x s) :=
  fun s x s' p e => let ⟨l, b, c, q, _⟩ := h γ₀ s x s' p e
    ⟨l, b, c, q, fun ⟨γ, i⟩ gx => ⟨γ, (h γ s x s' p e).2.2.2.2 i gx⟩⟩

/-- **A wrapper of the invariant that does not read the state rides along a triple** (track C15): `W` gives the
invariant back (`hE`) and wraps a later fact given a wrapped one (`hW`): the frame predicate's `FrAnd` (`kur_frAnd`)
and the frame law's `FlAnd` (`kurRG_frame`). -/
theorem kur_wrap {α : Type} {W : Prop → Prop} (hE : ∀ {A : Prop}, W A → A) (hW : ∀ {A B : Prop}, W A → B → W B)
    {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {J : α → σ → Prop}
    (h : kurT π I P ri m Q ro D X J) : kurT π (fun s => W (I s)) P ri m Q ro D X (fun x s => W (J x s)) :=
  fun s x s' p e => let ⟨l, b, c, q, i⟩ := h s x s' p e; ⟨l, b, c, q, fun a gx => hW a (i (hE a) gx)⟩

/-- **A frame predicate's fact rides along a triple** (track C9x; `kurRG_frame` threads `Fr γ` of the sub-run's
ghost from `GFam.enter` to `GFam.leave`). -/
theorem kur_frAnd {Γ α : Type} {Fr : Option (FrP Γ)} (γ : Γ) {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α}
    {Q : α → σ → Prop} {ro : α → List Nat} {J : α → σ → Prop} (h : kurT π I P ri m Q ro D X J) :
    kurT π (fun s => FrAnd Fr γ (I s)) P ri m Q ro D X (fun x s => FrAnd Fr γ (J x s)) :=
  kur_wrap (W := FrAnd Fr γ) FrAnd.elim (fun a y => FrAnd.imp (fun _ => y) a) h

/-- **A fact that does not read the state, as a precondition** (track O42). -/
theorem kur_preA {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    {ro : α → List Nat} {A : Prop} {J : α → σ → Prop} (h : A → kurT π I P ri m Q ro D X J) :
    kurT π I (fun s => P s ∧ A) ri m Q ro D X J :=
  fun s x s' p e => h p.2 s x s' p.1 e

/-- **The count alone of a step that outputs no register** holds from any registers (at `noD`). -/
theorem kur_nilOut {α : Type} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {Q : α → σ → Prop}
    (h : kurT π (fun _ => True) P ri m Q (fun _ => [])) (ri' : List Nat) :
    kurT π (fun _ => True) P ri' m Q (fun _ => []) := fun g x g' p e => by
  obtain ⟨l, b, -, q, -⟩ := h g x g' p e
  exact ⟨l, b, fun y => by simp, q, fun _ _ => trivial⟩

end Gen

theorem kur_ku {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop}
    {ro : α → List Nat} (h : KUC (Map := Map) ri m ro)
    (hq : ∀ g x g', P g → m g = some (x, g') → g.bo ≤ g'.bo → Q x g') : kurT id (fun _ => True) P ri m Q ro := by
  intro g x g' p e
  obtain ⟨l, b, c⟩ := h g x g' e
  exact ⟨l, b, cnt_noD c, hq g x g' p e b, fun _ _ => trivial⟩

/-- `KUC` as a count at `noD` with no pre or post. -/
theorem kur_kuN {α : Type} {ri : List Nat} {m : CM Map α} {ro : α → List Nat} (h : KUC (Map := Map) ri m ro) :
    kurT id (fun _ => True) (fun _ => True) ri m (fun _ _ => True) ro :=
  fun g x g' _ e => let ⟨l, b, c⟩ := h g x g' e; ⟨l, b, cnt_noD c, trivial, fun _ _ => trivial⟩

theorem kur_rb {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop}
    {ro : α → List Nat} (h : RB (Map := Map) m) (hc : ∀ x y, (ro x).count y ≤ ri.count y)
    (hq : ∀ g x g', P g → m g = some (x, g') → g.bo ≤ g'.bo → Q x g') : kurT id (fun _ => True) P ri m Q ro := by
  intro g x g' p e
  obtain ⟨l, b⟩ := h g x g' e
  exact ⟨l, b, cnt_noD fun y => by have := hc x y; omega, hq g x g' p e b, fun _ _ => trivial⟩

/-- `RB` as a count at `noD` from no register to none. -/
theorem kur_rbN {α : Type} {m : CM Map α} (h : RB (Map := Map) m) :
    kurT id (fun _ => True) (fun _ => True) [] m (fun _ _ => True) (fun _ => []) :=
  kur_rb h (fun _ _ => Nat.le_refl _) fun _ _ _ _ _ _ => trivial

/-- **A lift of `CM` that keeps the triple**: a step of `CM` with the triple at `id` has it lifted,
its pre and post read on the projection, at every invariant `I`.  `kuLift_id` (`CM` itself);
`kuLift_liftS` (`RawInvCLKURunS.lean`). -/
def KULift {σ : Type} (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (D : Comp.Gen Map → Nat → Nat := noD) (X : σ → List Nat := fun _ => []) : Prop :=
  ∀ {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat},
    kurT id (fun _ => True) P ri m Q ro D →
      kurT π (fun _ => True) (fun s => P (π s)) ri (lf m) (fun x s => Q x (π s)) ro D X

theorem kuLift_id {D : Comp.Gen Map → Nat → Nat} : KULift (Map := Map) id (fun m => m) D := fun h => h

/-- **The count of the registers from the count over a measure that only grows** (track O34): a step
whose measure of the state does not shrink has the count at `noD` (for `I` trivial: the `I` clause
of `noD` reads `GXl`, not the potential over `D`). -/
theorem kur_noD_of {σ α : Type} {π : σ → Comp.Gen Map} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α}
    {Q : α → σ → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}
    (h : kurT π (fun _ => True) P ri m Q ro D X) (hg : ∀ s x s', P s → m s = some (x, s') → ∀ y, D (π s) y ≤ D (π s') y) :
    kurT π (fun _ => True) P ri m Q ro noD X := fun s x s' p e => by
  obtain ⟨l, b, c, q, -⟩ := h s x s' p e
  exact ⟨l, b, fun y => by have := c y; have := hg s x s' p e y; simp only [noD_apply]; omega, q, fun _ _ => trivial⟩

/-- The jumps of a goal (track O42). -/
def goalJmps : CGoalL S → List Jmp
  | CGoalL.next _ th => [th]
  | CGoalL.pick z o => [z, o]
  | CGoalL.done => []

/-- **Every jump of the goal meets `Jx`** (track O42; at `Jx j := j.args = []` it is
`GoalNoArgs`, `RunAsserts.lean`). -/
def GoalJ (Jx : Jmp → Prop) (goal : CGoalL S) : Prop := ∀ j ∈ goalJmps goal, Jx j

theorem goalJ_true (goal : CGoalL S) : GoalJ (fun _ => True) goal := fun _ _ => trivial

/-- **A label that holds a block with no parameter**, or the state drops (track C9e; the last two cases
of `ForlAt`). -/
def LabNil (o : Nat) (g : Comp.Gen Map) : Prop :=
  g.drop = true ∨ ∃ c, HoonMap.get g.blocks o = some c ∧ c.par = []

/-- **Where the block of `tail` jumps** (track C9e): to a jump of the old top goal `G`, or to a `LabNil`
label (the blocks `+forl` and `doneBlocks` return). -/
def TailJ (G : CGoalL S) (b : Blob) (g : Comp.Gen Map) : Prop :=
  ∀ j ∈ getJmps b.fin, j ∈ goalJmps G ∨ LabNil j.there g

/-- **`tail`'s premise at a goal with no register** (track CU5): nothing to define. -/
theorem tailDefs_nil {G : CGoalL S} {b : Blob} {c : Bool} (hg : c = true → sarG G = []) :
    c = true → ∀ q ∈ sarG G, q ∈ blockDefs b := fun h q hq => by rw [hg h] at hq; cases hq

/-- **The registers of the trees `tail` puts on the stack** (track C9e): the new goal's and the new
riders'. -/
def tailRegs (sur : Sure S) (rs : List (Sure S)) : List Nat := flattenNeed sur.ned ++ rs.flatMap fun t => flattenNeed t.ned

/-- A register of a list counted within another is in it. -/
theorem mem_of_count_le {l l' : List Nat} (h : ∀ y, l.count y ≤ l'.count y) {q : Nat} (hq : q ∈ l) : q ∈ l' :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hq) (h q))

/-- **The registers of `tail`'s trees are counted (`ri`) or below `re`** (track C9e). -/
def TailR (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (ri : List Nat) (g : Comp.Gen Map) : Prop :=
  ∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q ∈ ri ∨ q < g.re

theorem tailR_ri {sur : Nat → Sure S} {rs : Nat → List (Sure S)} {ri : List Nat} {g : Comp.Gen Map}
    (h : ∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q ∈ ri) : TailR sur rs ri g := fun o q hq => Or.inl (h o q hq)

/-- **A label that holds an end block** (track CU6, CALC-TAIL): no parameter, no jump, and it reads no register
before defining it (the two blocks of `doneBlocks`), or the state drops. -/
def EndLab (o : Nat) (g : Comp.Gen Map) : Prop :=
  g.drop = true ∨ ∃ c, HoonMap.get g.blocks o = some c ∧ c.par = [] ∧ getJmps c.fin = [] ∧ ∀ z, ¬ BlockRF c z

theorem EndLab.labNil {o : Nat} {g : Comp.Gen Map} (h : EndLab o g) : LabNil o g :=
  h.imp id fun ⟨c, hc, hp, _⟩ => ⟨c, hc, hp⟩

/-- **Where the block of `tail` jumps, at a site of fresh registers** (track CU6, CALC-TAIL; DF4's T4): to a jump of
the old top goal, or to an end block (`EndLab`; `TailJ` says `LabNil` only). -/
def TailJE (G : CGoalL S) (b : Blob) (g : Comp.Gen Map) : Prop :=
  ∀ j ∈ getJmps b.fin, j ∈ goalJmps G ∨ EndLab j.there g

/-- **The site form of `tail`'s block** (track CU6, CALC-TAIL; DF4's T1, T2, T3 in list form): over the registers `l`
the site made by `re` since the family last held without them on the top's ghost (`KUStepsG.ohRe`): the block reads
first only registers of the old top goal's tree or made registers that are in the trees it puts on top (T1); it
defines only made registers or registers of the old goal's tree (T2); the new trees hold only made registers (T3). -/
def TailSite (G : CGoalL S) (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (l : List Nat) : Prop :=
  (∀ z, BlockRF b z → z ∈ sarG G ∨ (z ∈ l ∧ ∀ o, z ∈ tailRegs (sur o) (rs o))) ∧
  (∀ d ∈ blockDefs b, d ∈ l ∨ d ∈ sarG G) ∧
  (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q ∈ l)

theorem goalJ_next {Jx : Jmp → Prop} {laz : Lazy S} {th : Jmp} (h : Jx th) : GoalJ Jx (CGoalL.next laz th) :=
  fun j hj => by simp only [goalJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact h

/-- **Every result's jump meets `Jx` when the goal's jumps do** (track O42; at `j.args = []` it is
`RunNoArgs`, `runLCS2_args`). -/
def RunJ {σ : Type} (Jx : Jmp → Prop) (rp : CGoalL S → List Nat → StateT σ Option (NextL S)) : Prop :=
  ∀ (goal : CGoalL S) region s x s', GoalJ Jx goal → rp goal region s = some (x, s') → Jx x.th

theorem runJ_true {σ : Type} (rp : CGoalL S → List Nat → StateT σ Option (NextL S)) : RunJ (fun _ => True) rp :=
  fun _ _ _ _ _ _ _ => trivial

/-- **A stack element** (track G1b): a goal and its RIDERS, the trees merged at the target of the
goal's run's result (`+copy`).  A tree that waits for a run whose result is not known yet (the shut tree
of `%6` under the test's run, the head of a cell under the tail's run in `kur_bin`) rides on that run's
goal, so no target is invented for it: a consumer reads a rider at the targets of the goal it rides on. -/
abbrev GEl (S : Type) [HoonSet S] (Γ : Type) := CGoalL S × List (Lazy S) × Γ

/-- **A run over a goal stack** (track G1; track G1b: with riders): the invariant `I` is indexed by the
stack of elements (`GEl`), the running goal on top with its riders `R`, the pending elements `Gs` below
(the trees a sub-run must leave alone).  A run of `rp` from `goal` starts at `I ((goal, R, γ) :: Gs)` and
ends at `I ((x.goal, R, γ) :: Gs)`.  `kurR` is the instance at a constant family, no rider and the empty
stack. -/
abbrev kurRG {Γ : Type} {σ : Type} (π : σ → Comp.Gen Map) (I : List (GEl S Γ) → σ → Prop) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (rp : CGoalL S → List Nat → StateT σ Option (NextL S)) (D : Comp.Gen Map → Nat → Nat := noD)
    (Jx : Jmp → Prop := fun _ => True) (X : σ → List Nat := fun _ => []) : Prop :=
  ∀ (goal : CGoalL S) region, GoalJ Jx goal → kurT (Map := Map) π (I ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal)
    (rp goal region) (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D X (fun x => I ((x.goal, R, γ) :: Gs))

/-- `KURun` as a triple, over a projection, with an invariant `I`, from every goal whose jumps meet
`Jx` (track O42: the soft run's `I` is kept from goals whose jumps pass nothing; `True` by default).
Track G1: the instance of `kurRG` at the constant family `fun _ => I`. -/
abbrev kurR {σ : Type} (π : σ → Comp.Gen Map) (I : σ → Prop)
    (rp : CGoalL S → List Nat → StateT σ Option (NextL S)) (D : Comp.Gen Map → Nat → Nat := noD)
    (Jx : Jmp → Prop := fun _ => True) (X : σ → List Nat := fun _ => []) : Prop :=
  kurRG (Γ := Unit) π (fun _ => I) [] () [] rp D Jx X

/-- **A run at a constant family is a run over every stack** (track G1), with any riders (G1b). -/
theorem kurRG_const {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {rp : CGoalL S → List Nat → StateT σ Option (NextL S)}
    {D : Comp.Gen Map → Nat → Nat} {Jx : Jmp → Prop} {X : σ → List Nat} (h : kurR π I rp D Jx X) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) : kurRG π (fun _ => I) R γ Gs rp D Jx X := h

/-- **A run at a measure with registers held outside added** (track C9x; `kur_addD` at every goal): a run proved
at `D` alone, for a caller that frames its sub-runs at `addD D F` (`kur_frameX`). -/
theorem kurRG_addD {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop} {R : List (Lazy S)}
    {γ : Γ} {Gs : List (GEl S Γ)} {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {D : Comp.Gen Map → Nat → Nat}
    {Jx : Jmp → Prop} {X : σ → List Nat} (h : kurRG π I R γ Gs rp D Jx X) (F : List Nat) :
    kurRG π I R γ Gs rp (addD D F) Jx X :=
  fun goal region hj => kur_addD (h goal region hj) F

/-- **Registers added in two steps** (track C9x; `addD_append`): a run at every stack at `addD D (F ++ F')` is
one at `addD (addD D F) F'` (a sub-run framed at `F'` inside a run at `addD D F`). -/
theorem kurRG_addApp {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop}
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {D : Comp.Gen Map → Nat → Nat} {Jx : Jmp → Prop}
    {X : σ → List Nat} {F F' : List Nat} (h : ∀ R γ Gs, kurRG π I R γ Gs rp (addD D (F ++ F')) Jx X) :
    ∀ R γ Gs, kurRG π I R γ Gs rp (addD (addD D F) F') Jx X := by
  rw [addD_append]; exact h

/-- **The registers of a goal stack below the running goal's tree** (track C9y, C9x 7.2 b): the top's riders `R`,
then each lower element's goal tree and riders (`%pick` / `%done` goals hold none, `sarG`). -/
def stackRegs {Γ : Type} (R : List (Lazy S)) (Gs : List (GEl S Γ)) : List Nat :=
  R.flatMap sarR ++ Gs.flatMap fun e => sarG e.1 ++ e.2.1.flatMap sarR

theorem count_stackRegs {Γ : Type} (R : List (Lazy S)) (e : GEl S Γ) (Gs : List (GEl S Γ)) (y : Nat) :
    (stackRegs R (e :: Gs)).count y = (stackRegs R Gs).count y + (sarG e.1).count y + (e.2.1.flatMap sarR).count y := by
  simp only [stackRegs, List.flatMap_cons, List.count_append]; omega

theorem count_stackRegsR {Γ : Type} (R R' : List (Lazy S)) (Gs : List (GEl S Γ)) (y : Nat) :
    (stackRegs (R' ++ R) Gs).count y = (stackRegs R Gs).count y + (R'.flatMap sarR).count y := by
  simp only [stackRegs, List.flatMap_append, List.count_append]; omega

/-- **The floor of a stack tie** (track CU7, CALC-TIE): `0` at the default `none`, the floor's measure at `some f`. -/
@[reducible] def flo : Option (Comp.Gen Map → Nat → Nat) → Comp.Gen Map → Nat → Nat
  | none => fun _ _ => 0
  | some f => f

/-- **The stack tie** (track C9y, C9x 7.2 b): at the switch `true` the measure `D` counts, at every state, every
register of the stack below the running goal's tree (`stackRegs`); `True` at the default `false`, so a run at the
default asks nothing.  The run (`kurs_runCn`, `kur_runHAdd`) carries it from its start to every sub-run, and `+sect`
reads it at a family that asks it (`KUStepsGS`'s switch `Sm`, `KUStepsGS.sectK`).  Track CU7 (CALC-TIE): ABOVE a floor
`Dl`: at `some f` the measure counts the stack's registers on top of `f` (`f g y + count ≤ D g y`), so that at
`+sect` the potential at most one over `D` is one over `f` of the stack's registers too (`gxd_tieF`: at `f = keyDK
K0` no register of the stack below the arm is defined in a block or a key of `cond`); at the default `none` the old
tie.  The floor is fixed along the run, and every push adds its registers to the measure (`TieD.le`). -/
@[reducible] def TieD {Γ : Type} (Dl : Option (Comp.Gen Map → Nat → Nat)) :
    Bool → List (Lazy S) → List (GEl S Γ) → (Comp.Gen Map → Nat → Nat) → Prop
  | false, _, _, _ => True
  | true, R, Gs, D => ∀ g y, flo Dl g y + (stackRegs R Gs).count y ≤ D g y

/-- **The tie at another stack and measure** (track C9y): the new stack's registers are the old one's plus what the
new measure adds (a push framed by `kur_frameX` at its `extra`, a frame element with no tree, `Fm.mono`). -/
theorem TieD.le {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool} {R R' : List (Lazy S)} {Gs Gs' : List (GEl S Γ)}
    {D D' : Comp.Gen Map → Nat → Nat} (h : TieD Dl Sm R Gs D)
    (hc : ∀ g y, (stackRegs R' Gs').count y + D g y ≤ (stackRegs R Gs).count y + D' g y) : TieD Dl Sm R' Gs' D' := by
  cases Sm
  · trivial
  · intro g y; have := h g y; have := hc g y; omega

/-- **A sub-run hypothesis under the stack tie** (track C9y): `X` from the tie `TieD Dl Sm R Gs D`, which at the default
`false` is `X` itself (so a caller at the default passes its sub-runs as before; `KUBinI`'s switch fixes `Sm`). -/
@[reducible] def KRT {Γ : Type} (Dl : Option (Comp.Gen Map → Nat → Nat)) :
    Bool → List (Lazy S) → List (GEl S Γ) → (Comp.Gen Map → Nat → Nat) → Prop → Prop
  | false, _, _, _, X => X
  | true, R, Gs, D, X => TieD Dl true R Gs D → X

theorem KRT.mk {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool} {R : List (Lazy S)} {Gs : List (GEl S Γ)} {D : Comp.Gen Map → Nat → Nat} {X : Prop}
    (h : TieD Dl Sm R Gs D → X) : KRT Dl Sm R Gs D X := by
  cases Sm
  · exact h trivial
  · exact h

theorem KRT.app {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool} {R : List (Lazy S)} {Gs : List (GEl S Γ)} {D : Comp.Gen Map → Nat → Nat} {X : Prop}
    (h : KRT Dl Sm R Gs D X) (t : TieD Dl Sm R Gs D) : X := by
  cases Sm
  · exact h
  · exact h t

/-- **The tie at `true` puts the stack in the potential** (track C9y): a `GXD` at a measure that counts the stack
is the potential at most one of the stack's registers with `l`. -/
theorem gxd_tieD {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {R : List (Lazy S)} {Gs : List (GEl S Γ)} {D : Comp.Gen Map → Nat → Nat}
    {g : Comp.Gen Map} {l : List Nat} (h : TieD Dl true R Gs D) (hx : GXD D g l) : GXD noD g (stackRegs R Gs ++ l) :=
  fun y => by have := h g y; have := hx y; simp only [noD_apply, List.count_append] at *; omega

/-- **The tie above a floor puts the stack in the potential over the floor** (track CU7, CALC-TIE): a `GXD` at a
measure that counts the stack on top of `f` is the potential at most one over `f` of the stack's registers with `l`. -/
theorem gxd_tieF {Γ : Type} {f : Comp.Gen Map → Nat → Nat} {R : List (Lazy S)} {Gs : List (GEl S Γ)}
    {D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {l : List Nat} (h : TieD (some f) true R Gs D) (hx : GXD D g l) :
    GXD f g (stackRegs R Gs ++ l) :=
  fun y => by
    have h1 : f g y + (stackRegs R Gs).count y ≤ D g y := h g y
    have := hx y; simp only [List.count_append] at *; omega

/-- **The tie of the empty stack** (track C13; track CU7: above a floor below the measure): `stackRegs [] []` is
empty, so every measure above the floor ties it, at both switches (the run's top, `kurs_runCn` at `R = Gs = []`). -/
theorem tieD_nil {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool} {D : Comp.Gen Map → Nat → Nat}
    (h : ∀ f, Dl = some f → ∀ g y, f g y ≤ D g y := by exact fun _ e => nomatch e) :
    TieD (S := S) Dl Sm ([] : List (Lazy S)) ([] : List (GEl S Γ)) D := by
  cases Sm
  · trivial
  · intro g y
    cases Dl with
    | none => simp [stackRegs]
    | some f => have := h f rfl g y; simpa [stackRegs] using this

/-- **The top predicate** (track CU1, CALC-ENT): a predicate of the ghost of the element the run's steps are at
(`GFam.top`); `True` at the default `none`. -/
@[reducible] def TpSel {Γ : Type} : Option (Γ → Prop) → Γ → Prop
  | none, _ => True
  | some p, γ => p γ

/-- **A fact asked only under the top predicate at a ghost** (track CU1): `X` at the default `none` (a field stated
with it is the old field), `p γ → X` at `some p`. -/
@[reducible] def TpImp {Γ : Type} : Option (Γ → Prop) → Γ → Prop → Prop
  | none, _, X => X
  | some p, γ, X => p γ → X

/-- **A law asked only with no top predicate** (track DF2, CALC-DF): `X` at the default `none` (a law stated with it
is the old law), `True` at `some p`.  `GFam.dup0` is of this form: a family with a clause of the element the run is at
cannot hold at two copies of it, and the run then parks the goal with `KUStepsG.park` instead. -/
@[reducible] def TpOff {Γ : Type} : Option (Γ → Prop) → Prop → Prop
  | none, X => X
  | some _, _ => True

/-- **A field asked only under a top predicate** (track DF2, CALC-DF): `True` at the default `none`. -/
@[reducible] def TpOn {Γ : Type} : Option (Γ → Prop) → Prop → Prop
  | none, _ => True
  | some _, X => X

theorem TpOff.imp2 {Γ : Type} {Tp : Option (Γ → Prop)} {X Y Z : Prop} (f : X → Y → Z) (h1 : TpOff Tp X)
    (h2 : TpOff (Γ := Γ) none Y) : TpOff Tp Z := by
  cases Tp with
  | none => exact f h1 h2
  | some p => trivial

/-- **The permutation law under the top predicate** (track CU1): the old law at the default `none`; at `some p` the
head's ghost of a stack where the family holds meets `p` (`GFam.top`), and the law is asked only to a stack whose
head's ghost meets `p`. -/
@[reducible] def TpPerm {Γ σ : Type} : Option (Γ → Prop) → (List (GEl S Γ) → σ → Prop) → List (GEl S Γ) →
    List (GEl S Γ) → σ → Prop
  | none, I, Gs, Gs', s => I Gs s → I Gs' s
  | some p, I, Gs, Gs', s => (I Gs s → ∀ g R γ l, Gs = (g, R, γ) :: l → p γ) ∧
      ((∀ g R γ l, Gs' = (g, R, γ) :: l → p γ) → I Gs s → I Gs' s)

theorem TpImp.app {Γ : Type} {Tp : Option (Γ → Prop)} {γ : Γ} {X : Prop} (h : TpImp Tp γ X) (ht : TpSel Tp γ) : X := by
  cases Tp with
  | none => exact h
  | some _ => exact h ht

theorem TpOn.of {Γ : Type} {Tp : Option (Γ → Prop)} {X : Prop} (h : X) : TpOn Tp X := by
  cases Tp with
  | none => trivial
  | some _ => exact h

theorem TpOn.imp {Γ : Type} {Tp : Option (Γ → Prop)} {X Y : Prop} (f : X → Y) (h : TpOn Tp X) : TpOn Tp Y := by
  cases Tp with
  | none => trivial
  | some _ => exact f h

theorem TpImp.of {Γ : Type} {Tp : Option (Γ → Prop)} {γ : Γ} {X : Prop} (h : TpSel Tp γ → X) : TpImp Tp γ X := by
  cases Tp with
  | none => exact h trivial
  | some _ => exact h

/-- **The laws of a goal-indexed invariant** (track G1; G1b: the riders).  `perm`: the order of the
stack is not read, so a case of the run may put the goal it runs next on top (`%6`: branch 1 runs over
branch 0's goal, then branch 0 over branch 1's result).  `swap` and `shelve`: the trees at the top
goal's target are read as one collection, the goal's tree and the riders alike (`kur_bin`: the tail's
result becomes a rider and the head's tree the goal; `%6`: the shut tree rides on the test).  `dup0`
(track G1c): a goal with no tree is pushed again with no rider (`%6` on `%pick` / `%done` runs both
branches from it).  Track G1d, the ghost (`GEl`'s third component, kept by every step like the riders):
`enter`: a sub-run starts with a ghost chosen afresh (a law may read the state and the goal there), the
caller's ghost saved below it in a frame element with no tree, `(%done, [], γ0)`; `leave`: at its end
the frame is dropped and the caller's ghost is back (`kurRG_frame`); `reset`: the top's ghost chosen
afresh with no frame (`%6`'s branch runs, so that `+sect` and `join` read the ghosts their runs started
from; `kur_reset`).  A constant family meets them (`gFam_const`).  Track C9x: the frame predicate `Fr`
(`none` by default, where both fields are the old ones): `enter` picks a ghost with `Fr`, and `leave` drops
the frame only under a top ghost with `Fr`.  A family whose top ghost carries marks for a while (`+fork`'s on
the `%pick` element until `brn`) asks `leave` only at the unmarked ghosts its `enter` picks; the run keeps
its ghost, so `kurRG_frame` meets it.  Track C15 (C10 aim 3, HT2 7.1 (iii)): the frame law `Fl` (default `none`, the
old fields): `enter` relates the sub-run's ghost to the caller's (`FlAnd Fl γ0 γ`), `leave` asks it; at the level
family it is equality.  Track CU1 (CALC-ENT, the ask of DF1): the top predicate `Tp` (default `none`, the old laws): the
ghost of the first element meets it (`GFam.top`, from `perm`'s first half), and `perm` is asked only to a stack whose head's ghost meets it, so a
family may hold a clause of the element the run is at (which is never the pending element of `+fork` /
`+fork-sure`, marked by `Pm` of `KUStepsG`); the run supplies it at its five uses of `perm` (`GFam.permTop`).  Track DF2 (CALC-DF): `dup0` is asked only with no
top predicate (`TpOff`); under one the run parks the goal of a `%6` at a goal with no register by the field
`KUStepsG.park`, which marks the parked element. -/
structure GFam {Γ : Type} {σ : Type} (I : List (GEl S Γ) → σ → Prop) (Fr : Option (FrP Γ) := none)
    (Fl : Option (Γ → Γ → Prop) := none) (Tp : Option (Γ → Prop) := none) : Prop where
  perm : ∀ {Gs Gs' : List (GEl S Γ)} (s : σ), Gs.Perm Gs' → TpPerm Tp I Gs Gs' s
  swap : ∀ {a b : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ),
    I ((CGoalL.next a th, b :: R, γ) :: Gs) s → I ((CGoalL.next b th, a :: R, γ) :: Gs) s
  shelve : ∀ {a : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ),
    I ((CGoalL.next a th, R, γ) :: Gs) s → I ((CGoalL.next (ofSure Sure.bunt) th, a :: R, γ) :: Gs) s
  dup0 : ∀ {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ), (∀ laz th, G ≠ CGoalL.next laz th) →
    I ((G, R, γ) :: Gs) s → TpOff Tp (I ((G, [], γ) :: (G, R, γ) :: Gs) s)
  enter : ∀ {g : CGoalL S} {R : List (Lazy S)} {γ0 : Γ} {Gs : List (GEl S Γ)} (s : σ),
    I ((g, R, γ0) :: Gs) s → ∃ γ, FrAnd Fr γ (FlAnd Fl γ0 γ (I ((g, R, γ) :: (CGoalL.done, [], γ0) :: Gs) s))
  leave : ∀ {x : CGoalL S} {R : List (Lazy S)} {γ γ0 : Γ} {Gs : List (GEl S Γ)} (s : σ),
    FrAnd Fr γ (FlAnd Fl γ0 γ (I ((x, R, γ) :: (CGoalL.done, [], γ0) :: Gs) s)) → I ((x, R, γ0) :: Gs) s
  reset : ∀ {g : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ),
    I ((g, R, γ) :: Gs) s → ∃ γ', I ((g, R, γ') :: Gs) s

/-- **`GFam.perm` to a stack whose head's ghost meets the top predicate** (track CU1): the law at every `Tp`. -/
theorem GFam.permTop {Γ σ : Type} {I : List (GEl S Γ) → σ → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)}
    {Tp : Option (Γ → Prop)} (Fg : GFam I Fr Fl Tp) {Gs Gs' : List (GEl S Γ)} {g : CGoalL S} {R : List (Lazy S)} {γ : Γ}
    (s : σ) (hp : Gs.Perm ((g, R, γ) :: Gs')) (ht : TpSel Tp γ) (i : I Gs s) : I ((g, R, γ) :: Gs') s := by
  have h := Fg.perm s hp
  cases Tp with
  | none => exact h i
  | some p => exact h.2 (fun _ _ _ _ e => by cases e; exact ht) i

/-- **The ghost of the first element meets the top predicate** (track CU1). -/
theorem GFam.top {Γ σ : Type} {I : List (GEl S Γ) → σ → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)}
    {Tp : Option (Γ → Prop)} (Fg : GFam I Fr Fl Tp) {g : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    (s : σ) (i : I ((g, R, γ) :: Gs) s) : TpSel Tp γ := by
  have h := Fg.perm s (List.Perm.refl ((g, R, γ) :: Gs))
  cases Tp with
  | none => trivial
  | some p => exact h.1 i g R γ Gs rfl

theorem gFam_const {Γ σ : Type} (I : σ → Prop) : GFam (S := S) (Γ := Γ) (fun _ => I) :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h, fun {_ _ γ0 _} _ h => ⟨γ0, h⟩, fun _ h => h,
    fun {_ _ γ _} _ h => ⟨γ, h⟩⟩

/-- **A sub-run in a frame** (track G1d): the run at the caller's ghost `γ0` over `Gs` is the run over
`(%done, [], γ0) :: Gs` (the caller's ghost saved in a frame element) from a ghost chosen at its start
(`GFam.enter`, `kur_exI`), the frame dropped at its end (`GFam.leave`).  The statement is the run's own
at every stack; what it adds is the proof: every sub-run of `kurs_run` is taken through it, so a
consumer's `enter` picks each sub-run's ghost at the state where that run starts.  Track C9y: from the run at the
framed stack only (`h` at `R` and `(%done, [], γ0) :: Gs`, every ghost), so a run under the stack tie (`kurRG_sub`) passes
through it. -/
theorem kurRG_frame {Γ σ : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam I Fr Fl Tp)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {D : Comp.Gen Map → Nat → Nat} {Jx : Jmp → Prop}
    {X : σ → List Nat} (R : List (Lazy S)) (γ0 : Γ) (Gs : List (GEl S Γ))
    (h : ∀ γ, kurRG π I R γ ((CGoalL.done, [], γ0) :: Gs) rp D Jx X) :
    kurRG π I R γ0 Gs rp D Jx X :=
  fun goal region hj => kur_preI (kur_postI (kur_exI
    (Ig := fun γ s => FrAnd Fr γ (FlAnd Fl γ0 γ (I ((goal, R, γ) :: (CGoalL.done, [], γ0) :: Gs) s)))
    (Jg := fun γ x s => FrAnd Fr γ (FlAnd Fl γ0 γ (I ((x.goal, R, γ) :: (CGoalL.done, [], γ0) :: Gs) s))) γ0
      fun γ => kur_frAnd γ (kur_wrap (W := FlAnd Fl γ0 γ) FlAnd.elim (fun a y => FlAnd.imp (fun _ => y) a) (h γ goal region hj)))
    fun _ s _ ⟨_, i⟩ => Fg.leave s i) fun s _ i => Fg.enter s i

/-- **A sub-run under the stack tie, in a frame** (track C9y): a run at every `addD D F` whose stack the measure
counts (`TieD`) gives, inside a caller holding `F`, the sub-run hypothesis at every further `F'` (`KRT`), each sub-run
taken in a frame (`kurRG_frame`; the frame element `(%done, [], γ0)` holds no register). -/
theorem kurRG_sub {Γ σ : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam I Fr Fl Tp)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {D : Comp.Gen Map → Nat → Nat} {Jx : Jmp → Prop}
    {X : σ → List Nat} {Sm : Bool}
    (h : ∀ F R γ Gs, TieD Dl Sm R Gs (addD D F) → kurRG π I R γ Gs rp (addD D F) Jx X) (F : List Nat) :
    ∀ F' R γ Gs, KRT Dl Sm R Gs (addD (addD D F) F') (kurRG π I R γ Gs rp (addD (addD D F) F') Jx X) := by
  intro F' R γ0 Gs
  rw [addD_append]
  exact KRT.mk fun hT => kurRG_frame Fg R γ0 Gs fun γ => h (F ++ F') R γ _ (hT.le fun g y => by
    simp only [stackRegs, List.flatMap_cons, List.count_append, sarG, List.flatMap_nil, List.count_nil]; omega)

/-- **A run from a fresh ghost on top** (track G1d): a triple at every ghost of the top element is a
triple at its present one when the post does not read it (`GFam.reset`; `%6`'s branches).  Track C9:
the fresh ghost may be tied to the state where it is picked (`hr`, a law such as `GFam.reset` at `Rk :=
True` or `KUStepsG.rst`), and the triple is asked only at the ghosts `C` that such a tie gives from the
pre (`hP`: `+sect`'s `cond` snapshot), one of which exists (`hc`, for the count). -/
theorem kur_reset {Γ σ α : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop}
    {g : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} {J : α → σ → Prop} {Rk : Γ → σ → Prop} {C : Γ → Prop}
    (hr : ∀ s, I ((g, R, γ) :: Gs) s → ∃ γ', I ((g, R, γ') :: Gs) s ∧ Rk γ' s)
    (hP : ∀ s γ', P s → Rk γ' s → C γ') (hc : ∃ γ', C γ')
    (h : ∀ γ', C γ' → kurT π (I ((g, R, γ') :: Gs)) P ri m Q ro D X J) :
    kurT π (I ((g, R, γ) :: Gs)) P ri m Q ro D X J := by
  obtain ⟨γc, hγc⟩ := hc
  intro s x s' p e
  obtain ⟨l, b, cn, q, -⟩ := h γc hγc s x s' p e
  refine ⟨l, b, cn, q, fun i gx => ?_⟩
  obtain ⟨γ', i', rk⟩ := hr s i
  exact (h γ' (hP s γ' p rk) s x s' p e).2.2.2.2 i' gx

/-- **`kur_reset` under a rider** (track C9j): the fresh ghost of the top element, with `A` riding along. -/
theorem kur_resetA {Γ σ α : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop} {A : σ → Prop}
    {g : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} {J : α → σ → Prop} {Rk : Γ → σ → Prop} {C : Γ → Prop}
    (hr : ∀ s, I ((g, R, γ) :: Gs) s → ∃ γ', I ((g, R, γ') :: Gs) s ∧ Rk γ' s)
    (hP : ∀ s γ', P s → Rk γ' s → C γ') (hc : ∃ γ', C γ')
    (h : ∀ γ', C γ' → kurT π (fun s => I ((g, R, γ') :: Gs) s ∧ A s) P ri m Q ro D X J) :
    kurT π (fun s => I ((g, R, γ) :: Gs) s ∧ A s) P ri m Q ro D X J :=
  kur_reset (I := fun Gs s => I Gs s ∧ A s) (fun s i => let ⟨γ', i', r⟩ := hr s i.1; ⟨γ', ⟨i', i.2⟩, r⟩) hP hc h

theorem kur_ofR {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : KURun (Map := Map) rp) :
    kurR (Map := Map) id (fun _ => True) rp :=
  fun goal region _ g x g' p e => by
    obtain ⟨a, b, c, d⟩ := h goal region g g' x p e
    exact ⟨b, c, cnt_noD d, a, fun _ _ => trivial⟩

theorem kur_toR {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : kurR (Map := Map) id (fun _ => True) rp) :
    KURun (Map := Map) rp :=
  fun goal region g g' x p e => by
    obtain ⟨a, b, c, d, -⟩ := h goal region (goalJ_true goal) g x g' p e
    exact ⟨d, a, b, cnt_ofNoD c⟩

/-! ## The local steps at a measure (track O35)

`KUSteps D`: the local steps of the run with their count at the measure `D` (`noD` by default, the
count of the registers alone: `kuSteps`, `RawInvCLKIMidU.lean`); the steps whose product carries no
tree count the registers they define out of their input (`+mede`, `+collapse-lazy-atom` and `+kerf`
the goal's tree, `+forl` its join's parameter).  The plain and the `M` runs read the fields at `noD`
through `rb_ofKur`.  `DAx D`: the primitives of `CM` at the measure `D` (`dAx_noD`; `dAx_defD`,
`RawInvCLKUDefs.lean`). -/

/-- **The local steps of the induction** at the measure `D`. -/
structure KUSteps (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map]
    (D : Comp.Gen Map → Nat → Nat := noD) : Prop where
  split : ∀ (nex : NextL S), kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR nex.laz) (splitL nex)
    (fun _ _ => True) (fun x => sarR x.1 ++ sarR x.2.1) D
  into : ∀ (nex : NextL S) (axe : Nat), kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR nex.laz)
    (intoL nex axe) (fun _ _ => True) (fun x => sarR x.1 ++ sarR x.2.1) D
  copy : ∀ (first : NextL S) (second : Lazy S), LabUniq first.laz → LabUniq second →
    kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR first.laz ++ sarR second) (copyL first second)
      (fun _ _ => True) (fun x => sarR x.laz) D
  past : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat),
    kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR nex.laz) (pastL cod nex nom region)
      (fun _ _ => True) (fun x => sarR x.laz) D
  mede : ∀ (th : Jmp) (k : Noun) (laz : Lazy S), kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR laz)
    (medeL th k laz) (fun _ _ => True) (fun _ => []) D
  collapse : ∀ (nex : NextL S), kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR nex.laz)
    (collapseLazyAtomL nex) (fun _ _ => True) (fun _ => []) D
  kerf : ∀ (nex : NextL S), kurT (Map := Map) id (fun _ => True) (fun _ => True) (sarR nex.laz) (kerf nex)
    (fun _ _ => True) (fun _ => []) D
  forl : ∀ (r o : Nat), kurT (Map := Map) id (fun _ => True) (fun _ => True) [r] (forl r o) (fun _ _ => True)
    (fun _ => []) D
  doneBlocks : kurT (Map := Map) id (fun _ => True) (fun _ => True) [] (doneBlocks : CM Map (Nat × Nat))
    (fun _ _ => True) (fun _ => []) D

/-- **`re` and `bo` grow** in a step with a count at any measure. -/
theorem rb_ofKur {α : Type} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat}
    {D : Comp.Gen Map → Nat → Nat} (h : kurT id (fun _ => True) (fun _ => True) ri m Q ro D) : RB (Map := Map) m :=
  fun g x g' e => let ⟨l, b, _⟩ := h g x g' trivial e; ⟨l, b⟩

/-- `KeepI` at `noD` holds at every measure (the potential at most one gives `GXl`). -/
theorem keepI_ofNoD {σ α : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat} {X X' : σ → List Nat} {J : α → σ → Prop}
    (h : KeepI π I P ri m noD X' J)
    (hx : ∀ s y, (X' s).count y ≤ (X s).count y := by intros; simp) : KeepI π I P ri m D X J :=
  fun s x s' p e i gx => h s x s' p e i (gxd_of_gxl (gxl_of_gxd (gxd_sub gx fun y => by
    have := hx s y; simp only [List.count_append]; omega)))

/-! ### The threading of `+sect` grows `re` and `bo` (moved here from `RawInvCLKUStepsS` by track O39,
for `DAx.sectThread`) -/

theorem rb_sectStep (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    RB (Map := Map) (sectStep rid yes made acc k) := fun g x g' e => by
  unfold sectStep at e
  dsimp only at e
  split at e
  · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split at e
    · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at e
      · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · cases e; exact ⟨Nat.le_succ _, Nat.le_refl _⟩

theorem rb_foldlM_sectStep (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) :
    ∀ (ks : List Nat) (acc : SectAcc Map), RB (Map := Map) (ks.foldlM (sectStep rid yes made) acc)
  | [], acc => by simp only [List.foldlM]; exact rb_pure _
  | k :: ks, acc => by
    simp only [List.foldlM]
    exact rb_bind (rb_sectStep rid yes made acc k) fun a => rb_foldlM_sectStep rid yes made ks a

theorem rb_jabBlock (o : Nat) (f : Blob → Option Blob) : RB (Map := Map) (jabBlock o f) := fun g x g' e => by
  unfold jabBlock at e
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **The threading of `+sect`**: its join parameters come from `re`, `bo` is kept. -/
theorem rb_sectThread (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat)) :
    RB (Map := Map) (sectThread rid o0end o1end cB cW) := fun g x g' e => by
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  rotate_left
  · cases e
  split at e
  · cases e
  obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
  exact (rb_bind (rb_foldlM_sectStep _ _ _ _ _) fun acc => rb_bind (rb_foldlM_sectStep _ _ _ _ _) fun acc =>
    rb_bind (rb_jabBlock _ _) fun _ => rb_bind (rb_jabBlock _ _) fun _ => rb_jabBlock _ _) _ _ _ e

theorem proxy_blocks (r o : Nat) : ∀ (g : Comp.Gen Map) x g', proxy r o g = some (x, g') → g'.blocks = g.blocks := by
  intro g x g' e
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; rfl
  · obtain ⟨tag, -, he⟩ := Option.map_eq_some_iff.mp e
    cases he; rfl

/-- **The keys of `c` are remembered by the measure `D`** (track K1): a `put` into `cond` at a key
of `c` does not raise `D`.  A measure that does not read `cond` remembers every map (`keysIn_blind`). -/
def KeysIn (D : Comp.Gen Map → Nat → Nat) (c : Map (Nat × List Nat)) : Prop :=
  ∀ (g : Comp.Gen Map) (k : Nat) (v : Nat × List Nat) (y : Nat), (HoonMap.get c k).isSome = true →
    D { g with cond := HoonMap.put g.cond k v } y ≤ D g y

theorem keysIn_blind {D : Comp.Gen Map → Nat → Nat} (hD : ∀ (g : Comp.Gen Map) c, D { g with cond := c } = D g)
    (c : Map (Nat × List Nat)) : KeysIn D c := fun g k v y _ => by rw [hD]; exact Nat.le_refl _

/-- **The remembered keys and the keys of `c`** (track K1). -/
def remK (K : Nat → Bool) (c : Map (Nat × List Nat)) : Nat → Bool := fun y => K y || (HoonMap.get c y).isSome

/-- **A family of measures over the remembered keys** (track K1): `Df K` remembers the keys `K`.  At a
state the keys of its own `cond` need no remembering (`snap`), remembering more raises the measure
(`mono`), and `Df (remK K c)` remembers the keys of `c` (`keys`).  A measure that does not read `cond`
is a constant family (`dFam_blind`). -/
structure DFam (Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat) : Prop where
  snap : ∀ (K : Nat → Bool) (g : Comp.Gen Map) (y : Nat), Df (remK K g.cond) g y ≤ Df K g y
  mono : ∀ (K : Nat → Bool) (c : Map (Nat × List Nat)) (g : Comp.Gen Map) (y : Nat), Df K g y ≤ Df (remK K c) g y
  keys : ∀ (K : Nat → Bool) (c : Map (Nat × List Nat)), KeysIn (Df (remK K c)) c

theorem dFam_blind {D : Comp.Gen Map → Nat → Nat} (hD : ∀ (g : Comp.Gen Map) c, D { g with cond := c } = D g) :
    DFam (Map := Map) fun _ => D :=
  ⟨fun _ _ _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _, fun _ c => keysIn_blind hD c⟩

/-- **A run from a state whose `cond` is `c`, counted at the member that remembers `c`, counts at
`Df K`** (track K1): at the start the two members agree (`snap`), at the end `Df K` is below (`mono`). -/
theorem kur_remK {σ α : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {X : σ → List Nat}
    {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool} {c : Map (Nat × List Nat)}
    {J : α → σ → Prop} (h : kurT π I (fun s => P s ∧ (π s).cond = c) ri m Q ro (Df (remK K c)) X J) :
    kurT π I (fun s => P s ∧ (π s).cond = c) ri m Q ro (Df K) X J := by
  intro s x s' p e
  obtain ⟨l, b, cn, q, i⟩ := h s x s' p e
  have hs : ∀ y, Df (remK K c) (π s) y ≤ Df K (π s) y := fun y => by rw [← p.2]; exact Fm.snap K (π s) y
  refine ⟨l, b, fun y => ?_, q, fun a gx => i a fun y => ?_⟩
  · have := cn y; have := hs y; have := Fm.mono K c (π s') y; omega
  · have := gx y; have := hs y; omega

/-- **Two steps counted at the member that remembers `c`, then the rest at `Df K`** (track K1: the run
of `%6`'s first branch and `+sect`, from the snapshot `c` of `cond`). -/
theorem kur_bindRem {σ α β γ : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {R : α → σ → Prop} {r1 : α → List Nat} {f : α → StateT σ Option β}
    {Q2 : β → σ → Prop} {r2 : β → List Nat} {g : β → StateT σ Option γ} {Q : γ → σ → Prop} {ro : γ → List Nat}
    {X : σ → List Nat} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    {c : Map (Nat × List Nat)} {J₁ : α → σ → Prop} {J₂ : β → σ → Prop} {J₃ : γ → σ → Prop}
    (hm : kurT π I (fun s => P s ∧ (π s).cond = c) ri m R r1 (Df (remK K c)) X J₁)
    (hf : ∀ a, kurT π (J₁ a) (R a) (r1 a) (f a) Q2 r2 (Df (remK K c)) X J₂)
    (hg : ∀ b, kurT π (J₂ b) (Q2 b) (r2 b) (g b) Q ro (Df K) X J₃) :
    kurT π I (fun s => P s ∧ (π s).cond = c) ri (m >>= fun a => f a >>= g) Q ro (Df K) X J₃ := by
  have := kur_bind (kur_remK Fm (kur_bind hm hf)) hg
  rwa [bind_assoc] at this

/-- **The primitives of `CM` at the measure `D`**: a step that keeps the blocks keeps its count, and
`+emir` (put a block at a label: track O39, for `+fork-need`'s hop blocks; `+emit` is `+oo` then
`+emir`, `DAx.emit`) and `+add-ops` count the definitions they make out of `ri` (track O34);
`+insert-hop` moves a body and adds no definition, and the threading of `+sect` defines fresh
registers only (track O39, for `+fork` and `+sect`).  Track K1, for the measures that read `cond`
(`keyDK`, `RawInvCLKUKey.lean`): `same` asks that `cond` be kept too (`KC`), `+proxy` (a fresh key)
is the field `proxy`, and the threading of `+sect` asks that the keys of the map `cW` it threads be
remembered by `D` (`KeysIn`; every measure that does not read `cond` remembers every map). -/
structure DAx (D : Comp.Gen Map → Nat → Nat) : Prop where
  same : ∀ {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop}
    {ro : α → List Nat}, kurT id (fun _ => True) P ri m Q ro → (∀ g x g', m g = some (x, g') → g'.blocks = g.blocks) →
      KC m → kurT id (fun _ => True) P ri m Q ro D
  emir : ∀ (o : Nat) (b : Blob) (ri ro : List Nat), (∀ y, (blockDefs b).count y + ro.count y ≤ ri.count y) →
    kurT id (fun _ => True) (fun _ => True) ri (emir o b : CM Map Unit) (fun _ _ => True) (fun _ => ro) D
  addOps : ∀ (o : Nat) (A : List Pole) (ri ro : List Nat), (∀ y, (defsOf A).count y + ro.count y ≤ ri.count y) →
    kurT id (fun _ => True) (fun _ => True) ri (addOps o A : CM Map Unit) (fun _ _ => True) (fun _ => ro) D
  insertHop : ∀ (a o1 o2 : Nat) (ri : List Nat),
    kurT id (fun _ => True) (fun _ => True) ri (insertHop a o1 o2 : CM Map Unit) (fun _ _ => True) (fun _ => ri) D
  sectThread : ∀ (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat)), KeysIn D cW →
    kurT id (fun _ => True) (fun _ => True) [] (sectThread rid o0end o1end cB cW : CM Map Unit) (fun _ _ => True)
      (fun _ => []) D
  proxy : ∀ (r o : Nat) (ri : List Nat),
    kurT id (fun _ => True) (fun _ => True) ri (Comp.proxy r o : CM Map Nat) (fun _ _ => True) (fun _ => ri) D

theorem dAx_noD : DAx (Map := Map) noD where
  same := fun h _ _ => h
  emir := fun o b ri ro hc g x g' _ e => by
    unfold emir at e
    cases e
    refine ⟨by split <;> exact Nat.le_refl _, by split <;> exact Nat.le_refl _, fun y => ?_, trivial,
      fun _ _ => trivial⟩
    have := hc y
    simp only [noD_apply, List.count_nil]
    omega
  addOps := fun o A ri ro hc => kur_conseq (kur_ku (P := fun _ => True) (Q := fun _ _ => True) (ku_addOps ri o A)
    fun _ _ _ _ _ _ => trivial) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    fun _ y => by have := hc y; omega
  insertHop := fun a o1 o2 ri g x g' _ e => by
    have hg : g'.re = g.re ∧ g.bo ≤ g'.bo := by
      unfold insertHop at e
      split at e
      · cases e; exact ⟨rfl, Nat.le_refl _⟩
      · obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
        split at e
        · split at e
          · cases e
          · cases e; exact ⟨rfl, Nat.le_refl _⟩
        · cases e
    refine ⟨Nat.le_of_eq hg.1.symm, hg.2, fun y => ?_, trivial, fun _ _ => trivial⟩
    simp only [noD_apply, List.count_nil]; omega
  sectThread := fun rid o0end o1end cB cW _ => kur_rbN (rb_sectThread rid o0end o1end cB cW)
  proxy := fun r o ri => kur_ku (ku_proxy ri r o) fun _ _ _ _ _ _ => trivial

/-- **The keys of `cond` at a measure with registers added** (track C9x): the added count does not read `cond`. -/
theorem keysIn_addD {D : Comp.Gen Map → Nat → Nat} {e : List Nat} {c : Map (Nat × List Nat)} :
    KeysIn (addD D e) c ↔ KeysIn D c := by
  constructor <;> intro h g k v y hk <;> have := h g k v y hk <;> simp only [addD] at * <;> omega

/-- **The axioms at a measure with registers added** (track C9x; every field `kur_addD`). -/
theorem DAx.addD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (e : List Nat) : DAx (Map := Map) (addD D e) where
  same := fun h hb kc => kur_addD (Dx.same h hb kc) e
  emir := fun o b ri ro hc => kur_addD (Dx.emir o b ri ro hc) e
  addOps := fun o A ri ro hc => kur_addD (Dx.addOps o A ri ro hc) e
  insertHop := fun a o1 o2 ri => kur_addD (Dx.insertHop a o1 o2 ri) e
  sectThread := fun rid o0 o1 cB cW hk => kur_addD (Dx.sectThread rid o0 o1 cB cW (keysIn_addD.mp hk)) e
  proxy := fun r o ri => kur_addD (Dx.proxy r o ri) e

/-- **The local steps at a measure with registers added** (track C9x). -/
theorem KUSteps.addD {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) (e : List Nat) : KUSteps S Map (addD D e) where
  split nex := kur_addD (St.split nex) e
  into nex axe := kur_addD (St.into nex axe) e
  copy first second h1 h2 := kur_addD (St.copy first second h1 h2) e
  past cod nex nom region := kur_addD (St.past cod nex nom region) e
  mede th k laz := kur_addD (St.mede th k laz) e
  collapse nex := kur_addD (St.collapse nex) e
  kerf nex := kur_addD (St.kerf nex) e
  forl r o := kur_addD (St.forl r o) e
  doneBlocks := kur_addD St.doneBlocks e

/-- **A measure family with registers added** (track C9x): every member plus the count of `e`. -/
theorem DFam.addD {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam (Map := Map) Df) (e : List Nat) :
    DFam (Map := Map) fun K => addD (Df K) e :=
  ⟨fun K g y => Nat.add_le_add_right (Fm.snap K g y) _, fun K c g y => Nat.add_le_add_right (Fm.mono K c g y) _,
    fun K c => keysIn_addD.mpr (Fm.keys K c)⟩

/-- **`+re`** at every measure: the fresh register is counted by `fr`. -/
theorem DAx.re' {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (ri : List Nat) :
    kurT id (fun _ => True) (fun _ => True) ri (re : CM Map Nat) (fun _ _ => True) (fun r => ri ++ [r]) D :=
  Dx.same (kur_ku (ku_re ri) fun _ _ _ _ _ _ => trivial) (fun g x g' e => by
    rw [re_apply] at e; cases e; rfl) KC.re'

/-- **`+oo`** at every measure (it keeps the blocks). -/
theorem DAx.oo {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (ri : List Nat) :
    kurT id (fun _ => True) (fun _ => True) ri (oo : CM Map Nat) (fun _ _ => True) (fun _ => ri) D :=
  Dx.same (fun g x g' _ e => by
    cases e
    exact ⟨Nat.le_refl _, Nat.le_succ _, cnt_noD fun y => by simp [fr], trivial, fun _ _ => trivial⟩)
    (fun g x g' e => by cases e; rfl) KC.oo'

/-- **`+emit`** at every measure: `+oo`, then `+emir` at the fresh label. -/
theorem DAx.emit {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (b : Blob) (ri ro : List Nat)
    (hc : ∀ y, (blockDefs b).count y + ro.count y ≤ ri.count y) :
    kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ro) D :=
  kur_bind (Dx.oo ri) fun o => kur_bind (Dx.emir o b ri ro hc) fun _ => kur_pure (fun _ _ => trivial) fun _ => Nat.le_refl _

/-- **`+emit` of a block that defines nothing** passes the registers through, at every measure. -/
theorem DAx.emit0 {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (b : Blob) (hb : blockDefs b = [])
    (ri : List Nat) :
    kurT id (fun _ => True) (fun _ => True) ri (Comp.emit b : CM Map Nat) (fun _ _ => True) (fun _ => ri) D :=
  Dx.emit b ri ri fun y => by rw [hb]; simp

/-- **A step that keeps the blocks and grows `re` and `bo`**, from no register to none, at every
measure (track O37). -/
theorem DAx.rb {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) {α : Type} {m : CM Map α}
    (hr : RB (Map := Map) m) (hb : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks) (hc : KC m) :
    kurT id (fun _ => True) (fun _ => True) [] m (fun _ _ => True) (fun _ => []) D :=
  Dx.same (kur_rbN hr) hb hc

theorem setTag_blocks (o : Nat) (region : List Nat) :
    ∀ (g : Comp.Gen Map) x g', setTag o region g = some (x, g') → g'.blocks = g.blocks := by
  intro g x g' e
  unfold setTag at e
  cases e
  split <;> rfl

/-- **`+set-tag`** at every measure (it keeps the blocks). -/
theorem DAx.setTag {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (o : Nat) (region : List Nat) :
    kurT id (fun _ => True) (fun _ => True) [] (Comp.setTag o region : CM Map Unit) (fun _ _ => True) (fun _ => []) D :=
  Dx.rb (rb_setTag o region) (setTag_blocks o region) (KC.setTag' o region)

/-! ## Local steps at every measure (track O37) -/

/-- **`+forl`** at every measure: the join's parameter `r` and the two fresh registers its blocks
define are counted out. -/
theorem DAx.forl {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (r o : Nat) :
    kurT id (fun _ => True) (fun _ => True) [r] (Comp.forl r o : CM Map (Nat × Nat)) (fun _ _ => True) (fun _ => []) D := by
  unfold Comp.forl
  refine kur_bind (Dx.re' _) fun r0 => kur_bind (Dx.re' _) fun r1 => ?_
  refine kur_bind (Dx.emit _ _ ([r0] ++ [r1]) fun y => by
    simp [blockDefs]; simp only [List.count_cons, List.count_nil]; omega) fun barg => ?_
  refine kur_bind (Dx.emit _ _ [r1] fun y => by
    simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega) fun if0 => ?_
  refine kur_bind (Dx.emit _ _ [] fun y => by simp [blockDefs, aliasDst]) fun if1 => ?_
  exact kur_pure (fun _ _ => trivial) fun y => by simp

/-- **`+done-blocks`** at every measure: the two fresh registers its blocks define are counted out. -/
theorem DAx.doneBlocks {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) :
    kurT id (fun _ => True) (fun _ => True) [] (Comp.doneBlocks : CM Map (Nat × Nat)) (fun _ _ => True)
      (fun _ => []) D := by
  unfold Comp.doneBlocks
  refine kur_bind (Dx.re' _) fun r0 => kur_bind (Dx.re' _) fun r1 => ?_
  refine kur_bind (Dx.emit _ _ [r1] fun y => by
    simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega) fun o0 => ?_
  refine kur_bind (Dx.emit _ _ [] fun y => by simp [blockDefs, aliasDst]) fun o1 => ?_
  exact kur_pure (fun _ _ => trivial) fun y => by simp

/-- **`+past`** at every measure: a hop block and its tag (they define nothing), the sure need and the
forks under one new bond. -/
theorem DAx.past {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (cod : Bell → Option Bool) (nex : NextL S)
    (nom : Nomm) (region : List Nat) :
    kurT id (fun _ => True) (fun _ => True) (sarR nex.laz) (pastL cod nex nom region : CM Map (NextL S))
      (fun _ _ => True) (fun x => sarR x.laz) D := by
  unfold pastL
  refine kur_ite _ (kur_pure (fun _ _ => trivial) fun _ => Nat.le_refl _) ?_
  split
  · exact kur_fail
  · exact kur_pure (fun _ _ => trivial) fun _ => Nat.le_refl _
  · refine kur_bind (Dx.emit0 _ rfl (sarR nex.laz)) fun o => ?_
    refine kur_bind (kur_conseq (ri' := sarR nex.laz) (ro' := fun _ => sarR nex.laz)
      (kur_frame (Dx.setTag o region) (sarR nex.laz) (F := fun _ => True) fun _ _ _ _ => trivial)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp) (fun _ y => by simp)) fun _ => ?_
    exact kur_pure (fun _ _ => trivial) fun y => sarR_pastL_le o nex.laz y

/-! ## Small facts -/

theorem kur_ll_up {l : Lazy S} : ∀ g g' : Comp.Gen Map, g.bo ≤ g'.bo → LL l g → LL l g' :=
  fun _ _ k h => ⟨h.1, fun e he => Nat.lt_of_lt_of_le (h.2 e he) k⟩

theorem kur_sarR_this (r : Nat) : sarR (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure S)) = [r] := by
  rw [sarR_ofSure]; rfl

theorem kur_sarR_reg (r : Nat) : sarR (ofSure (lazyReg (S := S) r)) = [r] := by
  rw [sarR_ofSure]; rfl

theorem kur_sarR_bunt : sarR (ofSure (Sure.bunt : Sure S)) = [] := by
  rw [sarR_ofSure]; rfl

theorem kur_cnt0 (ri : List Nat) (y : Nat) : ([] : List Nat).count y ≤ ri.count y := by simp

/-! ## The steps -/

theorem kur_simpleNextL {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (goal : CGoalL S) :
    kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal) (simpleNextL goal) (fun nex g => LG nex.goal g)
      (fun nex => sarR nex.laz) D := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact kur_pure (fun g h => h) (fun y => Nat.le_refl _)
  | done =>
    refine kur_bind (kur_conseq (Dx.re' _) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun r => ?_
    refine kur_bind (Dx.emit0 _ rfl _) fun o => ?_
    refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
    rw [kur_sarR_this]; simp
  | pick z o =>
    refine kur_bind (kur_conseq (Dx.re' _) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun r => ?_
    refine kur_bind (Dx.emit0 _ rfl _) fun o => ?_
    refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
    rw [kur_sarR_this]; simp [sarG]

theorem kur_bombL {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) {P : Comp.Gen Map → Prop} (ri : List Nat)
    (miss : Option Nat) :
    kurT (Map := Map) id (fun _ => True) P ri (bombL miss : CM Map (NextL S)) (fun nex g => LG nex.goal g)
      (fun nex => sarR nex.laz) D := by
  unfold bombL
  refine kur_bind (kur_conseq (Dx.emit0 _ rfl ri) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) fun o => ?_
  refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
  rw [kur_sarR_bunt]; exact kur_cnt0 ri y

/-- **A post-condition from the run** of a step with a count at any measure. -/
theorem kur_post {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop}
    {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat}
    (h : kurT id (fun _ => True) (fun _ => True) ri m (fun _ _ => True) ro D)
    (hq : ∀ g x g', P g → m g = some (x, g') → g.bo ≤ g'.bo → Q x g') : kurT id (fun _ => True) P ri m Q ro D :=
  fun g x g' p e => let ⟨l, b, c, _, i⟩ := h g x g' trivial e; ⟨l, b, c, hq g x g' p e b, i⟩

theorem kur_splitL {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) (nex : NextL S) :
    kurT (Map := Map) id (fun _ => True) (LL nex.laz) (sarR nex.laz) (splitL nex) (fun x g => LL x.1 g ∧ LL x.2.1 g)
      (fun x => sarR x.1 ++ sarR x.2.1) D := by
  refine kur_post (St.split nex) fun g x g' hl e k => ?_
  rcases x with ⟨hed, tel, o⟩
  obtain ⟨a, b, c, d⟩ := lab_splitL (Q := fun n => n < g.bo) e hl.1 hl.2
  exact ⟨⟨a, fun y hy => Nat.lt_of_lt_of_le (c y hy) k⟩, ⟨b, fun y hy => Nat.lt_of_lt_of_le (d y hy) k⟩⟩

theorem kur_intoL {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) (nex : NextL S) (axe : Nat) :
    kurT (Map := Map) id (fun _ => True) (LL nex.laz) (sarR nex.laz) (intoL nex axe) (fun x g => LL x.1 g ∧ LL x.2.1 g)
      (fun x => sarR x.1 ++ sarR x.2.1) D := by
  refine kur_post (St.into nex axe) fun g x g' hl e k => ?_
  rcases x with ⟨d, r, o⟩
  obtain ⟨a, b, c, f⟩ := lab_intoL (Q := fun n => n < g.bo) e hl.1 hl.2
  exact ⟨⟨a, fun y hy => Nat.lt_of_lt_of_le (c y hy) k⟩, ⟨b, fun y hy => Nat.lt_of_lt_of_le (f y hy) k⟩⟩

theorem kur_pastL {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) (cod : Bell → Option Bool) (nex : NextL S)
    (nom : Nomm) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (LL nex.laz) (sarR nex.laz) (pastL cod nex nom region) (fun x g => LL x.laz g)
      (fun x => sarR x.laz) D :=
  kur_post (St.past cod nex nom region) fun g x g' hl e k => lab_pastL e hl.1 hl.2

theorem kur_copyL {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) (first : NextL S) (second : Lazy S) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL first.laz g ∧ LL second g) (sarR first.laz ++ sarR second) (copyL first second)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D := by
  intro g x g' p e
  obtain ⟨l, b, c, -, -⟩ := St.copy first second p.1.1 p.2.1 g x g' trivial e
  obtain ⟨a, b'⟩ := lab_copyL (Q := fun n => n < g.bo) e p.1.1 p.2.1 p.1.2 p.2.2
  exact ⟨l, b, c, ⟨a, fun y hy => Nat.lt_of_lt_of_le (b' y hy) b⟩, fun _ _ => trivial⟩

/-- **The op class of the run** (track C10, HT2 7.1 (i)): every op of a block the calculus' steps emit meets
`OpR Hh Op`: the class `Op` when given (`some P`); else, by the hint switch, any op (`true`) or no trace-hint op
(`false`).  So `Hh = true` is `Op := True` and `Hh = false` is `Op := (trOp · = false)`; a block-content family
(the trace bracket of `RunBrH`: `Op := some NoFrame`) runs at its own class. -/
def OpR (Hh : Bool) (Op : Option (Pole → Prop)) : Pole → Prop :=
  match Op with
  | some P => P
  | Option.none => match Hh with
    | true => fun _ => True
    | false => fun op => trOp op = false

/-- **Every op of every block meets `P`** (`NoTr` is the instance at `trOp · = false`, definitionally). -/
def OpsIn (P : Pole → Prop) (bl : Map Blob) : Prop := ∀ k b, HoonMap.get bl k = some b → ∀ op ∈ b.body, P op

theorem opsIn_put {P : Pole → Prop} {bl : Map Blob} {l : Nat} {b : Blob} (hn : OpsIn P bl) (hb : ∀ op ∈ b.body, P op) :
    OpsIn P (HoonMap.put bl l b) := by
  intro o b' hb'
  rcases get_put_cases hb' with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact hb
  · exact hn o b' h

/-- **The run's plain ops are in the class** (track C10): every op with no trace hint meets `OpR Hh Op`.  The
calculus' own steps outside the hint pair (`+kern`'s, `+collapse-lazy-atom`'s and `+mede`'s ops, the call blocks,
the emits of `%3`, `%4`, `%5`, `%6`, `%12`, the static hint's `%hsp` / `%hse`) emit only such ops.  At no class
(`Op = none`) it holds at every switch (`opBase_none`); at the bracket's class by `opBase_noFrame`
(`OptTrimBr.lean`'s `NoFrame`).  A class, so that the lemmas that take it (`[OpBase Hh Op]`) keep their
positional callers. -/
class OpBase (Hh : Bool) (Op : Option (Pole → Prop)) : Prop where
  base : ∀ op, trOp op = false → OpR Hh Op op

instance opBase_none {Hh : Bool} : OpBase Hh Option.none := by
  refine ⟨fun op h => ?_⟩
  cases Hh
  · exact h
  · exact trivial

/-- **A block a step of the calculus may emit, at the hint switch `Hh`** (track C9u, C9t 7.2): at `true` (the
default) a block with no parameter, as before; at `false` (a run over hint-free nomms, `kurs_runCn` at a class
`CnOK Cn false`) also no trace-hint op in its body (`trOp`) and, for `tailBond`'s entry `c`, no `%mean` entry
(kind 2).  `BlobOk true b c` unfolds to `b.par = []`, so an instance at the default needs no edit.  Track C10: at an
op class `Op = some P` (default `none`, the old forms) every op of the body meets `P` in place of the switch's. -/
def BlobOk (Hh : Bool) (b : Blob) (c : Option SoftCall := Option.none) (Op : Option (Pole → Prop) := Option.none) : Prop :=
  match Op with
  | Option.none => match Hh with
    | true => b.par = []
    | false => b.par = [] ∧ (∀ op ∈ b.body, trOp op = false) ∧ ∀ e ∈ c, e.kin ≠ 2
  | some P => b.par = [] ∧ (∀ op ∈ b.body, P op) ∧ (Hh = false → ∀ e ∈ c, e.kin ≠ 2)

theorem BlobOk.par {Hh : Bool} {b : Blob} {c : Option SoftCall} {Op : Option (Pole → Prop)} (h : BlobOk Hh b c Op) :
    b.par = [] := by
  cases Op
  · cases Hh
    · exact h.1
    · exact h
  · exact h.1

/-- **The ops of a `BlobOk` block are in the class** (track C10). -/
theorem BlobOk.ops {Hh : Bool} {b : Blob} {c : Option SoftCall} {Op : Option (Pole → Prop)} (h : BlobOk Hh b c Op) :
    ∀ op ∈ b.body, OpR Hh Op op := by
  cases Op
  · cases Hh
    · exact h.2.1
    · exact fun _ _ => trivial
  · exact h.2.1

/-- `BlobOk` at every switch and class, from the three facts (track C10: the ops in the class `OpR Hh Op`). -/
theorem blobOk_of {Hh : Bool} {b : Blob} {c : Option SoftCall} {Op : Option (Pole → Prop)} (hp : b.par = [])
    (ht : ∀ op ∈ b.body, OpR Hh Op op) (hc : ∀ e ∈ c, e.kin ≠ 2) : BlobOk Hh b c Op := by
  cases Op
  · cases Hh
    · exact ⟨hp, ht, hc⟩
    · exact hp
  · exact ⟨hp, ht, fun _ => hc⟩

/-- `BlobOk` of a block with no trace-hint op, at a class holding the run's plain ops (`OpBase`). -/
theorem blobOk_base {Hh : Bool} {b : Blob} {c : Option SoftCall} {Op : Option (Pole → Prop)} [hO : OpBase Hh Op]
    (hp : b.par = []) (ht : ∀ op ∈ b.body, trOp op = false) (hc : ∀ e ∈ c, e.kin ≠ 2) : BlobOk Hh b c Op :=
  blobOk_of hp (fun op h => hO.base op (ht op h)) hc

/-- **`BlobOk` of a block with no parameter and no trace-hint op, with no entry** (the run's blocks outside the
hint cases): `by blob_ok`.  Track C10: at the class's `OpBase` (an instance). -/
macro "blob_ok" : tactic =>
  `(tactic| exact blobOk_base rfl (by simp [trOp]) (fun _ h => by cases h))

/-! ### The per-block class (track C15, H15 7.1, C10 4)

A family about block contents may need more than a class of single ops (`Op`): H15's `PoisFam` asks of the ops a step
puts into a block a fact of the STATE and the LABEL (every destination fresh or a register of the goal's need, every
read below `re`): `Ok : Comp.Gen Map → Nat → List Pole → Prop`.  The selector `Ok` of `KUBinI`, `KUStepsG`, `KUStepsGS`
(default `none`, the old forms) asks it of the body a block field emits, at the state before the emit and its label
`g.bo` (`OkSel`), and of the ops a neutral step adds (`NCRh`'s `AddOk`).  The per-op class is its instance `opsK P`
(`okSel_opsK`, `ncrh_opsK`). -/

/-- **The per-block class at a state** (track C15): `X` at the default `none`; at `some K` also `K g g.bo ops`, the
class of the ops of the block `+emit` puts at the label `g.bo` from the state `g`. -/
@[reducible] def OkSel : Option (Comp.Gen Map → Nat → List Pole → Prop) → Comp.Gen Map → List Pole → Prop → Prop
  | none, _, _, X => X
  | some K, g, ops, X => X ∧ K g g.bo ops

theorem OkSel.elim {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)} {g : Comp.Gen Map} {ops : List Pole} {X : Prop}
    (h : OkSel Ok g ops X) : X := by
  cases Ok
  · exact h
  · exact h.1

/-- `OkSel` from the fact and the class at every `some` (track C15). -/
theorem okSel_of {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)} {g : Comp.Gen Map} {ops : List Pole} {X : Prop}
    (h : X) (hk : ∀ K, Ok = some K → K g g.bo ops) : OkSel Ok g ops X := by
  cases Ok
  · exact h
  · exact ⟨h, hk _ rfl⟩

/-- **The per-op class as a per-block class** (track C15): every op of the list meets `P`, at every state and label. -/
def opsK (P : Pole → Prop) : Comp.Gen Map → Nat → List Pole → Prop := fun _ _ ops => ∀ op ∈ ops, P op

/-- **The per-op class is an instance** (track C15): a block `BlobOk` at the per-op class `some P` meets the per-block
class `opsK P` at every state. -/
theorem okSel_opsK {Hh : Bool} {P : Pole → Prop} {b : Blob} {c : Option SoftCall} {g : Comp.Gen Map} {X : Prop}
    (hb : BlobOk Hh b c (some P)) (h : X) : OkSel (some (opsK P)) g b.body X :=
  ⟨h, hb.ops⟩

/-- **A field read one way at the switch `false` and another at `true`** (track C9y): `+sect`'s field of `KUStepsGS`
is the old one at the default `false` (so instances written for it build unchanged) and reads the run's measure and
potential at `true`. -/
@[reducible] def SmSel : Bool → Prop → Prop → Prop
  | false, X, _ => X
  | true, _, Y => Y

/-- **`I` through the steps of `CM` that the shared tails make** (`+past`, `+copy`, `+emit` of a block
with no parameter), lifted by `lf` (track O32: `I` reads the state `σ`): the fields of an invariant `I`
that `kur_tail`, `kur_bin` and `kum_bin` need.  Track G1b: `I` is indexed by the goal stack with riders
(`GEl`): `+past` replaces the top's goal (`past`), `+copy` merges the first rider into the result on top
(`copy`), a block then a goal at it on top, the old top's riders and fresh sure trees riding on it
(`tail`).  `kuBinI_true` (the count alone); `KUStepsI.bin` at a constant family; `KUStepsG` extends it.
Track C9e: `tail` is read where the new trees' registers are among the counted ones (`ri`, so below
`re`) and the block jumps where `TailJ` says.  Track C9u: the hint switch `Hh` (default `true`): `tail`'s block
is `BlobOk Hh` (at `false` also no trace-hint op).  Track C9y: the stack-tie switch `Sm` (default `false`) of the run
the bundle serves: no field reads it; it fixes the form of the sub-run hypotheses of the lemmas that take the bundle
(`kum_bin`, `kur_bin`, the case lemmas: `KRT Dl Sm`, the old form at `false`), so a caller at the default (the constant
families, the whole-subject run) passes its sub-runs as before.  Track C15: the per-block class `Ok` (default `none`): `tail`'s pre also asks
it of the block's body (`OkSel`).  Track CU5: the switch `Tn` (default `false`: the old statement; `KUStepsG` passes
its `Cs`): at `true`, `tail` is asked only at a block that DEFINES every register of the old top goal's tree (the step
drops that tree: with no such premise the field is false at a family that reads every tree of the stack; every call
site at a `%next` goal has it, the others are at `%pick` / `%done`).  Track CU6 (CALC-TAIL): the switch `To` (default
`false`: the old statement; `KUStepsG` passes `Oh.isSome`): at `true` `tail` is not asked (at a law of made registers
the block is `KUStepsG.tailO`'s, which has the site's facts). -/
structure KUBinI {Γ : Type} (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] {σ : Type}
    (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (I : List (GEl S Γ) → σ → Prop)
    (Jx : Jmp → Prop := fun _ => True) (Hh : Bool := true) (Sm : Bool := false)
    (Op : Option (Pole → Prop) := Option.none) (Ok : Option (Comp.Gen Map → Nat → List Pole → Prop) := none)
    (Tn : Bool := false) (To : Bool := false) (Dl : Option (Comp.Gen Map → Nat → Nat) := none) : Prop where
  past : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)), Jx nex.th →
    KeepI π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (pastL cod nex nom region)) noD
      (fun _ => []) (fun x => I ((x.goal, R, γ) :: Gs))
  copy : ∀ (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), Jx first.th →
    KeepI π (I ((first.goal, second :: R, γ) :: Gs)) (fun s => LL first.laz (π s) ∧ LL second (π s))
      (sarR first.laz ++ sarR second) (lf (copyL first second)) noD (fun _ => []) (fun x => I ((x.goal, R, γ) :: Gs))
  tail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (ri : List Nat), BlobOk Hh b Option.none Op → (∀ j ∈ getJmps b.fin, Jx j) →
    (Tn = true → ∀ q ∈ sarG G, q ∈ blockDefs b) → SmSel To
    (KeepI π (I ((G, R, γ) :: Gs)) (fun s => OkSel Ok (π s) b.body (TailJ G b (π s) ∧ TailR sur rs ri (π s))) ri (lf (emit b : CM Map Nat)) noD
      (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs))) True

theorem kuBinI_true {Γ σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {Jx : Jmp → Prop} (Tn : Bool := false) (To : Bool := false) :
    KUBinI (Γ := Γ) S Map π lf (fun _ _ => True) Jx (Tn := Tn) (To := To) :=
  ⟨fun _ _ _ _ _ _ _ _ => keepI_true, fun _ _ _ _ _ _ => keepI_true, fun _ _ _ _ _ _ _ _ _ _ _ => by
    cases To
    · exact keepI_true
    · exact trivial⟩

/-- **The jump of `+past`'s result** is its input's or a fresh `jmp0` (track O42). -/
theorem pastL_jx {Jx : Jmp → Prop} (hj0 : ∀ o, Jx (jmp0 o)) {cod : Bell → Option Bool} {nex : NextL S} {nom : Nomm}
    {region : List Nat} {g g' : Comp.Gen Map} {x : NextL S} (hj : Jx nex.th)
    (e : (pastL cod nex nom region : CM Map (NextL S)) g = some (x, g')) : Jx x.th := by
  unfold pastL at e
  split at e
  · cases e; exact hj
  · generalize hinted cod nom = c at e
    rcases c with _ | _ | _
    · cases e
    · cases e; exact hj
    · obtain ⟨o, g1, -, e⟩ := bind_some e
      obtain ⟨_, g2, -, e⟩ := bind_some e
      cases e; exact hj0 o

section Bin
variable {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} {I : List (GEl S Γ) → σ → Prop}

/-- `+past` on the top goal, with its count (track G1b: over the stack; `R Gs` default to none, for a
constant family). -/
theorem KUBinI.pastK {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} {Jx : Jmp → Prop} {Hh Sm : Bool} {Op : Option (Pole → Prop)} {Tn : Bool} {To : Bool} (Kb : KUBinI S Map π lf I Jx Hh Sm Op (Tn := Tn) (To := To) (Dl := Dl))
    (hl : KULift π lf D X) (St : KUSteps S Map D) (hj0 : ∀ o, Jx (jmp0 o)) (cod : Bell → Option Bool) (nex : NextL S)
    (nom : Nomm) (region : List Nat) (hj : Jx nex.th) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (pastL cod nex nom region))
      (fun x s => LL x.laz (π s) ∧ Jx x.th) (fun x => sarR x.laz) D X (fun x => I ((x.goal, R, γ) :: Gs)) :=
  kur_addI (hl (kur_postE (kur_pastL St cod nex nom region) fun _ _ _ _ e => pastL_jx hj0 hj e))
    (keepI_ofNoD (Kb.past cod nex nom region R γ Gs hj))

/-- `+copy` of the first rider into the result on top, with its count (track G1b: over the stack). -/
theorem KUBinI.copyK {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} {Jx : Jmp → Prop} {Hh Sm : Bool} {Op : Option (Pole → Prop)} {Tn : Bool} {To : Bool} (Kb : KUBinI S Map π lf I Jx Hh Sm Op (Tn := Tn) (To := To) (Dl := Dl))
    (hl : KULift π lf D X) (St : KUSteps S Map D) (first : NextL S) (second : Lazy S) (hj : Jx first.th)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT π (I ((first.goal, second :: R, γ) :: Gs)) (fun s => LL first.laz (π s) ∧ LL second (π s))
      (sarR first.laz ++ sarR second) (lf (copyL first second))
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D X (fun x => I ((x.goal, R, γ) :: Gs)) :=
  kur_addI (hl (kur_copyL St first second)) (keepI_ofNoD (Kb.copy first second R γ Gs hj))

end Bin

/-- **The arithmetic of a stack tie** (track C9y): `TieD.le`'s side condition, the stacks' registers unfolded to
counts. -/
syntax "tie_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tie_arith) => `(tactic| (simp only [stackRegs, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.count_append, List.count_nil, addD, sarG, NextL.goal, kur_sarR_bunt, List.append_nil, List.nil_append]; omega))
  | `(tactic| tie_arith [$xs,*]) => `(tactic| (simp only [stackRegs, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.count_append, List.count_nil, addD, sarG, NextL.goal, kur_sarR_bunt, List.append_nil, List.nil_append, $xs,*]; omega))

/-- **`+emit`** with the count of the registers (`noD`): the registers pass through. -/
theorem kur_emitN (ri : List Nat) (b : Blob) :
    kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ri) :=
  kur_ku (P := fun _ => True) (Q := fun _ _ => True) (ku_emit (Map := Map) ri b) fun _ _ _ _ _ _ => trivial

/-- **A block, then a sub-run for an `ofSure` goal at it**, over a lift `lf`.  Track G1b: over the goal
stack; the block's field `he` (`KUBinI.tail` with no new rider) puts the sub-run's goal on top with the
riders `R`, from any invariant `I0` before it (track C9e: from the pre `P`, at the counted `ri`). -/
theorem kur_tail {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} (hl : KULift π lf D X) {I : List (GEl S Γ) → σ → Prop} {I0 : σ → Prop}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {P : σ → Prop} {ri : List Nat}
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {Jx : Jmp → Prop}
    (h : kurRG (Map := Map) π I R γ Gs rp D Jx X) (hj0 : ∀ o, Jx (jmp0 o)) (b : Blob) {ro : List Nat}
    (hE : kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ro) D)
    (s : Nat → Sure S) (region : List Nat)
    (hc : ∀ o y, (flattenNeed (s o).ned).count y ≤ ro.count y)
    (he : KeepI π I0 P ri (lf (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure (s o)) (jmp0 o), R, γ) :: Gs))) :
    kurT (Map := Map) π I0 P ri (do let o ← lf (emit b); rp (CGoalL.next (ofSure (s o)) (jmp0 o)) region)
      (fun nex g => LG nex.goal (π g)) (fun nex => sarR nex.laz) D X (fun x => I ((x.goal, R, γ) :: Gs)) := by
  refine kur_bind (kur_addI (kur_conseq (hl hE) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) (keepI_ofNoD he)) fun o => ?_
  refine kur_conseq (h _ region (goalJ_next (hj0 o))) (fun g _ => lg_ofSure _ _ _) (fun _ _ h => h) (fun y => ?_)
    (fun _ _ => Nat.le_refl _)
  rw [sarG_next, sarR_ofSure]; exact hc o y

/-- **A producer of an `LG` result, `+past`, run p, `+copy`**, over a lift `lf` (`kuLift_id` for `CM`,
`kuLift_liftS` for the soft run).  Track G1b: over the goal stack.  The producer `m` ends with `lp` as the
first rider of its result; `+past` on the top; `swap` makes `lp` the goal at the result's target and the
result's tree its rider; `p` runs; `+copy` merges the rider. -/
theorem kum_bin {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D Xq) (St : KUSteps S Map D) {I : List (GEl S Γ) → σ → Prop}
    {Jx : Jmp → Prop} {Hh Sm : Bool} {Op : Option (Pole → Prop)} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} {Tn : Bool} {To : Bool} (Fg : GFam I Fr Fl Tp) (Kb : KUBinI S Map π lf I Jx Hh Sm Op (Tn := Tn) (To := To) (Dl := Dl)) (hj0 : ∀ o, Jx (jmp0 o)) (cod : Bell → Option Bool)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    (p : Nomm) (hp : ∀ F R', KRT Dl Sm R' Gs (addD D F) (kurRG (Map := Map) π I R' γ Gs rp (addD D F) Jx Xq)) (hpa : RunJ Jx rp)
    {I0 : σ → Prop} {P : σ → Prop}
    {ri : List Nat} {m : StateT σ Option (NextL S)} (lp : Lazy S)
    (hm : kurT (Map := Map) π I0 P ri m (fun x g => LG x.goal (π g) ∧ Jx x.th) (fun x => sarR x.laz) (addD D (sarR lp)) Xq
      (fun x => I ((x.goal, lp :: R, γ) :: Gs)))
    (region : List Nat) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT (Map := Map) π I0 (fun g => P g ∧ LL lp (π g)) (ri ++ sarR lp) (do
      let nex2 ← m
      let nex2 ← lf (pastL cod nex2 p region)
      let nex1 ← rp (CGoalL.next lp nex2.th) region
      lf (copyL nex1 nex2.laz) : StateT σ Option (NextL S)) (fun nex g => LG nex.goal (π g))
      (fun nex => sarR nex.laz) D Xq (fun x => I ((x.goal, R, γ) :: Gs)) := by
  have up : ∀ (l : Lazy S) (g g' : σ), (π g).bo ≤ (π g').bo → LL l (π g) → LL l (π g') :=
    fun l g g' k h => kur_ll_up _ _ k h
  refine kur_bind (kur_frameX hm (sarR lp) (fun _ => Nat.le_refl _) (F := fun g => LL lp (π g)) fun g g' _ => up lp g g')
    fun nex2 => ?_
  refine kur_bind (kur_conseq (kur_frame (kur_preA fun hj => Kb.pastK hl St hj0 cod nex2 p region hj (lp :: R) γ Gs) (sarR lp)
    (F := fun g => LL lp (π g)) (up lp))
    (fun g h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩) (fun _ _ h => h) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nex2' => ?_
  refine kur_bind (kur_preI (kur_conseq (kur_frameX (kur_preA fun hj => kur_postE (KRT.app (hp (sarR nex2'.laz) (nex2'.laz :: R))
    (hT.le fun g y => by tie_arith) (CGoalL.next lp nex2'.th) region (goalJ_next hj)) fun s x s' _ e => hpa _ region s x s' (goalJ_next hj) e) (sarR nex2'.laz)
    (fun _ => Nat.le_refl _) (F := fun g => LL nex2'.laz (π g)) fun g g' _ => up _ g g') (fun g h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩) (fun _ _ h => h) (fun y => by
      simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun s _ i => Fg.swap s i) fun nex1 => ?_
  exact kur_conseq (kur_preA fun hj => Kb.copyK hl St nex1 nex2'.laz hj R γ Gs) (fun g h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

/-- **The tail of the binary cases**: run `q` for `lq` with `lp` riding on it, `+past`, run `p` for
`lp`, `+copy`; over a lift `lf`.  Track G1b: the instance of `kum_bin` at the run of `q`. -/
theorem kur_bin {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} (hl : KULift π lf D X) (St : KUSteps S Map D)
    {I : List (GEl S Γ) → σ → Prop} {Jx : Jmp → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam I Fr Fl Tp)
    {Hh Sm : Bool} {Op : Option (Pole → Prop)} {Tn : Bool} {To : Bool} (Kb : KUBinI S Map π lf I Jx Hh Sm Op (Tn := Tn) (To := To) (Dl := Dl)) (hj0 : ∀ o, Jx (jmp0 o)) (cod : Bell → Option Bool)
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} {γ : Γ} {Gs : List (GEl S Γ)}
    (p : Nomm) (hp : ∀ F R', KRT Dl Sm R' Gs (addD D F) (kurRG (Map := Map) π I R' γ Gs rp (addD D F) Jx X))
    (hq : ∀ F R', KRT Dl Sm R' Gs (addD D F) (kurRG (Map := Map) π I R' γ Gs rq (addD D F) Jx X))
    (hpa : RunJ Jx rp) (hqa : RunJ Jx rq) (lq lp : Lazy S) (th : Jmp) (hth : Jx th) (region : List Nat)
    (R : List (Lazy S) := []) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT (Map := Map) π (I ((CGoalL.next lq th, lp :: R, γ) :: Gs)) (fun g => LL lq (π g) ∧ LL lp (π g)) (sarR lq ++ sarR lp) (do
      let nex2 ← rq (CGoalL.next lq th) region
      let nex2 ← lf (pastL cod nex2 p region)
      let nex1 ← rp (CGoalL.next lp nex2.th) region
      lf (copyL nex1 nex2.laz)) (fun nex g => LG nex.goal (π g)) (fun nex => sarR nex.laz) D X
      (fun x => I ((x.goal, R, γ) :: Gs)) :=
  kum_bin hl St Fg Kb hj0 cod p hp hpa lp (kur_postE (KRT.app (hq (sarR lp) (lp :: R)) (hT.le fun g y => by tie_arith)
    (CGoalL.next lq th) region (goalJ_next hth))
    fun s x s' _ e => hqa _ region s x s' (goalJ_next hth) e) region hT

/-- **The case `%0` of the plain run** at every measure (track O37). -/
theorem kur_runN0 {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (env : CallEnv) (sup : Option Nomm) (ax : Nat)
    (goal : CGoalL S) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (fun g => LG goal g) (sarG goal) (runLC (S := S) env sup (Nomm.n0 ax) goal region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D := by
  unfold runLC runLCG runLCX
  refine kur_ite _ (kur_bombL Dx _ _) (kur_bind (kur_simpleNextL Dx _) fun nex => kur_ite _
    (kur_pure (fun g h => h) (fun y => Nat.le_refl _)) ?_)
  cases hf : Lazy.fromL ax nex.laz with
  | none => exact kur_fail
  | some laz =>
    refine kur_pure (fun g h => lab_fromL (Q := fun n => n < g.bo) hf h.1 h.2) fun y => ?_
    rw [sar_fromL hf]; exact Nat.le_refl _

/-- **The case `%1` of the plain run** at every measure (track O37): `%done` defines its fresh register. -/
theorem kur_runN1 {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (env : CallEnv)
    (sup : Option Nomm) (k : Noun) (goal : CGoalL S) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (fun g => LG goal g) (sarG goal) (runLC (S := S) env sup (Nomm.n1 k) goal region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D := by
  unfold runLC runLCG runLCX
  cases goal with
  | done =>
    refine kur_bind (kur_conseq (Dx.re' _) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun r => ?_
    refine kur_bind (Dx.emit _ _ [] fun y => by simp [blockDefs, aliasDst, sarG]) fun o => ?_
    refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
    rw [kur_sarR_bunt]; exact kur_cnt0 _ y
  | pick z o =>
    refine kur_ite _ (kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_)
      (kur_ite _ (kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_) (kur_bombL Dx _ _))
    · rw [kur_sarR_bunt]; exact kur_cnt0 _ y
    · rw [kur_sarR_bunt]; exact kur_cnt0 _ y
  | next laz th =>
    refine kur_bind (kur_conseq (St.mede th k laz) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun o => ?_
    refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
    rw [kur_sarR_bunt]; exact Nat.le_refl _

/-- **The indirect call.** -/
theorem kur_callL (St : KUSteps S Map) (env : CallEnv) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (p q : Nomm) (sup : Option Nomm) (hp : kurR (Map := Map) id (fun _ => True) rp) (hq : kurR (Map := Map) id (fun _ => True) rq) (goal : CGoalL S)
    (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal) (callL env rp rq p q Option.none sup goal region)
      (fun nex g => LG nex.goal g) (fun nex => sarR nex.laz) := by
  unfold callL
  refine kur_bind (kur_simpleNextL dAx_noD goal) fun nex => ?_
  refine kur_bind (kur_rb (Q := fun _ _ => True) (ro := fun _ => []) (rb_ofKur (St.kerf nex)) (fun _ y => kur_cnt0 _ y)
    fun _ _ _ _ _ _ => trivial) fun a => ?_
  rcases a with ⟨out, pro⟩
  refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun rSub => ?_
  refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun rFol => ?_
  refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_emit _ _) fun _ _ _ _ _ _ => trivial) fun o => ?_
  refine kur_conseq (kur_bin (γ := ()) (Gs := []) kuLift_id St (gFam_const _) kuBinI_true (fun _ => trivial) env.cod p (fun F R' => kurRG_const (kurRG_addD hp F) R' () []) (fun F R' => kurRG_const (kurRG_addD hq F) R' () []) (runJ_true _) (runJ_true _) _ _ _ trivial region) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
    (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
  rw [kur_sarR_reg, kur_sarR_reg]; simp only [List.count_append]; omega

/-! ## The induction -/

theorem kur_run (env : CallEnv) (St : KUSteps S Map) : ∀ (nm : Nomm), PlainN nm → ∀ (sup : Option Nomm),
    kurR (Map := Map) id (fun _ => True) (runLC (S := S) env sup nm)
  | Nomm.cons p q, h, sup, goal, region, _ => by
    have ihp := kur_run env St p h.1 sup
    have ihq := kur_run env St q h.2 sup
    unfold runLC runLCG runLCX
    refine kur_bind (J₁ := fun _ _ => True) (R := fun (goal' : CGoalL S) (g : Comp.Gen Map) => LG goal' g) (r1 := fun goal' => sarG goal')
      ?_ fun goal' => ?_
    · cases goal with
      | done =>
        refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun r => ?_
        refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_emit _ _) fun _ _ _ _ _ _ => trivial) fun o => ?_
        refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
        rw [sarG_next, kur_sarR_reg]; simp
      | next laz th => exact kur_pure (fun g h => h) (fun y => Nat.le_refl _)
      | pick z o => exact kur_pure (fun g h => h) (fun y => Nat.le_refl _)
    · cases goal' with
      | pick z o =>
        refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_emit _ _) fun _ _ _ _ _ _ => trivial) fun o => ?_
        refine kur_conseq (kur_bin (γ := ()) (Gs := []) kuLift_id St (gFam_const _) kuBinI_true (fun _ => trivial) env.cod p (fun F R' => kurRG_const (kurRG_addD ihp F) R' () []) (fun F R' => kurRG_const (kurRG_addD ihq F) R' () []) (runJ_true _) (runJ_true _) _ _ _ trivial region) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
          (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
        rw [kur_sarR_bunt]; exact kur_cnt0 _ y
      | done => exact kur_fail
      | next laz th =>
        refine kur_bind (kur_splitL St ⟨laz, th⟩) fun a => ?_
        rcases a with ⟨hed, tel, o⟩
        refine kur_bind (kur_frame (kur_pastL St env.cod ⟨hed, jmp0 o⟩ q region) (sarR tel) (F := LL tel)
          kur_ll_up) fun nexh => ?_
        exact kur_conseq (kur_bin (γ := ()) (Gs := []) kuLift_id St (gFam_const _) kuBinI_true (fun _ => trivial) env.cod p (fun F R' => kurRG_const (kurRG_addD ihp F) R' () []) (fun F R' => kurRG_const (kurRG_addD ihq F) R' () []) (runJ_true _) (runJ_true _) tel nexh.laz nexh.th trivial region) (fun g h => ⟨h.2, h.1⟩)
          (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)
  | Nomm.n0 ax, _, sup, goal, region, _ => kur_runN0 dAx_noD env sup ax goal region
  | Nomm.n1 k, _, sup, goal, region, _ => kur_runN1 dAx_noD St env sup k goal region
  | Nomm.n3 p, h, sup, goal, region, _ => by
    have ih := kur_run env St p h sup
    unfold runLC runLCG runLCX
    cases goal with
    | pick z o =>
      refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun r => ?_
      exact kur_tail kuLift_id ih (fun _ => trivial) _ (kur_emitN _ _) (fun _ => lazyReg r) region (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega) keepI_true
    | done =>
      refine kur_bind (kur_rb (Q := fun _ _ => True) (ro := fun _ => []) (rb_ofKur St.doneBlocks) (fun _ y => kur_cnt0 _ y)
        fun _ _ _ _ _ _ => trivial) fun a => ?_
      rcases a with ⟨o0, o1⟩
      refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun r => ?_
      exact kur_tail kuLift_id ih (fun _ => trivial) _ (kur_emitN _ _) (fun _ => lazyReg r) region (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega) keepI_true
    | next laz th =>
      refine kur_ite _ (ih _ _ (goalJ_true _)) (kur_bind (kur_rb (Q := fun _ _ => True) (ro := fun _ => [])
        (rb_ofKur (St.collapse ⟨laz, th⟩)) (fun _ y => kur_cnt0 _ y) fun _ _ _ _ _ _ => trivial) fun a => ?_)
      rcases a with _ | ⟨r, o⟩
      · exact kur_fail
      · refine kur_bind (kur_rb (Q := fun _ _ => True) (ro := fun _ => []) (rb_ofKur (St.forl r o)) (fun _ y => kur_cnt0 _ y)
          fun _ _ _ _ _ _ => trivial) fun x => ?_
        rcases x with ⟨z, o'⟩
        refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun r' => ?_
        exact kur_tail kuLift_id ih (fun _ => trivial) _ (kur_emitN _ _) (fun _ => lazyReg r') region
          (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega) keepI_true
  | Nomm.n4 p, h, sup, goal, region, _ => by
    have ih := kur_run env St p h sup
    unfold runLC runLCG runLCX
    cases goal with
    | done =>
      refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun _ => ?_
      refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun arg => ?_
      exact kur_tail kuLift_id ih (fun _ => trivial) _ (kur_emitN _ _) (fun _ => lazyReg arg) region (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega) keepI_true
    | pick z o =>
      refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun _ => ?_
      refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun arg => ?_
      exact kur_tail kuLift_id ih (fun _ => trivial) _ (kur_emitN _ _) (fun _ => lazyReg arg) region (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega) keepI_true
    | next laz th =>
      refine kur_bind (kur_rb (Q := fun _ _ => True) (ro := fun _ => []) (rb_ofKur (St.collapse ⟨laz, th⟩))
        (fun _ y => kur_cnt0 _ y) fun _ _ _ _ _ _ => trivial) fun a => ?_
      refine kur_bind (J₁ := fun _ _ => True) (R := fun _ _ => True) (r1 := fun _ => []) ?_ fun x => ?_
      · cases a with
        | some x => exact kur_pure (fun _ _ => trivial) (fun y => Nat.le_refl _)
        | none =>
          refine kur_bind (kur_ku (Q := fun _ _ => True) (ro := fun _ => []) (ku_mono (ku_re []) (fun y => Nat.le_refl _)
            (fun _ y => by simp)) fun _ _ _ _ _ _ => trivial) fun r => ?_
          exact kur_ite _ (kur_pure (fun _ _ => trivial) (fun y => Nat.le_refl _)) kur_fail
      · rcases x with ⟨pro, th'⟩
        refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun arg => ?_
        exact kur_tail kuLift_id ih (fun _ => trivial) _ (kur_emitN _ _) (fun _ => lazyReg arg) region (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega) keepI_true
  | Nomm.n5 p q, h, sup, goal, region, _ => by
    have ihp := kur_run env St p h.1 sup
    have ihq := kur_run env St q h.2 sup
    unfold runLC runLCG runLCX
    refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun rp => ?_
    refine kur_bind (kur_ku (Q := fun _ _ => True) (ku_re _) fun _ _ _ _ _ _ => trivial) fun rq => ?_
    refine kur_bind (J₁ := fun _ _ => True) (R := fun _ _ => True) (r1 := fun _ => [rq] ++ [rp]) ?_ fun o => ?_
    · have hc : ∀ (x : Nat) y, ([rq] ++ [rp]).count y ≤ (sarG goal ++ [rp] ++ [rq]).count y := fun _ y => by
        simp only [List.count_append]; omega
      cases goal with
      | pick z o => exact kur_rb (rb_emit _) hc fun _ _ _ _ _ _ => trivial
      | done =>
        exact kur_rb (rb_bind (rb_ofKur St.doneBlocks) fun a => match a with | (o0, o1) => rb_emit _) hc
          fun _ _ _ _ _ _ => trivial
      | next laz th =>
        refine kur_rb (rb_bind (rb_ofKur (St.collapse ⟨laz, th⟩)) fun a => ?_) hc fun _ _ _ _ _ _ => trivial
        cases a with
        | none => exact rb_ite _ (rb_emit _) rb_fail
        | some x =>
          rcases x with ⟨r, o⟩
          exact rb_bind (rb_ofKur (St.forl r o)) fun x => match x with | (z, o') => rb_emit _
    · refine kur_conseq (kur_bin (γ := ()) (Gs := []) kuLift_id St (gFam_const _) kuBinI_true (fun _ => trivial) env.cod p (fun F R' => kurRG_const (kurRG_addD ihp F) R' () []) (fun F R' => kurRG_const (kurRG_addD ihq F) R' () []) (runJ_true _) (runJ_true _) _ _ _ trivial region) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
        (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
      rw [kur_sarR_reg, kur_sarR_reg]; exact Nat.le_refl _
  | Nomm.n7 p q, h, sup, goal, region, _ => by
    unfold runLC runLCG runLCX
    exact kur_bind (kur_run env St q h.2 (some p) goal region (goalJ_true _)) fun nex =>
      kur_conseq (kur_run env St p h.1 sup nex.goal region (goalJ_true _)) (fun _ h => h) (fun _ _ h => h)
        (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  | Nomm.n10 a v q, h, sup, goal, region, _ => by
    have ihv := kur_run env St v h.1 sup
    have ihq := kur_run env St q h.2 sup
    unfold runLC runLCG runLCX
    refine kur_bind (kur_simpleNextL dAx_noD _) fun next => ?_
    refine kur_bind (kur_conseq (kur_intoL St next a) (fun _ h => h) (fun _ _ h => h) (fun y => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun x => ?_
    rcases x with ⟨don, rec, o⟩
    refine kur_bind (kur_conseq (kur_frame (kur_pastL St env.cod ⟨rec, jmp0 o⟩ v region) (sarR don) (F := LL don)
      kur_ll_up) (fun g h => ⟨h.2, h.1⟩) (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun nexR => ?_
    exact kur_conseq (kur_bin (γ := ()) (Gs := []) kuLift_id St (gFam_const _) kuBinI_true (fun _ => trivial) env.cod q (fun F R' => kurRG_const (kurRG_addD ihq F) R' () []) (fun F R' => kurRG_const (kurRG_addD ihv F) R' () []) (runJ_true _) (runJ_true _) don nexR.laz nexR.th trivial region) (fun g h => ⟨h.2, h.1⟩)
      (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)
  | Nomm.n2 p q Option.none, h, sup, goal, region, _ => by
    unfold runLC runLCG runLCX
    exact kur_callL St env p q sup (kur_run env St p h.1 sup) (kur_run env St q h.2 sup) goal region
  | Nomm.n2 _ _ (some _), h, _, _, _, _ => h.elim
  | Nomm.n6 _ _ _, h, _, _, _, _ => h.elim
  | Nomm.n11s _ _ _, h, _, _, _, _ => h.elim
  | Nomm.n11d _ _ _ _, h, _, _, _, _ => h.elim
  | Nomm.n12 _ _, h, _, _, _, _ => h.elim
  | Nomm.mean _ _ _ _ _, h, _, _, _, _ => h.elim

/-- **Every run of `runLC` on `PlainN` meets `KURun`**, from the local
steps `KUSteps`, with no precondition on the state. -/
theorem kuRun_plainOf (env : CallEnv) (St : KUSteps S Map) : ∀ (nm : Nomm), PlainN nm → ∀ (sup : Option Nomm),
    KURun (runLC (S := S) (Map := Map) env sup nm) :=
  fun nm h sup => kur_toR (kur_run env St nm h sup)

#check @gxd_floor
#check @KUSteps
#check @rb_ofKur
#check @keepI_ofNoD
#check @DAx
#check @dAx_noD
#check @DAx.re'
#check @DAx.emit0
#check @kur_post
#check @kur_kuN
#check @kur_rbN
#check @kur_emitN
#check @kur_simpleNextL
#check @kur_tail
#check @kur_bin
#print axioms DAx.re'
#print axioms kur_tail
#print axioms kur_bin

#check @kur_qOf
#check @DAx.rb
#check @setTag_blocks
#check @DAx.setTag
#check @kur_bombL
#check @kur_runN0
#check @kur_runN1
#check @DAx.forl
#check @DAx.doneBlocks
#check @DAx.past
#print axioms kur_runN1

#check @goalJmps
#check @GoalJ
#check @goalJ_true
#check @goalJ_next
#check @RunJ
#check @runJ_true
#check @kurR
#check @kur_postE
#check @kur_stepPost
#check @kur_preA
#check @KUBinI
#check @BlobOk
#check @BlobOk.par
#check @blobOk_of
#check @kuBinI_true
#check @pastL_jx
#check @KUBinI.pastK
#check @KUBinI.copyK
#check @kur_tail
#check @kur_bin
#check @LabNil
#check @TailJ
#check @tailRegs
#check @mem_of_count_le
#check @TailR
#check @tailR_ri
#check @kur_frameR
#check @keepI_pre

-- track G1
#check @kurT
#check @kurRG
#check @kurRG_const
#check @GFam
#check @gFam_const
#check @kurRG_frame
#check @kurRG_addD
#check @kurRG_addApp
#check @addD
#check @addD_nil
#check @addD_append
#check @gxd_addD
#check @kur_addD
#check @kur_frameX
#check @keysIn_addD
#check @DAx.addD
#check @KUSteps.addD
#check @DFam.addD
#check @kur_reset
#check @kur_ride
#check @kur_rideA
#check @kur_past
#check @tailDefs_nil
#check @TpOn.of
#check @TpOn.imp
#check @kur_pinI
#check @kur_preIA
#check @kur_rideRead
#check @TpSel
#check @TpImp
#check @TpPerm
#check @GFam.top
#check @TpImp.app
#check @TpImp.of
#check @GFam.permTop
#check @kur_resetA
#check @GFam
#check @kur_preI
#check @kur_postI
#check @kur_exI
#check @kur_bind
#check @kur_pure
#print axioms kur_bind
#check @FrP
#check @FrAnd
#check @FrAnd.elim
#check @FrAnd.imp
#check @FrAnd.or
#check @frAnd_inh
#check @kur_frAnd
#check @OkSel
#check @OkSel.elim
#check @okSel_of
#check @opsK
#check @okSel_opsK
#print axioms okSel_opsK
#check @FlAnd
#check @FlAnd.elim
#check @FlAnd.imp
#check @flAnd_of
#check @kur_wrap
#check @GFam
#check @kurRG_frame
#print axioms kur_wrap
#print axioms kurRG_frame
#check @kurRG_frame
#check @kurRG_addD
#check @kurRG_addApp
#check @addD
#check @addD_nil
#check @addD_append
#check @gxd_addD
#check @kur_addD
#check @kur_frameX
#check @keysIn_addD
#check @DAx.addD
#check @KUSteps.addD
#check @DFam.addD
#check @stackRegs
#check @count_stackRegs
#check @count_stackRegsR
#check @flo
#check @TieD
#check @gxd_tieF
#check @tieD_nil
#check @TieD.le
#check @gxd_tieD
#check @KRT
#check @KRT.mk
#check @KRT.app
#check @kurRG_sub

end Raw
end SkaModel
end Formalization
