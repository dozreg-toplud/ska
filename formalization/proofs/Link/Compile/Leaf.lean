import proofs.Link.Compile.Class
import proofs.Total.DemInPlan

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The leaf of the closing induction: one compile on demand inside the compile of a class

Inside the compile of the class of `x` (members `X := (S x).1`) the Nock's cache is read by the model in two
ways: WHOLE (`d`: with the running sure needs of the members, which `member` writes into `sure.cache`), and
STRIPPED of the sure needs at `X` (`e`: what the chain `DemL` of the class and the laws of `Grow` are stated on;
`SameBut X e d`).  A miss of `+callee-compiled` at an ask `k` of the class runs `+compile-scc-in` of the class of
`k` on the whole cache: `Dem T S d (S k) d'`.

* `PB T S c0 U x e`: what the induction keeps of the stripped cache: it is below the plan's cache `U`, its classes are
  whole, it holds the start cache's bells, and a sure need without a straight is not under `x`.  These are the
  hypotheses of `dem_in_plan` (`proofs/Total/DemInPlan.lean`).
* `pb_ask`: the WHOLE cache has them at an ask `k` of the class (the sure needs at `X` are not under `k`:
  `ask_apart`), so the nested compile may be entered.
* **`leaf_keeps`**: behind the nested compile, the stripped cache `e'` has `PB` again, no member of `X` got a
  straight, the caches are in order (`CacheLe X e e'`), and the step is a chain of one ask (`RDem T S X e [k] e'`).
  By `dem_in_plan` (the end is below `U`; a sure need changes only where a straight is left; straights are added only
  under `k`), `dem_keep` and `ask_apart`.
* `leaf_arm`: the arm's theorem of the leaf, on the reader `needN` of a cache.

No model of the compiler is opened.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-- **What the closing induction keeps of a cache at the class of `x`** (the hypotheses of `dem_in_plan`). -/
structure PB (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 U : Drv.Cache) (x : Bell) (e : Drv.Cache) :
    Prop where
  /-- every straight is the plan's, with its sure need -/
  le : CacheLe [] e U
  /-- every class is wholly in or out -/
  whole : WholeS S e
  /-- the bells of the start cache are in -/
  keys : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get e.nary a).isSome = true
  /-- a sure need without a straight is not under `x` -/
  sure : ∀ a, (Drv.get e.sure a).isSome = true → (Drv.get e.nary a).isSome = true ∨ ¬ Under T S x a

/-- A bell under an ask of a class is under the class. -/
theorem under_ask {T : Drv.Tab} {S : Bell → List Bell × List Bell} {x k a : Bell} (hk : k ∈ asksOf T (S x))
    (h : Under T S k a) : Under T S x a := by
  obtain ⟨k', hr, ha⟩ := h
  exact ⟨k', AskReach.step hk hr, ha⟩

/-- An ask of a class is not a member of it. -/
theorem ask_out {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (hS : ClsS S)
    (hr : AskRank T S rk) {x k : Bell} (hk : k ∈ asksOf T (S x)) : k ∉ (S x).1 :=
  ask_apart hS hr hk (AskReach.refl k) (hS.self k)

/-- **The whole cache at an ask of the class**: the hypotheses of the nested compile. -/
theorem pb_ask {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache} {x k : Bell}
    (hS : ClsS S) (hr : AskRank T S rk) {e d : Drv.Cache} (hp : PB T S c0 U x e)
    (hout : ∀ a ∈ (S x).1, Drv.get e.nary a = Option.none) (hs : SameBut (S x).1 e d)
    (hrt : d.rets = e.rets) (hk : k ∈ asksOf T (S x)) : PB T S c0 U k d where
  le := ⟨fun b s hb => hp.le.1 b s (by rw [← hs.1 b]; exact hb), fun b hb => (by
    rcases hb with hb | hb
    · have hbe : (Drv.get e.nary b).isSome = true := by rw [← hs.1 b]; exact hb
      have hx : b ∉ (S x).1 := fun hx => by rw [hout b hx] at hbe; cases hbe
      rw [hs.2.1 b hx]
      exact hp.le.2.1 b (Or.inl hbe)
    · cases hb), hp.le.2.2.trans hrt.symm⟩
  whole := hp.whole.same hs.1
  keys := fun a ha => by rw [hs.1 a]; exact hp.keys a ha
  sure := fun a ha => by
    by_cases hx : a ∈ (S x).1
    · exact Or.inr fun hu => by
        obtain ⟨k', hr', ha'⟩ := hu
        exact ask_apart hS hr hk hr' ha' hx
    · rw [hs.2.1 a hx] at ha
      rcases hp.sure a ha with h | h
      · exact Or.inl (by rw [hs.1 a]; exact h)
      · exact Or.inr fun hu => h (under_ask hk hu)

/-- **Behind one compile on demand** at an ask `k` of the class of `x`, from the whole cache `d` to `d'`: the
stripped cache `e'` behind it has `PB` again, no member has a straight, the caches are in order, and the step is
a chain of one ask. -/
theorem leaf_keeps {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache}
    {b x k : Bell} (hC : DemInPlanCtx T S rk c0 U b) (hx : AskReach T S b x) {e d d' e' : Drv.Cache}
    (hp : PB T S c0 U x e) (hout : ∀ a ∈ (S x).1, Drv.get e.nary a = Option.none)
    (hs : SameBut (S x).1 e d) (hrt : d.rets = e.rets) (hk : k ∈ asksOf T (S x)) (hke : Drv.get e.nary k = Option.none)
    (hD : Dem T S d (S k) d') (hs' : SameBut (S x).1 d' e')
    (hrt' : e'.rets = d'.rets)
    (hsure : ∀ a ∈ (S x).1, Drv.get e'.sure a = Drv.get e.sure a) :
    PB T S c0 U x e' ∧ (∀ a ∈ (S x).1, Drv.get e'.nary a = Option.none) ∧ CacheLe (S x).1 e e' ∧
      RDem T S (S x).1 e [k] e' := by
  have hS := hC.cls
  have hr := hC.rank
  have hpd := pb_ask hS hr hp hout hs hrt hk
  obtain ⟨h1, h2, h3, -, -⟩ := dem_in_plan hC hD k rfl (hx.trans (AskReach.step hk (AskReach.refl k))) hpd.le
    hpd.whole hpd.keys hpd.sure
  obtain ⟨hdd, hw', -⟩ := dem_keep hS.partS hD k rfl hpd.whole
  -- no member got a straight
  have hout' : ∀ a ∈ (S x).1, Drv.get e'.nary a = Option.none := fun a ha => by
    cases hg : Drv.get e'.nary a with
    | none => rfl
    | some s =>
      have hd' : (Drv.get d'.nary a).isSome = true := by rw [← hs'.1 a, hg]; rfl
      rcases h3 a hd' with h | h
      · rw [hs.1 a, hout a ha] at h
        cases h
      · obtain ⟨k', hr', ha'⟩ := h
        exact absurd ha (ask_apart hS hr hk hr' ha')
  -- the straights only grow
  have hmono : ∀ a s, Drv.get e.nary a = some s → Drv.get e'.nary a = some s := fun a s ha => by
    rw [hs'.1 a]
    exact hdd.1 a s (by rw [hs.1 a]; exact ha)
  have hle : CacheLe (S x).1 e e' := ⟨hmono, fun a ha => by
    by_cases hxa : a ∈ (S x).1
    · exact hsure a hxa
    · rcases ha with ha | ha
      · rw [hs'.2.1 a hxa, ← hs.2.1 a hxa]
        exact hdd.2.1 a (Or.inl (by rw [hs.1 a]; exact ha))
      · exact absurd ha hxa, hrt'.trans (hdd.2.2.trans hrt)⟩
  refine ⟨⟨?_, hw'.same hs'.1, fun a ha => ?_, fun a ha => ?_⟩, hout', hle,
    rDem_one hke (ask_out hS hr hk) hs hD hs' hsure hle⟩
  · refine ⟨fun a s ha => h1.1 a s (by rw [← hs'.1 a]; exact ha), fun a ha => ?_, h1.2.2.trans hrt'.symm⟩
    rcases ha with ha | ha
    · have hxa : a ∉ (S x).1 := fun hxa => by rw [hout' a hxa] at ha; cases ha
      rw [hs'.2.1 a hxa]
      exact h1.2.1 a (Or.inl (by rw [← hs'.1 a]; exact ha))
    · cases ha
  · obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp (hp.keys a ha)
    rw [hmono a s hs0]
    rfl
  · have keep : (Drv.get e.sure a).isSome = true →
        (Drv.get e'.nary a).isSome = true ∨ ¬ Under T S x a := fun h => by
      rcases hp.sure a h with h' | h'
      · obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp h'
        exact Or.inl (by rw [hmono a s hs0]; rfl)
      · exact Or.inr h'
    by_cases hxa : a ∈ (S x).1
    · rw [hsure a hxa] at ha
      exact keep ha
    · rw [hs'.2.1 a hxa] at ha
      rcases h2 a with h | h
      · rw [h, hs.2.1 a hxa] at ha
        exact keep ha
      · exact Or.inl (by rw [hs'.1 a]; exact h)

/-- **The arm's theorem of the leaf**: a read of the need of `k` (`need.u.s` of `+callee-compiled`, Hoon 5406)
where the cache grew from `c` to `c'` by the one compile on demand of `k`: the model's side holds at the reader
`needN` of a cache. -/
theorem leaf_arm {κ σ : Type} {f : κ → Drv.Cache} {T : Drv.Tab} {S : Bell → List Bell × List Bell}
    {X A : List Bell} {P : κ → Prop} {c c' : κ} {k : Bell} {nd : NeedOrd} (g : σ) {run : κ → Prop}
    (hR : RDem T S X (f c) [k] (f c')) (hA : k ∈ A) (hP : P c') (hn : needN (f c') k = some nd) (hr : run c') :
    ArmGrowK (fun c a c' => RDem T S X (f c) a (f c') ∧ ∀ k ∈ a, k ∈ A) P f
      (fun a c' e2 => BGen X (CacheLe X) id needN a (f c') e2)
      (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c (nd, g) run :=
  armGrowK_leaf (fun C => needN C k) g ⟨hR, fun k' hk' => by
    cases hk' with
    | head => exact hA
    | tail _ h => cases h⟩ hP hn (fun e2 h2 => bGen_one h2) hr

end Formalization.Link
