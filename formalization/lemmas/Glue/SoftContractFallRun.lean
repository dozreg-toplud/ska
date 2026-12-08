import lemmas.Glue.SoftContractFall
import lemmas.Ska.CoerceSoft
import lemmas.Ska.CompDirectMCalK

/-! # F1 of the raw leaf of `softPess`: the run of the `+coerce-soft` entry at a fall (track S8)

`Glue/SoftContractFall.lean` (S7) states F1 `FallRun`: at a subject the plain need does not split, the
run of the straight `+coerce-soft` ends in is the oracle's answer to the bell by subject on `rebuild`.
Here its parts, in the order of the run (README Gaps 38):

* **`softConsM_run`**: the poles of `+soft-cons` (`softConsM [] nd axe k`), run on registers that hold
  `x` as `nd` asks, put `rebuild (needToOrd nd) k x` in the register they return, and keep every
  register below the state they start from.
* **`failBlock_run`**: the fail block of `+coerce-soft`, `⟨[], kon, jumpOpR b rin (some rub) []⟩`
  (a `%jsp` / `%jsf`), is the oracle's call of `b` by subject on the rebuilt subject.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp

section
variable {Map : Type → Type} [HoonMap Map] {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map}
  {gul : Noun} {st : σ} {t : Trace}

/-- **The poles of `+soft-cons` rebuild the subject**: run on registers that hold `x` as `nd` asks,
they put `rebuild (needToOrd nd) k x` in the register they return, and keep the registers below the
state they start from (they write only registers they allocate). -/
theorem softConsM_run : ∀ (nd : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen Map) (kon : List Pole) (rub : Nat),
    softConsM [] nd axe k g = some ((kon, rub), g') → (∀ y, NMem nd y → y < g.re) →
    g.re ≤ g'.re ∧ rub < g'.re ∧ ∀ (R : Map (Option Noun)) (x : Noun), HoldsN nd R x →
      ∃ R', Runs lib O c gul st t kon R R' ∧ SkaModel.read rub R' = some (rebuild (needToOrd nd) k x) ∧
        ∀ y, y < g.re → SkaModel.read y R' = SkaModel.read y R
  | Need.none, axe, k, g, g', kon, rub, h, _ => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨r, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    cases k with
    | void => simp [crashM] at h
    | mk cp d =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨by simp, by simp, fun R x _ => ⟨_, runs_imm d g.re R, read_store_eq _ _ _, fun y hy => ?_⟩⟩
      exact read_store_ne (by omega) _ _
  | Need.this r, axe, k, g, g', kon, rub, h, hlt => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, hlt r rfl, fun R x hx => ⟨R, Runs.nil R, hx, fun _ _ => rfl⟩⟩
  | Need.both r p q, axe, k, g, g', kon, rub, h, hlt => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨Nat.le_refl _, hlt r (Or.inl rfl), fun R x hx => ⟨R, Runs.nil R, ?_, fun _ _ => rfl⟩⟩
    cases x with
    | atom _ => exact hx.elim
    | cell _ _ => exact hx.1
  | Need.pair p q, axe, k, g, g', kon, rub, h, hlt => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨⟨oh, rh⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨ot, rt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨r, g3, h3, h⟩ := bind_some h
    rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨l1, b1, H1⟩ := softConsM_run p _ _ g g1 oh rh h1 (fun y hy => hlt y (Or.inl hy))
    obtain ⟨l2, b2, H2⟩ := softConsM_run q _ _ g1 g2 ot rt h2 (fun y hy => by have := hlt y (Or.inr hy); omega)
    refine ⟨by simp only; omega, by simp only; omega, fun R x hx => ?_⟩
    cases x with
    | atom _ => exact hx.elim
    | cell xh xt =>
      obtain ⟨R1, r1, v1, k1⟩ := H1 R xh hx.1
      obtain ⟨R2, r2, v2, k2⟩ := H2 R1 xt (holdsN_frame q hx.2 fun y hy => k1 y (hlt y (Or.inr hy)))
      refine ⟨_, (r1.append r2).append (runs_con (by rw [k2 rh b1]; exact v1) v2), read_store_eq _ _ _,
        fun y hy => ?_⟩
      rw [read_store_ne (by omega), k2 y (by omega), k1 y hy]

/-- A `jump-op` with a register (`%jsp`, or `%jsf` with a ring): the oracle's call by subject on what
the register holds. -/
theorem execBlob_jumpOpR_some (b : Bell) (rin : Option Noun) {r : Nat} {R : Map (Option Noun)} {v : Noun}
    (hv : SkaModel.read r R = some v) :
    execBlob lib O c gul st R t ⟨[], [], jumpOpR b rin (some r) []⟩ [] = O.call st b true [v] t gul := by
  cases rin <;> (rw [execBlob]; simp [jumpOpR, hv])

/-- **The fail block of `+coerce-soft`** (`⟨[], kon, jumpOpR b rin (some rub) []⟩`, `kon` / `rub` from
`softConsM [] nd 1 k`): on registers that hold `x` as `nd` asks, the oracle's call of `b` by subject on
`rebuild (needToOrd nd) k x`. -/
theorem failBlock_run {nd : Need} {k : Sock} {g g' : Comp.Gen Map} {kon : List Pole} {rub : Nat}
    (h : softConsM [] nd 1 k g = some ((kon, rub), g')) (hlt : ∀ y, NMem nd y → y < g.re)
    (b : Bell) (rin : Option Noun) {R : Map (Option Noun)} {x : Noun} (hx : HoldsN nd R x) :
    execBlob lib O c gul st R t ⟨[], kon, jumpOpR b rin (some rub) []⟩ [] =
      O.call st b true [rebuild (needToOrd nd) k x] t gul := by
  obtain ⟨_, _, H⟩ := softConsM_run (lib := lib) (O := O) (c := c) (gul := gul) (st := st) (t := t)
    nd 1 k g g' kon rub h hlt
  obtain ⟨R', hr, hv, _⟩ := H R x hx
  have e := hr [] (jumpOpR b rin (some rub) [])
  rw [List.append_nil] at e
  rw [e, execBlob_jumpOpR_some b rin hv]

end

/-! ## The walk of `+coerce-soft` (step (c), its first half) -/

section W
variable {Map : Type → Type} [HoonMap Map]

/-- **What the walk of `+coerce-soft` makes from the code's need `ned`**, with the registers it
allocates in `[lo, hi)`: the entry need `nd` (each register kept from `ned` or fresh) and the new tries
`new` (a fresh register of `nd` and the part of `ned` to take it apart by).  On registers that hold a
subject as `nd` asks, every try's register holds a noun, and when `ned` does not fit the subject one
try fails; (track S11) the tries' needs are disjoint, and where `ned` fits the subject, every try fits,
and registers that keep `nd`'s registers of `ned` and hold each try's noun as its need asks hold the subject as `ned`
asks (the all-fit run of the tries ends at the code's need). -/
structure SoftW (ned nd : Need) (new : List (Nat × Need)) (lo hi : Nat) : Prop where
  regs : ∀ y, NMem nd y → (y < lo ∧ NMem ned y) ∨ (lo ≤ y ∧ y < hi)
  dist : NDist nd
  tries : ∀ e ∈ new, NDist e.2 ∧ (∀ y, NMem e.2 y → NMem ned y) ∧ lo ≤ e.1 ∧ e.1 < hi ∧
    ∀ y, NMem nd y → ¬ NMem e.2 y
  holds : ∀ (R : Map (Option Noun)) (x : Noun), HoldsN nd R x → (∀ e ∈ new, ∃ v, SkaModel.read e.1 R = some v) ∧
    (¬ Comp.Fits ned x → ∃ e ∈ new, ∃ v, SkaModel.read e.1 R = some v ∧ ¬ Comp.Fits e.2 v)
  disj : new.Pairwise fun e e' => ∀ y, NMem e.2 y → ¬ NMem e'.2 y
  fit : ∀ (R : Map (Option Noun)) (x : Noun), HoldsN nd R x → Comp.Fits ned x →
    ∀ e ∈ new, ∀ v, SkaModel.read e.1 R = some v → Comp.Fits e.2 v
  pass : ∀ (R R' : Map (Option Noun)) (x : Noun), HoldsN nd R x → Comp.Fits ned x →
    (∀ y, NMem ned y → NMem nd y → SkaModel.read y R' = SkaModel.read y R) →
    (∀ e ∈ new, ∀ v, SkaModel.read e.1 R = some v → HoldsN e.2 R' v) → HoldsN ned R' x

theorem softW_none {lo hi : Nat} : SoftW (Map := Map) Need.none Need.none [] lo hi :=
  ⟨fun _ h => h.elim, trivial, fun _ h => by simp at h,
    fun _ _ _ => ⟨fun _ h => by simp at h, fun h => absurd trivial h⟩, List.Pairwise.nil,
    fun _ _ _ _ _ he => by simp at he, fun _ _ _ _ _ _ _ => trivial⟩

theorem softW_keep {r lo hi : Nat} (hr : r < lo) : SoftW (Map := Map) (Need.this r) (Need.this r) [] lo hi :=
  ⟨fun y h => Or.inl ⟨by simp only [NMem] at h; subst h; exact hr, h⟩, trivial, fun _ h => by simp at h,
    fun _ _ _ => ⟨fun _ h => by simp at h, fun h => absurd trivial h⟩, List.Pairwise.nil,
    fun _ _ _ _ _ he => by simp at he, fun R R' x hx _ hk _ => by
      show SkaModel.read r R' = some x
      rw [hk r rfl rfl]; exact hx⟩

theorem softW_fresh {r lo hi : Nat} (h1 : lo ≤ r) (h2 : r < hi) :
    SoftW (Map := Map) Need.none (Need.this r) [] lo hi :=
  ⟨fun y h => Or.inr (by simp only [NMem] at h; subst h; exact ⟨h1, h2⟩), trivial, fun _ h => by simp at h,
    fun _ _ _ => ⟨fun _ h => by simp at h, fun h => absurd trivial h⟩, List.Pairwise.nil,
    fun _ _ _ _ _ he => by simp at he, fun _ _ _ _ _ _ _ => trivial⟩

theorem softW_try {n : Need} {r lo hi : Nat} (dn : NDist n) (hl : ∀ y, NMem n y → y < lo) (h1 : lo ≤ r)
    (h2 : r < hi) : SoftW (Map := Map) n (Need.this r) [(r, n)] lo hi where
  regs y h := Or.inr (by simp only [NMem] at h; subst h; exact ⟨h1, h2⟩)
  dist := trivial
  tries e he := by
    simp only [List.mem_singleton] at he; subst he
    exact ⟨dn, fun y h => h, h1, h2, fun y hy hm => by simp only [NMem] at hy; subst hy; have := hl _ hm; omega⟩
  holds R x hx := ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨x, hx⟩,
    fun hf => ⟨(r, n), List.mem_singleton_self _, x, hx, hf⟩⟩
  disj := List.pairwise_singleton _ _
  fit R x hx hf e he v hv := by
    simp only [List.mem_singleton] at he; subst he
    simp only [HoldsN] at hx
    rw [hx] at hv; cases hv; exact hf
  pass R R' x hx _ _ ht := ht (r, n) (List.mem_singleton_self _) x hx

/-- `SoftW` over a code need that reads more and fits less (and whose holding is free where it fits:
`hp`, at `ned2 = ~`). -/
theorem SoftW.ned {ned1 ned2 nd : Need} {new : List (Nat × Need)} {lo hi : Nat}
    (A : SoftW (Map := Map) ned1 nd new lo hi) (hm : ∀ y, NMem ned1 y → NMem ned2 y)
    (hf : ∀ x, Comp.Fits ned1 x → Comp.Fits ned2 x)
    (hp : ∀ (R : Map (Option Noun)) x, Comp.Fits ned2 x → HoldsN ned2 R x)
    (hfit : ∀ (R : Map (Option Noun)) x, HoldsN nd R x → Comp.Fits ned2 x → Comp.Fits ned1 x) :
    SoftW (Map := Map) ned2 nd new lo hi where
  regs y hy := (A.regs y hy).imp (fun h => ⟨h.1, hm y h.2⟩) id
  dist := A.dist
  tries e he := let ⟨d, s, l1, l2, k⟩ := A.tries e he; ⟨d, fun y hy => hm y (s y hy), l1, l2, k⟩
  holds R x hx := let ⟨a, b⟩ := A.holds R x hx; ⟨a, fun h => b (fun f => h (hf x f))⟩
  disj := A.disj
  fit R x hx f := A.fit R x hx (hfit R x hx f)
  pass _ R' x _ f _ _ := hp R' x f

/-- The two halves of a pair walk, side by side. -/
theorem softW_two {hn tn hed tel : Need} {new1 new2 : List (Nat × Need)} {lo mid hi : Nat}
    (dh : NDist hn) (dt : NDist tn) (dht : ∀ y, NMem hn y → ¬ NMem tn y)
    (lt : ∀ y, NMem hn y ∨ NMem tn y → y < lo) (lm : lo ≤ mid) (mh : mid ≤ hi)
    (A : SoftW (Map := Map) hn hed new1 lo mid) (B : SoftW (Map := Map) tn tel new2 mid hi) :
    SoftW (Map := Map) (Need.pair hn tn) (Need.pair hed tel) (new2 ++ new1) lo hi where
  regs y hy := by
    rcases hy with hy | hy
    · rcases A.regs y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rcases B.regs y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨lt y (Or.inr h2), Or.inr h2⟩
      · exact Or.inr ⟨by omega, h2⟩
  dist := ⟨A.dist, B.dist, fun y h1 h2 => by
    rcases A.regs y h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases B.regs y h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact dht y a2 b2
    · omega
    · have := lt y (Or.inr b2); omega
    · omega⟩
  tries e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨d, s, l1, l2, k⟩ := B.tries e he
      refine ⟨d, fun y hy => Or.inr (s y hy), by omega, l2, fun y hy hm => ?_⟩
      rcases hy with hy | hy
      · rcases A.regs y hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact dht y a2 (s y hm)
        · have := lt y (Or.inr (s y hm)); omega
      · exact k y hy hm
    · obtain ⟨d, s, l1, l2, k⟩ := A.tries e he
      refine ⟨d, fun y hy => Or.inl (s y hy), l1, by omega, fun y hy hm => ?_⟩
      rcases hy with hy | hy
      · exact k y hy hm
      · rcases B.regs y hy with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact dht y (s y hm) b2
        · have := lt y (Or.inl (s y hm)); omega
  holds R x hx := by
    cases x with
    | atom _ => exact hx.elim
    | cell xh xt =>
      obtain ⟨a1, a2⟩ := A.holds R xh hx.1
      obtain ⟨b1, b2⟩ := B.holds R xt hx.2
      refine ⟨fun e he => (List.mem_append.mp he).elim (b1 e) (a1 e), fun hf => ?_⟩
      by_cases fh : Comp.Fits hn xh
      · obtain ⟨e, he, v⟩ := b2 (fun ft => hf ⟨fh, ft⟩)
        exact ⟨e, List.mem_append_left _ he, v⟩
      · obtain ⟨e, he, v⟩ := a2 fh
        exact ⟨e, List.mem_append_right _ he, v⟩
  disj := List.pairwise_append.2 ⟨B.disj, A.disj, fun a ha b hb y h1 h2 =>
    dht y ((A.tries b hb).2.1 y h2) ((B.tries a ha).2.1 y h1)⟩
  fit R x hx hf e he v hv := by
    cases x with
    | atom _ => exact hf.elim
    | cell xh xt =>
      rcases List.mem_append.mp he with he | he
      · exact B.fit R xt hx.2 hf.2 e he v hv
      · exact A.fit R xh hx.1 hf.1 e he v hv
  pass R R' x hx hf hk ht := by
    cases x with
    | atom _ => exact hf.elim
    | cell xh xt =>
      exact ⟨A.pass R R' xh hx.1 hf.1 (fun y h1 h2 => hk y (Or.inl h1) (Or.inl h2))
          (fun e he => ht e (List.mem_append_right _ he)),
        B.pass R R' xt hx.2 hf.2 (fun y h1 h2 => hk y (Or.inr h1) (Or.inr h2))
          (fun e he => ht e (List.mem_append_left _ he))⟩

/-- A pair walk under a `%both` register `r`, kept from `ned` or fresh below the walk. -/
theorem SoftW.both {ned hn tn hed tel : Need} {new : List (Nat × Need)} {r lo lo' hi : Nat}
    (A : SoftW (Map := Map) (Need.pair hn tn) (Need.pair hed tel) new lo' hi) (hlo : lo ≤ lo') (hhi : lo' ≤ hi)
    (hsub : ∀ y, NMem hn y ∨ NMem tn y → NMem ned y) (hlt : ∀ y, NMem hn y ∨ NMem tn y → y < lo)
    (hr : (r < lo ∧ NMem ned r ∧ ¬ (NMem hn r ∨ NMem tn r)) ∨ (lo ≤ r ∧ r < lo'))
    (hf : ∀ xh xt, Comp.Fits (Need.pair hn tn) (C xh xt) → Comp.Fits ned (C xh xt))
    (hf2 : ∀ xh xt, Comp.Fits ned (C xh xt) → Comp.Fits (Need.pair hn tn) (C xh xt))
    (hp : ∀ (R' : Map (Option Noun)) xh xt, Comp.Fits ned (C xh xt) →
      (NMem ned r → SkaModel.read r R' = some (C xh xt)) → HoldsN (Need.pair hn tn) R' (C xh xt) →
      HoldsN ned R' (C xh xt)) :
    SoftW (Map := Map) ned (Need.both r hed tel) new lo hi where
  regs y hy := by
    rcases hy with rfl | hy
    · rcases hr with ⟨h1, h2, _⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rcases A.regs y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hlt y h2, hsub y h2⟩
      · exact Or.inr ⟨by omega, h2⟩
  dist := by
    obtain ⟨d1, d2, d3⟩ := A.dist
    have nr : ∀ y, (NMem hed y ∨ NMem tel y) → y ≠ r := fun y hy e => by
      subst e
      rcases A.regs y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hr with ⟨_, _, h3⟩ | ⟨h3, _⟩
        · exact h3 h2
        · have := hlt y h2; omega
      · rcases hr with ⟨h3, _, _⟩ | ⟨_, h3⟩ <;> omega
    exact ⟨d1, d2, d3, fun h => nr r (Or.inl h) rfl, fun h => nr r (Or.inr h) rfl⟩
  tries e he := by
    obtain ⟨d, s, l1, l2, k⟩ := A.tries e he
    refine ⟨d, fun y hy => hsub y (s y hy), by omega, l2, fun y hy hm => ?_⟩
    rcases hy with rfl | hy
    · rcases hr with ⟨_, _, h3⟩ | ⟨h3, _⟩
      · exact h3 (s y hm)
      · have := hlt y (s y hm); omega
    · exact k y hy hm
  holds R x hx := by
    cases x with
    | atom _ => exact hx.elim
    | cell xh xt =>
      obtain ⟨a, b⟩ := A.holds R (C xh xt) ⟨hx.2.1, hx.2.2⟩
      exact ⟨a, fun h => b (fun f => h (hf xh xt f))⟩
  disj := A.disj
  fit R x hx hf e he v hv := by
    cases x with
    | atom _ => exact hx.elim
    | cell xh xt => exact A.fit R (C xh xt) ⟨hx.2.1, hx.2.2⟩ (hf2 xh xt hf) e he v hv
  pass R R' x hx hf hk ht := by
    cases x with
    | atom _ => exact hx.elim
    | cell xh xt =>
      exact hp R' xh xt hf (fun hm => by rw [hk r hm (Or.inl rfl)]; exact hx.1)
        (A.pass R R' (C xh xt) ⟨hx.2.1, hx.2.2⟩ (hf2 xh xt hf) (fun y h1 h2 => hk y (hsub y h1) (Or.inr h2)) ht)

/-- The statement of `coerceSoftW_spec` at one pessimized need. -/
def CSpec (Map : Type → Type) [HoonMap Map] (np : NeedOrd) : Prop :=
  ∀ (ned : Need) (req0 : List (Nat × Need)) (g g' : Comp.Gen Map) (nd : Need) (req : List (Nat × Need)),
    coerceSoftW np ned req0 g = some ((nd, req), g') → NDist ned → (∀ y, NMem ned y → y < g.re) →
    ∃ k, g' = { g with re := k } ∧ g.re ≤ k ∧ ∃ new, req = new ++ req0 ∧ SoftW (Map := Map) ned nd new g.re k

/-- The two walks of a pair or a `%both` of the pessimized need. -/
theorem coerceSoftW_two {p q : NeedOrd} (ihp : CSpec Map p) (ihq : CSpec Map q)
    {hn tn hed tel : Need} {req0 req1 req2 : List (Nat × Need)} {g g1 g2 : Comp.Gen Map}
    (h1 : coerceSoftW p hn req0 g = some ((hed, req1), g1)) (h2 : coerceSoftW q tn req1 g1 = some ((tel, req2), g2))
    (dh : NDist hn) (dt : NDist tn) (dht : ∀ y, NMem hn y → ¬ NMem tn y)
    (lt : ∀ y, NMem hn y ∨ NMem tn y → y < g.re) :
    ∃ k, g2 = { g with re := k } ∧ g.re ≤ k ∧ ∃ new, req2 = new ++ req0 ∧
      SoftW (Map := Map) (Need.pair hn tn) (Need.pair hed tel) new g.re k := by
  obtain ⟨k1, e1, l1, n1, rq1, A⟩ := ihp _ _ _ _ _ _ h1 dh (fun y hy => lt y (Or.inl hy))
  subst e1
  obtain ⟨k2, e2, l2, n2, rq2, B⟩ := ihq _ _ _ _ _ _ h2 dt (fun y hy => by have := lt y (Or.inr hy); simp only; omega)
  subst e2
  exact ⟨k2, rfl, by simp only at l2; omega, n2 ++ n1, by rw [rq2, rq1, List.append_assoc],
    softW_two dh dt dht lt l1 (by simpa using l2) A B⟩

/-- **The walk of `+coerce-soft`** (`coerceSoftW`): it only allocates registers, and what it makes is
`SoftW` of the code's need. -/
theorem coerceSoftW_spec : ∀ np : NeedOrd, CSpec Map np
  | NeedOrd.none, ned, req0, g, g', nd, req, h, dn, hl => by
    simp only [coerceSoftW] at h
    split at h
    · rename_i hn; subst hn
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨g.re, rfl, Nat.le_refl _, [], rfl, softW_none⟩
    · simp [crashM] at h
  | NeedOrd.this, ned, req0, g, g', nd, req, h, dn, hl => by
    cases ned with
    | none =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, h1, h⟩ := bind_some h
      rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨g.re + 1, rfl, by omega, [], rfl, softW_fresh (Nat.le_refl _) (Nat.lt_succ_self _)⟩
    | this r =>
      simp only [coerceSoftW, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨g.re, rfl, Nat.le_refl _, [], rfl, softW_keep (hl r rfl)⟩
    | pair _ _ | both _ _ _ =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, h1, h⟩ := bind_some h
      rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨g.re + 1, rfl, by omega, [(g.re, _)], rfl, softW_try dn hl (Nat.le_refl _) (Nat.lt_succ_self _)⟩
  | NeedOrd.pair p q, ned, req0, g, g', nd, req, h, dn, hl => by
    have ihp := coerceSoftW_spec p
    have ihq := coerceSoftW_spec q
    cases ned with
    | none =>
      simp only [coerceSoftW] at h
      obtain ⟨⟨hed, req1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨tel, req2⟩, g2, h2, h⟩ := bind_some h
      split at h
      · simp [crashM] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨k, e, l, new, rq, A⟩ := coerceSoftW_two ihp ihq h1 h2 trivial trivial (fun _ h => h.elim)
        (fun _ h => by simp [NMem] at h)
      exact ⟨k, e, l, new, rq, A.ned (fun y h => by simp [NMem] at h) (fun _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ x hx _ => by cases x with | atom _ => exact hx.elim | cell _ _ => exact ⟨trivial, trivial⟩)⟩
    | pair a b =>
      simp only [coerceSoftW] at h
      obtain ⟨⟨hed, req1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨tel, req2⟩, g2, h2, h⟩ := bind_some h
      split at h
      · simp [crashM] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact coerceSoftW_two ihp ihq h1 h2 dn.1 dn.2.1 dn.2.2 hl
    | this _ | both _ _ _ => simp [coerceSoftW, crashM] at h
  | NeedOrd.both p q, ned, req0, g, g', nd, req, h, dn, hl => by
    have ihp := coerceSoftW_spec p
    have ihq := coerceSoftW_spec q
    cases ned with
    | none =>
      simp only [coerceSoftW] at h
      obtain ⟨r, gr, hr, h⟩ := bind_some h
      rw [re_apply] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨⟨hed, req1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨tel, req2⟩, g2, h2, h⟩ := bind_some h
      split at h
      · simp [crashM] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨k, e, l, new, rq, A⟩ := coerceSoftW_two ihp ihq h1 h2 trivial trivial (fun _ h => h.elim)
        (fun _ h => by simp [NMem] at h)
      subst e
      simp only at l
      exact ⟨k, rfl, by omega, new, rq, A.both (Nat.le_succ _) l (fun _ h => by simp [NMem] at h)
        (fun _ h => by simp [NMem] at h) (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) (fun _ _ _ => trivial)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ => trivial)⟩
    | this r =>
      simp only [coerceSoftW] at h
      obtain ⟨⟨hed, req1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨tel, req2⟩, g2, h2, h⟩ := bind_some h
      split at h
      · simp [crashM] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨k, e, l, new, rq, A⟩ := coerceSoftW_two ihp ihq h1 h2 trivial trivial (fun _ h => h.elim)
        (fun _ h => by simp [NMem] at h)
      exact ⟨k, e, l, new, rq, A.both (Nat.le_refl _) l (fun _ h => by simp [NMem] at h)
        (fun _ h => by simp [NMem] at h) (Or.inl ⟨hl r rfl, rfl, by simp [NMem]⟩) (fun _ _ _ => trivial)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ hr _ => hr rfl)⟩
    | pair a b =>
      simp only [coerceSoftW] at h
      obtain ⟨r, gr, hr, h⟩ := bind_some h
      rw [re_apply] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨⟨hed, req1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨tel, req2⟩, g2, h2, h⟩ := bind_some h
      split at h
      · simp [crashM] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨k, e, l, new, rq, A⟩ := coerceSoftW_two ihp ihq h1 h2 dn.1 dn.2.1 dn.2.2
        (fun y hy => by have := hl y hy; simp only; omega)
      subst e
      simp only at l
      exact ⟨k, rfl, by omega, new, rq, A.both (Nat.le_succ _) l (fun _ h => h) hl
        (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) (fun _ _ f => f) (fun _ _ f => f) (fun _ _ _ _ _ h => h)⟩
    | both r a b =>
      simp only [coerceSoftW] at h
      obtain ⟨⟨hed, req1⟩, g1, h1, h⟩ := bind_some h
      obtain ⟨⟨tel, req2⟩, g2, h2, h⟩ := bind_some h
      split at h
      · simp [crashM] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨d1, d2, d3, d4, d5⟩ := dn
      obtain ⟨k, e, l, new, rq, A⟩ := coerceSoftW_two ihp ihq h1 h2 d1 d2 d3
        (fun y hy => hl y (Or.inr hy))
      exact ⟨k, e, l, new, rq, A.both (Nat.le_refl _) l (fun _ h => Or.inr h) (fun y hy => hl y (Or.inr hy))
        (Or.inl ⟨hl r (Or.inl rfl), Or.inl rfl, fun h => h.elim d4 d5⟩) (fun _ _ f => f)
        (fun _ _ f => f) (fun _ _ _ _ hr h => ⟨hr (Or.inl rfl), h⟩)⟩

end W

/-! ## The tries of `+coerce-soft` (step (c), its second half) -/

section Tries
variable {Map : Type → Type} [HoonMap Map] {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map}
  {gul : Noun} {st : σ}

/-- The fold of the tries keeps `drop` and the blocks below its start. -/
theorem tries_mono {fail : Nat} : ∀ (l : List (Nat × Need)) (o : Nat) (g g' : Comp.Gen Map) (o' : Nat),
    (l.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) o : CM Map Nat) g = some (o', g') →
    g'.drop = g.drop ∧ g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧
      ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k
  | [], o, g, g', o', h => by
    rw [List.foldlM_nil, pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
  | (r, n) :: l, o, g, g', o', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bind_some h
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ h1
    obtain ⟨d2, r2, b2, k2⟩ := tries_mono l o1 g1 g' o' h2
    exact ⟨d2.trans d1, by omega, by omega, fun k hk => by rw [k2 k (by omega), k1 k hk]⟩

/-- **The run of the tries of `+coerce-soft`**: from registers where every try's register holds a
noun, either every try fits and the run goes on at `o` (track S11: with each try's need holding its
noun, the needs being disjoint), or one try fails and it reaches the fail block; the registers outside
the tries' needs and the registers they allocate are kept. -/
theorem tries_go {fail : Nat} : ∀ (l : List (Nat × Need)) (o : Nat) (g g' : Comp.Gen Map) (o' : Nat),
    (l.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) o : CM Map Nat) g = some (o', g') → g.drop = false →
    (∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get c.blocks k = HoonMap.get g'.blocks k) →
    (∀ e ∈ l, NDist e.2 ∧ (∀ x, NMem e.2 x → x < g.re) ∧ e.1 < g.re) →
    (∀ e ∈ l, ∀ e' ∈ l, ¬ NMem e.2 e'.1) → l.Pairwise (fun e e' => ∀ y, NMem e.2 y → ¬ NMem e'.2 y) →
    ∀ (regs : Map (Option Noun)) (t : Trace), (∀ e ∈ l, ∃ v, SkaModel.read e.1 regs = some v) →
    ∃ regs', (∀ x, (x < g.re ∨ g'.re ≤ x) → (∀ e ∈ l, ¬ NMem e.2 x) →
        SkaModel.read x regs' = SkaModel.read x regs) ∧
      (((∀ e ∈ l, ∀ v, SkaModel.read e.1 regs = some v → Comp.Fits e.2 v ∧ HoldsN e.2 regs' v) ∧
          goJ lib O c gul st regs t (jmp0 o') = goJ lib O c gul st regs' t (jmp0 o)) ∨
        ((∃ e ∈ l, ∃ v, SkaModel.read e.1 regs = some v ∧ ¬ Comp.Fits e.2 v) ∧
          goJ lib O c gul st regs t (jmp0 o') = goJ lib O c gul st regs' t (jmp0 fail)))
  | [], o, g, g', o', h, _, _, _, _, _, regs, t, _ => by
    rw [List.foldlM_nil, pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨regs, fun _ _ _ => rfl, Or.inl ⟨fun _ h => by simp at h, rfl⟩⟩
  | (r, n) :: l, o, g, g', o', h, hd, hc, hE, hD, hP, regs, t, hv => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bind_some h
    have h1' : monoTryLoop fail n r o g = some (o1, g1) := h1
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ h1'
    obtain ⟨d2, r2, b2, k2⟩ := tries_mono l o1 g1 g' o' h2
    obtain ⟨R1, f1, c1⟩ := tries_go l o1 g1 g' o' h2 (by rw [d1]; exact hd)
      (fun k hk1 hk2 => hc k (by omega) hk2)
      (fun e he => let ⟨a, b, c⟩ := hE e (List.mem_cons_of_mem _ he)
        ⟨a, fun x hx => by have := b x hx; omega, by omega⟩)
      (fun e he e' he' => hD e (List.mem_cons_of_mem _ he) e' (List.mem_cons_of_mem _ he')) hP.of_cons
      regs t (fun e he => hv e (List.mem_cons_of_mem _ he))
    have frl : ∀ x, (x < g.re ∨ g'.re ≤ x) → (∀ e ∈ (r, n) :: l, ¬ NMem e.2 x) →
        SkaModel.read x R1 = SkaModel.read x regs := fun x hx hn =>
      f1 x (by rcases hx with h | h <;> omega) (fun e he => hn e (List.mem_cons_of_mem _ he))
    rcases c1 with ⟨pass, gl⟩ | gl
    · obtain ⟨hdn, hnlt, hrlt⟩ := hE (r, n) List.mem_cons_self
      obtain ⟨v, hrv⟩ := hv (r, n) List.mem_cons_self
      have hrv1 : SkaModel.read r R1 = some v := by
        rw [f1 r (Or.inl (by omega)) (fun e he => hD e (List.mem_cons_of_mem _ he) (r, n) List.mem_cons_self)]
        exact hrv
      obtain ⟨R2, f2, c2⟩ := monoTry_goW (lib := lib) (O := O) (c := c) (gul := gul) (st := st) n r o g g1 o1 h1' hd
        (fun k hk1 hk2 => by rw [hc k hk1 (by omega), k2 k hk2]) hdn hnlt hrlt
        (hD (r, n) List.mem_cons_self (r, n) List.mem_cons_self) R1 t v hrv1
      have fr : ∀ x, (x < g.re ∨ g'.re ≤ x) → (∀ e ∈ (r, n) :: l, ¬ NMem e.2 x) →
          SkaModel.read x R2 = SkaModel.read x regs := fun x hx hn => by
        rw [f2 x (by rcases hx with h | h <;> omega) (hn (r, n) List.mem_cons_self), frl x hx hn]
      rcases c2 with ⟨hf, hh, g2⟩ | ⟨hnf, g2⟩
      · refine ⟨R2, fr, Or.inl ⟨fun e he v' hv' => ?_, by rw [gl, g2]⟩⟩
        rcases List.mem_cons.mp he with rfl | he
        · rw [hrv] at hv'; cases hv'; exact ⟨hf, hh⟩
        · obtain ⟨p1, p2⟩ := pass e he v' hv'
          refine ⟨p1, holdsN_frame e.2 p2 fun x hx => f2 x (Or.inl ?_) fun hn => List.rel_of_pairwise_cons hP he x hn hx⟩
          have := (hE e (List.mem_cons_of_mem _ he)).2.1 x hx
          omega
      · exact ⟨R2, fr, Or.inr ⟨⟨(r, n), List.mem_cons_self, v, hrv, hnf⟩, by rw [gl, g2]⟩⟩
    · obtain ⟨⟨e, he, v, hv1, hnf⟩, gl⟩ := gl
      exact ⟨R1, frl, Or.inr ⟨⟨e, List.mem_cons_of_mem _ he, v, hv1, hnf⟩, gl⟩⟩

end Tries

/-! ## The run of `+coerce-soft`'s blocks at a fall, and F1 from the entry (step (d) as a premise) -/

section Fall
variable {Map : Type → Type} [HoonMap Map] {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map}
  {gul : Noun} {st : σ}

/-- `+soft-cons` only allocates registers. -/
theorem softConsM_frame : ∀ (nd : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen Map) (p : List Pole × Nat),
    softConsM [] nd axe k g = some (p, g') → ∃ m, g' = { g with re := m }
  | Need.none, axe, k, g, g', p, h => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨r, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    cases k with
    | void => simp [crashM] at h
    | mk _ _ =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨g.re + 1, h.2.symm⟩
  | Need.this _, axe, k, g, g', p, h => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨g.re, h.2.symm⟩
  | Need.both _ _ _, axe, k, g, g', p, h => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨g.re, h.2.symm⟩
  | Need.pair a b, axe, k, g, g', p, h => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨_, g1, h1, h⟩ := bind_some h
    obtain ⟨_, g2, h2, h⟩ := bind_some h
    obtain ⟨r, g3, h3, h⟩ := bind_some h
    rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨m1, rfl⟩ := softConsM_frame a _ _ g g1 _ h1
    obtain ⟨m2, rfl⟩ := softConsM_frame b _ _ _ g2 _ h2
    exact ⟨m2 + 1, h.2.symm⟩

/-- A subject the need fits is split by the need without its registers. -/
theorem split_of_fits : ∀ (ned : Need) (x : Noun), Comp.Fits ned x → (SkaModel.split (needToOrd ned) x).isSome
  | Need.none, _, _ => rfl
  | Need.this _, _, _ => rfl
  | Need.pair p q, Noun.cell h t, f => by
    have e1 := split_of_fits p h f.1
    have e2 := split_of_fits q t f.2
    simp only [needToOrd, SkaModel.split]
    cases a : SkaModel.split (needToOrd p) h <;> cases b : SkaModel.split (needToOrd q) t <;> simp_all
  | Need.both _ p q, Noun.cell h t, f => by
    have e1 := split_of_fits p h f.1
    have e2 := split_of_fits q t f.2
    simp only [needToOrd, SkaModel.split]
    cases a : SkaModel.split (needToOrd p) h <;> cases b : SkaModel.split (needToOrd q) t <;> simp_all
  | Need.pair _ _, Noun.atom _, f => f.elim
  | Need.both _ _ _, Noun.atom _, f => f.elim

/-- **The blocks of `+coerce-soft`** (at a fall, and track S11 at a pass): from registers that hold `x`
as the entry need `nd` asks, the run from the first block (in a program that holds the blocks
`+coerce-soft` emitted) is, where the code's need `ned` does not fit `x`, the oracle's call of the bell
by subject on `rebuild (needToOrd nd) b.less x`; where it fits, the run from the code's entry `o` on
registers that hold `x` as `ned` asks and keep every other register below the start's `re`. -/
theorem coerceSoftM_go {b : Bell} {rin : Option Noun} {np : NeedOrd} {ned nd : Need} {o first : Nat}
    {g g' : Comp.Gen Map} (h : coerceSoftM b rin np ned o g = some ((nd, first), g')) (hd : g.drop = false)
    (dn : NDist ned) (hl : ∀ y, NMem ned y → y < g.re)
    (hc : ∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get c.blocks k = HoonMap.get g'.blocks k)
    {R : Map (Option Noun)} {x : Noun} (hx : HoldsN nd R x) (t : Trace) :
    (¬ Comp.Fits ned x →
      goJ lib O c gul st R t (jmp0 first) = O.call st b true [rebuild (needToOrd nd) b.less x] t gul) ∧
    (Comp.Fits ned x → ∃ R' : Map (Option Noun), HoldsN ned R' x ∧
      (∀ y, y < g.re → ¬ NMem ned y → SkaModel.read y R' = SkaModel.read y R) ∧
      goJ lib O c gul st R t (jmp0 first) = goJ lib O c gul st R' t (jmp0 o)) ∧
    (∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) := by
  unfold coerceSoftM at h
  obtain ⟨⟨nd1, req⟩, g1, h1, h⟩ := bind_some h
  obtain ⟨k, rfl, l1, new, rq, W⟩ := coerceSoftW_spec np ned [] g g1 nd1 req h1 dn hl
  rw [List.append_nil] at rq; subst rq
  obtain ⟨g0, g1', hget, h⟩ := bind_some h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Option.some.injEq,
    Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  split at h
  · rename_i hn
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rcases hn with hn | hn
    · subst hn
      exact ⟨fun hf => by obtain ⟨e, he, _⟩ := (W.holds R x hx).2 hf; simp at he,
        fun hf => ⟨R, W.pass R R x hx hf (fun _ _ _ => rfl) (fun e he => by simp at he), fun _ _ _ => rfl, rfl⟩,
        fun _ _ => rfl⟩
    · simp only at hn; rw [hd] at hn; cases hn
  obtain ⟨⟨kon, rub⟩, g2, h2, h⟩ := bind_some h
  obtain ⟨fail, g3, h3, h⟩ := bind_some h
  rw [emit_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨first', g4, h4, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨ha, hb⟩ := W.holds R x hx
  obtain ⟨m, e2⟩ := softConsM_frame _ 1 b.less _ g2 _ h2
  subst e2
  have hlt : ∀ y, NMem nd1 y → y < k := fun y hy => by
    rcases W.regs y hy with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
  obtain ⟨l2, _, _⟩ := softConsM_run (lib := lib) (O := O) (c := c) (gul := gul) (st := st) (t := t)
    nd1 1 b.less _ _ kon rub h2 hlt
  try simp only at l2
  obtain ⟨d4, r4, b4, k4⟩ := tries_mono req _ _ _ _ h4
  simp only [emitted_drop, emitted_bo, emitted_re] at d4 r4 b4
  obtain ⟨R', fr, c4⟩ := tries_go (lib := lib) (O := O) (c := c) (gul := gul) (st := st) req _ _ _ _ h4
    (by simp only [emitted_drop]; exact hd) (fun k' h1 h2 => hc k' (by simp only [emitted_bo] at h1; omega) h2)
    (fun e he => by
      obtain ⟨d, s, _, e2, _⟩ := W.tries e he
      exact ⟨d, fun y hy => by have := hl y (s y hy); simp only [emitted_re]; omega, by simp only [emitted_re]; omega⟩)
    (fun e he e' he' hm => by
      obtain ⟨_, s, _, _, _⟩ := W.tries e he
      obtain ⟨_, _, e1, _, _⟩ := W.tries e' he'
      have := hl _ (s _ hm); omega)
    W.disj R t ha
  refine ⟨fun hf => ?_, fun hf => ?_, fun k hk => ?_⟩
  rotate_left
  · rcases c4 with ⟨pass, gl⟩ | ⟨⟨e, he, v, hv, hnf⟩, _⟩
    · refine ⟨R', W.pass R R' x hx hf (fun y h1 h2 => ?_) (fun e he v hv => (pass e he v hv).2),
        fun y hy hn => ?_, gl⟩
      · exact fr y (Or.inl (by simp only [emitted_re]; have := hl y h1; omega))
          (fun e he => (W.tries e he).2.2.2.2 y h2)
      · exact fr y (Or.inl (by simp only [emitted_re]; omega)) (fun e he hm => hn ((W.tries e he).2.1 y hm))
    · exact absurd (W.fit R x hx hf e he v hv) hnf
  · rw [k4 k (by simp only [emitted_bo]; omega)]
    exact emitted_get_ne _ _ (by simp only []; omega)
  rcases c4 with ⟨pass, _⟩ | ⟨_, gl⟩
  · obtain ⟨e, he, v, hv, hnf⟩ := hb hf
    exact absurd (pass e he v hv).1 hnf
  rw [gl]
  have hblk : HoonMap.get c.blocks g.bo = some ⟨[], kon, jumpOpR b rin (some rub) []⟩ := by
    rw [hc g.bo (Nat.le_refl _) (by omega), k4 g.bo (by simp only [emitted_bo]; omega)]
    exact emitted_get_self _ _ hd
  have hx' : HoldsN nd1 R' x := holdsN_frame nd1 hx fun y hy => fr y (Or.inl (by
    have := hlt y hy; simp only [emitted_re]; omega)) fun e he => (W.tries e he).2.2.2.2 y hy
  rw [goJ_jmp0 _ _ _ _ hblk]
  exact failBlock_run h2 hlt b rin hx'

/-- **Step (d), the entry, as a premise** (kind C: a model of `+to-straight`'s entry on the map path):
entering the straight `c'` on the arguments `split` takes out of a subject `x` is the run from the
first block `first` of `+coerce-soft`, in a program that holds the blocks `+coerce-soft` emitted
(`[g.bo, g'.bo)`), from registers that hold `x` as the entry need `nd` asks. -/
def FallEntry (lib : Lib) (g g' : Comp.Gen Map) (nd : Need) (first : Nat) (c' : Straight Map) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (st : σ) (x : Noun) (args : List Noun) (t : Trace) (gul : Noun),
    SkaModel.split c'.need x = some args → ∃ (c : Straight Map) (R : Map (Option Noun)), HoldsN nd R x ∧
      (∀ k, HoonMap.get c.blocks k = (HoonMap.get g'.blocks k).map (unproxyBlob g'.cond)) ∧
      (∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get c.blocks k = HoonMap.get g'.blocks k) ∧
      execEntry lib O st c' args t gul = goJ lib O c gul st R t (jmp0 first)

/-- **F1 from the entry**: the straight that `+to-straight` makes of what `+coerce-soft` returns
(`c'`, need `needToOrd nd`) runs as `FallRun` says, given its entry (`FallEntry`). -/
theorem fallRun_of_entry {b : Bell} {rin : Option Noun} {np : NeedOrd} {ned nd : Need} {o first : Nat}
    {g g' : Comp.Gen Map} {c' : Straight Map} (h : coerceSoftM b rin np ned o g = some ((nd, first), g'))
    (hd : g.drop = false) (dn : NDist ned) (hl : ∀ y, NMem ned y → y < g.re)
    (hneed : c'.need = needToOrd nd) (E : FallEntry lib g g' nd first c') :
    FallRun lib b (needToOrd ned) c' := by
  intro x _ h0 args ha σ O st t gul
  obtain ⟨c, R, hR, -, hc, he⟩ := E σ O st x args t gul ha
  rw [he, hneed]
  exact (coerceSoftM_go h hd dn hl hc hR t).1 (fun f => by have := split_of_fits ned x f; rw [h0] at this; cases this)

end Fall

#check @softConsM_run
#check @execBlob_jumpOpR_some
#check @failBlock_run
#check @SoftW
#check @coerceSoftW_spec
#check @tries_mono
#check @tries_go
#check @softConsM_frame
#check @split_of_fits
#check @coerceSoftM_go
#check @FallEntry
#check @fallRun_of_entry
#print axioms fallRun_of_entry

end Glue
end SkaModel
end Formalization
