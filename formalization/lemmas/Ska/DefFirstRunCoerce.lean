import lemmas.Ska.DefFirstRun
import lemmas.Ska.RawInvFinishX
import lemmas.Ska.CoerceOKOf
import lemmas.Ska.RawStSixNext
import lemmas.Ska.RawInvOut
import lemmas.Ska.RawStFin
import lemmas.Ska.TotInvSoftReq
import lemmas.Ska.RawInvCLKUStepsS

/-!
# `DefFirst` through the soft `+coerce-lazy` (track O49c, the stage `coerce` of `DFStages`)

`+coerce-lazy` with soft calls (`coerceLazyLS`) walks the run's tree; at each entry `o` it takes the
input need apart for the entry's sure need (`sure-loop`).  At a plain block it puts ops in front of
`o` (`+kern-need`, the moves of a `%both`); at a soft block (a key of the soft map, the bond block of
`+soft-bond`) a `%this` of the input need, or the register of `.up` over a `%none`, becomes a
requirement `[src ned]` of the soft call (`+soft-ask`), which `+soft-emit` turns into ops at the
call's HEAD.  So the kill of a register of the entry's need moves from the key `o` to the head.

* `Ask`, `AskGrow`: a register asked at a key; the soft map grown by asks (heads kept).
* **`CoR`**: what a stretch of `+coerce-lazy` does (ops in front of blocks that read first only input
  registers and define each register the stretch must cover unless it is asked there, and only the
  registers it may define or fresh ones; the soft map grown by asks of such registers), `CoR.refl`,
  `CoR.trans`, `CoR.mono`.
* `coR_leaf` (`+soft-ask` or `+kern-need`), `coR_mov`, `coR_sureNoneS`, **`coR_sureLoopS`**,
  **`coR_coerceLazyS`**: one entry, plain or soft (the soft flag is the test `~(has by soft.gen) o`).
* **`coerceLazyLS_flat`**: the soft walk is `walkL` of the node step over the root and the entries
  (the soft form of `Comp.coerceLazyL_flat`); **`coR_coerceLazyLS`**: the walk, by `walkL_prepI`
  (`RawInvFinishX.lean`, track D's `coerceList_prepI` generalized over the state monad).
* `liveK_move`: a kill moved to the only block that jumps into its label.
* **`coerce_live`** and **`dfStages_coerce`**: the stage `coerce` (formerly a field of `DFStages`)
  from `DFCoEnd` (`DefFirstRun.lean`: the orphan form of the run's end and four state facts, OPEN,
  what `DFRunEnd` now asks).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Asks -/

/-- **`y` is asked at the key `k`**: a need of the `req` of the soft entry at `k` has it. -/
def Ask (m : Map SoftCall) (k y : Nat) : Prop :=
  ∃ c, HoonMap.get m k = some c ∧ ∃ q ∈ c.req, y ∈ flattenNeed q.2

/-- **`m'` is `m` grown by asks**: the same entries with the same heads, each `req` grown by needs
whose registers meet `Q` at the key. -/
def AskGrow (Q : Nat → Nat → Prop) (m m' : Map SoftCall) : Prop :=
  (∀ k c, HoonMap.get m k = some c → ∃ c', HoonMap.get m' k = some c' ∧ ∀ q ∈ c.req, q ∈ c'.req) ∧
  ∀ k c', HoonMap.get m' k = some c' → ∃ c, HoonMap.get m k = some c ∧ c'.head = c.head ∧
    ∀ q ∈ c'.req, q ∈ c.req ∨ ∀ y ∈ flattenNeed q.2, Q k y

theorem AskGrow.refl (Q : Nat → Nat → Prop) (m : Map SoftCall) : AskGrow Q m m :=
  ⟨fun _ c h => ⟨c, h, fun _ hq => hq⟩, fun _ c h => ⟨c, h, rfl, fun _ hq => Or.inl hq⟩⟩

theorem AskGrow.mono {Q Q' : Nat → Nat → Prop} (hQ : ∀ k y, Q k y → Q' k y) {m m' : Map SoftCall}
    (h : AskGrow Q m m') : AskGrow Q' m m' :=
  ⟨h.1, fun k c' hc' => by
    obtain ⟨c, hc, eh, hr⟩ := h.2 k c' hc'
    exact ⟨c, hc, eh, fun q hq => (hr q hq).imp id fun hy y hy' => hQ k y (hy y hy')⟩⟩

theorem AskGrow.trans {Q : Nat → Nat → Prop} {m1 m2 m3 : Map SoftCall} (a : AskGrow Q m1 m2)
    (b : AskGrow Q m2 m3) : AskGrow Q m1 m3 :=
  ⟨fun k c hc => by
    obtain ⟨c2, h2, r2⟩ := a.1 k c hc
    obtain ⟨c3, h3, r3⟩ := b.1 k c2 h2
    exact ⟨c3, h3, fun q hq => r3 q (r2 q hq)⟩,
   fun k c3 h3 => by
    obtain ⟨c2, h2, e2, r2⟩ := b.2 k c3 h3
    obtain ⟨c1, h1, e1, r1⟩ := a.2 k c2 h2
    refine ⟨c1, h1, e2.trans e1, fun q hq => ?_⟩
    rcases r2 q hq with hq | hq
    · exact r1 q hq
    · exact Or.inr hq⟩

theorem Ask.grow {Q : Nat → Nat → Prop} {m m' : Map SoftCall} (h : AskGrow Q m m') {k y : Nat}
    (ha : Ask m k y) : Ask m' k y := by
  obtain ⟨c, hc, q, hq, hy⟩ := ha
  obtain ⟨c', hc', hr⟩ := h.1 k c hc
  exact ⟨c', hc', q, hr q hq, hy⟩

/-- **`+soft-ask`** (not dropping) records `[r T]` at `o`: every register of `T` is asked there. -/
theorem softAsk_grow {o r : Nat} {T : Need} {s s' : GenSf Map} {u : Unit} (hd : s.g.drop = false)
    (h : (softAsk o r T : CMS Map Unit) s = some (u, s')) :
    s'.g = s.g ∧ AskGrow (fun k y => k = o ∧ NMem T y) s.soft s'.soft ∧ ∀ y, NMem T y → Ask s'.soft o y := by
  unfold softAsk at h
  rw [if_neg (by simp [hd])] at h
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  refine ⟨rfl, ⟨fun k c0 h0 => ?_, fun k c' h' => ?_⟩, fun y hy =>
    ⟨{ c with req := (r, T) :: c.req }, by simp [HoonMap.get_put], (r, T), List.mem_cons_self,
      (mem_flatten T y).mpr hy⟩⟩
  · by_cases e : k = o
    · subst e; rw [hc] at h0; cases h0
      exact ⟨{ c with req := (r, T) :: c.req }, by simp [HoonMap.get_put], fun q hq => List.mem_cons_of_mem _ hq⟩
    · exact ⟨c0, by simp [HoonMap.get_put, e, h0], fun q hq => hq⟩
  · by_cases e : k = o
    · subst e
      simp only [HoonMap.get_put, if_true, Option.some.injEq] at h'
      subst h'
      refine ⟨c, hc, rfl, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr fun y hy => ⟨rfl, (mem_flatten T y).mp hy⟩
      · exact Or.inl hq
    · simp only [HoonMap.get_put, if_neg e] at h'
      exact ⟨c', h', rfl, fun q hq => Or.inl hq⟩

/-! ## What a stretch of `+coerce-lazy` does -/

/-- **What a stretch of `+coerce-lazy` does** from `s` to `s'`: `cond` and `drop` kept, `re` grown,
the soft map grown by asks of registers meeting `D` at the key or fresh from `R`, and ops `P k` in
front of the blocks that read first only registers meeting `N`, define every register `C` asks for
at `k` unless it is asked there, and define only registers meeting `D` at `k` or fresh from `R`. -/
def CoR (N : Nat → Prop) (C D : Nat → Nat → Prop) (R : Nat) (s s' : GenSf Map) : Prop :=
  s'.g.cond = s.g.cond ∧ s'.g.drop = s.g.drop ∧ s.g.re ≤ s'.g.re ∧
  AskGrow (fun k y => D k y ∨ R ≤ y) s.soft s'.soft ∧
  ∃ P, Prep P s.g.blocks s'.g.blocks ∧ (∀ k y, OpsRF (P k) y → N y) ∧
    (∀ k y, C k y → y ∈ defsOf (P k) ∨ Ask s'.soft k y) ∧ (∀ k y, y ∈ defsOf (P k) → D k y ∨ R ≤ y)

theorem CoR.refl (N : Nat → Prop) (D : Nat → Nat → Prop) (R : Nat) (s : GenSf Map) :
    CoR N (fun _ _ => False) D R s s :=
  ⟨rfl, rfl, Nat.le_refl _, AskGrow.refl _ _, fun _ => [], prep_nil _, fun _ _ h => h.elim,
    fun _ _ h => h.elim, fun _ _ h => by simp [defsOf] at h⟩

theorem CoR.mono {N N' : Nat → Prop} {C C' D D' : Nat → Nat → Prop} {R R' : Nat} {s s' : GenSf Map}
    (h : CoR N C D R s s') (hN : ∀ y, N y → N' y) (hC : ∀ k y, C' k y → C k y)
    (hD : ∀ k y, D k y → D' k y ∨ R' ≤ y) (hR : R' ≤ R) : CoR N' C' D' R' s s' := by
  obtain ⟨c, d, l, a, P, pP, rP, cP, dP⟩ := h
  have hD' : ∀ k y, D k y ∨ R ≤ y → D' k y ∨ R' ≤ y := fun k y h =>
    h.elim (hD k y) fun h => Or.inr (Nat.le_trans hR h)
  exact ⟨c, d, l, a.mono hD', P, pP, fun k y h => hN y (rP k y h), fun k y h => cP k y (hC k y h),
    fun k y h => hD' k y (dP k y h)⟩

theorem CoR.trans {N : Nat → Prop} {C1 C2 D : Nat → Nat → Prop} {R : Nat} {s1 s2 s3 : GenSf Map}
    (a : CoR N C1 D R s1 s2) (b : CoR N C2 D R s2 s3) :
    CoR N (fun k y => C1 k y ∨ C2 k y) D R s1 s3 := by
  obtain ⟨c1, d1, l1, a1, P, pP, rP, cP, dP⟩ := a
  obtain ⟨c2, d2, l2, a2, Q, pQ, rQ, cQ, dQ⟩ := b
  refine ⟨c2.trans c1, d2.trans d1, Nat.le_trans l1 l2, a1.trans a2, _, prep_trans pP pQ, fun k y h => ?_,
    fun k y h => ?_, fun k y h => ?_⟩
  · rcases opsRF_append.mp h with h | ⟨-, h⟩
    · exact rQ k y h
    · exact rP k y h
  · rw [defsOf_append, List.mem_append]
    rcases h with h | h
    · rcases cP k y h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (h.grow a2)
    · rcases cQ k y h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  · rw [defsOf_append, List.mem_append] at h
    rcases h with h | h
    · exact dQ k y h
    · exact dP k y h

/-- Two stretches at the block `o`, one after the other, for the parts `A` and `B` of `T`. -/
theorem CoR.seq {N : Nat → Prop} {o : Nat} {A B T : Nat → Prop} {s1 s2 s3 : GenSf Map}
    (a : CoR N (fun k y => k = o ∧ A y) (fun k y => k = o ∧ A y) s1.g.re s1 s2)
    (b : CoR N (fun k y => k = o ∧ B y) (fun k y => k = o ∧ B y) s2.g.re s2 s3)
    (hA : ∀ y, A y → T y) (hB : ∀ y, B y → T y) (hT : ∀ y, T y → A y ∨ B y) :
    CoR N (fun k y => k = o ∧ T y) (fun k y => k = o ∧ T y) s1.g.re s1 s3 :=
  ((a.mono (fun _ h => h) (fun _ _ h => h) (fun k y h => Or.inl ⟨h.1, hA y h.2⟩) (Nat.le_refl _)).trans
    (b.mono (fun _ h => h) (fun _ _ h => h) (fun k y h => Or.inl ⟨h.1, hB y h.2⟩) a.2.2.1)).mono (fun _ h => h)
    (fun k y h => (hT y h.2).imp (fun h' => ⟨h.1, h'⟩) (fun h' => ⟨h.1, h'⟩)) (fun _ _ h => Or.inl h)
    (Nat.le_refl _)

/-- A stretch from a state with the same `Gen` but for a larger `re`, and the same soft map. -/
theorem CoR.from {N : Nat → Prop} {C D : Nat → Nat → Prop} {R : Nat} {s s2 s' : GenSf Map}
    (h : CoR N C D R s2 s') (hc : s2.g.cond = s.g.cond) (hd : s2.g.drop = s.g.drop)
    (hb : s2.g.blocks = s.g.blocks) (hs : s2.soft = s.soft) (hr : s.g.re ≤ s2.g.re) : CoR N C D R s s' := by
  obtain ⟨c, d, l, a, P, pP, rP, cP, dP⟩ := h
  exact ⟨c.trans hc, d.trans hd, Nat.le_trans hr l, hs ▸ a, P, hb ▸ pP, rP, cP, dP⟩

theorem cms_bind_some {α β : Type} {x : CMS Map α} {f : α → CMS Map β} {s : GenSf Map} {r : β × GenSf Map}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s', h1, h2⟩

theorem liftS_crashM_none {α : Type} {s : GenSf Map} {x : α × GenSf Map} :
    (liftS (crashM : CM Map α) : CMS Map α) s ≠ some x := by
  simp [liftS, crashM]

/-! ## One entry: `sure-loop` with the soft flag -/

/-- **A leaf of `sure-loop`**: at a soft block `+soft-ask` of `[r T]`, else `+kern-need` from `r`
into `T` and `+add-ops`. -/
theorem coR_leaf {N : Nat → Prop} {T : Need} {r o : Nat} {s s' : GenSf Map} {u : Unit} (hd : s.g.drop = false)
    (dT : Distinct T) (nT : NB s.g.re T) (hr : r < s.g.re) (hrT : ¬ NMem T r) (hrN : N r)
    (hs : (withSoft fun sf => if sf o then softAsk o r T else
      liftS (do let ops ← kernNeed r T; addOps o ops) : CMS Map Unit) s = some (u, s')) :
    CoR N (fun k y => k = o ∧ NMem T y) (fun k y => k = o ∧ NMem T y) s.g.re s s' := by
  simp only [withSoft] at hs
  split at hs
  · obtain ⟨eg, ag, ak⟩ := softAsk_grow hd hs
    refine ⟨by rw [eg], by rw [eg], by rw [eg]; exact Nat.le_refl _, ag.mono fun k y h => Or.inl h,
      fun _ => [], by rw [eg]; exact prep_nil _, fun _ _ h => h.elim, fun k y h => Or.inr ?_,
      fun _ _ h => by simp [defsOf] at h⟩
    obtain ⟨rfl, hy⟩ := h
    exact ak y hy
  · obtain ⟨e1, e2⟩ := liftS_run hs
    obtain ⟨ops, g1, h1, h2⟩ := bind_some e1
    obtain ⟨A, eA, K⟩ := kernLoop_raw T r [] s.g g1 ops h1 hr hrT nT dT
    simp only [List.append_nil] at eA
    subst eA
    have hc1 : g1.cond = s.g.cond := by rw [K.gen]
    have hd1 : g1.drop = s.g.drop := by rw [K.gen]
    have b1 : g1.blocks = s.g.blocks := by rw [K.gen]
    obtain ⟨b, hb, e3⟩ := addOps_spec h2 (hd1.trans hd)
    refine ⟨by rw [e3]; exact hc1, by rw [e3]; exact hd1, by rw [e3]; exact K.le, by rw [e2]; exact AskGrow.refl _ _,
      fun k => if k = o then ops else [], ?_, fun k y h => ?_, fun k y h => ?_, fun k y h => ?_⟩
    · rw [e3]
      show Prep _ s.g.blocks (HoonMap.put g1.blocks o (pre ops b))
      rw [← b1]; exact prep_put hb
    · dsimp only at h
      by_cases e : k = o
      · rw [if_pos e] at h; rw [K.rf y h]; exact hrN
      · rw [if_neg e] at h; exact h.elim
    · obtain ⟨rfl, hy⟩ := h
      exact Or.inl (by dsimp only; rw [if_pos rfl]; exact K.cov y hy)
    · dsimp only at h
      by_cases e : k = o
      · rw [if_pos e] at h
        rcases K.defs y h with h | h
        · exact Or.inl ⟨e, h⟩
        · exact Or.inr h.1
      · rw [if_neg e] at h; simp [defsOf] at h

/-- **One move `r -> d`** in front of `o` (the `%both` of the input need, plain or soft block). -/
theorem coR_mov {N : Nat → Prop} {r d o : Nat} {s s' : GenSf Map} {u : Unit} (hd : s.g.drop = false)
    (hrN : N r) (hs : (liftS (addOps o [Pole.mov r d]) : CMS Map Unit) s = some (u, s')) :
    CoR N (fun k y => k = o ∧ NMem (Need.this d) y) (fun k y => k = o ∧ NMem (Need.this d) y) s.g.re s s' := by
  obtain ⟨e1, e2⟩ := liftS_run hs
  obtain ⟨b, hb, e3⟩ := addOps_spec e1 hd
  refine ⟨by rw [e3], by rw [e3], by rw [e3]; exact Nat.le_refl _, by rw [e2]; exact AskGrow.refl _ _,
    fun k => if k = o then [Pole.mov r d] else [], by rw [e3]; exact prep_put hb, fun k y h => ?_,
    fun k y h => ?_, fun k y h => ?_⟩
  · dsimp only at h
    by_cases e : k = o
    · rw [if_pos e] at h
      rcases opsRF_mov_cons h with h | ⟨-, h⟩
      · rw [h]; exact hrN
      · exact h.elim
    · rw [if_neg e] at h; exact h.elim
  · obtain ⟨rfl, hy⟩ := h
    simp only [NMem] at hy
    exact Or.inl (by simp [defsOf_mov, hy])
  · dsimp only at h
    by_cases e : k = o
    · rw [if_pos e] at h; simp [defsOf_mov] at h; exact Or.inl ⟨e, h⟩
    · rw [if_neg e] at h; simp [defsOf] at h

theorem coR_none (N : Nat → Prop) (o : Nat) (s : GenSf Map) :
    CoR N (fun k y => k = o ∧ NMem Need.none y) (fun k y => k = o ∧ NMem Need.none y) s.g.re s s :=
  (CoR.refl N _ _ s).mono (fun _ h => h) (fun _ _ h => h.2.elim) (fun _ _ h => Or.inl h) (Nat.le_refl _)

/-- **`sure-loop` on a `%none` of the input need.** -/
theorem coR_sureNoneS {N : Nat → Prop} {o : Nat} (up : Option (Nat × Nat)) (tgt : Need) {s s' : GenSf Map}
    {u : Unit} (hd : s.g.drop = false) (dt : Distinct tgt) (nt : NB s.g.re tgt)
    (hu : ∀ r a, up = some (r, a) → N r ∧ r < s.g.re ∧ ¬ NMem tgt r)
    (hs : (sureNoneS o up tgt : CMS Map Unit) s = some (u, s')) :
    CoR N (fun k y => k = o ∧ NMem tgt y) (fun k y => k = o ∧ NMem tgt y) s.g.re s s' := by
  unfold sureNoneS at hs
  by_cases e : tgt = Need.none
  · rw [if_pos e] at hs
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    subst e
    exact coR_none N o s
  rw [if_neg e] at hs
  match up, hu, hs with
  | Option.none, _, hs => exact absurd hs liftS_crashM_none
  | some (r, a), hu, hs =>
    obtain ⟨hrN, hr, hrt⟩ := hu r a rfl
    exact (coR_leaf hd (distinct_fromPath tgt dt a) (fun y hy => nt y (nmem_fromPath tgt a y hy)) hr
      (fun e => hrt (nmem_fromPath tgt a r e)) hrN hs).mono (fun _ h => h)
      (fun k y h => ⟨h.1, nmem_fromPath_of tgt a y h.2⟩) (fun k y h => Or.inl ⟨h.1, nmem_fromPath tgt a y h.2⟩)
      (Nat.le_refl _)

/-- **`sure-loop` with the soft flag** from `ned`, `.up` = `up`, into `tgt`: plain at a block that is
no soft key (track D's `raw_sureLoopP` without `SIP`), with `+soft-ask` at the leaves of a soft one. -/
theorem coR_sureLoopS {N : Nat → Prop} {o : Nat} : ∀ (up : Option (Nat × Nat)) (ned tgt : Need)
    (s s' : GenSf Map) (u : Unit), s.g.drop = false → Distinct tgt → NB s.g.re tgt → NB s.g.re ned →
    (∀ y, NMem ned y → ¬ NMem tgt y) → (∀ y, NMem ned y → N y) →
    (∀ r a, up = some (r, a) → N r ∧ r < s.g.re ∧ ¬ NMem tgt r) →
    (sureLoopS o up ned tgt : CMS Map Unit) s = some (u, s') →
    CoR N (fun k y => k = o ∧ NMem tgt y) (fun k y => k = o ∧ NMem tgt y) s.g.re s s' := by
  intro up ned
  induction ned generalizing up with
  | none =>
    intro tgt s s' u hd dt nt _ _ _ hu hs
    simp only [sureLoopS] at hs
    exact coR_sureNoneS up tgt hd dt nt hu hs
  | this r =>
    intro tgt s s' u hd dt nt nn ap sN _ hs
    simp only [sureLoopS] at hs
    exact coR_leaf hd dt nt (nn r rfl) (fun e => ap r rfl e) (sN r rfl) hs
  | pair p q ihp ihq =>
    intro tgt s s' u hd dt nt nn ap sN hu hs
    have hu' : ∀ i r a, upDown up i = some (r, a) → N r ∧ r < s.g.re ∧ ¬ NMem tgt r := fun i r a e => by
      obtain ⟨a', e'⟩ := upDown_reg e; exact hu r a' e'
    cases tgt with
    | none =>
      simp only [sureLoopS, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact coR_none N o s
    | pair tp tq =>
      simp only [sureLoopS] at hs
      obtain ⟨u1, s1, h1, hs⟩ := cms_bind_some hs
      obtain ⟨dp, dq, apq⟩ := dt
      have R1 := ihp (upDown up 2) tp s s1 u1 hd dp (fun y hy => nt y (Or.inl hy)) (fun y hy => nn y (Or.inl hy))
        (fun y hy e => ap y (Or.inl hy) (Or.inl e)) (fun y hy => sN y (Or.inl hy))
        (fun r a e => let ⟨a1, a2, a3⟩ := hu' 2 r a e; ⟨a1, a2, fun h => a3 (Or.inl h)⟩) h1
      have l1 := R1.2.2.1
      have R2 := ihq (upDown up 3) tq s1 s' u (R1.2.1.trans hd) dq
        (fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr hy)) l1)
        (fun y hy => Nat.lt_of_lt_of_le (nn y (Or.inr hy)) l1) (fun y hy e => ap y (Or.inr hy) (Or.inr e))
        (fun y hy => sN y (Or.inr hy))
        (fun r a e => let ⟨a1, a2, a3⟩ := hu' 3 r a e; ⟨a1, Nat.lt_of_lt_of_le a2 l1, fun h => a3 (Or.inr h)⟩) hs
      exact R1.seq R2 (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h)
    | this d =>
      simp only [sureLoopS] at hs
      exact coR_sureNoneS up _ hd dt nt hu hs
    | both d th tt =>
      simp only [sureLoopS] at hs
      exact coR_sureNoneS up _ hd dt nt hu hs
  | both r hh tt ihh iht =>
    intro tgt s s' u hd dt nt nn ap sN _ hs
    have hr := nn r (Or.inl rfl)
    have rN := sN r (Or.inl rfl)
    cases tgt with
    | none =>
      simp only [sureLoopS, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact coR_none N o s
    | this d =>
      simp only [sureLoopS] at hs
      by_cases e : r = d
      · rw [if_pos e] at hs; exact absurd hs liftS_crashM_none
      rw [if_neg e] at hs
      exact coR_mov hd rN hs
    | pair tp tq =>
      simp only [sureLoopS] at hs
      obtain ⟨u1, s1, h1, hs⟩ := cms_bind_some hs
      obtain ⟨dp, dq, apq⟩ := dt
      have R1 := ihh (some (r, 2)) tp s s1 u1 hd dp (fun y hy => nt y (Or.inl hy))
        (fun y hy => nn y (Or.inr (Or.inl hy))) (fun y hy e => ap y (Or.inr (Or.inl hy)) (Or.inl e))
        (fun y hy => sN y (Or.inr (Or.inl hy)))
        (fun r' a e => by cases e; exact ⟨rN, hr, fun h => ap r (Or.inl rfl) (Or.inl h)⟩) h1
      have l1 := R1.2.2.1
      have R2 := iht (some (r, 3)) tq s1 s' u (R1.2.1.trans hd) dq
        (fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr hy)) l1)
        (fun y hy => Nat.lt_of_lt_of_le (nn y (Or.inr (Or.inr hy))) l1)
        (fun y hy e => ap y (Or.inr (Or.inr hy)) (Or.inr e)) (fun y hy => sN y (Or.inr (Or.inr hy)))
        (fun r' a e => by cases e; exact ⟨rN, by omega, fun h => ap r (Or.inl rfl) (Or.inr h)⟩) hs
      exact R1.seq R2 (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h)
    | both d th tt' =>
      simp only [sureLoopS] at hs
      by_cases e : r = d
      · rw [if_pos e] at hs; exact absurd hs liftS_crashM_none
      rw [if_neg e] at hs
      obtain ⟨u0, s0, h0, hs⟩ := cms_bind_some hs
      obtain ⟨dth, dtt, aptt, ndh, ndt⟩ := dt
      have R0 := coR_mov (N := N) hd rN h0
      have l0 := R0.2.2.1
      obtain ⟨u1, s1, h1, hs⟩ := cms_bind_some hs
      have d0 : s0.g.drop = false := R0.2.1.trans hd
      have R1 := ihh (some (r, 2)) th s0 s1 u1 d0 dth
        (fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr (Or.inl hy))) l0)
        (fun y hy => Nat.lt_of_lt_of_le (nn y (Or.inr (Or.inl hy))) l0)
        (fun y hy e' => ap y (Or.inr (Or.inl hy)) (Or.inr (Or.inl e')))
        (fun y hy => sN y (Or.inr (Or.inl hy)))
        (fun r' a e => by cases e; exact ⟨rN, by omega, fun h => ap r (Or.inl rfl) (Or.inr (Or.inl h))⟩) h1
      have l1 := R1.2.2.1
      have R2 := iht (some (r, 3)) tt' s1 s' u (R1.2.1.trans d0) dtt
        (fun y hy => by have := nt y (Or.inr (Or.inr hy)); omega)
        (fun y hy => by have := nn y (Or.inr (Or.inr hy)); omega)
        (fun y hy e' => ap y (Or.inr (Or.inr hy)) (Or.inr (Or.inr e')))
        (fun y hy => sN y (Or.inr (Or.inr hy)))
        (fun r' a e => by cases e; exact ⟨rN, by omega, fun h => ap r (Or.inl rfl) (Or.inr (Or.inr h))⟩) hs
      exact R0.seq (R1.seq R2 (T := fun y => NMem th y ∨ NMem tt' y) (fun _ => Or.inl) (fun _ => Or.inr)
        (fun _ h => h)) (fun _ h => Or.inl h) (fun _ h => Or.inr h) (fun _ h => h)

/-- **`+coerce-lazy` at one entry with the soft flag**: ops in front of `o` that read first only
input registers and define every register of the sure need not asked at `o`, and only those or
fresh ones; the asks have registers of the need or fresh ones. -/
theorem coR_coerceLazyS {S : Type} [HoonSet S] {ned : Need} {o : Nat} {laz : Sure S} {less : Cape}
    {s s' : GenSf Map} {u : Unit} (hd : s.g.drop = false) (nn : NB s.g.re ned) (dl : Distinct laz.ned)
    (nl : NB s.g.re laz.ned) (ap : ∀ y, NMem ned y → ¬ NMem laz.ned y)
    (hc : (coerceLazyS ned o laz less : CMS Map Unit) s = some (u, s')) :
    CoR (NMem ned) (fun k y => k = o ∧ NMem laz.ned y) (fun k y => k = o ∧ NMem laz.ned y) s.g.re s s' := by
  unfold coerceLazyS at hc
  obtain ⟨lok, s1, hl, hc⟩ := cms_bind_some hc
  obtain ⟨tgt, s2, ht, hc⟩ := cms_bind_some hc
  obtain ⟨hl1, hl2⟩ := liftS_run hl
  obtain ⟨lk, -, el⟩ := Option.map_eq_some_iff.mp hl1
  simp only [Prod.mk.injEq] at el
  obtain ⟨-, e1⟩ := el
  obtain ⟨ht1, ht2⟩ := liftS_run ht
  rw [← e1] at ht1
  have L := sureRequireLook_spec ht1
  obtain ⟨k2, e2⟩ := L.gen
  have l2 := L.le
  have mT : ∀ y, NMem tgt y → NMem laz.ned y ∨ (s.g.re ≤ y ∧ y < s2.g.re) := L.mem
  have hd2 : s2.g.drop = false := by rw [e2]; exact hd
  have R := coR_sureLoopS (N := NMem ned) Option.none ned tgt s2 s' u hd2 (L.dist dl nl)
    (fun y hy => by rcases mT y hy with e | e
                    · have := nl y e; omega
                    · exact e.2)
    (fun y hy => by have := nn y hy; omega)
    (fun y hy ht' => by
      rcases mT y ht' with e | e
      · exact ap y hy e
      · have := nn y hy; omega) (fun _ h => h) (fun _ _ e => by cases e) hc
  refine (R.from (by rw [e2]) (by rw [e2]) (by rw [e2]) (ht2.trans hl2) l2).mono (fun _ h => h)
    (fun k y h => ⟨h.1, sureRequireLook_keeps ht1 h.2⟩) (fun k y h => ?_) l2
  rcases mT y h.2 with e | e
  · exact Or.inl ⟨h.1, e⟩
  · exact Or.inr e.1

/-! ## The walk over the tree -/

section Walk

variable {S : Type} [HoonSet S] [HoonMapKeys Map]

theorem walkL_append {σ : Type} (f : Nat → Lazy S → StateT σ Option Unit) : ∀ (a b : List (Nat × Lazy S)),
    walkL f (a ++ b) = (do walkL f a; walkL f b)
  | [], b => by simp [walkL]
  | (o, l) :: rest, b => by
    simp only [List.cons_append, walkL, bind_assoc]
    rw [walkL_append f rest b]

mutual
/-- **The soft `+coerce-lazy` is the node step at the root, then at every entry** (the soft form of
`Comp.coerceLazyL_flat`). -/
theorem coerceLazyLS_flat (ned : Need) (less : Cape) : ∀ (o : Nat) (l : Lazy S),
    (coerceLazyLS ned less o l : CMS Map Unit) =
      walkL (fun o l => coerceLazyS ned o l.sure less) ((o, l) :: entries l)
  | o, mk s f b => by
    unfold coerceLazyLS
    simp only [walkL, sure_mk, entries]
    congr 1
    funext u
    split
    · rename_i hfb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      simp [bondEntries, forkEntries, walkL]
    · rw [coerceBondsS_flat ned less b, coerceForksS_flat ned less f, walkL_append]

theorem coerceBondsS_flat (ned : Need) (less : Cape) : ∀ (b : List (Nat × Lazy S)),
    (coerceBondsS ned less b : CMS Map Unit) = walkL (fun o l => coerceLazyS ned o l.sure less) (bondEntries b)
  | [] => by simp [coerceBondsS, bondEntries, walkL]
  | (o, l) :: rest => by
    unfold coerceBondsS
    simp only [bondEntries]
    rw [coerceLazyLS_flat ned less o l, coerceBondsS_flat ned less rest, walkL_append]

theorem coerceForksS_flat (ned : Need) (less : Cape) : ∀ (f : List (ForkE S)),
    (coerceForksS ned less f : CMS Map Unit) = walkL (fun o l => coerceLazyS ned o l.sure less) (forkEntries f)
  | [] => by simp [coerceForksS, forkEntries, walkL]
  | ((oy, y), (on, n)) :: rest => by
    unfold coerceForksS
    rw [coerceLazyLS_flat ned less oy y, coerceLazyLS_flat ned less on n, coerceForksS_flat ned less rest]
    simp only [forkEntries, List.append_assoc, walkL_append]
end

/-- The kills of a list of entries: each first defines the registers of its sure need (`lazK o laz`
is `EntK ((o, laz) :: entries laz)`). -/
def EntK (es : List (Nat × Lazy S)) (k y : Nat) : Prop := ∃ e ∈ es, e.1 = k ∧ NMem e.2.sure.ned y

/-- **The soft `+coerce-lazy` over the tree** (`walkL_prepI` at `CoR`): the input need's registers in
`[R1, re)`, the tree's needs distinct and below `R1`. -/
theorem coR_coerceLazyLS {ned : Need} {less : Cape} {o : Nat} {laz : Lazy S} {R1 : Nat} {s s' : GenSf Map}
    {u : Unit} (hd : s.g.drop = false) (hR : R1 ≤ s.g.re) (hn : ∀ y, NMem ned y → R1 ≤ y ∧ y < s.g.re)
    (hl : ∀ e ∈ (o, laz) :: entries laz, Distinct e.2.sure.ned ∧ NB R1 e.2.sure.ned)
    (h : (coerceLazyLS ned less o laz : CMS Map Unit) s = some (u, s')) :
    CoR (NMem ned) (EntK ((o, laz) :: entries laz)) (EntK ((o, laz) :: entries laz)) s.g.re s s' := by
  rw [coerceLazyLS_flat] at h
  cases u
  let es := (o, laz) :: entries laz
  refine (walkL_prepI (St := fun st st' o l => CoR (NMem ned) (fun k y => k = o ∧ NMem l.sure.ned y) (EntK es)
      s.g.re st st') (Mn := fun st st' rest => CoR (NMem ned) (EntK rest) (EntK es) s.g.re st st')
    (fun st => (CoR.refl _ _ _ st).mono (fun _ h => h) (fun k y h => by obtain ⟨e, he, -⟩ := h; cases he)
      (fun _ _ h => Or.inl h) (Nat.le_refl _))
    (fun s1 s2 s3 o l rest a b => (a.trans b).mono (fun _ h => h) (fun k y h => by
        obtain ⟨e, he, ek, hy⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inl ⟨ek.symm, hy⟩
        · exact Or.inr ⟨e, he, ek, hy⟩) (fun _ _ h => Or.inl h) (Nat.le_refl _))
    (fun rest st => st.g.drop = false ∧ s.g.re ≤ st.g.re ∧ ∀ e ∈ rest, e ∈ es)
    (fun o l rest st st' u hI hs => ?_) es s s' ⟨hd, Nat.le_refl _, fun _ h => h⟩ h).2
  obtain ⟨d0, r0, m0⟩ := hI
  have me := m0 (o, l) List.mem_cons_self
  obtain ⟨dl, nl⟩ := hl _ me
  have R := coR_coerceLazyS (less := less) d0 (fun y hy => by have := hn y hy; omega) dl
    (fun y hy => by have := nl y hy; omega) (fun y hy e => by have := hn y hy; have := nl y e; omega) hs
  refine ⟨⟨R.2.1.trans d0, Nat.le_trans r0 R.2.2.1, fun e he => m0 e (List.mem_cons_of_mem _ he)⟩,
    R.mono (fun _ h => h) (fun _ _ h => h) (fun k y h => Or.inl ⟨(o, l), me, h.1.symm, h.2⟩) r0⟩

end Walk

/-! ## A kill moved into the only block that jumps there -/

/-- **A kill moved to the predecessors**: when every kill of `K` is a kill of `K'` or one of `M`, and
every block that jumps to a label kills there (in `K'`) what `M` kills at the label, a register live
with `K'` at a label where `M` does not kill it is live with `K`. -/
theorem liveK_move {bl : Map Blob} {K K' M : Nat → Nat → Prop} (hK : ∀ x y, K x y → K' x y ∨ M x y)
    (hM : ∀ k b j y, HoonMap.get bl k = some b → j ∈ getJmps b.fin → M j.there y → K' k y)
    {k r : Nat} (h : LiveK bl K' k r) : ¬ M k r → LiveK bl K k r := by
  induction h with
  | here hb hr hk =>
    intro hm
    exact LiveK.here hb hr fun h => (hK _ _ h).elim hk hm
  | next hb hj _ hd hk ih =>
    intro hm
    exact LiveK.next hb hj (ih fun h => hk (hM _ _ _ _ hb hj h)) hd fun h => (hK _ _ h).elim hk hm

/-! ## The stage -/

section Stage

variable {S : Type} [HoonSet S] [HoonMapKeys Map] [MapKeys Map]

/-- The needs of the tree's nodes are distinct and below `R` when its registers are (`GXL`). -/
theorem gxl_entries {R : Nat} {o : Nat} {laz : Lazy S} (h : GXL R laz) :
    ∀ e ∈ (o, laz) :: entries laz, Distinct e.2.sure.ned ∧ NB R e.2.sure.ned := by
  obtain ⟨hn, hl⟩ := h
  unfold sarR at hn hl
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨distinct_of_nodup (List.nodup_append.mp hn).1, fun y hy => hl y
      (List.mem_append_left _ ((mem_flatten _ y).mpr hy))⟩
  · have hn2 := (List.nodup_append.mp hn).2.1
    unfold regsL at hn2
    refine ⟨distinct_of_nodup ((List.pairwise_flatMap.mp hn2).1 e he), fun y hy => hl y
      (List.mem_append_right _ ?_)⟩
    unfold regsL
    exact List.mem_flatMap.mpr ⟨e, he, (mem_flatten _ y).mpr hy⟩

/-- **The stage `coerce`** from the run's end: after `+need-ord-alloc-regs` and the soft
`+coerce-lazy`, every register live at the entry with the soft kills, in the blocks read modulo
`unproxy`, has no definition and is no req register.  A register the ops of `+coerce-lazy` read
first is an input register (fresh, so neither); any other is live at the run's end with the tree's
kills (each entry's need is defined by its ops, or asked at its soft key, whose head is the only
block that jumps there: `liveK_move`) and so an orphan, which no op of the stage defines or asks. -/
theorem coerce_live {ord : NeedOrd} {less : Cape} {nex : NextL S} {g1 : GenSf Map} {nedF : Need}
    {g2 : Comp.Gen Map} {u : Unit} {g3 : GenSf Map}
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3))
    (hd : g1.g.drop = false) (hx : GXL g1.g.re nex.laz) (hsq : SoftReqLt g1.g g1.soft) (E : DFCoEnd nex g1) :
    ∀ r, LiveK (unpM g3.g) (fun x y => y ∈ softV g3.soft x) nex.th.there r →
      ¬ Defd (unpM g3.g) r ∧ ∀ x, r ∉ softV g3.soft x := by
  obtain ⟨⟨k2, e2⟩, l2, -, mF⟩ := needOrdAllocRegs_spec ord g1.g g2 nedF h2
  subst e2
  have l2' : g1.g.re ≤ k2 := l2
  have hl := gxl_entries (o := nex.th.there) hx
  obtain ⟨ec, -, -, AG, P, pP, rP, cP, dP⟩ := coR_coerceLazyLS (s := ⟨{ g1.g with re := k2 }, g1.soft⟩)
    (R1 := g1.g.re) hd l2 (fun y hy => mF y hy) hl h3
  -- the renamed prologues
  have hu : unpM g3.g = mapVals (renBlob (unproxy g1.g.cond)) g3.g.blocks := by
    unfold unpM; rw [ec]
  have pU : Prep (fun k => (P k).map (renPole (unproxy g1.g.cond))) (unpM g1.g) (unpM g3.g) := by
    rw [hu]; exact prep_mapVals pP _
  have tree : ∀ k y, EntK ((nex.th.there, nex.laz) :: entries nex.laz) k y → y < g1.g.re ∧
      unproxy g1.g.cond y = y := fun k y h => by
    obtain ⟨e, he, ek, hy⟩ := h
    exact ⟨(hl e he).2 y hy, E.unp y (Or.inr ⟨k, e, he, ek, hy⟩)⟩
  -- what the stage defines (modulo `unproxy`) and asks
  have defs3 : ∀ y, Defd (unpM g3.g) y → Defd (unpM g1.g) y ∨
      ∃ k, EntK ((nex.th.there, nex.laz) :: entries nex.laz) k y ∨ k2 ≤ y := fun y d => by
    obtain ⟨k, b, hb, m⟩ := (defd_prep pU).mp d
    rcases m with m | m
    · exact Or.inl (defd_iff.mpr ⟨k, b, hb, m⟩)
    · rw [defsOf_ren] at m
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp m
      right; refine ⟨k, ?_⟩
      rcases dP k x hx' with h | h
      · rw [(tree k x h).2]; exact Or.inl h
      · have h' : k2 ≤ x := h
        rw [E.unp x (Or.inl (by omega))]; exact Or.inr h'
  have asks3 : ∀ y z, y ∈ softV g3.soft z → y ∈ softV g1.soft z ∨
      ∃ k, EntK ((nex.th.there, nex.laz) :: entries nex.laz) k y ∨ k2 ≤ y := fun y z hy => by
    obtain ⟨k, c, hc, hz, q, hq, hyq⟩ := softV_mem.mp hy
    obtain ⟨c1, hc1, eh, hr⟩ := AG.2 k c hc
    rcases hr q hq with hq1 | hq1
    · exact Or.inl (softV_mem.mpr ⟨k, c1, hc1, eh ▸ hz, q, hq1, hyq⟩)
    · exact Or.inr ⟨k, hq1 y hyq⟩
  have softLt : ∀ y z, y ∈ softV g1.soft z → y < g1.g.re := fun y z hy => by
    obtain ⟨k, c, hc, -, q, hq, hyq⟩ := softV_mem.mp hy
    exact (hsq k c hc q hq).2 y hyq
  intro r hl3
  rcases liveK_prepK pU (K := fun x y => y ∈ softV g3.soft x)
      (K' := fun x y => y ∈ defsOf ((P x).map (renPole (unproxy g1.g.cond)))) (fun _ _ h => h) hl3 with
    h | ⟨k, hk⟩
  · -- live at the run's end: an orphan
    have hmv : LiveK (unpM g1.g) (RunK nex g1.soft) nex.th.there r := by
      refine liveK_move (M := fun x y => ∃ c, HoonMap.get g1.soft x = some c ∧ y ∈ softV g3.soft c.head)
        (fun x y hk => ?_) (fun k b j y hb hj hm => ?_) h (fun ⟨c, hc, _⟩ => by rw [E.ent] at hc; cases hc)
      · rcases hk with hk | hk
        · rcases cP x y hk with hd' | ha
          · left; right
            rw [defsOf_ren, ← (tree x y hk).2]
            exact List.mem_map.mpr ⟨y, hd', rfl⟩
          · obtain ⟨c3, hc3, q, hq, hyq⟩ := ha
            obtain ⟨c1, hc1, eh, -⟩ := AG.2 x c3 hc3
            right
            exact ⟨c1, hc1, softV_mem.mpr ⟨x, c3, hc3, eh, q, hq, hyq⟩⟩
        · left; left
          obtain ⟨k, c1, hc1, hz, q, hq, hyq⟩ := softV_mem.mp hk
          obtain ⟨c3, hc3, hr⟩ := AG.1 k c1 hc1
          obtain ⟨c1', hc1', eh, -⟩ := AG.2 k c3 hc3
          rw [hc1] at hc1'; cases hc1'
          exact softV_mem.mpr ⟨k, c3, hc3, eh.trans hz, q, hr q hq, hyq⟩
      · obtain ⟨c, hc, hy⟩ := hm
        left
        rw [E.into k b j c hb hj hc]
        exact hy
    obtain ⟨hlt, hnd, hnk⟩ := E.orphan r hmv
    refine ⟨fun d => ?_, fun z hz => ?_⟩
    · rcases defs3 r d with d | ⟨k, d | d⟩
      · exact hnd d
      · exact hnk k (Or.inl d)
      · omega
    · rcases asks3 r z hz with d | ⟨k, d | d⟩
      · exact hnk z (Or.inr d)
      · exact hnk k (Or.inl d)
      · omega
  · -- read first by the stage's ops: an input register
    obtain ⟨x, rfl, hx'⟩ := opsRF_ren_back _ hk
    have hxF := mF x (rP k x hx')
    have hx2 : x < k2 := hxF.2
    rw [E.unp x (Or.inl hxF.1)]
    refine ⟨fun d => ?_, fun z hz => ?_⟩
    · rcases defs3 x d with d | ⟨k, d | d⟩
      · have := E.defLt x d; omega
      · have := (tree k x d).1; omega
      · omega
    · rcases asks3 x z hz with d | ⟨k, d | d⟩
      · have := softLt x z d; omega
      · have := (tree k x d).1; omega
      · omega

/-- **The stage `coerce` of `DFStages` is a theorem** given the run's end `DFCoEnd`: `drop`, `GXL` of
the tree and the req fact at the run's end are theorems (`runOK_runLCS2`, `gx_runLCS2`,
`softReqEnd_of`). -/
theorem dfStages_coerce {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Comp.Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3)) (E : DFCoEnd nex g1) :
    ∀ r, LiveK (unpM g3.g) (fun x y => y ∈ softV g3.soft x) nex.th.there r →
      ¬ Defd (unpM g3.g) r ∧ ∀ x, r ∉ softV g3.soft x := by
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  have G1 := (gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  exact coerce_live h2 h3 P.rg.drop G1 (softReqEnd_of env snd nm nex g1 h1) E

end Stage

#check @Ask
#check @AskGrow
#check @AskGrow.refl
#check @AskGrow.mono
#check @AskGrow.trans
#check @Ask.grow
#check @softAsk_grow
#check @CoR
#check @CoR.refl
#check @CoR.mono
#check @CoR.trans
#check @CoR.seq
#check @CoR.from
#check @cms_bind_some
#check @coR_leaf
#check @coR_mov
#check @coR_none
#check @coR_sureNoneS
#check @coR_sureLoopS
#check @coR_coerceLazyS
#check @walkL_append
#check @coerceLazyLS_flat
#check @EntK
#check @coR_coerceLazyLS
#check @liveK_move
#check @gxl_entries
#check @coerce_live
#check @dfStages_coerce

end Raw
end SkaModel
end Formalization
