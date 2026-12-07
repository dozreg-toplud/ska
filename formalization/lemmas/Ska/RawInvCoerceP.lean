import lemmas.Ska.RawInvGenP
import lemmas.Ska.RawInvKern
import lemmas.Ska.RawInvCut

/-!
# Raw `+comp` output: `+sure-loop` and `+coerce-lazy` from a state with `SIP`

README Gaps 14, track D, the class `FragX`.  Generated from the section
`+sure-loop` of `RawInvKern.lean` and from `raw_coerce` of `RawInvCut.lean`
by text substitution: `SI g` becomes `SIP X ρ lo g`, `si_addOps` and
`si_reg` their `SIP` forms (`sip_addOps`, `sip_reg`), and the names get a
`P` (`SureRP`, `sureRP_nil`, `sureRP_mov`, `sureRP_seq`, `raw_sureLoopP`,
**`raw_coerceP`**).  The state after a `%6` under `%next` has blocks that
hop up and a join with several parameters, so `SI` is false there, while
the proofs use only the fields that `SIP` keeps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]
variable {X : Map Blob → Prop} [XOK X] {ρ : Nat → Nat} {lo : Nat}

/-! ## `+sure-loop` over any state (track O49d)

One induction over the case structure of `+sure-loop` for the plain loop (`sureLoop`, with `SIP`,
`raw_sureLoopP`) and the soft one (`sureLoopS`, `coR_sureLoopS` of `DefFirstRunCoerce.lean`): the loop
`sureLoopG` takes the leaf (`+kern-need` into `+add-ops`, or `+soft-ask` at a soft block) and the move as
parameters, and `SureLoopOK` lists what each step must give. -/

/-- `sure-loop` at a `%none` part of the input need, over any state: nothing at a `%none` target, else
`leaf` from `.up`'s register into the target at `.up`'s axis. -/
def sureNoneG {σ : Type} (leaf : Nat → Need → StateT σ Option Unit) (up : Option (Nat × Nat)) (tgt : Need) :
    StateT σ Option Unit :=
  if tgt = Need.none then pure () else
  match up with
  | Option.none => fun _ => Option.none
  | some (r, a) => leaf r (fromPath tgt a)

/-- **`sure-loop` over any state**, the leaf `leaf r T` (from the register `r` into `T`) and the move
`mov r d` parameters. -/
def sureLoopG {σ : Type} (leaf : Nat → Need → StateT σ Option Unit) (mov : Nat → Nat → StateT σ Option Unit) :
    Option (Nat × Nat) → Need → Need → StateT σ Option Unit
  | up, Need.none, tgt => sureNoneG leaf up tgt
  | _, Need.this r, tgt => leaf r tgt
  | up, Need.pair p q, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.pair tp tq => do sureLoopG leaf mov (upDown up 2) p tp; sureLoopG leaf mov (upDown up 3) q tq
      | _ => sureNoneG leaf up tgt
  | _, Need.both r h t, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.this d => if r = d then (fun _ => Option.none) else mov r d
      | Need.pair tp tq => do sureLoopG leaf mov (some (r, 2)) h tp; sureLoopG leaf mov (some (r, 3)) t tq
      | Need.both d th tt =>
          if r = d then (fun _ => Option.none) else do
            mov r d
            sureLoopG leaf mov (some (r, 2)) h th
            sureLoopG leaf mov (some (r, 3)) t tt

/-- **What each step of `sure-loop` must give** for `sureLoopG_spec`: `I t s` the state's facts at the
target `t` (fewer targets, fewer facts: `sub`), `Q t s s'` what a stretch into `t` does (by the
target's registers only: `same`; `re` grows: `le`), at no target (`nil`), at a leaf, at a move, for
two stretches one after the other (`seq`), and the facts at the second target after the first stretch
(`next`). -/
structure SureLoopOK {σ : Type} (re : σ → Nat) (leaf : Nat → Need → StateT σ Option Unit)
    (mov : Nat → Nat → StateT σ Option Unit) (N : Nat → Prop) (I : Need → σ → Prop) (Q : Need → σ → σ → Prop) :
    Prop where
  sub : ∀ t t' s, I t s → (∀ y, NMem t' y → NMem t y) → I t' s
  same : ∀ t t' s s', Q t s s' → (∀ y, NMem t y ↔ NMem t' y) → Q t' s s'
  le : ∀ t s s', I t s → Q t s s' → re s ≤ re s'
  nil : ∀ t s, I t s → (∀ y, ¬ NMem t y) → Q t s s
  leaf : ∀ r T s s' u, I T s → Distinct T → NB (re s) T → r < re s → ¬ NMem T r → N r →
    leaf r T s = some (u, s') → Q T s s'
  mov : ∀ r d s s' u, I (Need.this d) s → d < re s → r < re s → N r → mov r d s = some (u, s') →
    Q (Need.this d) s s'
  seq : ∀ A B T s1 s2 s3, Q A s1 s2 → Q B s2 s3 → (∀ y, NMem A y → NMem T y) → (∀ y, NMem B y → NMem T y) →
    (∀ y, NMem T y → NMem A y ∨ NMem B y) → Q T s1 s3
  next : ∀ A B s s1, I A s → I B s → Q A s s1 → (∀ y, NMem A y → ¬ NMem B y) → NB (re s) B → I B s1

section G

variable {σ : Type} {re : σ → Nat} {leaf : Nat → Need → StateT σ Option Unit} {mov : Nat → Nat → StateT σ Option Unit}
  {N : Nat → Prop} {I : Need → σ → Prop} {Q : Need → σ → σ → Prop}

theorem sureNoneG_spec (H : SureLoopOK re leaf mov N I Q) (up : Option (Nat × Nat)) (tgt : Need) {s s' : σ}
    {u : Unit} (hI : I tgt s) (dt : Distinct tgt) (nt : NB (re s) tgt)
    (hu : ∀ r a, up = some (r, a) → N r ∧ r < re s ∧ ¬ NMem tgt r)
    (hs : sureNoneG leaf up tgt s = some (u, s')) : Q tgt s s' := by
  unfold sureNoneG at hs
  by_cases e : tgt = Need.none
  · rw [if_pos e] at hs
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    subst e; exact H.nil _ s hI (fun y hy => hy)
  rw [if_neg e] at hs
  match up, hu, hs with
  | Option.none, _, hs => cases hs
  | some (r, a), hu, hs =>
    obtain ⟨hrN, hr, hrt⟩ := hu r a rfl
    exact H.same _ _ s s' (H.leaf r _ s s' u (H.sub tgt _ s hI (nmem_fromPath tgt a))
      (distinct_fromPath tgt dt a) (fun y hy => nt y (nmem_fromPath tgt a y hy)) hr
      (fun e => hrt (nmem_fromPath tgt a r e)) hrN hs) (fun y => ⟨nmem_fromPath tgt a y, nmem_fromPath_of tgt a y⟩)

theorem stateT_bind_some {α β : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s', h1, h2⟩

/-- **`sure-loop` over any state** from `ned`, `.up` = `up`, into `tgt`, by `SureLoopOK`: one induction
for `raw_sureLoopP` (plain, `SIP`) and `coR_sureLoopS` (soft). -/
theorem sureLoopG_spec (H : SureLoopOK re leaf mov N I Q) : ∀ (up : Option (Nat × Nat)) (ned tgt : Need) (s s' : σ)
    (u : Unit), I tgt s → Distinct tgt → NB (re s) tgt → NB (re s) ned → (∀ y, NMem ned y → ¬ NMem tgt y) →
    (∀ y, NMem ned y → N y) → (∀ r a, up = some (r, a) → N r ∧ r < re s ∧ ¬ NMem tgt r) →
    sureLoopG leaf mov up ned tgt s = some (u, s') → Q tgt s s' := by
  intro up ned
  induction ned generalizing up with
  | none =>
    intro tgt s s' u hI dt nt _ _ _ hu hs
    exact sureNoneG_spec H up tgt hI dt nt hu hs
  | this r =>
    intro tgt s s' u hI dt nt nn ap sN _ hs
    exact H.leaf r tgt s s' u hI dt nt (nn r rfl) (fun e => ap r rfl e) (sN r rfl) hs
  | pair p q ihp ihq =>
    intro tgt s s' u hI dt nt nn ap sN hu hs
    have hu' : ∀ i r a, upDown up i = some (r, a) → N r ∧ r < re s ∧ ¬ NMem tgt r := fun i r a e => by
      cases up with
      | none => cases e
      | some v =>
        obtain ⟨r0, a0⟩ := v
        simp only [upDown, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact hu _ a0 rfl
    cases tgt with
    | none =>
      simp only [sureLoopG, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact H.nil _ s hI (fun y hy => hy)
    | pair tp tq =>
      simp only [sureLoopG] at hs
      obtain ⟨u1, s1, h1, hs⟩ := stateT_bind_some hs
      obtain ⟨dp, dq, apq⟩ := dt
      have Ip := H.sub _ tp s hI (fun y hy => Or.inl hy)
      have Iq := H.sub _ tq s hI (fun y hy => Or.inr hy)
      have R1 := ihp (upDown up 2) tp s s1 u1 Ip dp (fun y hy => nt y (Or.inl hy)) (fun y hy => nn y (Or.inl hy))
        (fun y hy e => ap y (Or.inl hy) (Or.inl e)) (fun y hy => sN y (Or.inl hy))
        (fun r a e => let ⟨a1, a2, a3⟩ := hu' 2 r a e; ⟨a1, a2, fun h => a3 (Or.inl h)⟩) h1
      have l1 := H.le _ s s1 Ip R1
      have R2 := ihq (upDown up 3) tq s1 s' u (H.next tp tq s s1 Ip Iq R1 apq fun y hy => nt y (Or.inr hy)) dq
        (fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr hy)) l1)
        (fun y hy => Nat.lt_of_lt_of_le (nn y (Or.inr hy)) l1) (fun y hy e => ap y (Or.inr hy) (Or.inr e))
        (fun y hy => sN y (Or.inr hy))
        (fun r a e => let ⟨a1, a2, a3⟩ := hu' 3 r a e; ⟨a1, Nat.lt_of_lt_of_le a2 l1, fun h => a3 (Or.inr h)⟩) hs
      exact H.seq tp tq _ s s1 s' R1 R2 (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h)
    | this d =>
      simp only [sureLoopG] at hs
      exact sureNoneG_spec H up _ hI dt nt hu hs
    | both d th tt =>
      simp only [sureLoopG] at hs
      exact sureNoneG_spec H up _ hI dt nt hu hs
  | both r hh tt ihh iht =>
    intro tgt s s' u hI dt nt nn ap sN _ hs
    have hr := nn r (Or.inl rfl)
    have rN := sN r (Or.inl rfl)
    cases tgt with
    | none =>
      simp only [sureLoopG, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact H.nil _ s hI (fun y hy => hy)
    | this d =>
      simp only [sureLoopG] at hs
      by_cases e : r = d
      · rw [if_pos e] at hs; cases hs
      rw [if_neg e] at hs
      exact H.mov r d s s' u hI (nt d rfl) hr rN hs
    | pair tp tq =>
      simp only [sureLoopG] at hs
      obtain ⟨u1, s1, h1, hs⟩ := stateT_bind_some hs
      obtain ⟨dp, dq, apq⟩ := dt
      have Ip := H.sub _ tp s hI (fun y hy => Or.inl hy)
      have Iq := H.sub _ tq s hI (fun y hy => Or.inr hy)
      have R1 := ihh (some (r, 2)) tp s s1 u1 Ip dp (fun y hy => nt y (Or.inl hy))
        (fun y hy => nn y (Or.inr (Or.inl hy))) (fun y hy e => ap y (Or.inr (Or.inl hy)) (Or.inl e))
        (fun y hy => sN y (Or.inr (Or.inl hy)))
        (fun r' a e => by cases e; exact ⟨rN, hr, fun h => ap r (Or.inl rfl) (Or.inl h)⟩) h1
      have l1 := H.le _ s s1 Ip R1
      have R2 := iht (some (r, 3)) tq s1 s' u (H.next tp tq s s1 Ip Iq R1 apq fun y hy => nt y (Or.inr hy)) dq
        (fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr hy)) l1)
        (fun y hy => Nat.lt_of_lt_of_le (nn y (Or.inr (Or.inr hy))) l1)
        (fun y hy e => ap y (Or.inr (Or.inr hy)) (Or.inr e)) (fun y hy => sN y (Or.inr (Or.inr hy)))
        (fun r' a e => by cases e; exact ⟨rN, by omega, fun h => ap r (Or.inl rfl) (Or.inr h)⟩) hs
      exact H.seq tp tq _ s s1 s' R1 R2 (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h)
    | both d th tt' =>
      simp only [sureLoopG] at hs
      by_cases e : r = d
      · rw [if_pos e] at hs; cases hs
      rw [if_neg e] at hs
      obtain ⟨u0, s0, h0, hs⟩ := stateT_bind_some hs
      obtain ⟨dth, dtt, aptt, ndh, ndt⟩ := dt
      have Id := H.sub _ (Need.this d) s hI (fun y hy => Or.inl hy)
      have Ih := H.sub _ th s hI (fun y hy => Or.inr (Or.inl hy))
      have It := H.sub _ tt' s hI (fun y hy => Or.inr (Or.inr hy))
      have R0 := H.mov r d s s0 u0 Id (nt d (Or.inl rfl)) hr rN h0
      have l0 := H.le _ s s0 Id R0
      have Ih0 := H.next _ th s s0 Id Ih R0 (fun y hy h => ndh (hy ▸ h)) (fun y hy => nt y (Or.inr (Or.inl hy)))
      have It0 := H.next _ tt' s s0 Id It R0 (fun y hy h => ndt (hy ▸ h)) (fun y hy => nt y (Or.inr (Or.inr hy)))
      obtain ⟨u1, s1, h1, hs⟩ := stateT_bind_some hs
      have R1 := ihh (some (r, 2)) th s0 s1 u1 Ih0 dth
        (fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr (Or.inl hy))) l0)
        (fun y hy => Nat.lt_of_lt_of_le (nn y (Or.inr (Or.inl hy))) l0)
        (fun y hy e' => ap y (Or.inr (Or.inl hy)) (Or.inr (Or.inl e')))
        (fun y hy => sN y (Or.inr (Or.inl hy)))
        (fun r' a e => by cases e; exact ⟨rN, by omega, fun h => ap r (Or.inl rfl) (Or.inr (Or.inl h))⟩) h1
      have l1 := H.le _ s0 s1 Ih0 R1
      have R2 := iht (some (r, 3)) tt' s1 s' u
        (H.next th tt' s0 s1 Ih0 It0 R1 aptt fun y hy => Nat.lt_of_lt_of_le (nt y (Or.inr (Or.inr hy))) l0) dtt
        (fun y hy => by have := nt y (Or.inr (Or.inr hy)); omega)
        (fun y hy => by have := nn y (Or.inr (Or.inr hy)); omega)
        (fun y hy e' => ap y (Or.inr (Or.inr hy)) (Or.inr (Or.inr e')))
        (fun y hy => sN y (Or.inr (Or.inr hy)))
        (fun r' a e => by cases e; exact ⟨rN, by omega, fun h => ap r (Or.inl rfl) (Or.inr (Or.inr h))⟩) hs
      exact H.seq _ _ _ s s0 s' R0 (H.seq th tt' (Need.pair th tt') s0 s1 s' R1 R2 (fun _ => Or.inl)
        (fun _ => Or.inr) (fun _ h => h)) (fun _ h => Or.inl h) (fun _ h => Or.inr h) (fun _ h => h)

end G

/-! ## `+sure-loop` -/

/-- What `+sure-loop` leaves in front of block `o`. -/
def SureRP (X : Map Blob → Prop) (ρ : Nat → Nat) (lo : Nat) (ned tgt : Need) (g g' : Comp.Gen Map) (o : Nat) (b : Blob) : Prop :=
  SIP X ρ lo g' ∧ g'.bo = g.bo ∧ g.re ≤ g'.re ∧ ∃ A,
    (∀ k, HoonMap.get g'.blocks k = if k = o then some (pre A b) else HoonMap.get g.blocks k) ∧
    (∀ y, OpsRF A y → NMem ned y) ∧ (∀ y, NMem tgt y → y ∈ defsOf A) ∧
    (∀ y ∈ defsOf A, NMem tgt y ∨ (g.re ≤ y ∧ y < g'.re))

theorem sureRP_nil {ned tgt : Need} {g : Comp.Gen Map} {o : Nat} {b : Blob} (h : SIP X ρ lo g)
    (hb : HoonMap.get g.blocks o = some b) (ht : ∀ y, ¬ NMem tgt y) : SureRP X ρ lo ned tgt g g o b := by
  refine ⟨h, rfl, Nat.le_refl _, [], fun k => ?_, fun y hy => hy.elim, fun y hy => absurd hy (ht y),
    fun y hy => by simp [defsOf] at hy⟩
  by_cases e : k = o
  · subst e; simp [hb, pre_nil]
  · simp [e]

/-- One move into `d` from `r`. -/
theorem sureRP_mov {r d : Nat} {ned : Need} {g g' : Comp.Gen Map} {o : Nat} {b : Blob} {u : Unit} (h : SIP X ρ lo g)
    (hb : HoonMap.get g.blocks o = some b) (hr : r < g.re) (hd : d < g.re) (hnd : ¬ Defd g.blocks d)
    (hrn : NMem ned r) (ha : addOps o [Pole.mov r d] g = some (u, g')) :
    SIP X ρ lo g' ∧ g'.bo = g.bo ∧ g.re ≤ g'.re ∧
      (∀ k, HoonMap.get g'.blocks k = if k = o then some (pre [Pole.mov r d] b) else HoonMap.get g.blocks k) := by
  have P : OpsOK g [Pole.mov r d] :=
    ⟨regsIn_one (fun y hy => by simp [Comp.poleRegs] at hy; omega), by simp [defsOf_mov],
      fun y hy => by simp [defsOf_mov] at hy; subst hy; exact hnd, fun op hop => by simp at hop; subst hop; rfl⟩
  obtain ⟨S', b', hb', e', q', o'⟩ := sip_addOps h P ha
  rw [hb] at hb'; cases hb'
  refine ⟨S', o', by omega, fun k => ?_⟩
  rw [e']; by_cases e : k = o
  · subst e; simp [get_put_self]
  · simp [get_put_ne e, e]

/-- **Two loops one after the other at the same block.** -/
theorem sureRP_seq {n2 t2 ned tgt : Need} {g g1 g2 : Comp.Gen Map} {o : Nat} {b : Blob} {A1 : List Pole}
    (l1 : g.re ≤ g1.re) (bo1 : g1.bo = g.bo)
    (get1 : ∀ k, HoonMap.get g1.blocks k = if k = o then some (pre A1 b) else HoonMap.get g.blocks k)
    (rf1 : ∀ y, OpsRF A1 y → NMem ned y) (df1 : ∀ y ∈ defsOf A1, NMem tgt y ∨ (g.re ≤ y ∧ y < g1.re))
    (R2 : SureRP X ρ lo n2 t2 g1 g2 o (pre A1 b)) (s2 : ∀ y, NMem n2 y → NMem ned y) (u2 : ∀ y, NMem t2 y → NMem tgt y)
    (cov : ∀ y, NMem tgt y → y ∈ defsOf A1 ∨ NMem t2 y) : SureRP X ρ lo ned tgt g g2 o b := by
  obtain ⟨S2, bo2, l2, A2, get2, rf2, cv2, df2⟩ := R2
  refine ⟨S2, by omega, by omega, A2 ++ A1, fun k => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [get2, get1]; by_cases e : k = o
    · subst e; simp [pre_pre]
    · simp [e]
  · rcases opsRF_append.mp hy with e | ⟨-, e⟩
    · exact s2 y (rf2 y e)
    · exact rf1 y e
  · rw [defsOf_append, List.mem_append]
    rcases cov y hy with e | e
    · exact Or.inr e
    · exact Or.inl (cv2 y e)
  · rw [defsOf_append, List.mem_append] at hy
    rcases hy with e | e
    · rcases df2 y e with e' | e'
      · exact Or.inl (u2 y e')
      · exact Or.inr ⟨by omega, e'.2⟩
    · rcases df1 y e with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨e'.1, by omega⟩

/-- `+kern-need` from `r` into `T`, then `+add-ops`: what `+sure-loop` does at a `%this` of the
source (`T` the target) and at a `%none` under the register of `.up` (`T` the target at `.up`'s
axis, `fromPath`); the reads are `r`, a register of `N`. -/
theorem sureRP_kern {N T tgt : Need} {r o : Nat} {g g' : Comp.Gen Map} {b : Blob} {u : Unit} (h : SIP X ρ lo g)
    (hb : HoonMap.get g.blocks o = some b) (dT : Distinct T) (nT : NB g.re T) (hr : r < g.re) (hrT : ¬ NMem T r)
    (hf : ∀ y, NMem T y → ¬ Defd g.blocks y) (hrN : NMem N r) (toT : ∀ y, NMem tgt y → NMem T y)
    (ofT : ∀ y, NMem T y → NMem tgt y)
    (hs : ((kernNeed r T : CM Map (List Pole)) >>= fun ops => addOps o ops) g = some (u, g')) :
    SureRP X ρ lo N tgt g g' o b := by
  obtain ⟨ops, g1, h1, hs⟩ := bind_some hs
  obtain ⟨B, eB, K⟩ := kernLoop_raw T r [] g g1 ops h1 hr hrT nT dT
  simp only [List.append_nil] at eB
  rw [eB] at hs
  have S1 : SIP X ρ lo g1 := by rw [K.gen]; exact sip_reg h K.le
  have b1 : g1.blocks = g.blocks := by rw [K.gen]
  have P : OpsOK g1 B := ⟨K.regs, K.nd, fun y hy d => by
      rw [b1] at d
      rcases K.defs y hy with e | e
      · exact hf y e d
      · have := h.defd_lt d; omega, K.tr⟩
  obtain ⟨S2, b', hb', e2, q2, o2⟩ := sip_addOps S1 P hs
  rw [b1, hb] at hb'; cases hb'
  refine ⟨S2, by rw [o2, K.gen], by have := K.le; omega, B, fun k => ?_, fun y hy => ?_,
    fun y hy => K.cov y (toT y hy), fun y hy => ?_⟩
  · rw [e2, b1]; by_cases e : k = o
    · subst e; simp [get_put_self]
    · simp [e, get_put_ne e]
  · rw [K.rf y hy]; exact hrN
  · rcases K.defs y hy with e | e
    · exact Or.inl (ofT y e)
    · exact Or.inr ⟨e.1, by omega⟩

/-- **The plain `+sure-loop` meets `SureLoopOK`** (`I`: `SIP`, the block `o` there, the target
undefined; `Q`: `SureRP` from the block at `o`). -/
theorem sureLoopOK_raw (N : Need) (o : Nat) :
    SureLoopOK (fun g : Comp.Gen Map => g.re) (fun r T => do let ops ← kernNeed r T; addOps o ops)
      (fun r d => addOps o [Pole.mov r d]) (NMem N)
      (fun t g => SIP X ρ lo g ∧ (∃ b, HoonMap.get g.blocks o = some b) ∧ ∀ y, NMem t y → ¬ Defd g.blocks y)
      (fun t g g' => ∀ b, HoonMap.get g.blocks o = some b → SureRP X ρ lo N t g g' o b) where
  sub := fun _ _ _ ⟨h, hb, hf⟩ ht => ⟨h, hb, fun y hy => hf y (ht y hy)⟩
  same := fun _ _ _ _ hq ht b hb => by
    obtain ⟨S, bo, l, A, gt, rf, cv, df⟩ := hq b hb
    exact ⟨S, bo, l, A, gt, rf, fun y hy => cv y ((ht y).mpr hy), fun y hy => (df y hy).imp_left (ht y).mp⟩
  le := fun _ _ _ ⟨_, ⟨b, hb⟩, _⟩ hq => (hq b hb).2.2.1
  nil := fun _ _ ⟨h, _, _⟩ ht b hb => sureRP_nil h hb ht
  leaf := fun _ _ _ _ _ ⟨h, _, hf⟩ dT nT hr hrT hrN hs b hb =>
    sureRP_kern h hb dT nT hr hrT hf hrN (fun _ h => h) (fun _ h => h) hs
  mov := fun r d _ _ _ ⟨h, _, hf⟩ hd hr rN hs b hb => by
    obtain ⟨S1, bo1, l1, get1⟩ := sureRP_mov (ned := N) h hb hr hd (hf d rfl) rN hs
    refine ⟨S1, bo1, l1, [Pole.mov r d], get1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rcases opsRF_mov_cons hy with e' | ⟨-, e'⟩
      · rw [e']; exact rN
      · exact e'.elim
    · simp only [NMem] at hy; simp [defsOf_mov, hy]
    · simp [defsOf_mov] at hy; exact Or.inl hy
  seq := fun _ _ _ _ _ _ q1 q2 hA hB hT b hb => by
    obtain ⟨_, bo1, l1, A1, get1, rf1, cv1, df1⟩ := q1 b hb
    exact sureRP_seq l1 bo1 get1 rf1 (fun y hy => (df1 y hy).imp_left (hA y)) (q2 _ (by rw [get1, if_pos rfl]))
      (fun _ h => h) hB (fun y hy => (hT y hy).imp (cv1 y) id)
  next := fun _ _ _ _ ⟨_, ⟨b, hb⟩, _⟩ ⟨_, _, hf⟩ q1 ap nB => by
    obtain ⟨S1, -, -, A1, get1, -, -, df1⟩ := q1 b hb
    refine ⟨S1, ⟨_, by rw [get1, if_pos rfl]⟩, fun y hy d => ?_⟩
    rcases (defd_of_ifget hb get1).mp d with d | d
    · exact hf y hy d
    · rcases df1 y d with e | e
      · exact ap y e hy
      · have := nB y hy; omega

theorem sureNone_eqG (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) :
    (sureNone o up tgt : CM Map Unit) = sureNoneG (fun r T => do let ops ← kernNeed r T; addOps o ops) up tgt := by
  unfold sureNone sureNoneG; rcases up with _ | ⟨r, a⟩ <;> rfl

/-- **`+sure-loop` is `sureLoopG`** of `+kern-need` with `+add-ops` and of the move at `o`. -/
theorem sureLoop_eqG (o : Nat) : ∀ (up : Option (Nat × Nat)) (ned tgt : Need),
    (sureLoop o up ned tgt : CM Map Unit) =
      sureLoopG (fun r T => do let ops ← kernNeed r T; addOps o ops) (fun r d => addOps o [Pole.mov r d]) up ned tgt := by
  intro up ned
  induction ned generalizing up with
  | none => intro tgt; simp only [sureLoop, sureLoopG]; exact sureNone_eqG o up tgt
  | this r => intro tgt; simp only [sureLoop, sureLoopG]
  | pair p q ihp ihq =>
    intro tgt; cases tgt <;> simp only [sureLoop, sureLoopG, ihp, ihq, sureNone_eqG]
  | both r h t ihh iht =>
    intro tgt; cases tgt <;> simp only [sureLoop, sureLoopG, ihh, iht] <;> rfl

/-- `+sure-loop` on a `%none` part of the source: nothing at a `%none` target, else the target at
the axis of `.up` kerned from `.up`'s register (`sureNoneG_spec` at `sureLoopOK_raw`). -/
theorem raw_sureNoneP {o : Nat} (N : Need) (up : Option (Nat × Nat)) (tgt : Need) (g g' : Comp.Gen Map) (b : Blob)
    (u : Unit) (h : SIP X ρ lo g) (hb : HoonMap.get g.blocks o = some b) (dt : Distinct tgt) (nt : NB g.re tgt)
    (hf : ∀ y, NMem tgt y → ¬ Defd g.blocks y)
    (hu : ∀ r a, up = some (r, a) → NMem N r ∧ r < g.re ∧ ¬ NMem tgt r)
    (hs : sureNone o up tgt g = some (u, g')) : SureRP X ρ lo N tgt g g' o b := by
  rw [sureNone_eqG] at hs
  exact sureNoneG_spec (sureLoopOK_raw N o) up tgt ⟨h, ⟨b, hb⟩, hf⟩ dt nt hu hs b hb

/-- **`+sure-loop`** from `ned`, `.up` = `up`, into `tgt`: it reads registers of `N`, which has
`ned`'s and `.up`'s (track L2: `.up`, the author's patch of `+coerce-lazy`).  `sureLoopG_spec` at
`sureLoopOK_raw` (track O49d; the soft instance is `coR_sureLoopS`). -/
theorem raw_sureLoopP {o : Nat} (N : Need) : ∀ (up : Option (Nat × Nat)) (ned tgt : Need) (g g' : Comp.Gen Map) (b : Blob)
    (u : Unit), SIP X ρ lo g → HoonMap.get g.blocks o = some b → Distinct tgt → NB g.re tgt → NB g.re ned →
    (∀ y, NMem ned y → ¬ NMem tgt y) → (∀ y, NMem tgt y → ¬ Defd g.blocks y) → (∀ y, NMem ned y → NMem N y) →
    (∀ r a, up = some (r, a) → NMem N r ∧ r < g.re ∧ ¬ NMem tgt r) →
    sureLoop o up ned tgt g = some (u, g') → SureRP X ρ lo N tgt g g' o b := by
  intro up ned tgt g g' b u h hb dt nt nn ap hf sN hu hs
  rw [sureLoop_eqG] at hs
  exact sureLoopG_spec (sureLoopOK_raw N o) up ned tgt g g' u ⟨h, ⟨b, hb⟩, hf⟩ dt nt nn ap sN hu hs b hb

/-- **`+coerce-lazy` on a fork-free need at block `o`**: ops in front of `o`
that read first only input registers and define every register of the
need, each once, and fresh ones. -/
theorem raw_coerceP {S : Type} [HoonSet S] {ned : Need} {o : Nat} {laz : Sure S} {less : Cape}
    {g g' : Comp.Gen Map} {b : Blob} {u : Unit} (h : SIP X ρ lo g) (hb : HoonMap.get g.blocks o = some b)
    (nn : NB g.re ned) (dl : Distinct laz.ned) (nl : NB g.re laz.ned)
    (ap : ∀ y, NMem ned y → ¬ NMem laz.ned y) (hf : ∀ y, NMem laz.ned y → ¬ Defd g.blocks y)
    (hc : coerceLazy ned o laz less g = some (u, g')) :
    SIP X ρ lo g' ∧ g'.bo = g.bo ∧ g.re ≤ g'.re ∧ ∃ A,
      (∀ k, HoonMap.get g'.blocks k = if k = o then some (pre A b) else HoonMap.get g.blocks k) ∧
      (∀ y, OpsRF A y → NMem ned y) ∧ (∀ y, NMem laz.ned y → y ∈ defsOf A) ∧
      (∀ y ∈ defsOf A, NMem laz.ned y ∨ (g.re ≤ y ∧ y < g'.re)) := by
  simp only [coerceLazy] at hc
  obtain ⟨lok, g1, hl, hc⟩ := bind_some hc
  obtain ⟨lk, -, el⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at el
  obtain ⟨rfl, rfl⟩ := el
  obtain ⟨tgt, g2, ht, hc⟩ := bind_some hc
  have L := sureRequireLook_spec ht
  obtain ⟨k2, e2⟩ := L.gen
  have l2 := L.le
  have S2 : SIP X ρ lo g2 := by rw [e2]; exact sip_reg h (by rw [e2] at l2; exact l2)
  have b2 : g2.blocks = g.blocks := by rw [e2]
  have keepT : ∀ y, NMem laz.ned y → NMem tgt y := fun y hy => sureRequireLook_keeps ht hy
  have mT : ∀ y, NMem tgt y → NMem laz.ned y ∨ (g.re ≤ y ∧ y < g2.re) := L.mem
  obtain ⟨S3, bo3, l3, A, get3, rf3, cv3, df3⟩ := raw_sureLoopP ned Option.none ned tgt g2 g' b u S2 (by rw [b2]; exact hb)
    (L.dist dl nl)
    (fun y hy => by rcases mT y hy with e | e
                    · have := nl y e; omega
                    · exact e.2)
    (fun y hy => by have := nn y hy; omega)
    (fun y hy ht' => by
      rcases mT y ht' with e | e
      · exact ap y hy e
      · have := nn y hy; omega)
    (fun y hy d => by
      rw [b2] at d
      rcases mT y hy with e | e
      · exact hf y e d
      · have := h.defd_lt d; omega) (fun _ h => h) nofun hc
  refine ⟨S3, by rw [bo3, e2], by omega, A, fun k => by rw [get3, b2], rf3, fun y hy => cv3 y (keepT y hy),
    fun y hy => ?_⟩
  rcases df3 y hy with e | e
  · rcases mT y e with e' | e'
    · exact Or.inl e'
    · exact Or.inr ⟨e'.1, by omega⟩
  · exact Or.inr ⟨by omega, e.2⟩

#check @sureNoneG
#check @sureLoopG
#check @SureLoopOK
#check @sureNoneG_spec
#check @sureLoopG_spec
#check @stateT_bind_some
#check @sureLoopOK_raw
#check @sureNone_eqG
#check @sureLoop_eqG

end Raw
end SkaModel
end Formalization
