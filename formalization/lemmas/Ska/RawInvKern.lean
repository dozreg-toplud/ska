import lemmas.Ska.RawInvOutMain

/-!
# Raw `+comp` output: the prologue of the final pass

README Gaps 14.  The ops that the final pass puts in front of the run's
entry: `+kern-need` (`kernLoop_raw`, through `kernBoth_raw`) takes the noun
in one register apart into the registers of a need, defining each of them
once and fresh ones, and reads first only that register; `+sure-loop`
(`raw_sureLoop`) does it from the input need's registers into the target
need's, and reads first only input registers.  The loop is proved ONCE, over
any state (`sureLoopG`, `SureLoopOK`, `sureLoopG_spec`, track O49d): at `SIP`
(`sureLoopOK_raw`, `raw_sureLoopP`), at `SI` as `SIP Xstd` (`raw_sureLoop`,
track O49e), and soft (`coR_sureLoopS`, `DefFirstRunCoerce.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- What the ops `A` of `+kern-need` from register `r` into `tgt` are. -/
structure KR (tgt : Need) (r : Nat) (g g' : Comp.Gen Map) (A : List Pole) : Prop where
  gen : g' = { g with re := g'.re }
  le : g.re ≤ g'.re
  nd : (defsOf A).Nodup
  defs : ∀ y ∈ defsOf A, NMem tgt y ∨ (g.re ≤ y ∧ y < g'.re)
  cov : ∀ y, NMem tgt y → y ∈ defsOf A
  rf : ∀ y, OpsRF A y → y = r
  tr : ∀ op ∈ A, trOp op = false
  regs : RegsIn (· < g'.re) A
  nsrc : r ∉ defsOf A

theorem opsRF_mov_cons {s d y : Nat} {A : List Pole} (h : OpsRF (Pole.mov s d :: A) y) :
    y = s ∨ (y ≠ d ∧ OpsRF A y) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (reads_mov.mp h)
  · exact Or.inr ⟨fun e => h1 (by simp [aliasDst, e]), h2⟩

/-- A part behind its `%hed` or `%tal`: reads first only the source `d` of
the step, which the ops before wrote. -/
theorem opsRF_part {d x y : Nat} {B : List Pole} {mk : Nat → Nat → Pole} (hmk : ∀ z, z ∈ aliasReads (mk d x) ↔ z = d)
    (hdst : aliasDst (mk d x) = some x) (hB : ∀ z, OpsRF B z → z = x)
    (h : OpsRF (if B = [] then [] else mk d x :: B) y) : y = d := by
  split at h
  · exact h.elim
  · rcases h with h | ⟨h1, h2⟩
    · exact (hmk y).mp h
    · exact absurd (hB y h2) (fun e => h1 (by rw [hdst, e]))

theorem defsOf_part {d x : Nat} {B : List Pole} {mk : Nat → Nat → Pole} (hdst : aliasDst (mk d x) = some x) {y : Nat} :
    y ∈ defsOf (if B = [] then [] else mk d x :: B) ↔ B ≠ [] ∧ (y = x ∨ y ∈ defsOf B) := by
  split
  · rename_i hb; simp [defsOf, hb]
  · rename_i hb; simp [defsOf_cons, hdst, hb, eq_comm]

/-- **The case `%both` of the loop of `+kern-need`.** -/
theorem kernBoth_raw {r d : Nat} {kh kt : Nat → List Pole → CM Map (List Pole)} {h t : Need}
    {acc ops : List Pole} {g g' : Comp.Gen Map}
    (Kh : ∀ x acc g g' ops, kh x acc g = some (ops, g') → x < g.re → ¬ NMem h x → NB g.re h →
      ∃ A, ops = A ++ acc ∧ KR h x g g' A)
    (Kt : ∀ x acc g g' ops, kt x acc g = some (ops, g') → x < g.re → ¬ NMem t x → NB g.re t →
      ∃ A, ops = A ++ acc ∧ KR t x g g' A)
    (ap : ∀ y, NMem h y → ¬ NMem t y) (ndh : ¬ NMem h d) (ndt : ¬ NMem t d) (bh : NB g.re h) (bt : NB g.re t)
    (hd : d < g.re) (hr : r < g.re) (hrh : ¬ NMem h r) (hrt : ¬ NMem t r)
    (hk : kernBoth r d kh kt acc g = some (ops, g')) :
    ∃ A, ops = A ++ acc ∧ KR (Need.both d h t) r g g' A := by
  simp only [kernBoth] at hk
  obtain ⟨rt, g1, h1, hk⟩ := bind_some hk
  rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ops1, g2, h2, hk⟩ := bind_some hk
  obtain ⟨At, eAt, Kt'⟩ := Kt _ _ _ _ _ h2 (by simp) (fun e => by have := bt _ e; simp at this) (bt.mono (by simp))
  obtain ⟨rh, g3, h3, hk⟩ := bind_some hk
  rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨ops3, g4, h4, hk⟩ := bind_some hk
  have l2 := Kt'.le
  simp only at l2
  have hrt' : ¬ NMem h g2.re := fun e => by have := bh _ e; omega
  obtain ⟨Ah, eAh, Kh'⟩ := Kh _ _ _ _ _ h4 (by simp) hrt' (bh.mono (by simp; omega))
  have l4 := Kh'.le
  simp only at l4
  by_cases hrd : r = d
  · simp [hrd] at hk; cases hk
  simp only [hrd, if_false, pure_apply, Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  -- the shape
  have eT : (if ops1 ≠ acc then Pole.tal d g.re :: ops1 else ops1) =
      (if At = [] then [] else Pole.tal d g.re :: At) ++ acc := by
    rw [eAt]; by_cases e : At = [] <;> simp [e, app_eq_self]
  rw [eT] at eAh
  have eH : (if ops3 ≠ (if At = [] then [] else Pole.tal d g.re :: At) ++ acc then Pole.hed d g2.re :: ops3 else ops3) =
      (if Ah = [] then [] else Pole.hed d g2.re :: Ah) ++ ((if At = [] then [] else Pole.tal d g.re :: At) ++ acc) := by
    rw [eAh]; by_cases e : Ah = [] <;> simp [e, app_eq_self]
  rw [eT, eH]
  refine ⟨Pole.mov r d :: Pole.cel d :: ((if Ah = [] then [] else Pole.hed d g2.re :: Ah) ++
    (if At = [] then [] else Pole.tal d g.re :: At)), by simp, ?_⟩
  have g4e : g4 = { g with re := g4.re } := by
    rw [Kh'.gen, Kt'.gen]
  have dT : ∀ y, y ∈ defsOf (if At = [] then [] else Pole.tal d g.re :: At) →
      NMem t y ∨ (g.re ≤ y ∧ y < g2.re) := fun y hy => by
    rcases (defsOf_part (mk := Pole.tal) rfl).mp hy with ⟨-, e | e⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · rcases Kt'.defs y e with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨by simp at e'; omega, e'.2⟩
  have dH : ∀ y, y ∈ defsOf (if Ah = [] then [] else Pole.hed d g2.re :: Ah) →
      NMem h y ∨ (g2.re ≤ y ∧ y < g4.re) := fun y hy => by
    rcases (defsOf_part (mk := Pole.hed) rfl).mp hy with ⟨-, e | e⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · rcases Kh'.defs y e with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨by simp at e'; omega, e'.2⟩
  have ndT : (defsOf (if At = [] then [] else Pole.tal d g.re :: At)).Nodup := by
    split
    · simp [defsOf]
    · rw [defsOf_cons]; simp only [aliasDst, Option.toList_some, List.singleton_append]
      exact List.nodup_cons.mpr ⟨Kt'.nsrc, Kt'.nd⟩
  have ndH : (defsOf (if Ah = [] then [] else Pole.hed d g2.re :: Ah)).Nodup := by
    split
    · simp [defsOf]
    · rw [defsOf_cons]; simp only [aliasDst, Option.toList_some, List.singleton_append]
      exact List.nodup_cons.mpr ⟨Kh'.nsrc, Kh'.nd⟩
  refine ⟨g4e, by omega, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun op hop => ?_, ?_, ?_⟩
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨ndH, ndT, fun a ha c hc e => ?_⟩⟩
    · rcases List.mem_append.mp hm with hm | hm
      · rcases dH d hm with e | e
        · exact ndh e
        · omega
      · rcases dT d hm with e | e
        · exact ndt e
        · omega
    · subst e
      rcases dH a ha with e1 | e1 <;> rcases dT a hc with e2 | e2
      · exact ap a e1 e2
      · have := bh a e1; omega
      · have := bt a e2; omega
      · omega
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (Or.inl rfl)
    · rcases dH y hy with e | e
      · exact Or.inl (Or.inr (Or.inl e))
      · exact Or.inr ⟨by omega, e.2⟩
    · rcases dT y hy with e | e
      · exact Or.inl (Or.inr (Or.inr e))
      · exact Or.inr ⟨e.1, by omega⟩
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append]
    rcases hy with rfl | hy | hy
    · exact Or.inl rfl
    · have := Kh'.cov y hy
      right; left
      have hne : Ah ≠ [] := fun e => by rw [e] at this; simp [defsOf] at this
      exact (defsOf_part (mk := Pole.hed) rfl).mpr ⟨hne, Or.inr this⟩
    · have := Kt'.cov y hy
      right; right
      have hne : At ≠ [] := fun e => by rw [e] at this; simp [defsOf] at this
      exact (defsOf_part (mk := Pole.tal) rfl).mpr ⟨hne, Or.inr this⟩
  · rcases opsRF_mov_cons hy with e | ⟨hyd, hy⟩
    · exact e
    · exfalso
      rcases hy with hy | ⟨-, hy⟩
      · exact hyd (reads_cel.mp hy)
      · rcases opsRF_append.mp hy with e | ⟨-, e⟩
        · exact hyd (opsRF_part (mk := Pole.hed) (fun z => reads_hed) rfl Kh'.rf e)
        · exact hyd (opsRF_part (mk := Pole.tal) (fun z => reads_tal) rfl Kt'.rf e)
  · simp only [List.mem_cons, List.mem_append] at hop
    rcases hop with rfl | rfl | hop | hop
    · rfl
    · rfl
    · split at hop
      · exact absurd hop List.not_mem_nil
      · rcases List.mem_cons.mp hop with rfl | hop
        · rfl
        · exact Kh'.tr op hop
    · split at hop
      · exact absurd hop List.not_mem_nil
      · rcases List.mem_cons.mp hop with rfl | hop
        · rfl
        · exact Kt'.tr op hop
  · refine RegsIn.cons (fun y hy => by simp [Comp.poleRegs] at hy; omega) (RegsIn.cons
      (fun y hy => by simp [Comp.poleRegs] at hy; omega) (RegsIn.append ?_ ?_))
    · split
      · exact RegsIn.nil _
      · exact RegsIn.cons (fun y hy => by simp [Comp.poleRegs] at hy; omega) Kh'.regs
    · split
      · exact RegsIn.nil _
      · exact RegsIn.cons (fun y hy => by simp [Comp.poleRegs] at hy; omega) (Kt'.regs.mono fun y hy => by omega)
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append, not_or]
    refine ⟨hrd, fun hm => ?_, fun hm => ?_⟩
    · rcases dH r hm with e | e
      · exact hrh e
      · omega
    · rcases dT r hm with e | e
      · exact hrt e
      · omega

/-- **The loop of `+kern-need`.** -/
theorem kernLoop_raw : ∀ (tgt : Need) (r : Nat) (acc : List Pole) (g g' : Comp.Gen Map) (ops : List Pole),
    kernLoop r tgt acc g = some (ops, g') → r < g.re → ¬ NMem tgt r → NB g.re tgt → Distinct tgt →
    ∃ A, ops = A ++ acc ∧ KR tgt r g g' A := by
  intro tgt
  induction tgt with
  | none =>
    intro r acc g g' ops h _ _ _ _
    simp only [kernLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, ⟨rfl, Nat.le_refl _, by simp [defsOf], fun y hy => by simp [defsOf] at hy, fun y hy => hy.elim,
      fun y hy => hy.elim, fun _ h => absurd h List.not_mem_nil, RegsIn.nil _, by simp [defsOf]⟩⟩
  | this d =>
    intro r acc g g' ops h hr hn nb _
    simp only [kernLoop] at h
    by_cases e : r = d
    · rw [if_pos e] at h; cases h
    rw [if_neg e] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd := nb d rfl
    refine ⟨[Pole.mov r d], rfl, ⟨rfl, Nat.le_refl _, by simp [defsOf_mov], fun y hy => ?_, fun y hy => ?_,
      fun y hy => ?_, fun op hop => ?_, regsIn_one (fun y hy => by simp [Comp.poleRegs] at hy; omega), ?_⟩⟩
    · simp [defsOf_mov] at hy; exact Or.inl hy
    · simp only [NMem] at hy; simp [defsOf_mov, hy]
    · rcases opsRF_mov_cons hy with e' | ⟨-, e'⟩
      · exact e'
      · exact e'.elim
    · simp at hop; subst hop; rfl
    · simp [defsOf_mov]; exact e
  | pair p q ihp ihq =>
    intro r acc g g' ops h hr hn nb dn
    obtain ⟨dp, dq, ap⟩ := dn
    simp only [kernLoop] at h
    obtain ⟨rn, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨A, eA, K⟩ := kernBoth_raw (h := p) (t := q)
      (fun x acc g g' ops hk hx hnx bh => ihp x acc g g' ops hk hx hnx bh dp)
      (fun x acc g g' ops hk hx hnx bt => ihq x acc g g' ops hk hx hnx bt dq) ap
      (fun e => by have := nb _ (Or.inl e); simp at this) (fun e => by have := nb _ (Or.inr e); simp at this)
      (fun y hy => by have := nb y (Or.inl hy); simp; omega) (fun y hy => by have := nb y (Or.inr hy); simp; omega)
      (by simp) (by simp; omega) (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) h
    refine ⟨A, eA, ⟨by rw [K.gen], by have := K.le; simp at this; omega, K.nd, fun y hy => ?_,
      fun y hy => K.cov y (Or.inr hy), K.rf, K.tr, K.regs, K.nsrc⟩⟩
    rcases K.defs y hy with e | e
    · rcases e with e | e
      · subst e; exact Or.inr ⟨Nat.le_refl _, by have := K.le; simp at this; omega⟩
      · exact Or.inl e
    · exact Or.inr ⟨by simp at e; omega, e.2⟩
  | both d h t ihh iht =>
    intro r acc g g' ops hk hr hn nb dn
    obtain ⟨dh, dt, ap, ndh, ndt⟩ := dn
    simp only [kernLoop] at hk
    exact kernBoth_raw (h := h) (t := t)
      (fun x acc g g' ops hk hx hnx bh => ihh x acc g g' ops hk hx hnx bh dh)
      (fun x acc g g' ops hk hx hnx bt => iht x acc g g' ops hk hx hnx bt dt) ap ndh ndt
      (fun y hy => nb y (Or.inr (Or.inl hy))) (fun y hy => nb y (Or.inr (Or.inr hy))) (nb d (Or.inl rfl)) hr
      (fun e => hn (Or.inr (Or.inl e))) (fun e => hn (Or.inr (Or.inr e))) hk

/-! ## `+sure-loop` -/

/-- What `+sure-loop` leaves in front of block `o`. -/
def SureR (ned tgt : Need) (g g' : Comp.Gen Map) (o : Nat) (b : Blob) : Prop :=
  SI g' ∧ g'.bo = g.bo ∧ g.re ≤ g'.re ∧ ∃ A,
    (∀ k, HoonMap.get g'.blocks k = if k = o then some (pre A b) else HoonMap.get g.blocks k) ∧
    (∀ y, OpsRF A y → NMem ned y) ∧ (∀ y, NMem tgt y → y ∈ defsOf A) ∧
    (∀ y ∈ defsOf A, NMem tgt y ∨ (g.re ≤ y ∧ y < g'.re))

theorem defd_of_ifget {g g1 : Comp.Gen Map} {o : Nat} {b : Blob} {A : List Pole}
    (hb : HoonMap.get g.blocks o = some b)
    (hg : ∀ k, HoonMap.get g1.blocks k = if k = o then some (pre A b) else HoonMap.get g.blocks k) {y : Nat} :
    Defd g1.blocks y ↔ Defd g.blocks y ∨ y ∈ defsOf A := by
  have e : ∀ k, HoonMap.get g1.blocks k = HoonMap.get (HoonMap.put g.blocks o (pre A b)) k := fun k => by
    rw [hg k]; by_cases e : k = o
    · subst e; simp [get_put_self]
    · simp [e, get_put_ne e]
  rw [← defd_prepend hb]
  simp only [defd_iff, e]

section P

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

end P

/-- `+sure-loop` on a `%none` part of the source, at `SI`: `raw_sureNoneP` at `Xstd`. -/
theorem raw_sureNone {o : Nat} (N : Need) (up : Option (Nat × Nat)) (tgt : Need) (g g' : Comp.Gen Map) (b : Blob)
    (u : Unit) (h : SI g) (hb : HoonMap.get g.blocks o = some b) (dt : Distinct tgt) (nt : NB g.re tgt)
    (hf : ∀ y, NMem tgt y → ¬ Defd g.blocks y)
    (hu : ∀ r a, up = some (r, a) → NMem N r ∧ r < g.re ∧ ¬ NMem tgt r)
    (hs : sureNone o up tgt g = some (u, g')) : SureR N tgt g g' o b :=
  let ⟨S', R⟩ := raw_sureNoneP (X := Xstd) (ρ := fun k => 3 * k) (lo := 0) N up tgt g g' b u (si_sip h) hb dt nt hf hu hs
  ⟨sip_si S', R⟩

/-- **`+sure-loop`** from `ned`, `.up` = `up`, into `tgt`, at `SI`: it reads registers of `N`, which has
`ned`'s and `.up`'s (track L2: `.up`, the author's patch of `+coerce-lazy`).  `raw_sureLoopP` at `Xstd`,
so `sureLoopG_spec` at `sureLoopOK_raw` (track O49e: no third induction). -/
theorem raw_sureLoop {o : Nat} (N : Need) : ∀ (up : Option (Nat × Nat)) (ned tgt : Need) (g g' : Comp.Gen Map) (b : Blob)
    (u : Unit), SI g → HoonMap.get g.blocks o = some b → Distinct tgt → NB g.re tgt → NB g.re ned →
    (∀ y, NMem ned y → ¬ NMem tgt y) → (∀ y, NMem tgt y → ¬ Defd g.blocks y) → (∀ y, NMem ned y → NMem N y) →
    (∀ r a, up = some (r, a) → NMem N r ∧ r < g.re ∧ ¬ NMem tgt r) →
    sureLoop o up ned tgt g = some (u, g') → SureR N tgt g g' o b := by
  intro up ned tgt g g' b u h hb dt nt nn ap hf sN hu hs
  obtain ⟨S', R⟩ := raw_sureLoopP (X := Xstd) (ρ := fun k => 3 * k) (lo := 0) N up ned tgt g g' b u (si_sip h) hb
    dt nt nn ap hf sN hu hs
  exact ⟨sip_si S', R⟩

#check @sureNoneG
#check @sureLoopG
#check @SureLoopOK
#check @sureNoneG_spec
#check @sureLoopG_spec
#check @stateT_bind_some
#check @sureLoopOK_raw
#check @sureNone_eqG
#check @sureLoop_eqG
#check @raw_sureNone
#check @raw_sureLoop

end Raw
end SkaModel
end Formalization
