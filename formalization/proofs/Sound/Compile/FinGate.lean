import proofs.Sound.Compile.FinSure
import proofs.Sound.Compile.FinSureCel
import proofs.Sound.Run.RunTrapFit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Toward `CoerceSim`: the law of the gate of `+coerce-lazy` at a block

Step (B) of the proof: `GateLaw` (`proofs/Sound/Run/RunMede.lean`) for `coerceGate` (`FinCoSim.lean`), from the law of
`sure-loop` (`sureLoopG_sem`, `FinSure.lean`), the law of `+sure-require-look` (`sureRequireLook_sem`,
`proofs/Sound/Run/RunLook.lean`) and the looks that `+coerce-sure` drops (`coerceLok`).  Imported by no top. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The form of an entry exists -/

/-- The flags of the `%lax` parts of the need of an entry that `sure-loop` meets by `+lax-parts`. -/
def partFlags : Need → Need → List Nat
  | Need.pair p q, Need.lax g _ th tt => g :: (partFlags p th ++ partFlags q tt)
  | Need.pair p q, Need.pair tp tq => partFlags p tp ++ partFlags q tq
  | Need.both _ h t, Need.pair tp tq => partFlags h tp ++ partFlags t tq
  | Need.both _ h t, Need.both _ th tt => partFlags h th ++ partFlags t tt
  | _, _ => []

theorem partFlags_sub (nd : Need) : ∀ (tgt : Need) (y : Nat), y ∈ partFlags nd tgt → y ∈ flattenNeed tgt := by
  induction nd with
  | none => intro tgt y h; cases tgt <;> cases h
  | this r => intro tgt y h; cases tgt <;> cases h
  | lax g r h t _ _ => intro tgt y h; cases tgt <;> cases h
  | pair p q ihp ihq =>
    intro tgt y h
    cases tgt with
    | none => cases h
    | this d => cases h
    | both d th tt => cases h
    | pair tp tq =>
      simp only [partFlags, List.mem_append] at h
      simp only [flattenNeed, List.mem_append]
      exact h.imp (ihp tp y) (ihq tq y)
    | lax g r th tt =>
      simp only [partFlags, List.mem_cons, List.mem_append] at h
      simp only [flattenNeed, List.mem_cons, List.mem_append]
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (ihp th y h)))
      · exact Or.inr (Or.inr (Or.inr (ihq tt y h)))
  | both r hh t ihh iht =>
    intro tgt y h
    cases tgt with
    | none => cases h
    | this d => cases h
    | lax g d th tt => cases h
    | pair tp tq =>
      simp only [partFlags, List.mem_append] at h
      simp only [flattenNeed, List.mem_append]
      exact h.imp (ihh tp y) (iht tq y)
    | both d th tt =>
      simp only [partFlags, List.mem_append] at h
      simp only [flattenNeed, List.mem_cons, List.mem_append]
      exact Or.inr (h.imp (ihh th y) (iht tt y))

/-- The form that takes in parts the `%lax` parts whose flags are in `S`, and has 0 in every rest. -/
def formParts (S : List Nat) : Form := ⟨fun g => !decide (g ∈ S), fun _ => A 0⟩

theorem wholeOn_of (S : List Nat) (tgt : Need) (h : ∀ y ∈ flattenNeed tgt, y ∉ S) : WholeOn (formParts S) tgt :=
  fun y hy => ⟨by simp [formParts, h y hy], rfl⟩

/-- A form made of flags that, among the registers of the need of the entry, are exactly the flags met by
`+lax-parts`, is the form of the entry. -/
theorem formFor_of (S : List Nat) (nd : Need) : ∀ (tgt : Need), (flattenNeed tgt).Nodup →
    (∀ y ∈ partFlags nd tgt, y ∈ S) → (∀ y ∈ flattenNeed tgt, y ∈ S → y ∈ partFlags nd tgt) →
    FormFor (formParts S) nd tgt := by
  induction nd with
  | none => intro tgt hn h1 h2; cases tgt <;> exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
  | this r => intro tgt hn h1 h2; cases tgt <;> exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
  | lax g r h t _ _ =>
    intro tgt hn h1 h2; cases tgt <;> exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
  | pair p q ihp ihq =>
    intro tgt hn h1 h2
    cases tgt with
    | none => exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
    | this d => exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
    | both d th tt => exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
    | pair tp tq =>
      obtain ⟨n1, n2, hap⟩ := nodup_parts (show (flattenNeed tp ++ flattenNeed tq).Nodup from hn)
      show FormFor (formParts S) p tp ∧ FormFor (formParts S) q tq
      refine ⟨ihp tp n1 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_),
        ihq tq n2 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_)⟩
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_append] at a
        rcases a with a | a
        · exact a
        · exact absurd (partFlags_sub q tq y a) (hap y hy)
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_append] at a
        rcases a with a | a
        · exact absurd hy (hap y (partFlags_sub p tp y a))
        · exact a
    | lax g r th tt =>
      have hn1 := List.nodup_cons.1 (show (g :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup from hn)
      have hn2 := List.nodup_cons.1 hn1.2
      obtain ⟨n1, n2, hap⟩ := nodup_parts hn2.2
      show (formParts S).isWhole g = false ∧ (formParts S).rest r = A 0 ∧ FormFor (formParts S) p th ∧
        FormFor (formParts S) q tt
      refine ⟨by simp [formParts, h1 g (by simp [partFlags])], rfl,
        ihp th n1 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_),
        ihq tt n2 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_)⟩
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_cons, List.mem_append] at a
        rcases a with a | a | a
        · subst a; exact absurd (by simp [hy]) hn1.1
        · exact a
        · exact absurd (partFlags_sub q tt y a) (hap y hy)
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_cons, List.mem_append] at a
        rcases a with a | a | a
        · subst a; exact absurd (by simp [hy]) hn1.1
        · exact absurd hy (hap y (partFlags_sub p th y a))
        · exact a
  | both r hh t ihh iht =>
    intro tgt hn h1 h2
    cases tgt with
    | none => exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
    | this d => exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
    | lax g d th tt => exact wholeOn_of S _ (fun y hy hS => by cases h2 y hy hS)
    | pair tp tq =>
      obtain ⟨n1, n2, hap⟩ := nodup_parts (show (flattenNeed tp ++ flattenNeed tq).Nodup from hn)
      show FormFor (formParts S) hh tp ∧ FormFor (formParts S) t tq
      refine ⟨ihh tp n1 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_),
        iht tq n2 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_)⟩
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_append] at a
        rcases a with a | a
        · exact a
        · exact absurd (partFlags_sub t tq y a) (hap y hy)
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_append] at a
        rcases a with a | a
        · exact absurd hy (hap y (partFlags_sub hh tp y a))
        · exact a
    | both d th tt =>
      have hn1 := List.nodup_cons.1 (show (d :: (flattenNeed th ++ flattenNeed tt)).Nodup from hn)
      obtain ⟨n1, n2, hap⟩ := nodup_parts hn1.2
      show FormFor (formParts S) hh th ∧ FormFor (formParts S) t tt
      refine ⟨ihh th n1 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_),
        iht tt n2 (fun y hy => h1 y (by simp [partFlags, hy])) (fun y hy hS => ?_)⟩
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_append] at a
        rcases a with a | a
        · exact a
        · exact absurd (partFlags_sub t tt y a) (hap y hy)
      · have a := h2 y (by simp [flattenNeed, hy]) hS
        simp only [partFlags, List.mem_append] at a
        rcases a with a | a
        · exact absurd hy (hap y (partFlags_sub hh th y a))
        · exact a

/-- **The form of an entry exists.** -/
theorem formFor_exists (nd tgt : Need) (hn : (flattenNeed tgt).Nodup) :
    FormFor (formParts (partFlags nd tgt)) nd tgt :=
  formFor_of _ nd tgt hn (fun _ h => h) (fun _ _ h => h)

/-! ## 2. From ops on a store that holds the input need to the request -/

/-- Ops that fill a need as a request does, on a store where the registers of the input need hold the parts of
the noun, and then the ops of the looks into `%lax` parts, do what the request does on such a store, and leave
the input need held. -/
theorem opsSem_of_sdo {N B : Nat} {K lop : List Pole} {f : Form} {ned' nd : Need} {q : Req}
    (hK : SDo B K (fun m => Holds nd q.v m) (fillNeed f ned' q.v)) (hlop : PlainOps lop)
    (hNB : N ≤ B)
    (hnd : ∀ y ∈ flattenNeed nd, y < B ∧ y ∉ flattenNeed ned')
    (hlr : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x < B ∧ x ∉ flattenNeed nd)
    (hfit : ∀ m m', Holds nd q.v m' → (fillNeed f ned' q.v m').isSome = (fillReq m q).isSome)
    (hsem : ∀ m m', Agree N m m' → Holds nd q.v m' →
      FRel N (fillReq m q) ((fillNeed f ned' q.v m').bind (lopS lop))) :
    OpsSem N (fun a => Holds nd q.v a) (K ++ lop) [q] := by
  refine ⟨(hK.1.append hlop).ends, ?_⟩
  intro σ O scry st tr m m' hA hp
  rw [fills_one, runOps_append_end O scry K hK.1.ends]
  have hf := hsem m m' hA hp
  have hi := hfit m m' hp
  have hk := hK.2 σ O scry st tr m' hp
  cases e1 : fillReq m q with
  | none =>
    rw [e1] at hi
    have e2 : fillNeed f ned' q.v m' = none := by
      cases e : fillNeed f ned' q.v m' with
      | none => rfl
      | some _ => rw [e] at hi; cases hi
    rw [e2] at hk
    obtain ⟨m3, h3⟩ := hk
    exact ⟨m3, by rw [h3]; rfl⟩
  | some m2 =>
    rw [e1] at hf
    cases e2 : fillNeed f ned' q.v m' with
    | none => rw [e2] at hf; exact hf.elim
    | some m2' =>
      rw [e2] at hf hk
      obtain ⟨m4', e4', hA4'⟩ := hf.some_left
      obtain ⟨m3, h3, hA3⟩ := hk
      have hl := lopS_agree lop m2' m3 hA3 (fun p hp x hx => (hlr p hp x hx).1)
      have e4'' : lopS lop m2' = some m4' := e4'
      rw [e4''] at hl
      obtain ⟨m4, e4, hA4⟩ := hl.some_left
      rw [h3]
      refine ⟨m4, runOps_lopS O scry st tr lop m3 m4 e4, Agree.trans hA4' (hA4.le hNB), ?_⟩
      refine Holds.congr nd q.v m' m4 (fun y hy => ?_) hp
      exact (lopS_get lop m3 m4 e4 y (fun p hp hx => (hlr p hp y hx).2 hy)).trans
        ((hA3 y (hnd y hy).1).trans (fillNeed_get f ned' q.v m' m2' e2 y (hnd y hy).2))

/-! ## 3. The looks that `+coerce-sure` drops -/

/-- The noun at an axis of a cell: the way of `+cap`, then the axis `+mas`. -/
theorem slot_cell_cap {a : Nat} (ha : 2 ≤ a) (x y : Noun) :
    slot? a (Noun.cell x y) = if cap a = 2 then slot? (mas a) x else slot? (mas a) y := by
  rw [slot_capmas ha]
  rcases cap_cases a ha with e | e
  · rw [e, zslot_two]; rfl
  · rw [e, zslot_three]; rfl

/-- An axis that `+axe-in-need` finds in the input need is in every noun that the need fits. -/
theorem axeInNeedL_slot : ∀ (a : Nat) (ned : Need) (v : Noun), 1 ≤ a → fits ned v = true →
    axeInNeedL a ned = some true → (slot? a v).isSome = true := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ned v ha hf h
    by_cases h1 : a ≤ 1
    · have e : a = 1 := by omega
      subst e; simp
    · rw [axeInNeedL.eq_def, dite_eq_right h1] at h
      have h2 : 2 ≤ a := by omega
      have hm := mas_lt a h2
      have hp := mas_pos a h2
      cases ned with
      | none => simp at h
      | this r => simp at h
      | lax g r hh t => simp at h
      | pair p q =>
        cases v with
        | atom k => simp [fits] at hf
        | cell x y =>
          simp only [fits, Bool.and_eq_true] at hf
          rw [slot_cell_cap h2]
          try dsimp only at h
          by_cases hc : cap a = 2
          · rw [ite_eq_left hc] at h ⊢; exact ih (mas a) hm p x hp hf.1 h
          · rw [ite_eq_right hc] at h ⊢; exact ih (mas a) hm q y hp hf.2 h
      | both r hh t =>
        cases v with
        | atom k => simp [fits] at hf
        | cell x y =>
          simp only [fits, Bool.and_eq_true] at hf
          rw [slot_cell_cap h2]
          try dsimp only at h
          by_cases hc : cap a = 2
          · rw [ite_eq_left hc] at h ⊢; exact ih (mas a) hm hh x hp hf.1 h
          · rw [ite_eq_right hc] at h ⊢; exact ih (mas a) hm t y hp hf.2 h

/-- An axis that `+axe-in-less-cape` finds in a NORMALIZED cape is in every noun that the sock
fits.  (For the cape `[| |]` it says that the axis 2 is in, and `Fits` lets an atom through.) -/
theorem axeInCape_slot : ∀ (a : Nat) (c : Cape) (d n : Noun), 1 ≤ a → capeNorm c = true → FitsCape c d n →
    axeInCape a c = true → (slot? a n).isSome = true := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro c d n ha hn hf h
    by_cases h1 : a ≤ 1
    · have e : a = 1 := by omega
      subst e; simp
    · rw [axeInCape.eq_def, dite_eq_right h1] at h
      have h2 : 2 ≤ a := by omega
      cases c with
      | yes => simp at h
      | no => simp at h
      | cell ch ct =>
        simp only [capeNorm, Bool.and_eq_true, Bool.not_eq_true'] at hn
        have hf' : (ch.isNo && ct.isNo) = true ∨
            ∃ dh dt nh nt, d = C dh dt ∧ n = C nh nt ∧ FitsCape ch dh nh ∧ FitsCape ct dt nt := hf
        rcases hf' with e | ⟨dh, dt, nh, nt, rfl, rfl, f1, f2⟩
        · rw [hn.1.1] at e; cases e
        · show (slot? a (Noun.cell nh nt)).isSome = true
          rw [slot_cell_cap h2]
          try dsimp only at h
          by_cases hc : cap a = 2
          · rw [ite_eq_left hc] at h ⊢; exact ih (mas a) (mas_lt a h2) ch dh nh (mas_pos a h2) hn.1.2 f1 h
          · rw [ite_eq_right hc] at h ⊢; exact ih (mas a) (mas_lt a h2) ct dt nt (mas_pos a h2) hn.2 f2 h

/-- One step of the fold of `coerceLok`. -/
def lokStep (less : Cape) (ned : Need) (acc : Option LS) (axe : Nat) : Option LS :=
  acc.bind fun s => (axeInLessCape axe less).bind fun inLess => if inLess then some s else
    if axe = 0 then Option.none else (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe

theorem coerceLok_eq (lok : LS) (less : Cape) (ned : Need) :
    coerceLok lok less ned = (looks lok).foldl (lokStep less ned) (some HoonSet.empty) := rfl

theorem lokFold_mem (less : Cape) (ned : Need) : ∀ (L : List Nat) (s0 l' : LS),
    L.foldl (lokStep less ned) (some s0) = some l' →
    (∀ a ∈ HoonSet.toList l', a ∈ HoonSet.toList s0 ∨ a ∈ L) ∧
    (∀ a ∈ HoonSet.toList s0, a ∈ HoonSet.toList l') ∧
    (∀ a ∈ L, a ∉ HoonSet.toList l' → 1 ≤ a ∧ (axeInCape a less = true ∨ axeInNeedL a ned = some true))
  | [], s0, l', h => by
    cases h
    exact ⟨fun a ha => Or.inl ha, fun a ha => ha, fun a ha => by cases ha⟩
  | x :: L, s0, l', h => by
    rw [List.foldl_cons] at h
    have hnone : ∀ (L : List Nat), L.foldl (lokStep less ned) none = none := foldl_none_fix _ (fun _ => rfl)
    have keep : lokStep less ned (some s0) x = some s0 → 1 ≤ x →
        (axeInCape x less = true ∨ axeInNeedL x ned = some true) →
        (∀ a ∈ HoonSet.toList l', a ∈ HoonSet.toList s0 ∨ a ∈ x :: L) ∧
        (∀ a ∈ HoonSet.toList s0, a ∈ HoonSet.toList l') ∧
        (∀ a ∈ x :: L, a ∉ HoonSet.toList l' →
          1 ≤ a ∧ (axeInCape a less = true ∨ axeInNeedL a ned = some true)) := by
      intro e hx1 hx2
      rw [e] at h
      obtain ⟨a1, a2, a3⟩ := lokFold_mem less ned L s0 l' h
      refine ⟨fun a ha => (a1 a ha).imp id (List.mem_cons_of_mem _), a2, fun a ha hn => ?_⟩
      rcases List.mem_cons.1 ha with e | e
      · subst e; exact ⟨hx1, hx2⟩
      · exact a3 a e hn
    by_cases hx : x = 0
    · have e : lokStep less ned (some s0) x = none := by simp [lokStep, axeInLessCape, hx]
      rw [e, hnone] at h; cases h
    · cases hc : axeInCape x less with
      | true => exact keep (by simp [lokStep, axeInLessCape, hx, hc]) (by omega) (Or.inl hc)
      | false =>
        cases hn : axeInNeedL x ned with
        | none =>
          have e : lokStep less ned (some s0) x = none := by simp [lokStep, axeInLessCape, hx, hc, hn]
          rw [e, hnone] at h; cases h
        | some b =>
          cases b with
          | true => exact keep (by simp [lokStep, axeInLessCape, hx, hc, hn]) (by omega) (Or.inr hn)
          | false =>
            have e : lokStep less ned (some s0) x = some (HoonSet.put s0 x) := by
              simp [lokStep, axeInLessCape, hx, hc, hn]
            rw [e] at h
            obtain ⟨a1, a2, a3⟩ := lokFold_mem less ned L (HoonSet.put s0 x) l' h
            refine ⟨fun a ha => ?_, fun a ha => a2 a ((HoonSet.mem_put s0 x a).2 (Or.inr ha)), fun a ha hn' => ?_⟩
            · rcases a1 a ha with e | e
              · rcases (HoonSet.mem_put s0 x a).1 e with e | e
                · exact Or.inr (by simp [e])
                · exact Or.inl e
              · exact Or.inr (List.mem_cons_of_mem _ e)
            · rcases List.mem_cons.1 ha with e | e
              · subst e; exact absurd (a2 a ((HoonSet.mem_put s0 a a).2 (Or.inl rfl))) hn'
              · exact a3 a e hn'

/-- **(B2) The looks that `+coerce-sure` drops cannot fail**: for a noun that a sock with a normalized cape fits
and that the input need fits, every look of the entry is there exactly when every look kept is. -/
theorem coerceLok_looks {lok l' : LS} {less : Cape} {ned : Need} (h : coerceLok lok less ned = some l')
    (d v : Noun) (hn : capeNorm less = true) (hf : FitsCape less d v) (hfit : fits ned v = true) :
    (HoonSet.toList lok).all (fun a => (slot? a v).isSome) =
      (HoonSet.toList l').all (fun a => (slot? a v).isSome) := by
  rw [coerceLok_eq] at h
  obtain ⟨a1, a2, a3⟩ := lokFold_mem less ned _ _ l' h
  simp only [mem_looks] at a1 a2 a3
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hall a ha
    rcases a1 a ha with e | e
    · exact absurd e (HoonSet.mem_empty a)
    · exact hall a e
  · intro hall a ha
    by_cases ha' : a ∈ HoonSet.toList l'
    · exact hall a ha'
    · obtain ⟨h1, h2⟩ := a3 a ha ha'
      rcases h2 with h2 | h2
      · exact axeInCape_slot a less d v h1 hn hf h2
      · exact axeInNeedL_slot a ned v h1 hfit h2

/-! ## 4. `+sure-require-look` keeps (LAXFLAT) -/

theorem noLax_flatN : ∀ (n : Need), noLax n = true → laxFlat n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    simp [laxFlat, noLax_flatN p h.1, noLax_flatN q h.2]
  | Need.both _ p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    simp [laxFlat, noLax_flatN p h.1, noLax_flatN q h.2]
  | Need.lax _ _ _ _, h => by simp [noLax] at h

theorem laxFlat_split3 (n : Need) (hl : n.isLax = false) (h : laxFlat n = true) :
    laxFlat (split3 n).2.1 = true ∧ laxFlat (split3 n).2.2 = true := by
  cases n with
  | none => exact ⟨rfl, rfl⟩
  | this r => exact ⟨rfl, rfl⟩
  | pair p q => simpa [split3, laxFlat] using h
  | both r p q => simpa [split3, laxFlat] using h
  | lax g r p q => cases hl

theorem laxFlat_consNeed (a b : Need) (ha : laxFlat a = true) (hb : laxFlat b = true) :
    laxFlat (consNeed a b) = true := by
  unfold consNeed
  split
  · rfl
  · simp [laxFlat, ha, hb]

theorem laxFlat_wrapN (o : Option Nat) (n : Need) (h : laxFlat n = true) : laxFlat (wrapN o n) = true := by
  cases o with
  | none => exact h
  | some r =>
    cases n with
    | pair p q => simpa [wrapN, laxFlat] using h
    | none => rfl
    | this d => rfl
    | both d p q => rfl
    | lax g d p q => rfl

/-- The loop of `+sure-require-look` at one axis keeps (LAXFLAT): a `%lax` part is kept as it is, or replaced
by a register. -/
theorem lookPath_laxFlat : ∀ (axe : Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → laxFlat n = true → laxFlat n' = true
  | axe, n, lop, g, g', n', lop', h, hn => by
    by_cases h1 : axe ≤ 1
    · rw [lookPath.eq_def] at h
      simp only [h1, dite_true] at h
      cases n with
      | none =>
        obtain ⟨r, g1, e1, h⟩ := bindC_some h
        have h' : some ((Need.this r, lop), g1) = some ((n', lop'), g') := h
        cases h'
        rfl
      | this r =>
        have h' : some ((Need.this r, lop), g) = some ((n', lop'), g') := h
        cases h'
        rfl
      | pair p q =>
        have h' : some ((Need.pair p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact hn
      | both r p q =>
        have h' : some ((Need.both r p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact hn
      | lax gg r p q =>
        have h' : some ((Need.lax gg r p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact hn
    · cases hl : n.isLax with
      | true =>
        cases n with
        | lax gg r p q =>
          rw [lookPath.eq_def] at h
          simp only [h1, dite_false] at h
          obtain ⟨w, g1, e1, h⟩ := bindC_some h
          exact noLax_flatN _ (lookPath_nolax axe _ _ g1 g' n' lop' h rfl).1
        | none => cases hl
        | this r => cases hl
        | pair p q => cases hl
        | both r p q => cases hl
      | false =>
        rw [lookPath_step n hl axe h1 lop] at h
        obtain ⟨hs1, hs2⟩ := laxFlat_split3 n hl hn
        by_cases hc : cap axe = 2
        · rw [ite_eq_left hc] at h
          obtain ⟨xl, g1, e1, h⟩ := bindC_some h
          obtain ⟨x, lop1⟩ := xl
          have h' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          cases h'
          exact laxFlat_wrapN _ _ (laxFlat_consNeed _ _ (lookPath_laxFlat (mas axe) _ lop g g' x _ e1 hs1) hs2)
        · rw [ite_eq_right hc] at h
          obtain ⟨xl, g1, e1, h⟩ := bindC_some h
          obtain ⟨x, lop1⟩ := xl
          have h' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          cases h'
          exact laxFlat_wrapN _ _ (laxFlat_consNeed _ _ hs1 (lookPath_laxFlat (mas axe) _ lop g g' x _ e1 hs2))
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem lookFold_laxFlat : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') → laxFlat n = true → laxFlat n' = true
  | [], n, lop, g, g', n', lop', h, hn => by
    have h' : some ((n, lop), g) = some ((n', lop'), g') := h
    cases h'
    exact hn
  | a :: l, n, lop, g, g', n', lop', h, hn => by
    simp only [lookFold] at h
    obtain ⟨⟨m, lop1⟩, g1, e1, h2⟩ := bindC_some h
    unfold lookStep at e1
    by_cases ha : a = 1
    · rw [ite_eq_left ha] at e1
      have e1' : some ((n, lop), g) = some ((m, lop1), g1) := e1
      cases e1'
      exact lookFold_laxFlat l _ _ _ g' n' lop' h2 hn
    · rw [ite_eq_right ha] at e1
      by_cases h0 : a = 0
      · rw [ite_eq_left h0] at e1; cases e1
      · rw [ite_eq_right h0] at e1
        exact lookFold_laxFlat l _ _ _ g' n' lop' h2 (lookPath_laxFlat a n lop g g1 m _ e1 hn)

/-- **`+sure-require-look` keeps (LAXFLAT).** -/
theorem sureRequireLook_laxFlat {sur : Sure LS} {g g' : Gen TM} {n' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((n', lop), g')) (hn : laxFlat sur.ned = true) : laxFlat n' = true := by
  rw [sureRequireLook_eq] at h
  exact lookFold_laxFlat _ _ _ g g' n' lop h hn

/-! ## 4b.  The law of `+lax-open` (change (A))

`+lax-open` opens the `%lax` needs of the need of an entry that a kept look goes into while
the function's need is plain cells: the opened `%lax` is the cell of its halves, and `+lax-parts` (1 in the
flag, 0 in the register of the whole noun) goes in front of the ops of the looks.  Under (LAXFLAT), for a noun
that fits the function's need: filling the need of the entry in a form that takes the opened parts in parts is
filling the opened need and then running the ops, to the same store. -/

/-- Filling a need commutes with moves and immediates that name none of its registers. -/
theorem fillNeed_lopS (f : Form) (n : Need) (v : Noun) (K : List Pole) (m : Regs)
    (h : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∉ flattenNeed n) :
    (fillNeed f n v m).bind (lopS K) = (lopS K m).bind (fillNeed f n v) :=
  fillNeed_comm f (lopS K) n v m (fun r hr x m => lopS_put r x K m (fun p hp hx => h p hp r hx hr))

/-- The two puts of `+lax-parts`: 1 in the flag, 0 in the register of the whole noun. -/
def putGR (g r : Nat) (m : Regs) : Regs := HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0))

theorem fillNeed_putGR (f : Form) (g r : Nat) (n : Need) (v : Noun) (m : Regs) (hg : g ∉ flattenNeed n)
    (hr : r ∉ flattenNeed n) : fillNeed f n v (putGR g r m) = (fillNeed f n v m).map (putGR g r) := by
  unfold putGR
  rw [fillNeed_put f r _ n v _ hr, fillNeed_put f g _ n v _ hg]
  cases fillNeed f n v m <;> rfl

theorem lopS_putGR (g r : Nat) (K : List Pole) (m : Regs) (hg : ∀ p ∈ K, g ∉ Opt.poleRegs p)
    (hr : ∀ p ∈ K, r ∉ Opt.poleRegs p) : lopS K (putGR g r m) = (lopS K m).map (putGR g r) := by
  unfold putGR
  rw [lopS_put r _ K _ hr, lopS_put g _ K _ hg]
  cases lopS K m <;> rfl

theorem fits_consNeed (p q : Need) (a b : Noun) : fits (consNeed p q) (Noun.cell a b) = (fits p a && fits q b) := by
  unfold consNeed
  split
  · rename_i h; rw [h.1, h.2]; rfl
  · rfl

/-- Immediates into registers that a list of moves and immediates does not name commute with the list. -/
theorem lopS_imm_comm (K : List Pole) : ∀ (P : List Pole) (m : Regs),
    (∀ p ∈ P, ∃ n d, p = Pole.imm n d ∧ ∀ q ∈ K, d ∉ Opt.poleRegs q) →
    (lopS P m).bind (lopS K) = (lopS K m).bind (lopS P)
  | [], m, _ => by
    show lopS K m = (lopS K m).bind (lopS [])
    rw [bind_lopS_nil]
  | p :: P, m, h => by
    obtain ⟨n, d, rfl, hd⟩ := h p (List.mem_cons_self ..)
    simp only [lopS]
    rw [lopS_imm_comm K P _ (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')), lopS_put d _ K m hd]
    cases lopS K m <;> rfl

/-- What one look of `+lax-open` leaves, for the need `tgt` of the entry against the function's need `ned`. -/
def OpenLaw (ned tgt opn : Need) (pre : List Pole) : Prop :=
  laxFlat opn = true ∧
  (∀ p ∈ pre, ∃ n d, p = Pole.imm n d ∧ d ∈ flattenNeed tgt ∧ d ∉ flattenNeed opn) ∧
  (∀ v, fits ned v = true → fits opn v = fits tgt v) ∧
  ∀ (f : Form), (∀ y ∈ flattenNeed tgt, y ∉ flattenNeed opn → f.isWhole y = false ∧ f.rest y = A 0) →
    ∀ (v : Noun) (m : Regs), fits ned v = true → fillNeed f tgt v m = (fillNeed f opn v m).bind (lopS pre)

theorem OpenLaw.refl (ned tgt : Need) (h : laxFlat tgt = true) : OpenLaw ned tgt tgt [] :=
  ⟨h, (by intro p hp; cases hp), fun _ _ => rfl, fun _ _ _ _ _ => (bind_lopS_nil _).symm⟩

/-- **One look of `+lax-open`**, under (LAXFLAT): the ops it puts in front of `lop` are immediates into
registers of the need it is given that the opened need has no more, and they turn the opened need filled into
the need filled, for a noun that fits the function's need. -/
theorem laxOpenPath_sem (ned tgt : Need) (axe : Nat) (lop : List Pole)
    (hf : laxFlat tgt = true) (hnd : (flattenNeed tgt).Nodup) :
    ∃ pre, (laxOpenPath ned tgt axe lop).2 = pre ++ lop ∧ OpenLaw ned tgt (laxOpenPath ned tgt axe lop).1 pre := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact ⟨[], rfl, OpenLaw.refl _ _ hf⟩
  | case2 p q g r h t axe lop _ _ kl ih =>
    have hnd' : (g :: r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    obtain ⟨hg, hnd1⟩ := List.nodup_cons.1 hnd'
    obtain ⟨hr, hnd2⟩ := List.nodup_cons.1 hnd1
    obtain ⟨hh, ht, hdj⟩ := List.nodup_append.1 hnd2
    have hfl : flatN h = true ∧ flatN t = true := by simpa [laxFlat] using hf
    obtain ⟨pre', hk, ihf, ihr, ihv, ihs⟩ := ih (flatN_laxFlat h hfl.1) hh
    have hsub : ∀ x ∈ flattenNeed kl.1, x ∈ flattenNeed h := fun x hx =>
      (laxOpenPath_sub p h (mas axe) (laxPartsOps g r ++ lop)).subset hx
    have hgk : g ∉ flattenNeed kl.1 ++ flattenNeed t := fun e => hg (List.mem_cons_of_mem _ (by
      rcases List.mem_append.1 e with e | e
      · exact List.mem_append_left _ (hsub _ e)
      · exact List.mem_append_right _ e))
    have hrk : r ∉ flattenNeed kl.1 ++ flattenNeed t := fun e => hr (by
      rcases List.mem_append.1 e with e | e
      · exact List.mem_append_left _ (hsub _ e)
      · exact List.mem_append_right _ e)
    have hfo : flattenNeed (consNeed kl.1 t) = flattenNeed kl.1 ++ flattenNeed t := flatten_consNeedL _ _
    refine ⟨pre' ++ laxPartsOps g r, ?_, laxFlat_consNeed _ _ ihf (flatN_laxFlat t hfl.2), ?_, ?_, ?_⟩
    · show kl.2 = _
      rw [hk, List.append_assoc]
    · intro q' hq
      show ∃ n d, q' = Pole.imm n d ∧ d ∈ g :: r :: (flattenNeed h ++ flattenNeed t) ∧
        d ∉ flattenNeed (consNeed kl.1 t)
      rw [hfo]
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨n, d, e, h1, h2⟩ := ihr q' hq
        refine ⟨n, d, e, by simp [h1], fun e' => ?_⟩
        rcases List.mem_append.1 e' with e' | e'
        · exact h2 e'
        · exact hdj d h1 d e' rfl
      · simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, _, rfl, by simp, hgk⟩
        · exact ⟨_, _, rfl, by simp, hrk⟩
    · intro v hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show fits (consNeed kl.1 t) (Noun.cell a b) = true
        rw [fits_consNeed, ihv a hv'.1, flatN_fits h a hfl.1, flatN_fits t b hfl.2] <;> rfl
    · intro f hfm v m hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show fillNeed f (Need.lax g r h t) (Noun.cell a b) m =
          (fillNeed f (consNeed kl.1 t) (Noun.cell a b) m).bind (lopS (pre' ++ laxPartsOps g r))
        have hfg := hfm g (by simp [flattenNeed]) (by rw [hfo]; exact hgk)
        have hfr := hfm r (by simp [flattenNeed]) (by rw [hfo]; exact hrk)
        have e0 : ∀ m : Regs, HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0)) = putGR g r m := fun _ => rfl
        rw [fillNeed_lax_cell, ite_eq_right (by simp [hfg.1, flatN_fits h a hfl.1, flatN_fits t b hfl.2]), hfr.2, e0,
          fillNeed_consNeed, bind_lopS_append,
          ihs f (fun y hy hy' => hfm y (by simp [flattenNeed, hy]) (by
            rw [hfo]; intro e
            rcases List.mem_append.1 e with e | e
            · exact hy' e
            · exact hdj y hy y e rfl)) a _ hv'.1,
          fillNeed_putGR f g r kl.1 a m (fun e => hgk (List.mem_append_left _ e))
            (fun e => hrk (List.mem_append_left _ e))]
        cases e1 : fillNeed f kl.1 a m with
        | none => rfl
        | some m1 =>
          simp only [Option.map_some, Option.bind_some]
          have hpg : ∀ q' ∈ pre', g ∉ Opt.poleRegs q' := fun q' hq e => by
            obtain ⟨n, d, rfl, h1, _⟩ := ihr q' hq
            simp only [Opt.poleRegs, List.mem_singleton] at e
            subst e
            exact hg (List.mem_cons_of_mem _ (List.mem_append_left _ h1))
          have hpr : ∀ q' ∈ pre', r ∉ Opt.poleRegs q' := fun q' hq e => by
            obtain ⟨n, d, rfl, h1, _⟩ := ihr q' hq
            simp only [Opt.poleRegs, List.mem_singleton] at e
            subst e
            exact hr (List.mem_append_left _ h1)
          have hpt : ∀ q' ∈ pre', ∀ x ∈ Opt.poleRegs q', x ∉ flattenNeed t := fun q' hq x hx e => by
            obtain ⟨n, d, rfl, h1, _⟩ := ihr q' hq
            simp only [Opt.poleRegs, List.mem_singleton] at hx
            subst hx
            exact hdj x h1 x e rfl
          rw [lopS_putGR g r pre' m1 hpg hpr, fillNeed_lopS f t b pre' m1 hpt]
          cases e2 : lopS pre' m1 with
          | none => rfl
          | some m2 =>
            simp only [Option.map_some, Option.bind_some]
            rw [fillNeed_putGR f g r t b m2 (fun e => hgk (List.mem_append_right _ e))
              (fun e => hrk (List.mem_append_right _ e))]
            cases fillNeed f t b m2 <;> rfl
  | case3 p q g r h t axe lop _ _ kl ih =>
    have hnd' : (g :: r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    obtain ⟨hg, hnd1⟩ := List.nodup_cons.1 hnd'
    obtain ⟨hr, hnd2⟩ := List.nodup_cons.1 hnd1
    obtain ⟨hh, ht, hdj⟩ := List.nodup_append.1 hnd2
    have hfl : flatN h = true ∧ flatN t = true := by simpa [laxFlat] using hf
    obtain ⟨pre', hk, ihf, ihr, ihv, ihs⟩ := ih (flatN_laxFlat t hfl.2) ht
    have hsub : ∀ x ∈ flattenNeed kl.1, x ∈ flattenNeed t := fun x hx =>
      (laxOpenPath_sub q t (mas axe) (laxPartsOps g r ++ lop)).subset hx
    have hgk : g ∉ flattenNeed h ++ flattenNeed kl.1 := fun e => hg (List.mem_cons_of_mem _ (by
      rcases List.mem_append.1 e with e | e
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (hsub _ e)))
    have hrk : r ∉ flattenNeed h ++ flattenNeed kl.1 := fun e => hr (by
      rcases List.mem_append.1 e with e | e
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (hsub _ e))
    have hfo : flattenNeed (consNeed h kl.1) = flattenNeed h ++ flattenNeed kl.1 := flatten_consNeedL _ _
    refine ⟨pre' ++ laxPartsOps g r, ?_, laxFlat_consNeed _ _ (flatN_laxFlat h hfl.1) ihf, ?_, ?_, ?_⟩
    · show kl.2 = _
      rw [hk, List.append_assoc]
    · intro q' hq
      show ∃ n d, q' = Pole.imm n d ∧ d ∈ g :: r :: (flattenNeed h ++ flattenNeed t) ∧
        d ∉ flattenNeed (consNeed h kl.1)
      rw [hfo]
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨n, d, e, h1, h2⟩ := ihr q' hq
        refine ⟨n, d, e, by simp [h1], fun e' => ?_⟩
        rcases List.mem_append.1 e' with e' | e'
        · exact hdj d e' d h1 rfl
        · exact h2 e'
      · simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, _, rfl, by simp, hgk⟩
        · exact ⟨_, _, rfl, by simp, hrk⟩
    · intro v hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show fits (consNeed h kl.1) (Noun.cell a b) = true
        rw [fits_consNeed, ihv b hv'.2, flatN_fits h a hfl.1, flatN_fits t b hfl.2] <;> rfl
    · intro f hfm v m hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show fillNeed f (Need.lax g r h t) (Noun.cell a b) m =
          (fillNeed f (consNeed h kl.1) (Noun.cell a b) m).bind (lopS (pre' ++ laxPartsOps g r))
        have hfg := hfm g (by simp [flattenNeed]) (by rw [hfo]; exact hgk)
        have hfr := hfm r (by simp [flattenNeed]) (by rw [hfo]; exact hrk)
        have e0 : ∀ m : Regs, HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0)) = putGR g r m := fun _ => rfl
        rw [fillNeed_lax_cell, ite_eq_right (by simp [hfg.1, flatN_fits h a hfl.1, flatN_fits t b hfl.2]), hfr.2, e0,
          fillNeed_consNeed, bind_lopS_append,
          fillNeed_putGR f g r h a m (fun e => hgk (List.mem_append_left _ e))
            (fun e => hrk (List.mem_append_left _ e))]
        cases e1 : fillNeed f h a m with
        | none => rfl
        | some m1 =>
          simp only [Option.map_some, Option.bind_some]
          have hpg : ∀ q' ∈ pre', g ∉ Opt.poleRegs q' := fun q' hq e => by
            obtain ⟨n, d, rfl, h1, _⟩ := ihr q' hq
            simp only [Opt.poleRegs, List.mem_singleton] at e
            subst e
            exact hg (List.mem_cons_of_mem _ (List.mem_append_right _ h1))
          have hpr : ∀ q' ∈ pre', r ∉ Opt.poleRegs q' := fun q' hq e => by
            obtain ⟨n, d, rfl, h1, _⟩ := ihr q' hq
            simp only [Opt.poleRegs, List.mem_singleton] at e
            subst e
            exact hr (List.mem_append_right _ h1)
          rw [ihs f (fun y hy hy' => hfm y (by simp [flattenNeed, hy]) (by
              rw [hfo]; intro e
              rcases List.mem_append.1 e with e | e
              · exact hdj y e y hy rfl
              · exact hy' e)) b _ hv'.2,
            fillNeed_putGR f g r kl.1 b m1 (fun e => hgk (List.mem_append_right _ e))
              (fun e => hrk (List.mem_append_right _ e))]
          cases e2 : fillNeed f kl.1 b m1 with
          | none => rfl
          | some m2 =>
            simp only [Option.map_some, Option.bind_some]
            rw [lopS_putGR g r pre' m2 hpg hpr]
            cases lopS pre' m2 <;> rfl
  | case4 => exact ⟨[], rfl, OpenLaw.refl _ _ hf⟩
  | case5 p q tp tq axe lop _ _ kl ih =>
    have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
    obtain ⟨hh, ht, hdj⟩ := List.nodup_append.1 hnd'
    have hfl : laxFlat tp = true ∧ laxFlat tq = true := by simpa [laxFlat] using hf
    obtain ⟨pre', hk, ihf, ihr, ihv, ihs⟩ := ih hfl.1 hh
    have hfo : flattenNeed (consNeed kl.1 tq) = flattenNeed kl.1 ++ flattenNeed tq := flatten_consNeedL _ _
    refine ⟨pre', hk, laxFlat_consNeed _ _ ihf hfl.2, ?_, ?_, ?_⟩
    · intro q' hq
      show ∃ n d, q' = Pole.imm n d ∧ d ∈ flattenNeed tp ++ flattenNeed tq ∧ d ∉ flattenNeed (consNeed kl.1 tq)
      rw [hfo]
      obtain ⟨n, d, e, h1, h2⟩ := ihr q' hq
      refine ⟨n, d, e, List.mem_append_left _ h1, fun e' => ?_⟩
      rcases List.mem_append.1 e' with e' | e'
      · exact h2 e'
      · exact hdj d h1 d e' rfl
    · intro v hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show fits (consNeed kl.1 tq) (Noun.cell a b) = fits (Need.pair tp tq) (Noun.cell a b)
        rw [fits_consNeed, ihv a hv'.1] <;> rfl
    · intro f hfm v m hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show (fillNeed f tp a m).bind (fillNeed f tq b) =
          (fillNeed f (consNeed kl.1 tq) (Noun.cell a b) m).bind (lopS pre')
        rw [fillNeed_consNeed, ihs f (fun y hy hy' => hfm y (List.mem_append_left _ hy) (by
            rw [hfo]; intro e
            rcases List.mem_append.1 e with e | e
            · exact hy' e
            · exact hdj y hy y e rfl)) a m hv'.1]
        cases e1 : fillNeed f kl.1 a m with
        | none => rfl
        | some m1 =>
          simp only [Option.bind_some]
          refine (fillNeed_lopS f tq b pre' m1 (fun q' hq x hx e => ?_)).symm
          obtain ⟨n, d, rfl, h1, _⟩ := ihr q' hq
          simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx
          exact hdj x h1 x e rfl
  | case6 p q tp tq axe lop _ _ kl ih =>
    have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
    obtain ⟨hh, ht, hdj⟩ := List.nodup_append.1 hnd'
    have hfl : laxFlat tp = true ∧ laxFlat tq = true := by simpa [laxFlat] using hf
    obtain ⟨pre', hk, ihf, ihr, ihv, ihs⟩ := ih hfl.2 ht
    have hfo : flattenNeed (consNeed tp kl.1) = flattenNeed tp ++ flattenNeed kl.1 := flatten_consNeedL _ _
    refine ⟨pre', hk, laxFlat_consNeed _ _ hfl.1 ihf, ?_, ?_, ?_⟩
    · intro q' hq
      show ∃ n d, q' = Pole.imm n d ∧ d ∈ flattenNeed tp ++ flattenNeed tq ∧ d ∉ flattenNeed (consNeed tp kl.1)
      rw [hfo]
      obtain ⟨n, d, e, h1, h2⟩ := ihr q' hq
      refine ⟨n, d, e, List.mem_append_right _ h1, fun e' => ?_⟩
      rcases List.mem_append.1 e' with e' | e'
      · exact hdj d e' d h1 rfl
      · exact h2 e'
    · intro v hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show fits (consNeed tp kl.1) (Noun.cell a b) = fits (Need.pair tp tq) (Noun.cell a b)
        rw [fits_consNeed, ihv b hv'.2] <;> rfl
    · intro f hfm v m hv
      cases v with
      | atom k => simp [fits] at hv
      | cell a b =>
        have hv' : fits p a = true ∧ fits q b = true := by simpa [fits] using hv
        show (fillNeed f tp a m).bind (fillNeed f tq b) =
          (fillNeed f (consNeed tp kl.1) (Noun.cell a b) m).bind (lopS pre')
        rw [fillNeed_consNeed]
        cases e1 : fillNeed f tp a m with
        | none => rfl
        | some m1 =>
          simp only [Option.bind_some]
          exact ihs f (fun y hy hy' => hfm y (List.mem_append_right _ hy) (by
            rw [hfo]; intro e
            rcases List.mem_append.1 e with e | e
            · exact hdj y e y hy rfl
            · exact hy' e)) b m1 hv'.2
  | case7 => exact ⟨[], rfl, OpenLaw.refl _ _ hf⟩

/-- Two openings in a row. -/
theorem OpenLaw.trans {ned tgt mid opn : Need} {pre1 pre2 : List Pole} (h1 : OpenLaw ned tgt mid pre1)
    (h2 : OpenLaw ned mid opn pre2) (hs1 : ∀ x ∈ flattenNeed mid, x ∈ flattenNeed tgt)
    (hs2 : ∀ x ∈ flattenNeed opn, x ∈ flattenNeed mid) : OpenLaw ned tgt opn (pre2 ++ pre1) := by
  obtain ⟨_, r1, v1, s1⟩ := h1
  obtain ⟨f2, r2, v2, s2⟩ := h2
  refine ⟨f2, fun p hp => ?_, fun v hv => (v2 v hv).trans (v1 v hv), fun f hfm v m hv => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨n, d, e, a, b⟩ := r2 p hp
      exact ⟨n, d, e, hs1 d a, b⟩
    · obtain ⟨n, d, e, a, b⟩ := r1 p hp
      exact ⟨n, d, e, a, fun e' => b (hs2 d e')⟩
  · rw [bind_lopS_append, s1 f (fun y hy hy' => hfm y hy (fun e => hy' (hs2 y e))) v m hv,
      s2 f (fun y hy hy' => hfm y (hs1 y hy) hy') v m hv]

theorem laxOpenFold_sem (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole), laxFlat acc.1 = true →
    (flattenNeed acc.1).Nodup →
    ∃ pre, (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2 = pre ++ acc.2 ∧
      OpenLaw ned acc.1 (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1 pre
  | [], acc, hf, _ => ⟨[], rfl, OpenLaw.refl _ _ hf⟩
  | a :: l, acc, hf, hnd => by
    rw [List.foldl_cons]
    obtain ⟨pre1, e1, o1⟩ := laxOpenPath_sem ned acc.1 a acc.2 hf hnd
    have hsb := laxOpenPath_sub ned acc.1 a acc.2
    obtain ⟨pre2, e2, o2⟩ := laxOpenFold_sem ned l (laxOpenPath ned acc.1 a acc.2) o1.1 (List.Nodup.sublist hsb hnd)
    refine ⟨pre2 ++ pre1, ?_, o1.trans o2 (fun x hx => hsb.subset hx)
      (fun x hx => (laxOpenFold_sub ned l _).subset hx)⟩
    rw [e2, e1, List.append_assoc]

/-- **The law of `+lax-open`**, under (LAXFLAT): the opened need meets (LAXFLAT); the ops are immediates into
registers of the need of the entry that the opened need has no more; a noun that fits the function's need fits
the two needs alike; and for such a noun, in a form that takes the opened parts in parts, filling the need of
the entry is filling the opened need and then running the ops. -/
theorem laxOpen_sem (ned tgt : Need) (lok : List Nat) (hf : laxFlat tgt = true) (hnd : (flattenNeed tgt).Nodup) :
    OpenLaw ned tgt (laxOpen ned tgt lok).1 (laxOpen ned tgt lok).2 := by
  obtain ⟨pre, e, o⟩ := laxOpenFold_sem ned lok (tgt, []) hf hnd
  have e' : (laxOpen ned tgt lok).2 = pre := by rw [← List.append_nil pre]; exact e
  rw [e']
  exact o

/-! ## 5. The law of the gate -/

/-- What the gate assumes of the state and keeps: the registers of the input need are at or above `N`, below
`re-gen`, and no proxies. -/
def CoJ (N : Nat) (nedF : Need) (g : Gen TM) : Prop :=
  ∀ y ∈ flattenNeed nedF, N ≤ y ∧ y < g.re ∧ HoonMap.get g.cond y = none

/-- A request with the looks that `+coerce-sure` keeps is the request, where the looks dropped are there. -/
theorem fillReq_lok {m : Regs} {o : Nat} {sur : Sure LS} {lok : LS} {v : Noun} {f : Form}
    (h : (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) =
      (HoonSet.toList lok).all (fun a => (slot? a v).isSome)) :
    fillReq m ⟨o, sur, v, f⟩ = fillReq m ⟨o, ⟨sur.ned, lok⟩, v, f⟩ := by
  unfold fillReq
  simp only [h]

/-- **Conses in front of ops**: on a store that holds the noun by the need given, the conses run first, and
then the store holds the noun by the need with the consed registers. -/
theorem opsSem_kon {N : Nat} {g g' : Gen TM} {ned bot : Need} {kon K : List Pole} {v : Noun} {L : List Req}
    (hk : KonSem g g' ned bot kon) (hN : N ≤ g.re) (h : OpsSem N (fun a => Holds bot v a) K L) :
    OpsSem N (fun a => Holds ned v a) (kon ++ K) L := by
  refine ⟨endsPlain_app h.1 hk.plain.ends, ?_⟩
  intro σ O scry st tr m m' hA hp
  obtain ⟨M2, r2, f2, H2⟩ := hk.sem O scry st tr v m' hp
  have hA2 : Agree N m M2 := fun x hx => (f2 x (Or.inl (by omega))).trans (hA x hx)
  have a := h.2 O scry st tr m M2 hA2 H2
  rw [runOps_append_end O scry kon hk.plain.ends, r2]
  simp only [Option.bind_some]
  cases e : fills m L with
  | none => rw [e] at a; exact a
  | some m2 =>
    rw [e] at a
    obtain ⟨m3', h1, h2, h3⟩ := a
    exact ⟨m3', h1, h2, hk.back v m3' h3⟩

/-- **(B) The law of the gate of `+coerce-lazy` at one entry** (`+coerce-sure`, at a block that
is no soft label), for a subject that a sock with a normalized cape fits.  The gate hands back the need `r.1`
with the registers that `+whole-pre` consed and the conses `r.2` (`KonSem`, made from the state `ga` to `gb`).
The ops `K0` that the gate itself puts in front of the block of the entry do, in the open code, what the
request of the entry about the subject does, in the form of the entry, on a store where the registers of
`r.1` hold the parts of the subject: on the store behind the conses.  No proxy is made, and no op of `K0`
writes a consed register. -/
theorem coerce_gate (N : Nat) (nedF : Need) (less : Cape) (d subj : Noun) (hcn : capeNorm less = true)
    (hfit : FitsCape less d subj) (o : Nat) (sur : Sure LS) (g g' : Gen TM) (r : Need × List Pole)
    (h : coerceGate nedF less o sur g = some (r, g')) (hlf : laxFlat sur.ned = true)
    (hJ : CoJ N nedF g) (hw : WalkPre N g [⟨o, sur, subj, whole⟩]) :
    ∃ ga gb fe K0, KonSem ga gb nedF r.1 r.2 ∧ g.re ≤ ga.re ∧ gb.re ≤ g'.re ∧
      Wk N (fun a => Holds r.1 subj a) (fun _ => False) g g' [⟨o, sur, subj, fe⟩] (at1 o K0) ∧
      (∀ x ∈ K0.filterMap Opt.aliasDst, x < ga.re ∨ gb.re ≤ x) ∧ CoJ N nedF g' := by
  unfold coerceGate at h
  obtain ⟨lok, g0, h0, h⟩ := bindC_some h
  have h0' : coerceLok sur.lok less nedF = some lok ∧ g0 = g := by
    have h0'' : (coerceLok sur.lok less nedF).map (fun l => (l, g)) = some (lok, g0) := h0
    cases e : coerceLok sur.lok less nedF with
    | none => rw [e] at h0''; cases h0''
    | some l => rw [e] at h0''; cases h0''; exact ⟨rfl, rfl⟩
  obtain ⟨hlok, e0⟩ := h0'
  rw [e0] at h
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨o, sur, subj, whole⟩ : Req)] := fun x hx => by
    simp [regsOf, hx]
  have hsl : ∀ x ∈ flattenNeed sur.ned, x < N := fun x hx => hw.lt x (hin x hx)
  -- `+lax-open`: the opened need and the ops of `+lax-parts`
  have hopen := laxOpen_sem nedF sur.ned (looks lok) hlf hnd
  have hsubO := laxOpen_sub nedF sur.ned (looks lok)
  cases hop : laxOpen nedF sur.ned (looks lok) with
  | mk opn pre =>
  rw [hop] at h hopen hsubO
  dsimp only at h hopen hsubO
  obtain ⟨hlfO, hpreR, hfitO, hpreS⟩ := hopen
  obtain ⟨⟨ned', lop0⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  obtain ⟨ua, g2, h2, h3⟩ := bindC_some h
  obtain ⟨⟨bot, kon0⟩, g3, hwp, h3⟩ := bindC_some h3
  dsimp only at h3
  obtain ⟨ub, g4, h3, hfin⟩ := bindC_some h3
  have hfin' : some ((if (kon0.isEmpty || g4.drop) = true then (nedF, ([] : List Pole)) else (bot, kon0)), g4) =
      some (r, g') := hfin
  have hr : r = (if (kon0.isEmpty || g4.drop) = true then (nedF, ([] : List Pole)) else (bot, kon0)) := by
    injection hfin' with e
    exact (congrArg Prod.fst e).symm
  have e4 : g4 = g' := by
    injection hfin' with e
    exact congrArg Prod.snd e
  rw [e4] at h3 hr
  obtain ⟨hg1, hre1, hnd', hreg'0, hlreg0, hfitL, X, _, hsem⟩ :=
    sureRequireLook_sem (⟨opn, lok⟩ : Sure LS) g g1 ned' lop0 h1 (List.Nodup.sublist hsubO hnd)
      (fun x hx => Nat.lt_of_lt_of_le (hsl x (hsubO.subset hx)) hw.re)
  have hreg' : ∀ x ∈ flattenNeed ned', x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) := fun x hx =>
    (hreg'0 x hx).imp (fun h' => hsubO.subset h') id
  have hlf' : laxFlat ned' = true := sureRequireLook_laxFlat (sur := ⟨opn, lok⟩) h1 hlfO
  -- the ops in front of the block: those of `+lax-parts`, then those of the looks
  have hlop : ∃ lop, lop = pre ++ lop0 := ⟨_, rfl⟩
  obtain ⟨lop, elop⟩ := hlop
  rw [← elop] at h2
  have hlreg : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) := by
    intro p hp x hx
    rw [elop] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨n, d, rfl, hd, _⟩ := hpreR p hp
      simp only [Opt.poleRegs, List.mem_singleton] at hx
      subst hx
      exact Or.inl hd
    · exact (hlreg0 p hp x hx).imp (fun h' => hsubO.subset h') id
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have hP1 := prep_addOps g1 g2 o lop hd1 h2
  have hd2 : g2.drop = false := by rw [hP1.rest]; exact hd1
  have hre2 : g1.re ≤ g2.re := hP1.re_le
  have hNre : N ≤ g.re := hw.re
  -- `+whole-pre`: the need with the consed registers, and the conses
  obtain ⟨kon, ek, KS⟩ := wholePre_sem nedF ned' [] g2 g3 bot kon0 hwp
    (fun y hy => by have := (hJ y hy).2.1; omega)
  rw [List.nil_append] at ek
  have hre3 : g2.re ≤ g3.re := KS.re_le
  obtain ⟨n3, e3⟩ := KS.gen
  have hn3 : g2.re ≤ n3 := by
    have := KS.re_le
    rw [e3] at this
    exact this
  have hd3 : g3.drop = false := by rw [e3]; exact hd2
  have hP23 : Prep (fun _ => []) g2 g3 := by rw [e3]; exact Prep.re g2 _ hn3
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some v => have := hw.ck x v e; omega
  have ufix : ∀ x, HoonMap.get g.cond x = none → unproxy g.cond x = x := fun x hn => by simp [unproxy, hn]
  -- the registers of the need returned
  have hned : ∀ x ∈ flattenNeed ned', x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ∉ flattenNeed nedF := by
    intro x hx
    rcases hreg' x hx with h' | h'
    · have := hsl x h'
      exact ⟨by have := hw.re; omega, hw.nc x (hin x h'), fun e => by have := (hJ x e).1; omega⟩
    · exact ⟨h'.2, hnone x h'.1, fun e => by have := (hJ x e).2.1; omega⟩
  -- the registers of the need with the consed registers
  have hbot : ∀ y ∈ flattenNeed bot, N ≤ y ∧ y < g3.re ∧ HoonMap.get g.cond y = none := by
    intro y hy
    rcases KS.regsB y hy with c | c
    · exact ⟨(hJ y c).1, by have := (hJ y c).2.1; omega, (hJ y c).2.2⟩
    · exact ⟨by omega, c.2, hnone y (by omega)⟩
  have hnb : ∀ x, x < g1.re → x ∉ flattenNeed nedF → x ∉ flattenNeed bot := by
    intro x hx hn hb
    rcases KS.regsB x hb with c | c
    · exact hn c
    · omega
  have hfitsF : ∀ m', Holds bot subj m' → fits nedF subj = true := fun m' hp =>
    Holds.fits nedF subj m' (KS.back subj m' hp)
  have hI : SureIn (unproxy g.cond) g3 none bot ned' :=
    ⟨hd3, hnd', fun y hy => by have := (hned y hy).1; omega,
      fun y hy => ⟨(hbot y hy).2.1, fun e => hnb y (hned y e).1 (hned y e).2.2 hy, ufix y (hbot y hy).2.2⟩,
      (fun u' hu' => by cases hu'), fun y hy => ufix y (hned y hy).2.1,
      fun y hy => ufix y (hnone y (by omega)), hlf'⟩
  obtain ⟨K, k, sK⟩ := sureLoopG_sem o (formParts (partFlags bot ned')) (unproxy g.cond) bot none 1 ned' g3 g' h3
    hI (formFor_exists bot ned' hnd')
  obtain ⟨hPK, hKr, hKd⟩ := k
  have hre4 : g3.re ≤ g'.re := hPK.re_le
  have hPre : Prep (fun _ => []) g g1 := by rw [hg1]; exact Prep.re g _ hre1
  have hP2 : Prep (at1 o (K ++ lop)) g g' := (((hPre.trans hP1).trans hP23).trans hPK).of_eq (fun x => by
    simp only [at1]; split <;> simp)
  have hd' : g'.drop = false := by rw [hP2.rest]; exact hw.drop
  -- what the gate hands back
  have hrb : r = (bot, kon) := by
    rw [hr, ek]
    by_cases c : (kon.isEmpty || g'.drop) = true
    · rw [ite_eq_left c]
      have hk0 : kon = [] := by
        rw [hd', Bool.or_false] at c
        exact List.isEmpty_iff.1 c
      have hsame := KS.same hk0
      rw [hk0, hsame]
    · rw [ite_eq_right c]
  have hc : g'.cond = g.cond := by rw [hP2.rest]
  have hg' : ({ g' with cond := g.cond } : Gen TM) = g' := by rw [← hc]
  have hlopr : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ∉ flattenNeed nedF := by
    intro p hp x hx
    rcases hlreg p hp x hx with h' | h'
    · have := hsl x h'
      exact ⟨by have := hw.re; omega, hw.nc x (hin x h'), fun e => by have := (hJ x e).1; omega⟩
    · exact ⟨h'.2, hnone x h'.1, fun e => by have := (hJ x e).2.1; omega⟩
  have hmem : ∀ x, ∀ p ∈ at1 o (K ++ lop) x, p ∈ K ++ lop := by
    intro x p hp
    unfold at1 at hp
    split at hp
    · exact hp
    · cases hp
  have hlfix : lop.map (renPole (unproxy g.cond)) = lop := map_ren_id (fun p hp x hx => ufix x (hlopr p hp x hx).2.1)
  -- the form of the entry: the parts that `+lax-open` opened come in parts
  have hFE : ∃ F : Form, F = ⟨fun y => (turnF (formParts (partFlags bot ned')) X).isWhole y &&
      decide (y ∈ flattenNeed opn), fun _ => A 0⟩ := ⟨_, rfl⟩
  obtain ⟨F, eF⟩ := hFE
  have hFo : ∀ (v : Noun) (m : Regs), fillNeed F opn v m = fillNeed (turnF (formParts (partFlags bot ned')) X) opn v m :=
    fun v m => fillNeed_congr _ _ opn v m (fun y hy => by
      rw [eF]
      refine ⟨by simp [hy], ?_⟩
      simp only [turnF, formParts]
      split <;> rfl)
  have hFt : ∀ y ∈ flattenNeed sur.ned, y ∉ flattenNeed opn → F.isWhole y = false ∧ F.rest y = A 0 :=
    fun y _ hy => by rw [eF]; exact ⟨by simp [hy], rfl⟩
  have hopenReq : ∀ (x : Nat) (m : Regs), fits nedF subj = true →
      fillReq m ⟨x, ⟨sur.ned, lok⟩, subj, F⟩ =
        (fillReq m ⟨x, ⟨opn, lok⟩, subj, turnF (formParts (partFlags bot ned')) X⟩).bind (lopS pre) := by
    intro x m hft
    simp only [fillReq]
    split
    · rw [hpreS F hFt subj m hft, hFo]
    · rfl
  -- (CEL): the ops of `+lax-parts` and of the looks hold no split, those of `sure-loop` are guarded
  have hFr : FrontCel g g' :=
    ((FrontCel.ofBlocks (g := g) (g' := g1) (by rw [hg1])).trans
      (frontCel_addOps h2 (OpsCel.of_noSplit (fun p hp => by
        rw [elop] at hp
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨n, d, rfl, _, _⟩ := hpreR p hp
          rfl
        · exact sureRequireLook_noSplit h1 p hp)))).trans
      ((FrontCel.ofBlocks (g := g2) (g' := g3) (by rw [e3])).trans
        (sureLoopG_front o bot none 1 ned' g3 g' h3 hI.nodup hI.tlt).1)
  -- (ONCE): the ops of `+lax-parts` write registers that the opened need holds no more, those of the
  -- looks registers that the need returned holds no more, those of `sure-loop` registers of that need or new
  have hOnce : OnceK g (at1 o (K ++ lop)) := by
    have hpo := laxOpen_once nedF sur.ned (looks lok) hnd
    rw [hop] at hpo
    dsimp only at hpo
    have hlo := sureRequireLook_once (sur := (⟨opn, lok⟩ : Sure LS)) h1 (List.Nodup.sublist hsubO hnd)
      (fun x hx => Nat.lt_of_lt_of_le (hsl x (hsubO.subset hx)) hw.re)
    have F1 : FrontO (fun d => (d ∈ flattenNeed sur.ned ∨ (g.re ≤ d ∧ d < g1.re)) ∧ d ∉ flattenNeed ned') g g2 := by
      refine (frontO_addOps h2 ?_ (fun d hd => ?_)).congr (by rw [hg1]) rfl
      · rw [elop, opDsts_append, List.nodup_append]
        refine ⟨hpo.1, hlo.1, fun a ha b hb e => ?_⟩
        subst e
        rcases (hlo.2 a hb).1 with h' | h'
        · exact (hpo.2 a ha).2 h'
        · have := hsl a (hpo.2 a ha).1; omega
      · rw [elop, opDsts_append] at hd
        rcases List.mem_append.1 hd with hd | hd
        · refine ⟨Or.inl (hpo.2 d hd).1, fun hm => ?_⟩
          rcases hreg'0 d hm with h' | h'
          · exact (hpo.2 d hd).2 h'
          · have := hsl d (hpo.2 d hd).1; omega
        · exact ⟨(hlo.2 d hd).1.imp (fun h' => hsubO.subset h') id, (hlo.2 d hd).2⟩
    have F1' : FrontO (fun d => (d ∈ flattenNeed sur.ned ∨ (g.re ≤ d ∧ d < g1.re)) ∧ d ∉ flattenNeed ned') g g3 :=
      F1.congr rfl (by rw [e3])
    exact ((F1'.trans (sureLoopG_once o bot none 1 ned' g3 g' h3 hI.nodup hI.tlt).1 (fun d a b => by
      rcases b with b | b
      · exact a.2 b
      · rcases a.1 with a | a
        · have := hsl d a; omega
        · omega)).once hP2 rfl).1
  subst hrb
  refine ⟨g2, g3, F, K ++ lop, KS, by omega, hre4,
    { prep := by rw [hg']; exact hP2
      cond_old := fun _ _ => by rw [hc]
      cond_new := fun _ _ h => Or.inl (by rw [hc] at h; exact h)
      cel := ⟨hFr.opsCel hP2 rfl, fun _ _ h => Or.inl (by rw [hc] at h; exact h)⟩
      once := hOnce
      regs := ?_
      nil := ?_
      sem := ?_
      dfs := ?_ }, ?_, fun y hy => ⟨(hJ y hy).1, by have := (hJ y hy).2.1; have := hP2.re_le; omega,
        by rw [hc]; exact (hJ y hy).2.2⟩⟩
  · intro x p hp r hr
    rcases List.mem_append.1 (hmem x p hp) with hp' | hp'
    · exact hKr p hp' r hr
    · have := (hlopr p hp' r hr).1; omega
  · intro x hx
    by_cases hxo : x = o
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, subj, _⟩ : Req) []] at hx
      cases hx
    · simp [at1, hxo]
  · intro x
    by_cases hxo : x = o
    case neg =>
      have e : at1 o (K ++ lop) x = [] := by simp [at1, hxo]
      rw [e]
      exact opsSem_other (q := ⟨o, sur, subj, _⟩) hxo
    subst hxo
    have e : at1 x (K ++ lop) x = K ++ lop := by simp [at1]
    rw [e, filter_cons_eq (⟨x, sur, subj, _⟩ : Req) [], hc, List.map_append, hlfix]
    have hlk : ∀ (m : Regs) (f : Form), fits nedF subj = true →
        fillReq m ⟨x, sur, subj, f⟩ = fillReq m ⟨x, ⟨sur.ned, lok⟩, subj, f⟩ := fun m f hft =>
      fillReq_lok (coerceLok_looks hlok d subj hcn hfit hft)
    refine opsSem_of_sdo (q := ⟨x, sur, subj, _⟩) (nd := bot) (ned' := ned')
      (f := formParts (partFlags bot ned'))
      ((sK subj).weaken (Nat.le_refl _) (fun m hm => ⟨hm, fun u' hu' => by cases hu'⟩))
      (by
        rw [elop]
        exact PlainOps.append (fun p hp => by obtain ⟨n, d, rfl, _, _⟩ := hpreR p hp; rfl)
          (sureRequireLook_plain _ _ _ _ _ h1))
      (by omega)
      (fun y hy => ⟨(hbot y hy).2.1, fun e => hnb y (hned y e).1 (hned y e).2.2 hy⟩)
      (fun p hp y hy => ⟨by have := (hlopr p hp y hy).1; omega,
        hnb y (hlopr p hp y hy).1 (hlopr p hp y hy).2.2⟩)
      (fun m m' hp => ?_) (fun m m' hA hp => ?_)
    · show (fillNeed _ ned' subj m').isSome = (fillReq m ⟨x, sur, subj, _⟩).isSome
      rw [hlk m _ (hfitsF m' hp), hfitL x _ whole subj m m']
      simp only [fillReq]
      split
      · rw [fillNeed_isSome, fillNeed_isSome, hfitO subj (hfitsF m' hp)]
      · rfl
    · show FRel N (fillReq m ⟨x, sur, subj, _⟩) _
      rw [hlk m _ (hfitsF m' hp), hopenReq x m (hfitsF m' hp), elop, bind_lopS_append]
      have hcm : ((fillNeed (formParts (partFlags bot ned')) ned' subj m').bind (lopS pre)).bind (lopS lop0) =
          ((fillNeed (formParts (partFlags bot ned')) ned' subj m').bind (lopS lop0)).bind (lopS pre) := by
        cases fillNeed (formParts (partFlags bot ned')) ned' subj m' with
        | none => rfl
        | some m1 =>
          simp only [Option.bind_some]
          refine lopS_imm_comm lop0 pre m1 (fun p hp' => ?_)
          obtain ⟨n, d, e, hd, hdo⟩ := hpreR p hp'
          refine ⟨n, d, e, fun q hq hx => ?_⟩
          rcases hlreg0 q hq d hx with h' | h'
          · exact hdo h'
          · have := hsl d hd
            have := hw.re
            omega
      rw [hcm]
      refine FRel.lopS pre (fun p hp' y hy => ?_) (hsem N hw.re x _ subj m m' hA)
      obtain ⟨n, d, rfl, hd, _⟩ := hpreR p hp'
      simp only [Opt.poleRegs, List.mem_singleton] at hy
      subst hy
      exact hsl y hd
  · intro x p hp dd hdd
    rcases List.mem_append.1 (hmem x p hp) with hp' | hp'
    · rcases hKd p hp' dd hdd with h' | h'
      · rcases hreg' dd h' with h'' | h''
        · exact ⟨by rw [hc]; exact hw.nc dd (hin dd h''), Or.inr (hin dd h'')⟩
        · exact ⟨by rw [hc]; exact hnone dd h''.1, Or.inl h''.1⟩
      · exact ⟨by rw [hc]; exact hnone dd (by omega), Or.inl (by omega)⟩
    · rcases hlreg p hp' dd (aliasDst_mem hdd) with h' | h'
      · exact ⟨by rw [hc]; exact hw.nc dd (hin dd h'), Or.inr (hin dd h')⟩
      · exact ⟨by rw [hc]; exact hnone dd h'.1, Or.inl h'.1⟩
  · intro x hx
    obtain ⟨p, hp, hdd⟩ := List.mem_filterMap.1 hx
    rcases List.mem_append.1 hp with hp' | hp'
    · rcases hKd p hp' x hdd with h' | h'
      · have := (hned x h').1
        exact Or.inl (by omega)
      · exact Or.inr h'
    · have := (hlopr p hp' x (aliasDst_mem hdd)).1
      exact Or.inl (by omega)

end Formalization.SkaModel.RunSpec
