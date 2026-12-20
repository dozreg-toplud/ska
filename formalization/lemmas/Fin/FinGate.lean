import lemmas.Fin.FinSure

/-! # Toward `CoerceSim`: the law of the gate of `+coerce-lazy` at a block (track FIN, run five, 2026-12-20)

Step (B) of the plan of the report, section 24.1: `GateLaw` (`RunS/RunMede.lean`) for `coerceGate`
(`FinCoSim.lean`), from the law of `sure-loop` (`sureLoopG_sem`, `FinSure.lean`), the law of
`+sure-require-look` (`sureRequireLook_sem`, `RunS/RunLook.lean`) and the looks that `+coerce-sure` drops
(`coerceLok`).  Imported by no top. -/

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
    (hK : SDo B K (fun m => Holds nd q.v m) (fillNeed f ned' q.v)) (hNB : N ≤ B)
    (hnd : ∀ y ∈ flattenNeed nd, y < B ∧ y ∉ flattenNeed ned')
    (hlr : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x < B ∧ x ∉ flattenNeed nd)
    (hfit : ∀ m m', Holds nd q.v m' → (fillNeed f ned' q.v m').isSome = (fillReq m q).isSome)
    (hsem : ∀ m m', Agree N m m' → Holds nd q.v m' →
      FRel N (fillReq m q) ((fillNeed f ned' q.v m').bind (lopS lop))) :
    OpsSem N (fun a => Holds nd q.v a) (K ++ lop) [q] := by
  intro σ O scry st tr m m' hA hp
  rw [fills_one, runOps_append]
  have hf := hsem m m' hA hp
  have hi := hfit m m' hp
  have hk := hK σ O scry st tr m' hp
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

/-- An axis that `+axe-in-need` (Hoon line 7876) finds in the input need is in every noun that the need fits. -/
theorem axeInNeedL_slot : ∀ (a : Nat) (ned : Need) (v : Noun), 1 ≤ a → fits ned v = true →
    axeInNeedL a ned = some true → (slot? a v).isSome = true := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ned v ha hf h
    by_cases h1 : a ≤ 1
    · have e : a = 1 := by omega
      subst e; simp
    · rw [axeInNeedL.eq_def, dif_neg h1] at h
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
          · rw [if_pos hc] at h ⊢; exact ih (mas a) hm p x hp hf.1 h
          · rw [if_neg hc] at h ⊢; exact ih (mas a) hm q y hp hf.2 h
      | both r hh t =>
        cases v with
        | atom k => simp [fits] at hf
        | cell x y =>
          simp only [fits, Bool.and_eq_true] at hf
          rw [slot_cell_cap h2]
          try dsimp only at h
          by_cases hc : cap a = 2
          · rw [if_pos hc] at h ⊢; exact ih (mas a) hm hh x hp hf.1 h
          · rw [if_neg hc] at h ⊢; exact ih (mas a) hm t y hp hf.2 h

/-- **A normalized cape**: no cell of two capes that know nothing (`[| |]` is `|`). -/
def capeNorm : Cape → Bool
  | Cape.cell h t => !(h.isNo && t.isNo) && capeNorm h && capeNorm t
  | _ => true

/-- An axis that `+axe-in-less-cape` (Hoon line 7864) finds in a NORMALIZED cape is in every noun that the sock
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
    · rw [axeInCape.eq_def, dif_neg h1] at h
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
          · rw [if_pos hc] at h ⊢; exact ih (mas a) (mas_lt a h2) ch dh nh (mas_pos a h2) hn.1.2 f1 h
          · rw [if_neg hc] at h ⊢; exact ih (mas a) (mas_lt a h2) ct dt nt (mas_pos a h2) hn.2 f2 h

/-- One step of the fold of `coerceLok`. -/
def lokStep (less : Cape) (ned : Need) (acc : Option LS) (axe : Nat) : Option LS :=
  acc.bind fun s => (axeInLessCape axe less).bind fun inLess => if inLess then some s else
    if axe = 0 then Option.none else (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe

theorem coerceLok_eq (lok : LS) (less : Cape) (ned : Need) :
    coerceLok lok less ned = (HoonSet.toList lok).foldl (lokStep less ned) (some HoonSet.empty) := rfl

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
        · rw [if_pos hc] at h
          obtain ⟨xl, g1, e1, h⟩ := bindC_some h
          obtain ⟨x, lop1⟩ := xl
          have h' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          cases h'
          exact laxFlat_wrapN _ _ (laxFlat_consNeed _ _ (lookPath_laxFlat (mas axe) _ lop g g' x _ e1 hs1) hs2)
        · rw [if_neg hc] at h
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
    · rw [if_pos ha] at e1
      have e1' : some ((n, lop), g) = some ((m, lop1), g1) := e1
      cases e1'
      exact lookFold_laxFlat l _ _ _ g' n' lop' h2 hn
    · rw [if_neg ha] at e1
      by_cases h0 : a = 0
      · rw [if_pos h0] at e1; cases e1
      · rw [if_neg h0] at e1
        exact lookFold_laxFlat l _ _ _ g' n' lop' h2 (lookPath_laxFlat a n lop g g1 m _ e1 hn)

/-- **`+sure-require-look` keeps (LAXFLAT).** -/
theorem sureRequireLook_laxFlat {sur : Sure LS} {g g' : Gen TM} {n' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((n', lop), g')) (hn : laxFlat sur.ned = true) : laxFlat n' = true := by
  rw [sureRequireLook_eq] at h
  exact lookFold_laxFlat _ _ _ g g' n' lop h hn

end Formalization.SkaModel.RunSpec
