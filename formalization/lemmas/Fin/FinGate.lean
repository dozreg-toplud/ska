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

end Formalization.SkaModel.RunSpec
