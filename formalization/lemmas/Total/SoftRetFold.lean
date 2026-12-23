import lemmas.Total.SoftStepMean
import lemmas.RunS.RunSoftRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SOFT-RET), half 2b: `RetPre` is kept across the `softEmit` of the other open calls (track TOT, run twenty-five)

`RetPre g o e` (`lemmas/RunS/RunSoftRet.lean`, the walk's track) is what `softEmit o e` reads of the `gen` and of
the record of an open call; half 1 there: from `RetPre`, `softEmit` returns (`softEmit_ret`).  Half 2a (the finish
track): `RetPre` of every open call at the state behind `+coerce-lazy`.  Half 2b, here (ruling 4 of the brief):

* **`retPre_step`**: one `softEmit o e` of a state of the invariant keeps `RetPre` of every OTHER open call: the
  step rewrites below the old `bo-gen` only the blocks at the labels the closed call owns
  (`HStep.keep_old`), no label of another call is one of them (`HStep.notOwn`, from `SOK.disj`), and it only
  allocates (`WOK.re`, `WOK.bo`).
* **`softDoneL_ret`**: so the fold `softDoneL softEmit` RETURNS from a state of the invariant where every open
  call has `RetPre` (with the hypotheses of `softDoneL_mid`, `SoftFold.lean`, which carries `MidN`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **One `softEmit` keeps `RetPre` of every other open call.** -/
theorem retPre_step {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {e : SoftCall} {π : Nat → Nat}
    {g' : Comp.Gen TM} (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) (h : RetPre s.g o2 e2) : RetPre g' o2 e2 := by
  have hbo : s.g.bo ≤ g'.bo := H.wok.bo
  have hre : s.g.re ≤ g'.re := H.wok.re
  have nO : ∀ x ∈ ownL o2 e2, ¬ (wparOf s e).Own x := fun x hx => H.notOwn hne h2 hx
  refine ⟨H.wok.nodrop, h.kin, h.nolax, h.bell, h.fits, h.pre,
    fun q hq r hr => Nat.lt_of_lt_of_le (h.regs q hq r hr) hre, h.norm, h.once, ?_, ?_, ?_,
    ⟨Nat.lt_of_lt_of_le h.lab.1 hbo, Nat.lt_of_lt_of_le h.lab.2.1 hbo, h.lab.2.2⟩, ?_⟩
  · obtain ⟨b, hb, hp, hf⟩ := h.head
    exact ⟨b, H.keep_old hb (nO _ (by simp [ownL])), hp, hf⟩
  · exact H.keep_old h.last (nO _ (by simp [ownL]))
  · obtain ⟨b, hb, hf⟩ := h.bond
    exact ⟨b, H.keep_old hb (nO _ (by simp [ownL])), hf⟩
  · intro hk
    obtain ⟨ep, body, pla, epi, ha, hpl, hpp, hpj, hep, hepp, hej, hel, hlt, n1, n2, n3⟩ := h.k2 hk
    refine ⟨ep, body, pla, epi, ha, H.keep_old hpl (nO _ (by simp [ownL])), hpp, hpj,
      H.keep_old hep (nO _ ?_), hepp, hej, hel, Nat.lt_of_lt_of_le hlt hbo, n1, n2, n3⟩
    show ep ∈ [e2.head, o2, e2.last, e2.plain] ++ epiOf e2
    exact List.mem_append_right _ (mem_epiOf.2 ⟨hk, body, ha⟩)

/-- **The fold `softDoneL softEmit` returns** from a state of the invariant where every open call has `RetPre`. -/
theorem softDoneL_ret (hS : SoftStepN) {need : Bell → Option NeedOrd} (ent : Nat) (giv : List Nat) :
    ∀ (l : List (Nat × SoftCall)) (s : GenSf TM),
    AllOK need s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → TermL s.g.blocks s.g.bo →
    (∀ x ∈ l, SoftEnt False s.g (fun _ => 0) x.2) →
    (∀ x e, HoonMap.get s.soft x = some e → StartOK s x e (jmp0 ent)) → MidN s.g ent giv (reqOps s.soft) →
    (∀ x ∈ l, RetPre s.g x.1 x.2) →
    ∃ gF, softDoneL softEmit l s.g = some ((), gF) := by
  intro l
  induction l with
  | nil =>
    intro s _ _ _ _ _ _ _ _ _
    exact ⟨s.g, rfl⟩
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s hA hnl hnd hmem hl hSE hst hM hR
    obtain ⟨⟨⟩, g1, e1, -, -, -⟩ := softEmit_ret (hR (o, e) List.mem_cons_self)
    have he := (hmem o e).2 List.mem_cons_self
    have hA1 : AllOK need (hyb s o g1) := allOK_hyb hA hnl he e1
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨B1, r1, I1⟩ := softEmit_inv (rk := False) (Q := fun _ => True) (r := fun _ => 0) e1 hM.live hl
      (fun h => h.elim) (hSE (o, e) List.mem_cons_self) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
      (fun _ _ => trivial) (fun _ => trivial)
    obtain ⟨π, hW⟩ := softEmit_wok hA.sok he e1
    have H : HStep need s o e π g1 := ⟨hA, he, hnl, hW⟩
    have hlt : (jmp0 ent).there < s.g.bo := by
      obtain ⟨b, hb, -⟩ := hM.ent
      exact (hl.lab _ _ hb).2
    have hmem' : ∀ x e', HoonMap.get (hyb s o g1).soft x = some e' ↔ (x, e') ∈ rest := by
      intro x e'
      refine ⟨fun h => ?_, fun hx => ?_⟩
      · rw [hyb_soft] at h
        split at h
        · cases h
        · rename_i hxo
          rcases List.mem_cons.1 ((hmem x e').1 h) with h1 | h1
          · cases h1; exact absurd rfl hxo
          · exact h1
      · rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
        exact (hmem x e').2 (List.mem_cons_of_mem _ hx)
    obtain ⟨gF, hF⟩ := ih (hyb s o g1) hA1 hnl hnd'.2 hmem' I1.loc
      (fun x hx => (by
        have E := (hSE x (List.mem_cons_of_mem _ hx)).lift I1 hl
        exact ⟨E.out, E.plain, E.last, fun h => h.elim⟩))
      (fun o2 e2 h2 => H.start (H.other h2).1 (H.other h2).2 hlt (hst o2 e2 (H.other h2).2))
      (hS need s ent giv o e g1 hA hnl he hl hst hM e1)
      (fun x hx => retPre_step H
        (fun h => hnd'.1 (List.mem_map.2 ⟨x, hx, h⟩))
        ((hmem x.1 x.2).2 (List.mem_cons_of_mem _ hx)) (hR x (List.mem_cons_of_mem _ hx)))
    refine ⟨gF, ?_⟩
    show ((softEmit o e) s.g).bind (fun p => softDoneL softEmit rest p.2) = some ((), gF)
    rw [e1]
    exact hF

/-- The same with the step of `MidN` discharged (`softStepN_of_tries`, a theorem). -/
theorem softDoneL_ret' {need : Bell → Option NeedOrd} (ent : Nat) (giv : List Nat)
    (l : List (Nat × SoftCall)) (s : GenSf TM)
    (hA : AllOK need s) (hnl : ∀ x, HoonMap.get s.sofp x = none) (hnd : (l.map (·.1)).Nodup)
    (hmem : ∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) (hl : TermL s.g.blocks s.g.bo)
    (hSE : ∀ x ∈ l, SoftEnt False s.g (fun _ => 0) x.2)
    (hst : ∀ x e, HoonMap.get s.soft x = some e → StartOK s x e (jmp0 ent))
    (hM : MidN s.g ent giv (reqOps s.soft)) (hR : ∀ x ∈ l, RetPre s.g x.1 x.2) :
    ∃ gF, softDoneL softEmit l s.g = some ((), gF) :=
  softDoneL_ret (softStepN_of_tries softStepTries01 softStepTries2) ent giv l s hA hnl hnd hmem hl hSE hst hM hR

#print axioms retPre_step
#print axioms softDoneL_ret
#print axioms softDoneL_ret'

end Formalization.SkaModel.Total
