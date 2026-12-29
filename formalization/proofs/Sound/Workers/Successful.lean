import proofs.Sound.Workers.Scanned

namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open Path

variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}
    {st : σ} {vs : List Noun} {tr : Trace} {r : Tone × σ}

theorem moved_exists {args : List (Option Nat)} {ps : List Nat} {m a : Map (Option Noun)}
    (h : evalPassLoop args ps m = some a) {k : Nat}
    (hk : some k ∈ args) (hn : k ∉ ps) : (HoonMap.get m k).isSome := by
  induction args generalizing ps m with
  | nil => cases hk
  | cons x xs ih =>
    cases ps with
    | nil => cases h
    | cons p ps =>
      simp only [evalPassLoop.eq_def] at h
      obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.mem_cons,not_or] at hn
      rcases List.mem_cons.mp hk with eq|hk
      · subst x
        obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp hv
        rw [e]; rfl
      · have key := ih h hk hn.2
        cases x with
        | none =>
          cases hv
          simpa [poison,HoonMap.get_put,hn.1] using key
        | some i =>
          obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hv
          simpa [HoonMap.get_put,hn.1] using key

theorem entered_run (h : execEntry lib O st c vs tr gul = some r)
    {es : List (Nat × Nat)} {x : Cfg σ Map}
    (he : FromEntry (lib := lib) (O := O) (c := c) (gul := gul) st vs tr es x) :
    Path.run lib O c gul x = some r := by
  obtain ⟨b,hb,p⟩ := he
  unfold execEntry at h
  rw [hb,Option.bind_some] at h
  rw [← steps_run p]
  exact h

theorem successful_entry (h : execEntry lib O st c vs tr gul = some r) :
    EntryOK lib O c gul st vs tr := by
  refine ⟨fun es x k he hr => ?_,fun es x k he hk => ?_,fun es x p rest he h₁ h₂ h₃ _ => ?_⟩
  · cases e : read k x.regs with
    | none =>
      have h' := entered_run h he
      rw [run_poison hr e] at h'
      cases h'
    | some v => exact ⟨v,rfl⟩
  · have h' := entered_run h he
    have hp : x.params ≠ [] ∨ x.b.par ≠ [] := Or.inl (by intro e;rw [e] at hk; cases hk)
    unfold Path.run at h'
    rw [execBlob,ite_eq_left hp] at h'
    obtain ⟨m,hm,_⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨ha,hb⟩ := evalPass_check hm
    exact moved_exists hb hk (ha _ hk _ rfl)
  · have h' := entered_run h he
    unfold Path.run at h'
    rw [execBlob] at h'
    simp only [h₁,h₂,ne_eq,not_true,or_self,ite_false,h₃] at h'
    obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp h'
    rw [hv];rfl

end Formalization.SkaModel.Worker
