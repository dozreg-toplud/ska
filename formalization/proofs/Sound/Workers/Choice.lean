import proofs.Sound.Workers.Offer

namespace Formalization.SkaModel.Worker
open Nock Comp Total Formalization.Compiler

/-- At a cold call the whole entry has one argument. The split entry can
have zero arguments after baking, so the entry selector is explicit. -/
inductive Entry where
  | whole
  | split (need : NeedOrd)
  deriving DecidableEq

def Entry.need : Entry → NeedOrd
  | .whole => .this
  | .split t => t

def Entry.reads (offer : Lay) : Entry → Bool
  | .whole => false
  | .split t => !offerFits offer t

def choose (v : Lay) (plan baked sur : NeedOrd) (k : Sock) : Option Entry :=
  match v,plan with
  | .cell _ _, .pair _ _ =>
    if offerFits v plan then some (.split baked)
    else (fitsLocal v plan sur k).map fun ok => if ok then .split baked else .whole
  | _,_ => some .whole

theorem choose_total (v : Lay) (plan baked sur : NeedOrd) {k : Sock} (hk : k ≠ .void) :
    ∃ d, choose v plan baked sur k = some d ∧ (d = .whole ∨ d = .split baked) := by
  obtain ⟨ok,h⟩ := fitsLocal_some v plan sur k hk
  unfold choose
  split
  · split
    · exact ⟨_,rfl,.inr rfl⟩
    · rw [h]
      cases ok
      · exact ⟨_,rfl,.inl rfl⟩
      · exact ⟨_,rfl,.inr rfl⟩
  · exact ⟨_,rfl,.inl rfl⟩

theorem choose_exact {a b : NeedOrd} {l r : Lay} {k : Sock} {baked : NeedOrd}
    (hp : Tree (.pair a b)) (hb : bakeNeedOrd (.pair a b) k = some baked)
    (fit : offerFits (.cell l r) (.pair a b) = true) (sur : NeedOrd) :
    choose (.cell l r) (.pair a b) baked sur k = some (.split baked) ∧
      Entry.reads (.cell l r) (.split baked) = false := by
  exact ⟨by rw [choose,ite_eq_left fit],by simp only [Entry.reads,hp.offer_baked fit hb,Bool.not_true]⟩

/-- If the post-bake test can consult the read summary, the pre-bake test
must already have forced its computation for this bell. -/
theorem choose_reads {plan baked sur : NeedOrd} {v : Lay} {k : Sock} {d : Entry}
    (hp : Tree plan) (hb : bakeNeedOrd plan k = some baked)
    (h : choose v plan baked sur k = some d) (hr : d.reads v = true) :
    d = .split baked ∧ offerFits v plan = false ∧ fitsLocal v plan sur k = some true := by
  unfold choose at h
  split at h
  · split at h
    · rename_i he
      cases h
      simp [Entry.reads,hp.offer_baked he hb] at hr
    · rename_i he
      obtain ⟨ok,hf,rfl⟩ := Option.map_eq_some_iff.mp h
      cases ok
      · contradiction
      · exact ⟨rfl,Bool.eq_false_iff.mpr he,hf⟩
  · cases h
    contradiction

end Formalization.SkaModel.Worker
