import proofs.Sound.Nary.LayFits

namespace Formalization.SkaModel.Nary
open Nock Comp Total Formalization.Compiler

/-- At a cold call the mono entry has one argument. The nary entry can
have zero arguments after baking, so the entry selector is explicit. -/
inductive Entry where
  | mono
  | nary (need : NeedOrd)
  deriving DecidableEq

def Entry.need : Entry → NeedOrd
  | .mono => .this
  | .nary t => t

def Entry.reads (lay : Lay) : Entry → Bool
  | .mono => false
  | .nary t => !layFits lay t

def choose (v : Lay) (shape baked sur : NeedOrd) (k : Sock) : Option Entry :=
  match v,shape with
  | .cell _ _, .pair _ _ =>
    if layFits v shape then some (.nary baked)
    else (layFitsLocal v shape sur k).map fun ok => if ok then .nary baked else .mono
  | _,_ => some .mono

theorem choose_total (v : Lay) (shape baked sur : NeedOrd) {k : Sock} (hk : k ≠ .void) :
    ∃ d, choose v shape baked sur k = some d ∧ (d = .mono ∨ d = .nary baked) := by
  obtain ⟨ok,h⟩ := layFitsLocal_some v shape sur k hk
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
    (fit : layFits (.cell l r) (.pair a b) = true) (sur : NeedOrd) :
    choose (.cell l r) (.pair a b) baked sur k = some (.nary baked) ∧
      Entry.reads (.cell l r) (.nary baked) = false := by
  exact ⟨by rw [choose,ite_eq_left fit],by simp only [Entry.reads,hp.lay_baked fit hb,Bool.not_true]⟩

/-- If the post-bake test can consult the read summary, the pre-bake test
must already have forced its computation for this bell. -/
theorem choose_reads {shape baked sur : NeedOrd} {v : Lay} {k : Sock} {d : Entry}
    (hp : Tree shape) (hb : bakeNeedOrd shape k = some baked)
    (h : choose v shape baked sur k = some d) (hr : d.reads v = true) :
    d = .nary baked ∧ layFits v shape = false ∧ layFitsLocal v shape sur k = some true := by
  unfold choose at h
  split at h
  · split at h
    · rename_i he
      cases h
      simp [Entry.reads,hp.lay_baked he hb] at hr
    · rename_i he
      obtain ⟨ok,hf,rfl⟩ := Option.map_eq_some_iff.mp h
      cases ok
      · contradiction
      · exact ⟨rfl,Bool.eq_false_iff.mpr he,hf⟩
  · cases h
    contradiction

end Formalization.SkaModel.Nary
