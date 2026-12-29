import proofs.Sound.Nary.InputShape
import proofs.Model.Ska.InputLay

namespace Formalization.SkaModel.Nary
open Nock Comp Total Formalization.Compiler

theorem layFitsLocal_some (v : Lay) (t sur : NeedOrd) (k : Sock) (hk : k ≠ Sock.void) :
    ∃ b, layFitsLocal v t sur k = some b := by
  induction v generalizing t sur k with
  | x | w | p =>
    cases t <;> try exact ⟨true,rfl⟩
    all_goals
      rename_i a b
      obtain ⟨y,hy⟩ := needSoft_some (.pair a b) sur k hk
      exact ⟨!y,by simp [layFitsLocal,hy]⟩
  | cell l r ih jh =>
    cases t <;> try exact ⟨true,rfl⟩
    rename_i a b
    obtain ⟨u,hu⟩ := ih a (ordHed sur) _ (hed_ne_void hk)
    obtain ⟨v,hv⟩ := jh b (ordTel sur) _ (tel_ne_void hk)
    exact ⟨u && v,by cases u <;> simp [layFitsLocal,hu,hv,andB]⟩

/-- A full match before baking is still a match afterwards. On this path the
soft-call test cannot depend on whether another caller populated sure.cache. -/
theorem Tree.lay_baked {t : NeedOrd} (h : Tree t) {v : Lay} {k : Sock} {r : NeedOrd}
    (hv : layFits v t = true) (hb : bakeNeedOrd t k = some r) : layFits v r = true := by
  induction h generalizing v k r with
  | empty =>
    obtain ⟨b,e⟩ := bakeTestO_some (n := .none) trivial k
    simp [bakeNeedOrd,e] at hb
    subst r
    cases v <;> rfl
  | leaf =>
    obtain ⟨b,e⟩ := bakeTestO_some (n := .this) trivial k
    cases b <;> simp [bakeNeedOrd,e] at hb <;> subst r <;> cases v <;> rfl
  | pair ha hb' ih jh =>
    obtain ⟨b,e⟩ := bakeTestO_some (Tree.pair ha hb').noLax k
    cases b with
    | true =>
      simp [bakeNeedOrd,e] at hb
      subst r
      cases v <;> rfl
    | false =>
      cases v <;> try contradiction
      simp only [layFits,Bool.and_eq_true] at hv
      obtain ⟨x,hx,_⟩ := ha.baked (So.hed k)
      obtain ⟨y,hy,_⟩ := hb'.baked (So.tel k)
      simp [bakeNeedOrd,e,hx,hy] at hb
      rw [← hb]
      unfold consOrd
      split
      · rfl
      · exact Bool.and_eq_true_iff.mpr ⟨ih hv.1 hx,jh hv.2 hy⟩

end Formalization.SkaModel.Nary
