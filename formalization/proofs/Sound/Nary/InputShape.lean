import proofs.Sound.Nary.PieceTree
import proofs.Model.Ska.InputShape
import proofs.Sound.Nary.Renumber
import proofs.Total.ShapeRun
import proofs.Sound.Analysis.ProvFacts

namespace Formalization.SkaModel.Nary
open Nock Comp Total Formalization.Compiler

theorem use_total (who : Bell) {n : Nomm} (ha : Axis10 n) (v : Noun) (u : Usage) :
    ∃ w, useNomm who n v u = some w := by
  induction n generalizing v u with
  | n0 a =>
    cases a with
    | zero => exact ⟨_,rfl⟩
    | succ a =>
      obtain ⟨p,hp⟩ := axisPath_pos (a+1) (by omega)
      simp [useNomm,hp]
  | n1 => exact ⟨_,rfl⟩
  | n3 p ih | n4 p ih | n11s _ p _ ih =>
    obtain ⟨⟨a,u'⟩,he⟩ := ih ha v u
    simp [useNomm,he]
  | cons p q ih jh | n2 p q _ ih jh | n5 p q ih jh | n12 p q ih jh =>
    obtain ⟨⟨a,u'⟩,he⟩ := ih ha.1 v u
    obtain ⟨⟨b,u''⟩,hf⟩ := jh ha.2 v u'
    simp [useNomm,he,hf]
  | n7 p q ih jh | n11d _ p q _ ih jh | mean p _ q _ _ ih jh =>
    obtain ⟨⟨a,u'⟩,he⟩ := ih ha.1 v u
    simp only [useNomm,he,bind,Option.bind_some]
    exact jh ha.2 _ _
  | n6 p q r ih jh kh =>
    obtain ⟨⟨a,u'⟩,he⟩ := ih ha.1 v u
    obtain ⟨⟨b,u''⟩,hf⟩ := jh ha.2.1 v u'
    obtain ⟨⟨c,u'''⟩,hg⟩ := kh ha.2.2 v u''
    simp [useNomm,he,hf,hg]
  | n10 ax p q ih jh =>
    obtain ⟨ne,hp,hq⟩ := ha
    obtain ⟨path,he⟩ := axisPath_pos ax (by omega)
    obtain ⟨⟨a,u'⟩,hf⟩ := ih hp v u
    obtain ⟨⟨b,u''⟩,hg⟩ := jh hq v u'
    simp [useNomm,he,hf,hg]

/-- Before baking, every leaf has a register. This stronger property is
needed when coerce-sure has to reconstruct a whole noun. -/
inductive Complete : NeedOrd → Prop where
  | leaf : Complete .this
  | pair {a b} : Complete a → Complete b → Complete (.pair a b)

theorem Complete.tree {t} (h : Complete t) : Tree t := by
  induction h with
  | leaf => exact .leaf
  | pair _ _ ih jh => exact .pair ih jh

theorem shape_tree (u : Usage) (a sib : Nat) (pos : 0 < a) : Complete (shapeAt u a sib pos) := by
  rw [shapeAt]
  split
  · next h =>
    split
    · split
      · exact .leaf
      · split
        · exact .pair .leaf .leaf
        · exact .leaf
    · exact .pair (shape_tree u (2*a) (2*a+1) (by omega)) (shape_tree u (2*a+1) (2*a) (by omega))
  · exact .leaf
termination_by u.opened.sum + 1 - a
decreasing_by all_goals have := axis_le (show a ∈ u.opened by assumption); omega

theorem shape_total (who : Bell) {n : Nomm} (ha : Axis10 n) : ∃ t, inputShape who n = some t ∧ Complete t := by
  obtain ⟨⟨x,u⟩,h⟩ := use_total who ha (A 1) {}
  exact ⟨_,by simp [inputShape,h],shape_tree (useVal x u) 1 0 (by decide)⟩

theorem Tree.noLax {n} (h : Tree n) : NoLaxO n := by
  induction h with
  | empty | leaf => trivial
  | pair _ _ ih jh => exact ⟨ih,jh⟩

theorem Tree.baked {n} (h : Tree n) (k : Sock) :
    ∃ r, bakeNeedOrd n k = some r ∧ Tree r := by
  induction h generalizing k with
  | empty =>
    obtain ⟨b,e⟩ := bakeTestO_some (n := .none) trivial k
    exact ⟨.none,by simp [bakeNeedOrd,e],.empty⟩
  | leaf =>
    obtain ⟨b,e⟩ := bakeTestO_some (n := .this) trivial k
    cases b
    · exact ⟨.this,by simp [bakeNeedOrd,e],.leaf⟩
    · exact ⟨.none,by simp [bakeNeedOrd,e],.empty⟩
  | pair ha hb ih jh =>
    obtain ⟨b,e⟩ := bakeTestO_some (Tree.pair ha hb).noLax k
    cases b with
    | true => exact ⟨.none, by simp [bakeNeedOrd,e],.empty⟩
    | false =>
      obtain ⟨x,hx,tx⟩ := ih (So.hed k)
      obtain ⟨y,hy,ty⟩ := jh (So.tel k)
      exact ⟨consOrd x y,by simp [bakeNeedOrd,e,hx,hy],tx.cons ty⟩

theorem Tree.cut {n} (h : Tree n) (use : Nat → Bool) (i : Nat) :
    ∃ c w, cutInput use n i = some c ∧ Tree c.need ∧ countArgs n = some w ∧ c.next = i + w := by
  induction h generalizing i with
  | empty => exact ⟨_,0,rfl,.empty,rfl,rfl⟩
  | leaf =>
    cases he : use i
    · exact ⟨⟨.none,i+1,[]⟩,1,by simp [cutInput,he],.empty,rfl,rfl⟩
    · exact ⟨⟨.this,i+1,[i]⟩,1,by simp [cutInput,he],.leaf,rfl,rfl⟩
  | pair _ _ ih jh =>
    obtain ⟨x,a,hx,tx,ca,ex⟩ := ih i
    obtain ⟨y,b,hy,ty,cb,ey⟩ := jh x.next
    exact ⟨⟨consOrd x.need y.need,y.next,x.keys ++ y.keys⟩,a+b,by simp [cutInput,hx,hy],
      tx.cons ty,by simp [countArgs,ca,cb],by simp [ey,ex,Nat.add_assoc]⟩

end Formalization.SkaModel.Nary
