import proofs.Sound.Workers.PieceTree

namespace Formalization.SkaModel.RunSpec
open Nock Comp Raw.RawStGenCheck Worker

private theorem unbind {σ α β} {m : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (m >>= f) s = some r) : ∃ a v, m s = some (a,v) ∧ f a v = some r := by
  obtain ⟨⟨a,v⟩,hm,hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_,_,hm,hf⟩

private theorem lifted {α} {m : CM TM α} {s v : GenSf TM} {x : α}
    (h : liftS m s = some (x,v)) : m s.g = some (x,v.g) := by
  unfold liftS at h
  cases e : m s.g with
  | none => rw [e] at h; cases h
  | some z => rw [e] at h; cases h; rfl

private theorem tree_roll (l : List (Bool × Need)) (h : ∀ p ∈ l, Tree (needToOrd p.2)) :
    Tree (needToOrd (rollTack l)) := by
  suffices ∀ n, Tree (needToOrd n) → Tree (needToOrd (l.foldl (fun a p => side p.1 a p.2) n)) from
    this .none .empty
  induction l with
  | nil => exact fun _ h => h
  | cons p l ih =>
    intro n hn
    apply ih (fun q hq => h q (.tail _ hq))
    have hp := h p (.head _)
    dsimp only [side]
    split <;> unfold consNeed <;> split
    · exact .empty
    · exact .pair hn hp
    · exact .empty
    · exact .pair hp hn

private theorem tree_into (o : Nat) : ∀ (a : Nat) (n : Need) (l : List (Bool × Need)) (ops : List Pole)
    (g g' : Comp.Gen TM) (d r : Need), intoLoop o a n l ops g = some ((d,r),g') →
    Tree (needToOrd n) → (∀ p ∈ l, Tree (needToOrd p.2)) →
    Tree (needToOrd d) ∧ Tree (needToOrd r) ∧ (n = .none → d = .none)
  | a,n,l,ops,g,g',d,r,h,ht,hl => by
    rw [intoLoop.eq_def] at h
    split at h
    · obtain ⟨_,_,_,h⟩ := unbind h
      cases h; exact ⟨ht,tree_roll l hl,id⟩
    have add : ∀ (b : Bool) m, Tree (needToOrd m) → ∀ p ∈ (b,m)::l, Tree (needToOrd p.2) :=
      fun b m hm => List.forall_mem_cons.mpr ⟨hm,hl⟩
    cases n with
    | both | lax => cases ht
    | none => exact tree_into o (mas a) _ _ _ _ _ _ _ h .empty (add _ _ .empty)
    | this i =>
      obtain ⟨_,_,_,h⟩ := unbind h
      obtain ⟨_,_,_,h⟩ := unbind h
      have t := tree_into o (mas a) _ _ _ _ _ _ _ h .leaf (add _ _ .leaf)
      exact ⟨t.1,t.2.1,by simp⟩
    | pair x y =>
      cases ht with
      | pair hx hy =>
        dsimp only at h
        have t := tree_into o (mas a) _ _ _ _ _ _ _ h (by split <;> assumption) (add _ _ (by split <;> assumption))
        exact ⟨t.1,t.2.1,by simp⟩
termination_by a => a
decreasing_by all_goals exact mas_lt a (by omega)

private theorem tree_don {u d r : Sure LS} {o a : Nat} {g v : Comp.Gen TM}
    (h : intoSure a u o g = some ((d,r),v)) (ht : SoftTree u) :
    SoftTree d ∧ Tree (needToOrd r.ned) := by
  unfold intoSure at h
  obtain ⟨⟨ld,lr⟩,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nd,nr⟩,g'⟩,he,h⟩ := Option.map_eq_some_iff.mp h
  cases h
  have t : Tree (needToOrd nd) ∧ Tree (needToOrd nr) ∧ (u.ned = .none → nd = .none) := by
    unfold intoNeed at he
    split at he
    · cases he
    split at he
    · cases he; exact ⟨ht.1,.empty,id⟩
    exact tree_into _ _ _ _ _ _ _ _ _ he ht.1 (by simp)
  refine ⟨⟨t.1,?_⟩,t.2.1⟩
  rcases ht.2 with h|h
  · exact .inl (t.2.2 h)
  · rw [intoLok,looks_eq_nil.mpr h,List.foldl_nil] at hl
    cases hl
    exact .inr (List.eq_nil_iff_forall_not_mem.mpr fun x => HoonSet.mem_empty x)

private theorem tree_split {u d r : Sure LS} {o : Nat} {g v : Comp.Gen TM}
    (h : splitSure u o g = some ((d,r),v)) (ht : SoftTree u) : SoftTree d ∧ SoftTree r := by
  unfold splitSure at h
  obtain ⟨⟨ld,lr⟩,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nd,nr⟩,g'⟩,he,h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rcases ht.2 with hn|hlk
  · rw [hn] at he
    cases he
    exact ⟨⟨.empty,.inl rfl⟩,⟨.empty,.inl rfl⟩⟩
  rw [splitLok,looks_eq_nil.mpr hlk,List.foldl_nil] at hl
  cases hl
  have t := ht.1
  cases hn : u.ned <;> rw [hn] at t he
  case none => cases he; exact ⟨.empty _ .empty,.empty _ .empty⟩
  case this =>
    simp only [splitNeed] at he
    obtain ⟨_,_,_,he⟩ := unbind he
    obtain ⟨_,_,_,he⟩ := unbind he
    obtain ⟨_,_,_,he⟩ := unbind he
    cases he; exact ⟨.empty _ .leaf,.empty _ .leaf⟩
  case pair =>
    cases t with
    | pair x y => cases he; exact ⟨.empty _ x,.empty _ y⟩
  all_goals cases t

private theorem made_tree {p : SoftPart} {x a : Nat} {way : LazyWay} {u : Sure LS}
    {s v : GenSf TM} {es : List (LazyEnt LS)} (h : softMake p x a way u s = some (es,v)) (ht : SoftTree u) :
    ∀ e ∈ es, SoftTree e.sure := by
  unfold softMake at h
  split at h
  · cases h; simp
  cases hr : softRel p.node p.pre x with
  | none => rw [hr] at h; cases h
  | some z =>
    cases z
    rw [hr] at h
    obtain ⟨_,_,_,h⟩ := unbind h
    cases h
    intro e he
    rw [List.mem_singleton.mp he]; exact ht

theorem softSplit_tree {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh,bt),s')) (ht : SoftTree e.sure) : ∀ b ∈ bh ++ bt, SoftTree b.sure := by
  unfold softSplit at h
  obtain ⟨_,_,_,h⟩ := unbind h
  obtain ⟨_,_,_,h⟩ := unbind h
  obtain ⟨⟨l,r⟩,_,hl,h⟩ := unbind h
  obtain ⟨_,_,hx,h⟩ := unbind h
  obtain ⟨_,_,hy,h⟩ := unbind h
  cases h
  obtain ⟨x,y⟩ := tree_split (lifted hl) ht
  exact fun b hb => (List.mem_append.mp hb).elim (made_tree hx x b) (made_tree hy y b)

private theorem needFrom_tree {a : Nat} {n v : Need} (he : needFrom a n = some v) (ht : Tree (needToOrd n)) :
    Tree (needToOrd v) := by
  unfold needFrom at he
  split at he
  · cases he; exact ht
  split at he
  · cases he
  · cases he; exact tree_fromPath n ht a

private theorem edits_tree (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ n s a l (g v : GenSf TM) d r, softIntoLoop p way bd n s a l g = some ((d,r),v) →
    Tree (needToOrd n) → (∀ b ∈ bd, SoftTree b.sure) → (∀ b ∈ l, SoftTree b.sure) →
    ∀ b ∈ d ++ r, SoftTree b.sure
  | n,s,a,l,g,v,d,r,h,ht,hb,hl => by
    have stop : ∀ d r v, (pure (bd,l) : CMS TM _) g = some ((d,r),v) → ∀ b ∈ d ++ r, SoftTree b.sure := by
      intro d r v he
      cases he
      exact fun b h => (List.mem_append.mp h).elim (hb b) (hl b)
    rw [softIntoLoop.eq_def] at h
    split at h
    · exact stop _ _ _ h
    cases n with
    | both | lax => cases ht
    | this => cases h
    | none => exact stop _ _ _ h
    | pair x y =>
      cases ht with
      | pair hx hy =>
        dsimp only at h
        cases he : needFrom (Hoon.pegF s (if cap a = 2 then 3 else 2)) (if cap a = 2 then y else x) with
        | none => rw [he] at h; cases h
        | some nf =>
          rw [he] at h
          obtain ⟨_,_,hm,h⟩ := unbind h
          have hn := needFrom_tree he (by split <;> assumption)
          exact edits_tree p way bd _ _ (mas a) _ _ _ _ _ h (by split <;> assumption) hb
            (fun b h => (List.mem_append.mp h).elim (made_tree hm (.empty _ hn) b) (hl b))
termination_by _ _ a => a
decreasing_by exact mas_lt a (by omega)

theorem softInto_tree {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd,out),s')) (ht : SoftTree e.sure) : ∀ b ∈ bd ++ out, SoftTree b.sure := by
  unfold softInto at h
  obtain ⟨_,_,_,h⟩ := unbind h
  obtain ⟨_,_,_,h⟩ := unbind h
  obtain ⟨⟨l,r⟩,_,hl,h⟩ := unbind h
  obtain ⟨_,_,hx,h⟩ := unbind h
  obtain ⟨_,_,hy,h⟩ := unbind h
  obtain ⟨x,y⟩ := tree_don (lifted hl) ht
  exact edits_tree _ _ _ _ _ _ _ _ _ _ _ h y (made_tree hx x) (made_tree hy ⟨.empty,.inl rfl⟩)

end Formalization.SkaModel.RunSpec
