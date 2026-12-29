import proofs.Sound.Run.RunBlkCel
import proofs.Sound.Run.RunLook
import proofs.Sound.Optimizer.CelWalk

/-! Worker bodies may contain whole calls, so the soft compiler's
no-call-by-subject argument does not apply. A different syntactic fact
excludes the exceptional suffix in BodyCel. Inside kernNeed each head
extraction is followed by the move at the start of the left child's
code. A mono-try body would put a tail extraction there. -/
namespace Formalization.SkaModel.WorkerCel
open Nock Comp RunSpec Raw.RawStGenCheck

def headOp : Pole → Bool
  | .hed _ _ => true
  | _ => false

inductive Paired : List Pole → Prop
  | nil : Paired []
  | cons {p l} : headOp p = false → Paired l → Paired (p :: l)
  | take {i j k m l} : Paired l → Paired (.hed i j :: .mov k m :: l)

theorem Paired.append {l m} (h : Paired l) (h' : Paired m) : Paired (l ++ m) := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e ih
  | take _ ih => exact .take ih

theorem Paired.tail {p l} (h : Paired (p :: l)) : Paired l := by
  cases h with
  | cons _ ht => exact ht
  | take ht => exact .cons rfl ht

theorem Paired.dropFront {m} (l : List Pole) (h : Paired (l ++ m)) : Paired m := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih h.tail

theorem Paired.noMono {m} (h : Paired m) (hm : MonoBody m) : False := by
  rcases hm with ⟨_,_,_,_,_,_,rfl|⟨_,_,rfl⟩⟩ <;> cases h <;> contradiction

theorem Paired.ops {s : GenSf TM} {m} (h : Paired m) (b : BodyCel s m) : OpsCel m := by
  obtain ⟨K,M,rfl,H,e|⟨hm,_⟩⟩ := b
  · simpa [e] using H
  · exact ((h.dropFront K).noMono hm).elim

theorem Paired.noHead {l} (h : ∀ p ∈ l, headOp p = false) : Paired l := by
  induction l with
  | nil => exact .nil
  | cons p l ih => exact .cons (h p (.head _)) (ih fun q hq => h q (.tail _ hq))

def Child (l m : List Pole) : Prop :=
  m = l ∨ ∃ i j a, m = Pole.mov i j :: a ++ l ∧ Paired a

theorem Child.pre {l m} (h : Child l m) (p : Pole) (hp : ∀ i j a, Paired a → Paired (p :: .mov i j :: a)) :
    ∃ a, (if m ≠ l then p :: m else m) = a ++ l ∧ Paired a := by
  rcases h with rfl|⟨i,j,a,rfl,ha⟩
  · exact ⟨[],by simp,.nil⟩
  · have hn : Pole.mov i j :: a ++ l ≠ l := by
      intro e
      have := congrArg List.length e
      simp only [List.length_cons,List.length_append] at this
      omega
    rw [ite_eq_left hn]
    exact ⟨_,rfl,hp i j a ha⟩

variable {Map : Type → Type}

theorem kern_both {r d : Nat} {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ i l g m g', kh i l g = some (m,g') → Child l m)
    (ht : ∀ i l g m g', kt i l g = some (m,g') → Child l m)
    {l m} {g g'} (he : kernBoth r d kh kt l g = some (m,g')) : Child l m := by
  unfold kernBoth at he
  simp only [bind,StateT.bind,re,Option.bind_some] at he
  obtain ⟨⟨t,gt⟩,et,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨u,gu⟩,eu,he⟩ := Option.bind_eq_some_iff.mp he
  split at he
  · cases he
  · change some (_,gu) = some (m,g') at he
    cases he
    have T := ht _ _ _ _ _ et
    have H := hh _ _ _ _ _ eu
    obtain ⟨a,ea,ha⟩ := T.pre (.tal d g.re) (fun _ _ _ h => .cons rfl (.cons rfl h))
    obtain ⟨b,eb,hb⟩ := H.pre (.hed d gt.re) (fun _ _ _ h => .take h)
    refine .inr ⟨r,d,.cel d :: (b ++ a),?_,.cons rfl (hb.append ha)⟩
    rw [eb,ea]; simp only [List.cons_append,List.append_assoc]

theorem kern_child (n : Need) : ∀ (i : Nat) (l : List Pole) (g : Comp.Gen Map) m g',
    kernLoop i n l g = some (m,g') → Child l m := by
  induction n <;> intro i l g m g' e <;> simp only [kernLoop] at e
  case none => cases e; exact .inl rfl
  case this d =>
    split at e
    · cases e
    · cases e; exact .inr ⟨i,d,[],rfl,.nil⟩
  case pair p q ih jh =>
    simp only [bind,StateT.bind,re,Option.bind_some] at e
    exact kern_both ih jh e
  case both d p q ih jh => exact kern_both ih jh e
  case lax z d p q _ _ =>
    split at e
    · cases e
    · cases e
      refine .inr ⟨i,d,.imm (A 0) z :: (flattenNeed p ++ flattenNeed q).map (fun x => .imm (A 0) x),
        rfl,.cons rfl (.noHead ?_)⟩
      intro op hop
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hop
      rfl

theorem kern_paired {i : Nat} {n : Need} {g g' : Comp.Gen Map} {m : List Pole}
    (h : kernNeed i n g = some (m,g')) : Paired m := by
  rcases kern_child n i [] g m g' h with rfl|⟨_,_,a,rfl,ha⟩
  · exact .nil
  · rw [List.append_nil]; exact .cons rfl ha

def Bodies [HoonMap Map] (bs : Map Blob) : Prop :=
  ∀ o b, HoonMap.get bs o = some b → Paired b.body

theorem guarded {s : GenSf TM} (h : BlkCel s) (hn : Bodies s.g.blocks) : Opt.CelBodyW s.g := by
  intro o b i p r hb hp hs
  change splitOf p = some r at hs
  rw [List.getElem?_map] at hp
  cases hp0 : b.body[i]? with
  | none => rw [hp0] at hp; cases hp
  | some p0 =>
    rw [hp0] at hp
    cases hp
    rw [RunSpec.splitOf_renPole] at hs
    cases hd : splitOf p0 with
    | none => rw [hd] at hs; cases hs
    | some d =>
      rw [hd] at hs
      cases hs
      obtain ⟨j, hj, hc, hno, m, q, hm, hq, hqd⟩ := (hn o b hb).ops (h.cel o b hb) i p0 d hp0 hd
      have hdn : HoonMap.get s.g.cond d = none :=
        h.pdef o b hb d (List.mem_append_right _ (List.mem_filterMap.2 ⟨q, List.mem_of_getElem? hq, hqd⟩))
      rw [unproxy_noPx hdn]
      refine ⟨j, hj, by rw [List.getElem?_map, hc]; simp [renPole, unproxy_noPx hdn], ?_⟩
      intro l hl1 hl2 q' hq' he
      rw [List.getElem?_map] at hq'
      cases hq0 : b.body[l]? with
      | none => rw [hq0] at hq'; cases hq'
      | some q0 =>
        rw [hq0] at hq'
        cases hq'
        rw [aliasDst_renPole'] at he
        cases hd0 : Opt.aliasDst q0 with
        | none => rw [hd0] at he; cases he
        | some d0 =>
          rw [hd0] at he
          have hn0 : HoonMap.get s.g.cond d0 = none :=
            h.pdef o b hb d0 (List.mem_append_right _ (List.mem_filterMap.2 ⟨q0, List.mem_of_getElem? hq0, hd0⟩))
          simp only [Option.map_some, Option.some.injEq, unproxy_noPx hn0] at he

          exact hno l hl1 hl2 q0 hq0 (by rw [hd0, he])
end Formalization.SkaModel.WorkerCel
