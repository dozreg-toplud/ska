import proofs.Sound.Workers.Bond
import proofs.Sound.Workers.CoerceTotal
import proofs.Sound.Run.RunSoftEmitFree1

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {need : Bell → Option NeedOrd} {s s' : GenSf TM} {P : Nat → Nat → Prop}
    {o d : Nat} {e : SoftCall} {ops : List Pole} {a b : Need}

theorem rebuild_pure {nd : Need} (hc : Complete (needToOrd nd)) {g g' : Comp.Gen TM}
    {ax r : Nat} {k : Sock} (he : softConsM [] nd ax k g = some (([],ops,r),g')) :
    ∀ p ∈ ops, pureOp p = true := by
  induction nd generalizing ax k g g' ops r with
  | none | both | lax => cases hc
  | this i =>
    have h : some ((([] : List SoftWalk),[],i),g) = some (([],ops,r),g') := by simp only [softConsM] at he; exact he
    cases h; simp
  | pair l t ih jh =>
    cases hc with
    | pair hl ht =>
      obtain ⟨ls,i,g₁,h₁⟩ := rebuild_total hl (Hoon.pegF ax 2) (So.hed k) g
      obtain ⟨ts,j,g₂,h₂⟩ := rebuild_total ht (Hoon.pegF ax 3) (So.tel k) g₁
      rw [softConsM.eq_def] at he
      simp only [List.lookup_nil,bind,StateT.bind,h₁,h₂,Option.bind_some] at he
      change some (([],ls ++ ts ++ [.con i j g₂.re],g₂.re),{g₂ with re := g₂.re+1}) = _ at he
      cases he
      intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact (List.mem_append.mp h).elim (ih hl h₁ p) (jh ht h₂ p)
      · rw [List.mem_singleton.mp h]; rfl

theorem add_after_move {x : Nat} {v : GenSf TM} (hd : s.g.drop = false)
    (h₁ : liftS (addOps o [.mov x d]) s = some ((),v))
    (h₂ : liftS (addOps o ops) v = some ((),s')) :
    liftS (addOps o (ops ++ [.mov x d])) s = some ((),s') := by
  obtain ⟨bl,hb,rfl⟩ := addOps_fronted hd h₁
  have twice (m : TM Blob) (k : Nat) (a b : Blob) : HoonMap.put (HoonMap.put m k a) k b = HoonMap.put m k b := by
    apply TreapMap.ext
    intro x
    have e : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
    rw [e,e]
    simp only [HoonMap.get_put]
    split <;> rfl
  simp [fronted,liftS,addOps,twice,hd,hb,HoonMap.get_put,List.append_assoc] at h₂ ⊢
  exact h₂

theorem rebuild_parts {x : Nat} {l : Nat} {sof : Option SoftPart}
    (hc : Complete (needToOrd (.pair a b))) (hd : s.g.drop = false)
    (h : rebuildS l o sof x a b (.this d) s = some ((),s')) :
    ∃ G ops r, softConsM [] (.pair a b) 1 Sock.dunno s.g = some (([],ops,r),G) ∧
      liftS (addOps o (ops ++ [.mov r d])) ⟨G,s.soft,s.sofp⟩ = some ((),s') := by
  unfold rebuildS at h
  obtain ⟨⟨wal,ops,r⟩,_,hl,h⟩ := bindS_some h
  obtain ⟨G,hg,rfl⟩ := liftS_some hl
  cases wal with
  | cons => cases h
  | nil =>
    obtain ⟨_,_,h₁,h₂⟩ := bindS_some (x := sureLoopS l o sof none x (.both r a b) (.this d))
      (f := fun _ => liftS (addOps o ops)) (s := ⟨G,s.soft,s.sofp⟩) (r := ((),s')) h
    simp only [sureLoopS] at h₁
    split at h₁
    · cases h₁
    · obtain ⟨_,_,_,he,hr,-⟩ := Total.rebuild_regs hc 1 Sock.dunno s.g
      rw [hg] at he
      cases he
      exact ⟨_,_,_,hg,add_after_move (hr.keepsR.keep.drop.trans hd) h₁ h₂⟩

theorem rebuild_bond {x l : Nat} {sof : Option SoftPart}
    (hc : Complete (needToOrd (.pair a b))) (hw : WI need s P) (hr : RI s P)
    (he : HoonMap.get s.soft o = some e) (hs : ∀ r ∈ flattenNeed (.pair a b), FreeAll s P r)
    (hd : P o d) (h : rebuildS l o sof x a b (.this d) s = some ((),s')) :
    WI need s' (cut P o [d]) ∧ WExt s P s' (cut P o [d]) ∧ RI s' (cut P o [d]) ∧ s'.soft = s.soft := by
  haveI : LibAt libRow := ⟨⟩
  obtain ⟨G,ops,r,hg,hop⟩ := rebuild_parts hc hw.pre.ok.nodrop h
  obtain ⟨⟨n,hG⟩,le,lt,hr',hregs,_⟩ := softCons_sem _ _ _ _ _ _ _ _ hg (fun i hi => (hs i hi).1)
  have hdst := (softConsM_dst [] _ _ _ _ _ _ _ _ hg).2
  let N := List.range' s.g.re (G.re-s.g.re)
  have hN : ∀ i, i ∈ N ↔ s.g.re ≤ i ∧ i < G.re := by
    intro i; simp only [N,List.mem_range']; constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · intro h; exact ⟨i - s.g.re,by omega,by omega⟩
  have hg' : G = {s.g with re := G.re} := by rw [hG]
  obtain ⟨W,E⟩ := step_grow hw hg' le o N (fun i hi => (hN i).1 hi)
  have R := grow_R hw.pre.ok hr hg' o N (fun i hi => ((hN i).1 hi).1)
  let Q := fun j y => P j y ∨ j = o ∧ y ∈ N
  have new : ∀ y, s.g.re ≤ y ∧ y < G.re → Q o y ∧ ¬ cut P o [d] o y := by
    intro y hy
    exact ⟨.inr ⟨rfl,(hN y).2 hy⟩,fun h => (Nat.not_lt_of_ge hy.1) (hw.plt _ _ h.1)⟩
  have old : Q o d ∧ ¬ cut P o [d] o d := ⟨.inl hd,fun h => h.2 ⟨rfl,by simp⟩⟩
  have src : ∀ y, y < G.re → (y ∈ flattenNeed (.pair a b) ∨ s.g.re ≤ y) →
      FreeAll ⟨G,s.soft,s.sofp⟩ Q y ∨ (Q o y ∧ ¬ cut P o [d] o y) :=
    fun y hy h => h.elim (fun i => .inl (E.all _ (hs _ i))) (fun i => .inr (new _ ⟨i,hy⟩))
  refine (bond_ops (Q:=cut P o [d]) W R (e:=e) he hop (fun _ _ h => .inl h.1) ?_ ?_ ?_).imp_right
    (fun h => ⟨E.trans h.1,h.2⟩)
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact rebuild_pure hc hg p hp
    · rw [List.mem_singleton.mp hp]; rfl
  · intro p hp y hy
    rcases List.mem_append.mp hp with hp|hp
    · exact src y (hregs _ hp _ hy).1 (hregs _ hp _ hy).2
    · rw [List.mem_singleton.mp hp] at hy
      simp only [Opt.poleRegs,List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact src _ lt hr'
      · exact .inr old
  · intro p hp y hy
    rcases List.mem_append.mp hp with hp|hp
    · exact new _ (hdst y (List.mem_filterMap.mpr ⟨p,hp,hy⟩))
    · rw [List.mem_singleton.mp hp] at hy
      cases hy; exact old

theorem rebuild_free {x : Nat} {tgt : Need}
    (hw : WI need s P) (hb : AtBlock s o)
    (hs : ∀ r ∈ flattenNeed (.pair a b), FreeAll s P r) (ht : ∀ y ∈ flattenNeed tgt, FreeAt s P o y)
    (h : rebuildS o o none x a b tgt s = some ((),s')) :
    WI need s' P ∧ WExt s P s' P ∧ Fr o s s' := by
  haveI : LibAt libRow := ⟨⟩
  unfold rebuildS at h
  obtain ⟨⟨wal,ops,r⟩,_,hl,h⟩ := bindS_some h
  obtain ⟨G,hg,rfl⟩ := liftS_some hl
  cases wal with
  | cons => cases h
  | nil =>
    obtain ⟨_,v,h₁,h₂⟩ := bindS_some (x := sureLoopS o o none none x (.both r a b) tgt)
      (f := fun _ => liftS (addOps o ops)) (s := ⟨G,s.soft,s.sofp⟩) (r := ((),s')) h
    obtain ⟨⟨n,hG⟩,le,lt,hr,hregs,_⟩ := softCons_sem _ _ _ _ _ _ _ _ hg (fun i hi => (hs i hi).1)
    have hg' : G = {s.g with re := G.re} := by rw [hG]
    obtain ⟨W,E⟩ := grow_free hw hg' le
    have src : ∀ y, y < G.re → (y ∈ flattenNeed (.pair a b) ∨ s.g.re ≤ y) →
        FreeAll ⟨G,s.soft,s.sofp⟩ P y :=
      fun y hy h => h.elim (fun i => E.all _ (hs _ i)) (fun i => freeAll_new hw hg' i hy)
    have F : Fr o s ⟨G,s.soft,s.sofp⟩ := by rw [hG]; exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
    have F₁ := fr_loop o _ _ _ _ _ _ h₁ W.pre.ok.nodrop
    rw [← sureLoopT_none] at h₁
    obtain ⟨W₁,E₁⟩ := loop_free _ _ _ _ _ _ h₁ W (hb.ext E) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact src _ lt hr
      · exact E.all _ (hs _ hy)) (by simp) (fun y hy => E.loc o y (ht _ hy))
    obtain ⟨W₂,E₂⟩ := ops_free h₂ W₁ ((hb.ext E).ext E₁) (fun p hp y hy =>
      (E₁.all _ (src _ (hregs _ hp _ hy).1 (hregs _ hp _ hy).2)).loc _)
    exact ⟨W₂,E.trans (E₁.trans E₂),F.trans (F₁.trans (fr_add W₁.pre.ok.nodrop h₂))⟩

end Formalization.SkaModel.RunSpec
