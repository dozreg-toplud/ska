import proofs.Sound.Run.RunSoftAsk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The state behind a `%mov` put in front of the body of the block of a bond

`+coerce-lazy` at a soft label puts its moves in front of the body of the block of the bond of the call that the
label names (`sureLoopS` of `CoerceLazy.lean`: `addOps blk [Pole.mov r d]` at a `%both r` of `ned-final` against
a `%this d` or `%both d` of the need of the entry).  `softRecord` never does that.  `fronted`: the state with ops in front of the body of
one block, and what its blocks, its jumps and its reach are. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The state with the ops `ops` in front of the body of the block `bO` at `o`. -/
def fronted (s : GenSf TM) (o : Nat) (bO : Blob) (ops : List Pole) : GenSf TM :=
  ⟨{ s.g with blocks := HoonMap.put s.g.blocks o ⟨bO.par, ops ++ bO.body, bO.fin⟩ }, s.soft, s.sofp⟩

/-- What `+add-ops` gives on a state that emits code. -/
theorem addOps_fronted {s s' : GenSf TM} {o : Nat} {ops : List Pole} (hd : s.g.drop = false)
    (h : liftS (addOps o ops) s = some ((), s')) :
    ∃ bO, HoonMap.get s.g.blocks o = some bO ∧ s' = fronted s o bO ops := by
  obtain ⟨g1, h1, rfl⟩ := liftS_some h
  unfold addOps at h1
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)] at h1
  cases hb : HoonMap.get s.g.blocks o with
  | none => rw [hb] at h1; cases h1
  | some bO =>
    rw [hb] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h1
    exact ⟨bO, rfl, by rw [← h1]; rfl⟩

section front

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {e : SoftCall} {bO : Blob} {r d : Nat}

theorem fronted_blk (s : GenSf TM) (o : Nat) (bO : Blob) (ops : List Pole) (x : Nat) :
    HoonMap.get (fronted s o bO ops).g.blocks x =
      if x = o then some ⟨bO.par, ops ++ bO.body, bO.fin⟩ else HoonMap.get s.g.blocks x :=
  HoonMap.get_put _ _ _ _

theorem fronted_prep (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) :
    Prep (fun x => if x = o then ops else []) s.g (fronted s o bO ops).g := by
  refine ⟨fun x => ?_, rfl, Nat.le_refl _⟩
  rw [fronted_blk]
  by_cases hx : x = o
  · subst hx; rw [ite_eq_left rfl, hbO, ite_eq_left rfl]; rfl
  · rw [ite_eq_right hx, ite_eq_right hx]
    cases HoonMap.get s.g.blocks x <;> rfl

/-- A block of the open code behind is the block of the bond with the ops in front, or an old block. -/
theorem fronted_unp (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) {x : Nat} {b : Blob}
    (h : HoonMap.get (unpM (fronted s o bO ops).g) x = some b) :
    (x = o ∧ b = ⟨(renBlob (unproxy s.g.cond) bO).par,
        ops.map (renPole (unproxy s.g.cond)) ++ (renBlob (unproxy s.g.cond) bO).body,
        (renBlob (unproxy s.g.cond) bO).fin⟩ ∧ HoonMap.get (unpM s.g) o = some (renBlob (unproxy s.g.cond) bO)) ∨
      (x ≠ o ∧ HoonMap.get (unpM s.g) x = some b) := by
  rw [get_unpM, fronted_blk] at h
  by_cases hx : x = o
  · rw [ite_eq_left hx] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine Or.inl ⟨hx, ?_, by rw [get_unpM, hbO]; rfl⟩
    rw [← h]
    show renBlob (unproxy s.g.cond) _ = _
    simp only [renBlob, List.map_append]
  · rw [ite_eq_right hx] at h
    exact Or.inr ⟨hx, by rw [get_unpM]; exact h⟩

theorem fronted_fin (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) {x : Nat} {b' : Blob}
    (h : HoonMap.get (unpM (fronted s o bO ops).g) x = some b') :
    ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin := by
  rcases fronted_unp hbO ops h with ⟨rfl, rfl, h0⟩ | ⟨_, h0⟩
  · exact ⟨_, h0, rfl⟩
  · exact ⟨b', h0, rfl⟩

theorem fronted_reach (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) {a x : Nat}
    (h : Reach (fronted s o bO ops) a x) : Reach s a x :=
  Reach.frame (s := s) (s' := fronted s o bO ops) (fun _ _ hb => fronted_fin hbO ops hb)
    (fun _ c hc => ⟨c, hc, rfl, rfl⟩) h

theorem ownL_plain_ne {o : Nat} {e : SoftCall} (h : (ownL o e).Nodup) : e.plain ≠ o := by
  intro hp
  have h1 : (e.head :: o :: e.last :: e.plain :: epiOf e).Nodup := h
  obtain ⟨_, h2⟩ := List.nodup_cons.1 h1
  obtain ⟨h3, _⟩ := List.nodup_cons.1 h2
  exact h3 (by rw [← hp]; simp)

/-- The registers of the needs of the tries are registers of the needs of the recorded requests. -/
theorem tries_regs {e : SoftCall} {axs : List (Nat × Nat)} {g0 g1 : Gen TM} {opsC : List Pole}
    {topsC : List (Nat × Nat × Need)}
    (hcut : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 = some ((opsC, topsC), g1)) :
    ∀ t ∈ softTriesP topsC, ∀ x ∈ flattenNeed t.2.2, ∃ q ∈ e.req, x ∈ flattenNeed q.2.1 := by
  intro t ht x hx
  obtain ⟨t0, ht0, _, hsub⟩ := softTriesP_cls topsC t ht
  obtain ⟨_, _, _, htop⟩ := softCutsM_cls (fun _ => True) g0.re (fun y => ∃ q ∈ e.req, y ∈ flattenNeed q.2.1)
    axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 g1 opsC topsC hcut (Nat.le_refl _)
    (fun q hq => ⟨trivial, fun y hy => ⟨q, List.mem_reverse.1 hq, hy⟩⟩) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)
  exact (htop t0 ht0).2 x (hsub x hx)

end front

end Formalization.SkaModel.RunSpec
