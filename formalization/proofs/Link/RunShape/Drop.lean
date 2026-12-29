import proofs.Link.RunShape.Door

namespace Formalization.Link.Shape
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Worker Workers.Coerce Workers.Body SkaModel.Frame SkaModel.Bake SkaModel.Total
noncomputable section

def noChange (c : CacheX) (_ : List Unit) (d : CacheX) := d = c
def noRead (_ : List Unit) (_ : CacheX) (_ : Unit) := False
def fixed (_ : CacheX) := ()
def dropNeed (_ : Unit) (_ : Bell) := some NeedOrd.this
def dropSure (_ : Unit) (_ : Bell) := NeedOrd.none
def dropKon (cod : CodeTab) (b : Bell) := (meanKonstC cod b).map Option.isSome
def dropEnv (cod : CodeTab) := envS cod (dropKon cod) (dropNeed ()) (dropSure ())

theorem steady : GrowLaws Eq noChange fixed noRead where
  nil _ := rfl
  app _ _ _ _ _ h k := Eq.trans k h
  leE _ _ _ _ := rfl
  leB _ _ _ _ _ _ := rfl
  split _ _ _ _ h := False.elim h
  back _ _ _ _ _ _ h := h
  none _ _ h := h

theorem constant (cod : CodeTab) :
    ShapeLaws Eq (fun _ => True) fixed (fun e => envS cod (dropKon cod) (dropNeed e) (dropSure e)) () where
  le _ _ _ := ⟨fun _ _ h => h,fun _ _ _ _ => rfl,rfl,rfl,rfl,rfl⟩
  drv _ _ := ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

variable (ls caller : Noun)

theorem leaf : LeafS libP battery (pay ls caller) dropGen HoonMap.empty HoonMap.empty
    noChange (fun _ => True) fixed noRead dropNeed () := by
  intro b s c ned _ h
  cases h
  refine armGrow_const (m := (shLiftS (some NeedOrd.this) : SM LS NeedOrd)) steady trivial rfl ?_
  intro gul tr
  rw [← cndFol_eq]
  apply minkR_of_nock
  simp [callee_eq,calleeBody,nock_exec,doorS,genShNoun,genNoun,dropGen,modeNoun,
    dropping_at,dropping,NeedOrd.toNoun,Tag.this]

theorem run_drop (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend b : Noun)
    (n : Nomm) (goal : GoalS LS) (s : RSt LS) (c : CacheX) {r : Laze LS × RSt LS}
    (h : runShape (dropEnv (codeTabOf L.code)) n goal s = some r) :
    Workers.returns rsFol (C n.toNoun (goalSNoun goal))
      (doorS battery (pay (args L j pend) b) dropGen HoonMap.empty HoonMap.empty s c)
      (C (lazeNoun r.1) (genShNoun dropGen HoonMap.empty HoonMap.empty (cacheNoun c) r.2)) := by
  have hw := walk_all (door_ok L j pend b) steady (constant _) (leaf _ _)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ h => Option.map_eq_some_iff.mp h) n goal s c r trivial h
  obtain ⟨d,_,he,_,_,hr⟩ := hw
  change d = c at he
  subst d
  rw [rsFol_eq]
  exact nock_of_minkR (hr (A 0) [])

end
end Formalization.Link.Shape
