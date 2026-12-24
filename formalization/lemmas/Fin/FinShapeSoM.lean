import lemmas.Fin.FinShapeEat

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arms of `+run` that leave `soft.gen` as it is (track FIN, run thirteen)

A direct call that is not soft asks `(~(has by soft.gen) o)` at the block it has just made (`callLS`, `withSoft`),
and goes on without `+soft-bond`.  For the walk of the two compilers that needs a fact about `soft.gen`: NO CALL IS
OPEN AT A BLOCK AT OR ABOVE `bo-gen` (`SoftTop`, `FinShapeEat.lean`).  The arms that consume a need (`+kerf`,
`+mede`, `+collapse-lazy-atom`, `+lerf`) open no call: the last clause of their frames (`KsS`).  The arms here
do not touch `soft.gen` at all:

* `splitLS_so`, `intoLS_so`, `softFrom_so`, `copyLS_so`: `+split`, `+into`, `+soft-from`, `+copy` in `CMS`.

`SoM m`: the step `m` returns with the `soft.gen` it started from.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- A step of `CMS` that leaves `soft.gen` as it is. -/
def SoM {α : Type} (m : CMS TM α) : Prop := ∀ s a s', m s = some (a, s') → s'.soft = s.soft

theorem SoM.pure {α : Type} (a : α) : SoM (Pure.pure a : CMS TM α) := fun s b s' h => by
  have h' : some (a, s) = some (b, s') := h
  cases h'
  rfl

theorem SoM.bind {α β : Type} {m : CMS TM α} {f : α → CMS TM β} (hm : SoM m) (hf : ∀ a, SoM (f a)) :
    SoM (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, e1, e2⟩ := bind_some h
  exact (hf a s1 b s' e2).trans (hm s a s1 e1)

theorem SoM.crash {α : Type} : SoM (crashS : CMS TM α) := fun _ _ _ h => by cases h

theorem SoM.ite {α : Type} {c : Prop} [Decidable c] {a b : CMS TM α} (ha : SoM a) (hb : SoM b) :
    SoM (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem SoM.lift {α : Type} {m : CM TM α} : SoM (liftS m) := fun s a s' e => by
  obtain ⟨g1, e1, rfl⟩ := liftS_inv e
  rfl

theorem SoM.sofpGet (l : Nat) : SoM (sofpGet l : CMS TM (Option SoftPart)) := fun s a s' h => by
  have h' : some (HoonMap.get s.sofp l, s) = some (a, s') := h
  cases h'
  rfl

theorem SoM.softEnd (l : Nat) : SoM (softEnd l : CMS TM Unit) := fun s a s' h => by
  have h' : some ((), ({ s with sofp := HoonMap.del s.sofp l } : GenSf TM)) = some (a, s') := h
  cases h'
  rfl

theorem SoM.softName (p : SoftPart) : SoM (softName p : CMS TM Nat) := by
  unfold Comp.softName
  exact SoM.bind SoM.lift fun n => fun s a s' h => by
    have h' : some (n, ({ s with sofp := HoonMap.put s.sofp n p } : GenSf TM)) = some (a, s') := h
    cases h'
    rfl

theorem SoM.softSaneGot (l : Nat) (sur : Sure LS) : SoM (softSaneGot l sur : CMS TM SoftPart) := fun s a s' h => by
  unfold Comp.softSaneGot at h
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at h; cases h
  | some p =>
    rw [hg] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases h

theorem SoM.softMake (p : SoftPart) (x s : Nat) (way : LazyWay) (sur : Sure LS) :
    SoM (softMake p x s way sur : CMS TM (List (LazyEnt LS))) := by
  unfold Comp.softMake
  refine SoM.ite (SoM.pure _) ?_
  cases softRel p.node p.pre x with
  | none => exact SoM.crash
  | some np =>
    obtain ⟨node, pre⟩ := np
    exact SoM.bind (SoM.softName _) fun n => SoM.pure _

/-! ## `+soft-from` -/

theorem softFromEnt_so (axe : Nat) (e : LazyEnt LS) : SoM (softFromEnt axe e : CMS TM (LazyEnt LS)) := by
  unfold softFromEnt
  refine SoM.bind (SoM.sofpGet _) fun p => ?_
  cases p with
  | none => exact SoM.pure _
  | some p =>
    refine SoM.bind (SoM.softSaneGot _ _) fun _ => ?_
    by_cases hz : p.node ≠ 0 ∧ p.pre = 0
    · rw [if_pos hz]; intro s a s' h; cases h
    · rw [if_neg hz]
      exact SoM.bind (SoM.softEnd _) fun _ => SoM.bind (SoM.softName _) fun n => SoM.pure _

theorem softFromEnts_so (axe : Nat) : ∀ l : List (LazyEnt LS), SoM (softFromEnts axe l : CMS TM (List (LazyEnt LS)))
  | [] => by rw [softFromEnts]; exact SoM.pure _
  | e :: rest => by
    rw [softFromEnts]
    exact SoM.bind (softFromEnt_so axe e) fun _ => SoM.bind (softFromEnts_so axe rest) fun _ => SoM.pure _

/-- **`+soft-from` leaves `soft.gen` as it is.** -/
theorem softFrom_so {axe : Nat} {z z1 : Lazy LS} {s s1 : GenSf TM} (h : softFrom axe z s = some (z1, s1)) :
    s1.soft = s.soft := by
  unfold softFrom at h
  by_cases he : z.ents.isEmpty = true
  · rw [if_pos he] at h
    cases h
    rfl
  · rw [if_neg he] at h
    by_cases ha : (!(z.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true
    · rw [if_pos ha] at h
      cases h
      rfl
    · rw [if_neg ha] at h
      have h' : (softFromEnts axe z.ents s).bind (fun p => some ((⟨z.sure, p.1⟩ : Lazy LS), p.2)) =
          some (z1, s1) := h
      cases hx : softFromEnts axe z.ents s with
      | none => rw [hx] at h'; cases h'
      | some r =>
        rw [hx] at h'
        obtain ⟨es, s2⟩ := r
        have h'' : some ((⟨z.sure, es⟩ : Lazy LS), s2) = some (z1, s1) := h'
        cases h''
        exact softFromEnts_so axe z.ents s es s1 hx

/-! ## `+split` and `+into` -/

theorem spinSplit_so {α β γ : Type} {f : α → CMS TM (β × γ)} (hf : ∀ a, SoM (f a)) :
    ∀ l : List α, SoM (spinSplit f l)
  | [] => by rw [spinSplit]; exact SoM.pure _
  | a :: rest => by
    rw [spinSplit]
    refine SoM.bind (hf a) fun x => ?_
    obtain ⟨b, c⟩ := x
    refine SoM.bind (spinSplit_so hf rest) fun y => ?_
    obtain ⟨bs, cs⟩ := y
    exact SoM.pure _

theorem softSplit_so (e : LazyEnt LS) : SoM (softSplit e : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) := by
  unfold softSplit
  refine SoM.bind (SoM.softSaneGot _ _) fun p => SoM.bind (SoM.softEnd _) fun _ => SoM.bind SoM.lift fun x => ?_
  obtain ⟨h, t⟩ := x
  exact SoM.bind (SoM.softMake _ _ _ _ _) fun bh => SoM.bind (SoM.softMake _ _ _ _ _) fun bt => SoM.pure _

theorem splitEntS_so (e : LazyEnt LS) : SoM (splitEntS e : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) := by
  unfold splitEntS
  refine SoM.bind (SoM.sofpGet _) fun sof => ?_
  cases sof with
  | none => exact SoM.lift
  | some _ => exact softSplit_so e

theorem splitLoopS_so (laz : Lazy LS) (o : Nat) : SoM (splitLoopS laz o : CMS TM (Lazy LS × Lazy LS)) := by
  unfold splitLoopS
  refine SoM.bind SoM.lift fun x => ?_
  obtain ⟨sh, st⟩ := x
  refine SoM.ite (SoM.pure _) ?_
  refine SoM.bind (spinSplit_so splitEntS_so _) fun y => ?_
  obtain ⟨hed, tel⟩ := y
  exact SoM.pure _

/-- **`+split` leaves `soft.gen` as it is.** -/
theorem splitLS_so (nex : NextL LS) : SoM (splitLS nex : CMS TM (Lazy LS × Lazy LS × Nat)) := by
  unfold splitLS
  refine SoM.bind SoM.lift fun o => SoM.bind (splitLoopS_so _ _) fun x => ?_
  obtain ⟨h, t⟩ := x
  exact SoM.pure _

theorem softIntoLoop_so (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ (rut : Nat) (ned : Need) (s : Nat) (out : List (LazyEnt LS)),
      SoM (softIntoLoop p way bd ned s rut out : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) := by
  intro rut
  induction rut using Nat.strongRecOn with
  | _ rut ih =>
    intro ned s out
    unfold softIntoLoop
    by_cases h : rut ≤ 1
    · rw [dif_pos h]; exact SoM.pure _
    · rw [dif_neg h]
      cases ned with
      | none => exact SoM.pure _
      | pair pn qn =>
        dsimp only
        split
        · exact SoM.crash
        · exact SoM.bind (SoM.softMake _ _ _ _ _) fun b => ih (mas rut) (mas_lt rut (by omega)) _ _ _
      | both _ _ _ => exact SoM.crash
      | this _ => exact SoM.crash
      | lax _ _ _ _ => exact SoM.crash

theorem softInto_so (e : LazyEnt LS) (axe : Nat) :
    SoM (softInto e axe : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) := by
  unfold softInto
  refine SoM.bind (SoM.softSaneGot _ _) fun p => SoM.bind (SoM.softEnd _) fun _ => SoM.bind SoM.lift fun x => ?_
  obtain ⟨don, rec⟩ := x
  exact SoM.bind (SoM.softMake _ _ _ _ _) fun bd => SoM.bind (SoM.softMake _ _ _ _ _) fun bl =>
    softIntoLoop_so _ _ _ _ _ _ _

theorem intoEntS_so (axe : Nat) (e : LazyEnt LS) :
    SoM (intoEntS axe e : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) := by
  unfold intoEntS
  refine SoM.bind (SoM.sofpGet _) fun sof => ?_
  cases sof with
  | none => exact SoM.lift
  | some _ => exact softInto_so e axe

theorem intoLoopLS_so (axe : Nat) (laz : Lazy LS) (o : Nat) :
    SoM (intoLoopLS axe laz o : CMS TM (Lazy LS × Lazy LS)) := by
  unfold intoLoopLS
  refine SoM.bind SoM.lift fun x => ?_
  obtain ⟨sd, sr⟩ := x
  refine SoM.ite (SoM.pure _) ?_
  refine SoM.bind (spinSplit_so (intoEntS_so axe) _) fun y => ?_
  obtain ⟨don, rec⟩ := y
  exact SoM.pure _

/-- **`+into` leaves `soft.gen` as it is.** -/
theorem intoLS_so (nex : NextL LS) (axe : Nat) : SoM (intoLS nex axe : CMS TM (Lazy LS × Lazy LS × Nat)) := by
  unfold intoLS
  refine SoM.bind SoM.lift fun o => SoM.bind (intoLoopLS_so _ _ _) fun x => ?_
  obtain ⟨d, r⟩ := x
  exact SoM.pure _

/-! ## `+copy` -/

theorem mergeEntS_so (idx : TM (LazyEnt LS)) (e : LazyEnt LS) : SoM (mergeEntS idx e : CMS TM (LazyEnt LS)) := by
  unfold mergeEntS
  cases HoonMap.get idx e.o with
  | none => exact SoM.pure _
  | some _ =>
    refine SoM.bind (SoM.sofpGet _) fun sof => ?_
    cases sof with
    | none => exact SoM.lift
    | some _ => exact SoM.crash

theorem mergeEntsS_so (idx : TM (LazyEnt LS)) :
    ∀ l : List (LazyEnt LS), SoM (mergeEntsS idx l : CMS TM (List (LazyEnt LS)))
  | [] => by rw [mergeEntsS]; exact SoM.pure _
  | e :: rest => by
    rw [mergeEntsS]
    exact SoM.bind (mergeEntS_so idx e) fun _ => SoM.bind (mergeEntsS_so idx rest) fun _ => SoM.pure _

theorem copyLazyLS_so (o : Nat) (first second : Lazy LS) : SoM (copyLazyLS o first second : CMS TM (Lazy LS)) := by
  unfold copyLazyLS
  refine SoM.bind SoM.lift fun x => ?_
  obtain ⟨ned, ops⟩ := x
  refine SoM.bind SoM.lift fun _ => ?_
  refine SoM.ite (SoM.pure _) (SoM.ite (SoM.pure _) (SoM.ite SoM.crash ?_))
  exact SoM.bind (mergeEntsS_so _ _) fun merged => SoM.pure _

/-- **`+copy` leaves `soft.gen` as it is.** -/
theorem copyLS_so (first : NextL LS) (second : Lazy LS) : SoM (copyLS first second : CMS TM (NextL LS)) := by
  unfold copyLS
  exact SoM.bind SoM.lift fun o => SoM.bind (copyLazyLS_so _ _ _) fun laz => SoM.pure _

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms splitLS_so
open Formalization.SkaModel.RunSpec.Drv in
#print axioms intoLS_so
open Formalization.SkaModel.RunSpec.Drv in
#print axioms softFrom_so
open Formalization.SkaModel.RunSpec.Drv in
#print axioms copyLS_so
