import proofs.Link.Analysis.SkaJoint

/-!
# The model against the levels

The model of `proofs/Sound/Analysis/Analysis.lean` at fuel `m` is below the level `J` of `SkaJoint.lean` for every
`J ≥ 2 m` (`lv_above`).  The factor `2` comes from the trap `fol-loop`, whose level `J` reads the loop `resolve` at
level `J - 2` (through the trap `nock-2-direct-non-inlined` at `J - 1`), while the model's `folLoop` at fuel `m + 1`
reads `resolve` at fuel `m`.  For example the model's `folLoop` at fuel `3` is below the trap's level `6`.

It is monotonicity: of each step in the arms it calls (`folStep_le`, `resolveStep_le`, `runStep_le`, `memberStep_le`
of `AnaFuel.lean`, and `analyzeStepH_le`, `passStepH_le` here for the Hoon's steps with `+sweep` and `+cull` given),
and of the model in its fuel.

With `lvIs` and `E_le_nock` the pill's arms return what the model returns (`nock_of_levels`), for example the gate
`+analyze` (`analyze_runs`).  The converse is not claimed: the gate `+eval:ev` of the pill may return where its model
does not.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-! ## The Hoon's steps are monotone in `+sweep` and `+cull` -/

theorem analyzeStepH_le (memoF : Memo FinMap) {cu cu' : Ident → SkaState FinMap R → Option (SkaState FinMap R)}
    {run run' : RunGo FinMap R} {pl pl' : PassGo FinMap R}
    (hcu : ∀ i st, OLe (cu i st) (cu' i st))
    (hrun : ∀ i index st, OLe (run i index st) (run' i index st))
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (st : SkaState FinMap R) :
    OLe (analyzeStepH cu memoF run pl id st) (analyzeStepH cu' memoF run' pl' id st) := by
  unfold analyzeStepH
  split
  · exact OLe.refl _
  · exact OLe.refl _
  · refine OLe.bind (hrun _ _ _) fun r => ?_
    split
    · exact OLe.refl _
    · split
      · exact OLe.bind (hcu _ _) fun _ => hpl _ _ _ _
      · refine OLe.bind (OLe.refl _) fun ab => ?_
        split
        · exact OLe.bind (hcu _ _) fun _ => hpl _ _ _ _
        · exact OLe.refl _

theorem passEndH_le {sw sw' : Ident → FinMap Ident Unit → SkaState FinMap R → Option (List Ident)}
    {cu cu' : Ident → SkaState FinMap R → Option (SkaState FinMap R)}
    {pl pl' : PassGo FinMap R}
    (hsw : ∀ i was st, OLe (sw i was st) (sw' i was st))
    (hcu : ∀ i st, OLe (cu i st) (cu' i st))
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (index pass : Nat) (st : SkaState FinMap R) :
    OLe (passEndH sw cu pl id index pass st) (passEndH sw' cu' pl' id index pass st) := by
  unfold passEndH
  refine OLe.bind (OLe.refl _) fun ab => OLe.bind (hsw _ _ _) fun ms => ?_
  split
  · exact hpl _ _ _ _
  · exact OLe.bind (hcu _ _) fun _ => OLe.refl _

theorem passStepH_le {sw sw' : Ident → FinMap Ident Unit → SkaState FinMap R → Option (List Ident)}
    {cu cu' : Ident → SkaState FinMap R → Option (SkaState FinMap R)}
    {ml ml' : MemGo FinMap R} {pl pl' : PassGo FinMap R}
    (hsw : ∀ i was st, OLe (sw i was st) (sw' i was st))
    (hcu : ∀ i st, OLe (cu i st) (cu' i st))
    (hml : ∀ index pass ms st, OLe (ml index pass ms st) (ml' index pass ms st))
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (index pass : Nat) (st : SkaState FinMap R) :
    OLe (passStepH sw cu ml pl id index pass st) (passStepH sw' cu' ml' pl' id index pass st) := by
  unfold passStepH
  refine OLe.bind (OLe.refl _) fun ab => OLe.bind (hsw _ _ _) fun members => ?_
  refine OLe.bind (hml _ _ _ _) fun r => ?_
  split
  · exact OLe.refl _
  · by_cases hc : r.1.2 = false ∧ r.2.next = st.next
    · rw [ite_eq_left hc, ite_eq_left hc]; exact passEndH_le hsw hcu hpl _ _ _ _
    · rw [ite_eq_right hc, ite_eq_right hc]; exact hpl _ _ _ _

/-! ## `+sweep` and `+cull` in the model's fuel -/

theorem sweep_fuel_le {n m : Nat} (h : n ≤ m) (i : Ident) (was : FinMap Ident Unit) (st : SkaState FinMap R) :
    OLe (Ana.sweep n i was st) (Ana.sweep m i was st) :=
  fuel_chain (f := fun k => Ana.sweep k i was st) (fun k => sweep_fuel k i was st) h

theorem cull_fuel_le {n m : Nat} (h : n ≤ m) (i : Ident) (st : SkaState FinMap R) :
    OLe (Ana.cull n i st) (Ana.cull m i st) :=
  fuel_chain (f := fun k => Ana.cull k i st) (fun k => cull_fuel k i st) h

/-! ## The model below the levels -/

/-- Every arm of the model at fuel `m` is below the level `p`. -/
structure LvAbove (env : Env R) (memoF : Memo FinMap) (m : Nat) (p : Lv R) : Prop where
  fol : ∀ cx, Ana.GoLe (Ana.folLoop env memoF m cx) (p.fol cx)
  res : ∀ cx kok orig, Ana.ResLe (Ana.resolve env memoF m cx kok orig) (p.res cx kok orig)
  ana : ∀ i st, OLe (Ana.analyze env memoF m i st) (p.ana i st)
  run : ∀ i index st, OLe (Ana.run env memoF m i index st) (p.run i index st)
  mem : ∀ index pass ms st, OLe (Ana.memberLoop env memoF m index pass ms st) (p.mem index pass ms st)
  pass : ∀ id index pass st, OLe (Ana.passLoop env memoF m id index pass st) (p.pass id index pass st)

/-- **The model at fuel `m` is below every level `J ≥ 2 m`.** -/
theorem lv_above (env : Env R) (memoF : Memo FinMap) : ∀ m J, 2 * m ≤ J → LvAbove env memoF m (lv env memoF J)
  | 0, _, _ => {
      fol := fun _ _ _ _ _ _ _ _ _ h => by simp [Ana.folLoop] at h
      res := fun _ _ _ _ _ _ h => by simp [Ana.resolve] at h
      ana := fun _ _ _ h => by simp [Ana.analyze] at h
      run := fun _ _ _ _ h => by simp [Ana.run] at h
      mem := fun _ _ _ _ _ h => by simp [Ana.memberLoop] at h
      pass := fun _ _ _ _ _ h => by simp [Ana.passLoop] at h }
  | m + 1, 0, h => absurd h (by omega)
  | m + 1, 1, h => absurd h (by omega)
  | m + 1, J + 2, h =>
    have ih1 := lv_above env memoF m (J + 1) (by omega)
    have ih0 := lv_above env memoF m J (by omega)
    { fol := by
        intro cx fol sub seat mk bc df gen
        rw [Ana.folLoop_unfold env memoF m]
        exact folStep_le env (fun kok i gen => OLe.bind (OLe.refl (foldDark i.1)) fun s => ih0.res cx kok i (s, i.2) gen) (ih1.fol cx) fol sub seat mk
          bc df gen
      res := fun cx kok orig i gen => by
        rw [Ana.resolve_unfold env memoF m]
        exact resolveStep_le env (ih1.res cx kok orig) ih1.ana orig i gen
      ana := fun i st => by
        rw [Ana.analyze_unfold env memoF m, ← analyzeStepH_eq]
        exact analyzeStepH_le memoF (fun i st => cull_fuel_le (by omega) i st) ih1.run ih1.pass i st
      run := fun i index st => by
        rw [Ana.run_unfold env memoF m]
        exact runStep_le ih1.fol i index st
      mem := fun index pass ms st => by
        rw [Ana.memberLoop_unfold env memoF m]
        exact memberStep_le ih1.run ih1.mem index pass ms st
      pass := fun id index pass st => by
        rw [Ana.passLoop_unfold env memoF m, ← passStepH_eq]
        exact passStepH_le (fun i was st => sweep_fuel_le (by omega) i was st)
          (fun i st => cull_fuel_le (by omega) i st) ih1.mem ih1.pass id index pass st }

/-! ## The pill's arms against the model -/

/-- A formula whose run under every `E o j` is a model at level `j`, above the model at fuel `m` from level `2 m`,
returns what the model returns at any fuel. -/
theorem nock_of_levels {α : Type} (o : Noun → Option Noun) (ho : ∀ s, Below? (o s) (nock s evEvalBat)) (s f : Noun)
    (enc : α → Noun) (lvf an : Nat → Option α) (his : ∀ j, E o j s f = (lvf j).map enc)
    (ha : ∀ m, OLe (an m) (lvf (2 * m))) {r : α} {m : Nat} (hm : an m = some r) : nock s f = some (enc r) := by
  have e := his (2 * m)
  rw [ha m r hm, Option.map_some] at e
  exact E_le_nock o ho _ _ _ _ e

section
variable (o : Noun → Option Noun) (ho : ∀ s, Below? (o s) (nock s evEvalBat))
  (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (K : Noun)
  (hK : slot? 31 K = some ana) (hKb : slot? 2 K = some ska_cg.k_bat)
  (hmemo : slot? 122 K = some (memoNoun memoF))
  (hmug : env.mug = mugF) (hhe : env.he = heSock) (hth : env.threshold = 32) (hsoft : env.softSpot = softSpotF)
  (hreg : RegisterFastIs regsNoun env) (hev : EvRuns (fun s _ => o s) regsNoun env.ev)
include ho hK hKb hmemo hmug hhe hth hsoft hreg hev

/-- **`+analyze`**: the pill's gate returns what `Ana.analyze` returns at any fuel, in every context `K` of
`+ska-callgraph` with `ana` at axis `31`, the battery at `2` and `memo-final` at `122`. -/
theorem analyze_runs (id : Ident) (st : SkaState FinMap R) {r : Nat × SkaState FinMap R} {m : Nat}
    (hr : Ana.analyze env memoF m id st = some r) :
    nock (anaSubj regsNoun K id st) ska_analyze.battery = some (anaNoun regsNoun r) :=
  nock_of_levels o ho _ _ (anaNoun regsNoun) (fun j => (lv env memoF j).ana id st) (fun m => Ana.analyze env memoF m id st)
    (fun j => (lvIs o regsNoun env memoF K hK hKb hmemo hmug hhe hth hsoft hreg hev j).ana id st)
    (fun m => (lv_above env memoF m (2 * m) (Nat.le_refl _)).ana id st) hr

end

end Compiler
end Formalization
