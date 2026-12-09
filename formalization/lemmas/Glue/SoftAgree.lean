import lemmas.Glue.SccLeaf
import lemmas.Compiler.CompSoftOffHint

/-!
# `SoftAgree` is a theorem (track V4, 2026-12-06)

The field `agree` of `LinkedLeft` (`SoftAgree`, `Glue/SccLeaf.lean`): where the ring reference
`refR D` answers and the final pass does not pessimize, the soft model `softR D` is `SameO` to
it.  Here it holds at EVERY `D` and `I`, with the two straights EQUAL (as executed in
`checks/Ska/SoftAgreeCheck.lean`, LEDGER 10.2 row 19), by a success-conditional simulation:

* `SimS m n true` (`Ska/SccLoopSoftEq.lean`, the flag `le` of track V4): where `n` answers from a
  state, `m` answers the same from it with an empty `soft.gen` and leaves `soft.gen` empty.
* **`runLCS2_of_runLCR`**: `SimS (runLCS2 env snd ..) (runLCR env ..) true`, one induction over the
  nomm.  The soft run does something the reference cannot only where the reference fails: a
  direct call with no memo key whose `sof` holds (`callLR` crashes, `callLS` makes the soft call;
  `callLS_sim` at `le`), the hint cases `%11`, `%12`, `%mean` (`runLCR` has none).  Everywhere
  else the empty `soft.gen` makes the soft arms the plain ones (`+crash-need` never asks:
  `medeLS_sim`, `collapseLazyAtomLS_sim`; `%6` reads `snd` only at a soft fork: `sixNextLCS_sim`).
* `coerceLazyLS_sim`: `+coerce-lazy` at the empty `soft.gen` is the plain one.
* **`finishLFCS2_of_finishLFCR`**: at every end `pes`, where `finishLFCR` answers `finishLFCS2`
  answers the same (`+soft-done` of an empty `soft.gen` is the identity, for a `tapS` that lists
  nothing of the empty map).
* **`softAgree_all`**: `SoftAgree Ar D I` at every `Ar`, `D`, `I` (`sameO_refl`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## `+coerce-lazy` at the empty `soft.gen` -/

theorem sureNoneS_sim (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) :
    SimS (sureNoneS (Map := Map) o up tgt) (sureNone o up tgt) := by
  unfold sureNoneS sureNone
  refine simS_ite _ (simS_pure _) ?_
  split
  · exact simS_liftS _
  · refine simS_withSoft ?_
    rw [if_neg (by simp [noSoft])]; exact simS_liftS _

theorem sureLoopS_sim (o : Nat) : ∀ (up : Option (Nat × Nat)) (ned tgt : Need),
    SimS (sureLoopS (Map := Map) o up ned tgt) (sureLoop o up ned tgt)
  | up, Need.none, tgt => by
    unfold sureLoopS sureLoop; exact sureNoneS_sim o up tgt
  | _, Need.this r, tgt => by
    unfold sureLoopS sureLoop
    refine simS_withSoft ?_
    rw [if_neg (by simp [noSoft])]; exact simS_liftS _
  | up, Need.pair p q, tgt => by
    unfold sureLoopS sureLoop
    cases tgt with
    | none => exact simS_pure _
    | pair tp tq => exact simS_bind (sureLoopS_sim o _ p tp) fun _ => sureLoopS_sim o _ q tq
    | this _ => exact sureNoneS_sim o up _
    | both _ _ _ => exact sureNoneS_sim o up _
  | _, Need.both r h t, tgt => by
    unfold sureLoopS sureLoop
    cases tgt with
    | none => exact simS_pure _
    | this d => exact simS_ite _ (simS_liftS _) (simS_liftS _)
    | pair tp tq => exact simS_bind (sureLoopS_sim o _ h tp) fun _ => sureLoopS_sim o _ t tq
    | both d th tt =>
      exact simS_ite _ (simS_liftS _) (simS_bind (simS_liftS _) fun _ =>
        simS_bind (sureLoopS_sim o _ h th) fun _ => sureLoopS_sim o _ t tt)

theorem coerceLazyS_sim (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) :
    SimS (coerceLazyS (Map := Map) ned o laz less) (coerceLazy ned o laz less) := by
  unfold coerceLazyS coerceLazy
  exact simS_bind (simS_liftS _) fun lok => simS_bind (simS_liftS _) fun tgt => sureLoopS_sim o Option.none ned tgt

variable [HoonMapKeys Map]

mutual
/-- **`+coerce-lazy` at the empty `soft.gen` is the plain one.** -/
theorem coerceLazyLS_sim (ned : Need) (less : Cape) : ∀ (o : Nat) (l : Lazy S),
    SimS (coerceLazyLS (Map := Map) ned less o l) (coerceLazyL ned less o l)
  | o, mk s f b => by
    simp only [coerceLazyLS, coerceLazyL]
    exact simS_bind (coerceLazyS_sim ned o s less) fun _ => simS_ite _ (simS_pure _)
      (simS_bind (coerceBondsS_sim ned less b) fun _ => coerceForksS_sim ned less f)
theorem coerceBondsS_sim (ned : Need) (less : Cape) : ∀ (l : List (Nat × Lazy S)),
    SimS (coerceBondsS (Map := Map) ned less l) (coerceBonds ned less l)
  | [] => by simp only [coerceBondsS, coerceBonds]; exact simS_pure _
  | (o, l) :: rest => by
    simp only [coerceBondsS, coerceBonds]
    exact simS_bind (coerceLazyLS_sim ned less o l) fun _ => coerceBondsS_sim ned less rest
theorem coerceForksS_sim (ned : Need) (less : Cape) : ∀ (l : List (ForkE S)),
    SimS (coerceForksS (Map := Map) ned less l) (coerceForks ned less l)
  | [] => by simp only [coerceForksS, coerceForks]; exact simS_pure _
  | ((oy, y), (on, n)) :: rest => by
    simp only [coerceForksS, coerceForks]
    exact simS_bind (coerceLazyLS_sim ned less oy y) fun _ => simS_bind (coerceLazyLS_sim ned less on n) fun _ =>
      coerceForksS_sim ned less rest
end

end Comp
end SkaModel

namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-! ## The run: where the ring reference answers, the soft run answers the same -/

/-- **`runLCS2` simulates `runLCR` where `runLCR` answers** (track V4): from every state with an
empty `soft.gen` where `runLCR env` answers, `runLCS2 env snd` answers the same and leaves
`soft.gen` empty, at every `env`, `snd` and nomm.  The soft run can do more only where the
reference fails: at a `sof` call (`callLS_sim` at `le`) and at a hint (`runLCR` is `none`). -/
theorem runLCS2_of_runLCR (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL CSet) (region : List Nat),
      SimS (runLCS2 (Map := TreapMap mugF) env snd sup nm goal region) (runLCR env sup nm goal region) true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    refine simS_bind ?_ fun g' => ?_
    · cases goal with
      | done => exact simS_bind (simS_liftS _) fun r => simS_bind (simS_liftS _) fun o => simS_pure _
      | pick _ _ => exact simS_pure _
      | next _ _ => exact simS_pure _
    · cases g' with
      | pick _ _ =>
        exact simS_bind (simS_liftS _) fun o => simS_bind (ihq _ _ _) fun nex2 =>
              simS_bind (simS_liftS _) fun nex2 => simS_bind (ihp _ _ _) fun nex1 => simS_liftS _
      | next laz th =>
        exact simS_bind3 (simS_liftS _) fun hed tel o => simS_bind (simS_liftS _) fun nexh =>
              simS_bind (ihq _ _ _) fun nex2 => simS_bind (simS_liftS _) fun nex2 =>
              simS_bind (ihp _ _ _) fun nex1 => simS_liftS _
      | done => exact simS_none
  | n0 _ =>
    intro sup goal region
    rw [runLCS2]; exact simS_liftS_eq (by simp only [runLC, runLCR, runLCMR, runLCG, runLCX] <;> first | rfl | (cases goal <;> rfl))
  | n1 k =>
    intro sup goal region
    cases goal with
    | next laz th =>
      simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
      exact simS_bind (medeLS_sim _ _ _).weak fun o => simS_pure _
    | done => simp only [runLCS2]; exact simS_liftS_eq (by simp only [runLC, runLCR, runLCMR, runLCG, runLCX] <;> rfl)
    | pick z o => simp only [runLCS2]; exact simS_liftS_eq (by simp only [runLC, runLCR, runLCMR, runLCG, runLCX] <;> rfl)
  | n2 p q info ihp ihq =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    rw [callLMR_false]
    exact callLS_sim env (fun g rg => ihp sup g rg) (fun g rg => ihq sup g rg) p q _ sup goal region
      fun _ _ _ _ => trivial
  | n3 p ihp =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    cases goal with
    | next laz th =>
      refine simS_ite _ (ihp _ _ _) (simS_bind (collapseLazyAtomLS_sim _).weak fun a => ?_)
      rcases a with _ | ⟨r, o⟩
      · exact simS_none
      · exact simS_bind2 (simS_liftS _) fun z o' => simS_bind (simS_liftS _) fun r' =>
          simS_bind (simS_liftS _) fun oc => ihp _ _ _
    | pick z o => exact simS_bind (simS_liftS _) fun r => simS_bind (simS_liftS _) fun oc => ihp _ _ _
    | done =>
      exact simS_bind2 (simS_liftS _) fun o0 o1 => simS_bind (simS_liftS _) fun r =>
            simS_bind (simS_liftS _) fun oc => ihp _ _ _
  | n4 p ihp =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    cases goal with
    | done =>
      exact simS_bind (simS_liftS _) fun pro => simS_bind (simS_liftS _) fun arg =>
            simS_bind (simS_liftS _) fun o => ihp _ _ _
    | pick z o =>
      exact simS_bind (simS_liftS _) fun pro => simS_bind (simS_liftS _) fun arg =>
            simS_bind (simS_liftS _) fun o => ihp _ _ _
    | next laz th =>
      refine simS_bind (collapseLazyAtomLS_sim _).weak fun a => simS_bind2 ?_ fun pro th' =>
        simS_bind (simS_liftS _) fun arg => simS_bind (simS_liftS _) fun o => ihp _ _ _
      rcases a with _ | x
      · exact simS_bind (simS_liftS _) fun r => simS_ite _ (simS_pure _) simS_none
      · exact simS_pure _
  | n5 p q ihp ihq =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    refine simS_bind (simS_liftS _) fun rp => simS_bind (simS_liftS _) fun rq => simS_bind ?_ fun o =>
      simS_bind (ihq _ _ _) fun nexq => simS_bind (simS_liftS _) fun nexq =>
      simS_bind (ihp _ _ _) fun nexp => simS_liftS _
    cases goal with
    | pick z o => exact simS_liftS _
    | done => exact simS_bind2 (simS_liftS _) fun o0 o1 => simS_liftS _
    | next laz th =>
      refine simS_bind (collapseLazyAtomLS_sim _).weak fun a => ?_
      rcases a with _ | ⟨r, o⟩
      · exact simS_ite _ (simS_liftS _) simS_none
      · exact simS_bind2 (simS_liftS _) fun z o' => simS_liftS _
  | n6 p q r ihp ihq ihr =>
    intro sup goal region
    cases goal with
    | next laz th =>
      simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
      exact sixNextLCS_sim _ _ (fun g rg => ihp sup g rg) (fun g rg => ihq sup g rg)
            (fun g rg => ihr sup g rg) p q r 3 laz th region
    | done =>
      simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
      exact simS_bind (ihr _ _ _) fun nex1 => simS_bind (ihq _ _ _) fun nex0 =>
        simS_bind (simS_liftS _) fun yes => simS_bind (simS_liftS _) fun nuh => simS_bind (simS_liftS _) fun _ =>
        simS_bind (simS_liftS _) fun _ => simS_ite _ simS_none (simS_ite _ simS_none (simS_bind (simS_liftS _) fun lazy =>
          simS_bind (ihp _ _ _) fun nexCond => simS_withSoft (simS_ite _ (simS_liftS _)
            (simS_bind (simS_liftS _) fun o => simS_bind (lazyShutS_sim _ _) fun lazy => simS_liftS _))))
    | pick z o =>
      simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
      exact simS_bind (ihr _ _ _) fun nex1 => simS_bind (ihq _ _ _) fun nex0 =>
        simS_bind (simS_liftS _) fun yes => simS_bind (simS_liftS _) fun nuh => simS_bind (simS_liftS _) fun _ =>
        simS_bind (simS_liftS _) fun _ => simS_ite _ simS_none (simS_ite _ simS_none (simS_bind (simS_liftS _) fun lazy =>
          simS_bind (ihp _ _ _) fun nexCond => simS_withSoft (simS_ite _ (simS_liftS _)
            (simS_bind (simS_liftS _) fun o => simS_bind (lazyShutS_sim _ _) fun lazy => simS_liftS _))))
  | n7 p q ihp ihq =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    exact simS_bind (ihq _ _ _) fun nex => ihp _ _ _
  | n10 a v q ihv ihq =>
    intro sup goal region
    simp only [runLCS2, runLCR, runLCMR, runLCG, runLCX]
    exact simS_bind (simS_liftS _) fun next => simS_bind3 (simS_liftS _) fun don rec o =>
      simS_bind (simS_liftS _) fun nexR => simS_bind (ihv _ _ _) fun nexDon =>
      simS_bind (simS_liftS _) fun nexDon => simS_bind (ihq _ _ _) fun nexRec => simS_liftS _
  | n11s _ _ _ _ => intro sup goal region; exact simS_le_none
  | n11d _ _ _ _ _ _ => intro sup goal region; exact simS_le_none
  | n12 _ _ _ _ => intro sup goal region; exact simS_le_none
  | mean _ _ _ _ _ _ _ => intro sup goal region; exact simS_le_none

/-- **The final pass: where `finishLFCR` answers, `finishLFCS2` answers the same** (track V4), at
every end `pes`, for a `tapS` that lists nothing of the empty map (`+soft-done` of the empty
`soft.gen` the run leaves is then the identity). -/
theorem finishLFCS2_of_finishLFCR (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    {tapS : TreapMap mugF SoftCall → List (Nat × SoftCall)} (htap : tapS HoonMap.empty = [])
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) {x : Straight (TreapMap mugF)}
    (h : finishLFCR (S := CSet) env nm ord less bake pes = some x) :
    finishLFCS2 (S := CSet) env snd tapS nm ord less bake pes = some x := by
  unfold finishLFCR at h
  unfold finishLFCS2
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [runLCS2_of_runLCR env snd nm Option.none CGoalL.done [] gen0 (nex, g1) h1]
  simp only [embS, Option.bind_some]
  dsimp only at h ⊢
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  rw [if_neg ha]
  obtain ⟨⟨nedFinal, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  have e2 : needOrdAllocRegs ord (GenSf.ofGen g1 : GenSf (TreapMap mugF)).g = some (nedFinal, g2) := h2
  rw [e2, Option.bind_some]
  dsimp only at h ⊢
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  have e3 := coerceLazyLS_sim (Map := TreapMap mugF) nedFinal less nex.th.there nex.laz g2
  rw [h3] at e3
  have e3' : coerceLazyLS nedFinal less nex.th.there nex.laz
      (⟨g2, (GenSf.ofGen g1 : GenSf (TreapMap mugF)).soft⟩ : GenSf (TreapMap mugF)) = some (u, GenSf.ofGen g3) := e3
  rw [e3', Option.bind_some]
  dsimp only at h ⊢
  have e4 : softDone softEmit tapS (GenSf.ofGen g3) = some g3 := by
    unfold softDone
    split
    · rfl
    · show (softDoneL softEmit (tapS HoonMap.empty) g3).map (·.2) = some g3
      rw [htap]; rfl
  rw [e4, Option.bind_some]
  exact h

end Compiler

namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **`SoftAgree` holds at every `D` and `I`** (track V4; the field `agree` of `LinkedLeft`): where
the final pass does not pessimize, `softR D` ends at `(finish ~)` as `refR D` does, so where
`refR D` answers `softR D` answers the same straight (`finishLFCS2_of_finishLFCR`), and `SameO`
is `sameO_refl`.  No property of the table is used. -/
theorem softAgree_all (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop) :
    SoftAgree Ar D I := by
  intro st b x s _ hp hr hs
  have e : softR D st.long st.jets st.hot b false = some x := by
    simp only [refR, refDHR, Bool.false_eq_true, if_false] at hr
    simp only [softR, Bool.false_eq_true, if_false, hp, Option.map_none]
    revert hr
    cases b.less with
    | mk cape data =>
      simp only []
      intro hr
      obtain ⟨_, hreal, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨nm, hinl, hr⟩ := Option.bind_eq_some_iff.1 hr
      rw [hreal, Option.bind_some, hinl, Option.bind_some]
      exact finishLFCS2_of_finishLFCR _ _ rfl _ _ _ _ _ hr
    | _ => intro hr; cases hr
  rw [hs] at e
  cases e
  exact sameO_refl Ar _

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Comp in
#check @Comp.SimS
open Formalization SkaModel Comp in
#check @Comp.coerceLazyLS_sim
open Formalization Compiler in
#check @Compiler.runLCS2_of_runLCR
open Formalization Compiler in
#check @Compiler.finishLFCS2_of_finishLFCR
open Formalization SkaModel Glue in
#check @Glue.softAgree_all
open Formalization Compiler in
#print axioms Compiler.runLCS2_of_runLCR
open Formalization Compiler in
#print axioms Compiler.finishLFCS2_of_finishLFCR
open Formalization SkaModel Glue in
#print axioms Glue.softAgree_all
