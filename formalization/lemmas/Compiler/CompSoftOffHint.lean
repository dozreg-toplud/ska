import lemmas.Compiler.CompRunSoftLift2
import lemmas.Compiler.CompRunHintMeanClass
import lemmas.Ska.SccLoopSoftEq

/-! # Without a soft event, the soft run `runLCS2` is the hinted run `runLCHR .. false` (track K20)

`hsim` of `oneRunS_of_run` (`CompSccOfSoftOneRun.lean`): from every state with an empty `soft.gen`,
`runLCS2 env snd` does what the plain n-ary run with hints and rings `runLCHR env snd false` does and
leaves `soft.gen` empty, on a nomm where no soft event can happen.  The three soft events of
`+run` at `mono` `|` are: a direct call with no memo key whose `sof` is true (`+soft-new` of kind
`0` / `1`), a `%mean` with no constant (`+mean-konst`: the push is `%hmp`, which `runLCHR .. false`
does not model), and a `%mean` with a constant whose trap formula is not `+sound` at `[%none ~]`
(`+soft-new` of kind `2`).  The facts that exclude them are read from the hypotheses the class
theorem `comp_run_hintM` already asks at `mono` `|`: `HintCallsM false` (`CallOkTNG` of a direct
call holds `(key.isNone && env.sof ..) = false`; its `%mean` case holds the constant) and
`HintSoundM` (`snd p [%none ~]` at a `%mean` with a constant).  So no new predicate is needed.

* `medeLS_sim`, `collapseLazyAtomLS_sim`: `+mede` and `+collapse-lazy-atom` at the empty soft map
  (`medeLS_lifts`, `collapseLazyAtomLS_lifts`: no block is soft, `+crash-need` never asks).
* **`runLCS2_simH`**: `SimS (runLCS2 env snd sup nm goal region) (runLCHR env snd false sup nm goal
  region)`, by induction on the nomm; the call is `callLS_sim` (against `callLR`, any ring). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `LiftsAt` at the empty soft map is `SimS`. -/
theorem simS_of_liftsAt {α : Type} {m : CMS (TreapMap mugF) α} {n : CM (TreapMap mugF) α}
    (h : LiftsAt (HoonMap.empty : TreapMap mugF SoftCall) m n) : SimS m n := fun g => h g

theorem medeLS_sim (th : Jmp) (som : Noun) (laz : Lazy CSet) :
    SimS (medeLS (Map := TreapMap mugF) th som laz) (medeL th som laz) :=
  simS_of_liftsAt (medeLS_lifts _ th som laz fun o =>
    lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o laz)

theorem collapseLazyAtomLS_sim (nex : NextL CSet) :
    SimS (collapseLazyAtomLS (Map := TreapMap mugF) nex) (collapseLazyAtomL nex) :=
  simS_of_liftsAt (collapseLazyAtomLS_lifts _ nex fun r o =>
    lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _)

/-- **Without a soft event, `runLCS2` is `runLCHR .. false`** (`hsim`): on a nomm whose direct
calls meet `CallOkTNG` (`sof` false or a memo key), whose `%mean`s have a constant
(`HintCallsM false`) with a trap formula sound at `[%none ~]` (`HintSoundM`). -/
theorem runLCS2_simH {cod ctx : Noun} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), HintCallsM false env cod ctx E Y sup nm → HintSoundM env ctx snd nm →
      ∀ (goal : CGoalL CSet) (region : List Nat),
        SimS (runLCS2 (Map := TreapMap mugF) env snd sup nm goal region)
          (runLCHR env snd false sup nm goal region) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    obtain ⟨hdp, hdq⟩ := hd; obtain ⟨hsp, hsq⟩ := hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    refine simS_bind ?_ fun g' => ?_
    · cases goal with
      | done => exact simS_bind (simS_liftS _) fun r => simS_bind (simS_liftS _) fun o => simS_pure _
      | pick _ _ => exact simS_pure _
      | next _ _ => exact simS_pure _
    · cases g' with
      | pick _ _ =>
        exact simS_bind (simS_liftS _) fun o => simS_bind (ihq _ hdq hsq _ _) fun nex2 =>
              simS_bind (simS_liftS _) fun nex2 => simS_bind (ihp _ hdp hsp _ _) fun nex1 => simS_liftS _
      | next laz th =>
        exact simS_bind3 (simS_liftS _) fun hed tel o => simS_bind (simS_liftS _) fun nexh =>
              simS_bind (ihq _ hdq hsq _ _) fun nex2 => simS_bind (simS_liftS _) fun nex2 =>
              simS_bind (ihp _ hdp hsp _ _) fun nex1 => simS_liftS _
      | done => exact simS_none
  | n0 _ =>
    intro sup hd hs goal region
    rw [runLCS2]; exact simS_liftS_eq (by simp only [runLC, runLCG, runLCX, runLCHR, runLCHG] <;> first | rfl | (cases goal <;> rfl))
  | n1 k =>
    intro sup hd hs goal region
    cases goal with
    | next laz th =>
      simp only [runLCS2, runLCHR, runLCHG, runLCX]
      exact simS_bind (medeLS_sim _ _ _) fun o => simS_pure _
    | done => simp only [runLCS2]; exact simS_liftS_eq (by simp only [runLC, runLCG, runLCX, runLCHR, runLCHG] <;> rfl)
    | pick z o => simp only [runLCS2]; exact simS_liftS_eq (by simp only [runLC, runLCG, runLCX, runLCHR, runLCHG] <;> rfl)
  | n2 p q info ihp ihq =>
    intro sup hd hs goal region
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    rw [callLMR_false]
    rcases info with _ | ⟨b, k⟩
    · simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
      exact callLS_sim env (fun g rg => ihp sup hd.1 hs.1 g rg) (fun g rg => ihq sup hd.2 hs.2 g rg) p q _ sup goal
        region (fun _ _ e => by cases e)
    · simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
      obtain ⟨hc, hdp, hdq⟩ := hd
      refine callLS_sim env (fun g rg => ihp sup hdp hs.1 g rg) (fun g rg => ihq sup hdq hs.2 g rg) p q _ sup goal
        region fun b' nb' e hn => ?_
      cases e
      obtain ⟨-, -, -, nb, hm, hsf, -⟩ := hc
      rw [memoNeed_none, hn] at hm
      cases hm
      simpa using hsf
  | n3 p ihp =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    cases goal with
    | next laz th =>
      refine simS_ite _ (ihp _ hd hs _ _) (simS_bind (collapseLazyAtomLS_sim _) fun a => ?_)
      rcases a with _ | ⟨r, o⟩
      · exact simS_none
      · exact simS_bind2 (simS_liftS _) fun z o' => simS_bind (simS_liftS _) fun r' =>
          simS_bind (simS_liftS _) fun oc => ihp _ hd hs _ _
    | pick z o => exact simS_bind (simS_liftS _) fun r => simS_bind (simS_liftS _) fun oc => ihp _ hd hs _ _
    | done =>
      exact simS_bind2 (simS_liftS _) fun o0 o1 => simS_bind (simS_liftS _) fun r =>
            simS_bind (simS_liftS _) fun oc => ihp _ hd hs _ _
  | n4 p ihp =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    cases goal with
    | done =>
      exact simS_bind (simS_liftS _) fun pro => simS_bind (simS_liftS _) fun arg =>
            simS_bind (simS_liftS _) fun o => ihp _ hd hs _ _
    | pick z o =>
      exact simS_bind (simS_liftS _) fun pro => simS_bind (simS_liftS _) fun arg =>
            simS_bind (simS_liftS _) fun o => ihp _ hd hs _ _
    | next laz th =>
      refine simS_bind (collapseLazyAtomLS_sim _) fun a => simS_bind2 ?_ fun pro th' =>
        simS_bind (simS_liftS _) fun arg => simS_bind (simS_liftS _) fun o => ihp _ hd hs _ _
      rcases a with _ | x
      · exact simS_bind (simS_liftS _) fun r => simS_ite _ (simS_pure _) simS_none
      · exact simS_pure _
  | n5 p q ihp ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    obtain ⟨hdp, hdq⟩ := hd; obtain ⟨hsp, hsq⟩ := hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    refine simS_bind (simS_liftS _) fun rp => simS_bind (simS_liftS _) fun rq => simS_bind ?_ fun o =>
      simS_bind (ihq _ hdq hsq _ _) fun nexq => simS_bind (simS_liftS _) fun nexq =>
      simS_bind (ihp _ hdp hsp _ _) fun nexp => simS_liftS _
    cases goal with
    | pick z o => exact simS_liftS _
    | done => exact simS_bind2 (simS_liftS _) fun o0 o1 => simS_liftS _
    | next laz th =>
      refine simS_bind (collapseLazyAtomLS_sim _) fun a => ?_
      rcases a with _ | ⟨r, o⟩
      · exact simS_ite _ (simS_liftS _) simS_none
      · exact simS_bind2 (simS_liftS _) fun z o' => simS_liftS _
  | n6 p q r ihp ihq ihr =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    obtain ⟨hdp, hdq, hdr⟩ := hd; obtain ⟨hsp, hsq, hsr⟩ := hs
    cases goal with
    | next laz th =>
      simp only [runLCS2, runLCHR, runLCHG, runLCX]
      exact sixNextLCS_sim _ _ (fun g rg => ihp sup hdp hsp g rg) (fun g rg => ihq sup hdq hsq g rg)
            (fun g rg => ihr sup hdr hsr g rg) p q r 3 laz th region
    | done =>
      simp only [runLCS2, runLCHR, runLCHG, runLCX]
      exact simS_bind (ihr _ hdr hsr _ _) fun nex1 => simS_bind (ihq _ hdq hsq _ _) fun nex0 =>
        simS_bind (simS_liftS _) fun yes => simS_bind (simS_liftS _) fun nuh => simS_bind (simS_liftS _) fun _ =>
        simS_bind (simS_liftS _) fun _ => simS_ite _ simS_none (simS_ite _ simS_none (simS_bind (simS_liftS _) fun lazy =>
          simS_bind (ihp _ hdp hsp _ _) fun nexCond => simS_withSoft (simS_ite _ (simS_liftS _)
            (simS_bind (simS_liftS _) fun o => simS_bind (lazyShutS_sim _ _) fun lazy => simS_liftS _))))
    | pick z o =>
      simp only [runLCS2, runLCHR, runLCHG, runLCX]
      exact simS_bind (ihr _ hdr hsr _ _) fun nex1 => simS_bind (ihq _ hdq hsq _ _) fun nex0 =>
        simS_bind (simS_liftS _) fun yes => simS_bind (simS_liftS _) fun nuh => simS_bind (simS_liftS _) fun _ =>
        simS_bind (simS_liftS _) fun _ => simS_ite _ simS_none (simS_ite _ simS_none (simS_bind (simS_liftS _) fun lazy =>
          simS_bind (ihp _ hdp hsp _ _) fun nexCond => simS_withSoft (simS_ite _ (simS_liftS _)
            (simS_bind (simS_liftS _) fun o => simS_bind (lazyShutS_sim _ _) fun lazy => simS_liftS _))))
  | n7 p q ihp ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    exact simS_bind (ihq _ hd.2 hs.2 _ _) fun nex => ihp _ hd.1 hs.1 _ _
  | n10 a v q ihv ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    exact simS_bind (simS_liftS _) fun next => simS_bind3 (simS_liftS _) fun don rec o =>
      simS_bind (simS_liftS _) fun nexR => simS_bind (ihv _ hd.1 hs.1 _ _) fun nexDon =>
      simS_bind (simS_liftS _) fun nexDon => simS_bind (ihq _ hd.2 hs.2 _ _) fun nexRec => simS_liftS _
  | n11s tag q body ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    refine simS_ite _ (ihq _ hd hs.2 _ _) ?_
    exact simS_bind (simS_liftS _) fun nex => simS_bind (simS_liftS _) fun nex => simS_bind (simS_liftS _) fun epil =>
      simS_bind (ihq _ hd hs.2 _ _) fun nexFol => simS_bind (simS_liftS _) fun nexFol =>
      simS_bind (simS_liftS _) fun prol => simS_pure _
  | n11d tag h q body ihh ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    obtain ⟨hdh, hdq⟩ := hd; obtain ⟨-, hsh, hsq⟩ := hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    refine simS_ite _ ?_ ?_
    · exact simS_bind (ihq _ hdq hsq _ _) fun nexFol => simS_ite _ (simS_pure _)
        (simS_bind (simS_liftS _) fun nexFol => simS_bind (ihh _ hdh hsh _ _) fun nexToke => simS_liftS _)
    · exact simS_bind (simS_liftS _) fun nex => simS_bind (simS_liftS _) fun nex => simS_bind (simS_liftS _) fun toke =>
        simS_bind (simS_liftS _) fun epil => simS_bind (ihq _ hdq hsq _ _) fun nexFol1 =>
        simS_bind (simS_liftS _) fun nexFol2 => simS_bind (simS_liftS _) fun prol =>
        simS_bind (ihh _ hdh hsh _ _) fun nexToke => simS_liftS _
  | n12 p q ihp ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    simp only [runLCS2, runLCHR, runLCHG, runLCX]
    exact simS_bind (simS_liftS _) fun nex => simS_bind2 (kerfS_sim _) fun out pro =>
      simS_bind (simS_liftS _) fun rPath => simS_bind (simS_liftS _) fun rRef => simS_bind (simS_liftS _) fun oSpy =>
      simS_bind (ihq _ hd.2 hs.2 _ _) fun nexPath => simS_bind (simS_liftS _) fun nexPath =>
      simS_bind (ihp _ hd.1 hs.1 _ _) fun nexRef => simS_liftS _
  | mean p b q body k ihp ihq =>
    intro sup hd hs goal region
    simp only [HintCallsM] at hd; simp only [HintSoundM] at hs
    obtain ⟨⟨-, hkon⟩, hdp, hdq⟩ := hd
    obtain ⟨-, -, hsn, hsp, hsq⟩ := hs
    obtain ⟨n, hk⟩ := Option.isSome_iff_exists.1 (hkon trivial)
    have hsn' : snd p NeedOrd.none = true := hsn (by rw [hk]; rfl)
    simp only [runLCS2, runLCHR, runLCHG, runLCX, hk, hsn', if_true, Bool.not_true, Bool.false_eq_true, if_false]
    exact simS_bind (simS_liftS _) fun subNed => simS_bind (simS_liftS _) fun nex => simS_bind (simS_liftS _) fun nex =>
      simS_bind (simS_liftS _) fun epil => simS_bind (ihq _ hdq hsq _ _) fun nexFol1 =>
      simS_bind (simS_liftS _) fun nexFol2 => simS_bind (simS_liftS _) fun prol =>
      simS_bind_left (simS_pure _) (simS_bind (ihp _ hdp hsp _ _) fun nexTrap => simS_liftS _)

end Compiler
end Formalization
