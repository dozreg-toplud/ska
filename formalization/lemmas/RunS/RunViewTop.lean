import lemmas.RunS.RunViewOfArg
import lemmas.RunS.RunViewOfKit3
import lemmas.RunS.RunOnceBEq
import lemmas.RunS.RunVwKit3

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The end derivation of the view pass: `view` and `psrc` at the state that a top run hands back

Track V, run six, 2026-12-24.  This leaf imports `lemmas/Total` (through `RunPreOptRead2.lean`) and is NOT
imported by `lemmas/RunS/All.lean`.

The top owes of the walk the three fields `PreOptNRest.view`, `PreOptNRest.psrc` (mono `|`) and
`PreOptRest.view` (mono `&`) of `lemmas/Total/WalkPreNRest.lean`.  Here they are THEOREMS OF `+run` BEHIND THE
SCAFFOLD: each takes `hT : Total.VwTodo` as its first argument and gives it to the clause `vw` of the flat law of
the top run, and to nothing else.  When the sweep of the sites is over and `VwTodo` has no field, the argument is
`⟨⟩`.

* `run_viewN_static`: mono `|`.  The two fields, word for word, at the state that `+run` toward `%done` hands
  back from the first state `gen0`, under the statics of the twins of `RunPreOptRead2.lean` (`EnvStat`, (SOUND) at
  the empty table, the class `Cls`) and (TERM) of the end state.
* `run_view_static_H`: mono `&`.  The field `view`, under `EnvStat`, (SOUND) and (TERM) of the end state.

(TERM) of the end state (`TermOK s1.g`: every block is below `bo-gen` and above the label 0, every jump goes to a
block, no circle) is a theorem of the totality side (`post.keeps.g.keep.term termOK_gen0`, from `runBody_ret_inst`
and `runBodyM_ret_inst` of `lemmas/Total`), under the statics that `WalkPreNRest` / `WalkPreRest` have in front;
it stays a premise here so that this file states nothing about (CALLED) or (HINTED).

## The route (every step a theorem that was in the tree)

The flat law of the top run (`closesPA_empty .. .flat`, `run_post_static_H`) gives `Post gen0 s1 %done ~ nex`; its
clause `vw` at the heads of `%done` (none) is `VwF gen0 s1 [] nex`: the three flat fields.  From the first state,
which has no block, no soft call and no register:

* (LIVE-END) of the end view: `LiveFieldFlat.liveEnd`;
* (ARG-ND) of the end view without its block 0: `ArgFieldFlat.argND` (the view of `gen0` passes no argument: it
  has no block);
* (SRC-ND) of the end view without its block 0: `SrcFieldFlat.srcND` (no call is open in `gen0`).

(ONCE-ALL) of the end view is `onceAll_preViewN_preR` (mono `|`: `RawOnce` from the field `once` of `BlkShape`,
the first half of `proxy`, the three posts of the need, `PreR` of the end state, (FAM-HOME)) and
`onceAll_preViewN_need` (mono `&`: no call is open, so `ReqDefs` asks nothing).  Then `preViewN_gInvA`,
`preView_gInvA` give `view`, and `srcND_preViewN` with `preViewN_psrcA` gives `psrc`.

## Where `bo-gen ≠ 0` at the start of a top run comes from

The view has a synthetic block 0, the entry (`preViewN`: it fills the sure need and hops to `then.nex`), so the
derivation needs that the label 0 names no block of the compiled code and that no jump goes to it.  This is no
premise of the law and no premise here.  It is a fact of the FIRST STATE: `gen0` (`lemmas/Run/Model/Ska/
CompTop.lean`) is `⟨re 0, bo 1, ..⟩`, the model of the bunt of `line-short` in `nock-compilation.hoon`
(`bo-gen=_`@uwoo`1`, with the author's comment "0 is reserved for the entry point"; `+compile-one` starts from
`=|  gen=line-short`).  The laws carry it to the end state in two ways, both used below: (TERM)
(`termOK_gen0 := TermB.empty (Nat.succ_pos 0)`, kept by every step: a block is at a label `0 < o < bo-gen`), which
gives "no jump of the view goes to the label 0" (`view_term`); and (POS) of `CallShape` (the block of a bond is
two labels behind its `plain`), which gives "the block of a bond is not at the label 0" for `srcND_preViewN`.
The kit of the sites has `h0 : s0.g.bo ≠ 0` only at `+emit` of a block from a flat side; every such site reads
it off a label below `bo-gen` that its goal names, or emits a block that jumps nowhere (`VwG.emitFin`,
`VwF.finBlock`), so no site asks the top for it.

`#print axioms` at the end.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Total (needRegs reqOps)
open Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The view of the first state passes no argument: it has no block. -/
theorem argND_gen0 : Total.ArgND (Total.viewE ([] : List (LazyEnt LS)) (GenSf.ofGen gen0 : GenSf TM)) := by
  intro y b j hb
  obtain ⟨b0, hb0, _⟩ := Total.viewE_viewOf _ _ hb
  rw [show HoonMap.get (GenSf.ofGen gen0 : GenSf TM).g.blocks y = none from HoonMap.get_empty _] at hb0
  cases hb0

/-- The jump handed back goes to a block of `blocks.gen` (`Post.th_blk`, read off the open code). -/
theorem Post.th_some {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) : (HoonMap.get sb.g.blocks nex.th.there).isSome = true := by
  obtain ⟨b, hb, _⟩ := P.th_blk
  rw [get_unpM] at hb
  cases hg : HoonMap.get sb.g.blocks nex.th.there with
  | none => rw [hg] at hb; cases hb
  | some _ => rfl

/-- **THE END DERIVATION AT MONO `|`, BEHIND THE SCAFFOLD**: the fields `view` and `psrc` of `PreOptNRest`
(`lemmas/Total/WalkPreNRest.lean`), word for word, at the state that `+run` toward `%done` hands back from
`gen0`.  `hT` goes to the clause `vw` of the flat law and nowhere else. -/
theorem run_viewN_static (hT : Total.VwTodo) {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {code : Bell → Option Nomm} {nm : Nomm} (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hTerm : Total.TermOK s1.g) :
    Total.GInv (fun _ => False) (Total.preViewN nex s1) 0 ∧
    ∀ k op r z bz, op ∈ reqOps s1.soft k → r ∈ Opt.aliasReads (renPole (unproxy s1.g.cond) op) →
      Total.GFrom (Total.preViewN nex s1) k z → Total.preViewN nex s1 z = some bz → r ∉ bz.par := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using hrun
  have H := (closesPA_empty (gul := gul) (ans := default) (Ev := False) hst hsound hcl).flat CGoalL.done []
    (GenSf.ofGen gen0) s1 nex h' trivial (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  have P : Post (GenSf.ofGen gen0) s1 CGoalL.done [] nex := H.2.1
  have h0 : ∀ o, HoonMap.get (GenSf.ofGen gen0 : GenSf TM).soft o = none := fun o => HoonMap.get_empty o
  -- the three flat fields of the top run
  have V : Total.VwF (GenSf.ofGen gen0) s1 [] nex := P.vw hT stOK_gen0 trivial
  have hL : Total.LiveEnd nex s1 := Total.LiveFieldFlat.liveEnd V.live
  have hA : Total.ArgND (Total.viewE nex.laz.ents s1) := Total.ArgFieldFlat.argND V.arg argND_gen0
  have hS : Total.SrcNDv (Total.viewE nex.laz.ents s1) s1 := Total.SrcFieldFlat.srcND V.src h0
  -- (ONCE-ALL) of the end view
  obtain ⟨⟨⟨hnd, _⟩, _, _, hnreq⟩, _⟩ :=
    run_preOptRead2_static (gul := gul) (code := code) hst hsound hcl hrun
  obtain ⟨hnodef, _, _⟩ := run_preOptRead_static (gul := gul) (code := code) hst hsound hcl hrun
  have hprox := (run_proxy_static (gul := gul) (code := code) hst hsound hcl hrun).1
  have hraw : Total.RawOnce s1 :=
    (Total.rawOnceB_iff s1).1 (run_blkShape_static (gul := gul) (code := code) hst hsound hcl hrun).once
  have hR := run_preR_of_none (gul := gul) env snd (fun _ => none) nm codeOK_empty (hst.empty hsound)
    (sureRead_empty env) (ClsG.code_irrel hcl) (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩ h0
  have hH : FamHome s1 := (P.fam (FamHome.ofNone h0)).1.1
  have hU : Total.OnceAll (Total.preViewN nex s1) :=
    Total.onceAll_preViewN_preR hraw hprox hnd hnodef hnreq hR hH
  have hb := P.th_some
  refine ⟨Total.preViewN_gInvA hL hU hA P.th_args hTerm hb, ?_⟩
  exact Total.preViewN_psrcA P.ok (Total.srcND_preViewN hS
    (Total.view_term (Total.preViewN_zero nex s1) (Total.preViewN_viewOf nex s1) hTerm hb).1
    (fun o c hc e => by have := (P.ok.dom.shape o c hc).pos; omega))

/-- **THE END DERIVATION AT MONO `&`, BEHIND THE SCAFFOLD**: the field `view` of `PreOptRest`, word for word, at
the state that `+run` toward `%done` hands back from `gen0`.  No hypothesis of the class. -/
theorem run_view_static_H (hT : Total.VwTodo) {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hTerm : Total.TermOK s1.g) :
    Total.GInv (fun _ => False) (Total.preView nex s1) 0 := by
  obtain ⟨hsn, P⟩ := run_post_static_H (gul := gul) hst hsound hrun
  have h0 : ∀ o, HoonMap.get (GenSf.ofGen gen0 : GenSf TM).soft o = none := fun o => HoonMap.get_empty o
  have V : Total.VwF (GenSf.ofGen gen0) s1 [] nex := P.vw hT stOK_gen0 trivial
  have hL : Total.LiveEnd nex s1 := Total.LiveFieldFlat.liveEnd V.live
  have hA : Total.ArgND (Total.viewE nex.laz.ents s1) := Total.ArgFieldFlat.argND V.arg argND_gen0
  obtain ⟨⟨⟨hnd, _⟩, _, _, hnreq⟩, _⟩ := run_preOptRead2_static_H (gul := gul) hst hsound hrun
  obtain ⟨hnodef, _, _⟩ := run_preOptRead_static_H (gul := gul) hst hsound hrun
  have hprox := (run_proxy_static_H (gul := gul) hst hsound hrun).1
  have hraw : Total.RawOnce s1 :=
    (Total.rawOnceB_iff s1).1 (run_blkShape_static_H (gul := gul) hst hsound hrun).once
  have hF : FamHome s1 := FamHome.ofNone hsn
  have hQ : Total.ReqDefs s1 :=
    Total.reqDefs_fam P.ok hF hprox
      (Total.reqDst_nodup P.ok (fun o e he => by rw [hsn o] at he; cases he))
      (Total.reqDst_noDst P.ok hF hprox (fun o e he => by rw [hsn o] at he; cases he))
  have hU : Total.OnceAll (Total.preViewN nex s1) :=
    Total.onceAll_preViewN_need hraw hprox hnd hnodef hnreq hQ
  obtain ⟨hso, hsp⟩ := Total.runModel_true_sofp hrun
  exact Total.preView_gInvA hL hU hA P.th_args hTerm P.th_some
    (fun o => by rw [hsp]; exact HoonMap.get_empty o) hso

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms run_viewN_static
open Formalization.SkaModel.RunSpec in
#print axioms run_view_static_H
