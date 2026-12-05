import lemmas.Compiler.CompRunSoftChain2
import lemmas.Compiler.CompRunHintMeanP

/-! # The kept dynamic tag and the constant `%mean` on `runLCS2` (track K16, LEDGER 10 row 7)

Two more cases of the table at the head of `CompRunSoftChain2.lean` in the soft shape
`CompRunAtXTS (runLCS2 env snd msup)`: each is ONE application, at the run state `MS`, of the
lemma that also gives the `CompRunAtXT` case (`CompRunHintKD.lean`, `CompRunHintMeanP.lean`,
stated over `M : RunSt`), with the model equation proved by unfolding `runLCS2`.

* `crxts_n11d_kept` (`[11 [tag h] q]` with `tag` `hint-dynamic`) moved to `CompRunSoftChain2.lean`
  (track K30), where the class `SoftChainOk2` uses it;
* **`crxts_mean_konst`**: `%mean` with a constant of `+mean-konst` (`%hcp` / `%hce`, no soft call:
  `+sound p [%none ~]` is `&`), every goal, every soft map, either `mono`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **`%mean` with a constant on `runLCS2`** (`konst` `[~ n]`: the product of a pure arm is pushed,
`%hcp` / `%hce`), every goal, every soft map, at either `mono` (`hXm`): from `SoundAt` of `p`
and `q`, `snd p [%none ~]` (so `+soft-new` is not reached), the code entry of `b`, and what the
part from the run of `q` takes at `MS` (`CmRest`). -/
theorem crxts_mean_konst (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop}
    {Y : GenRest → GenRest → Prop} (hXm : ∀ {x mono sup}, X x mono sup → mono = A 0 ∨ mono = A 1) (hYk : YOkS X Y)
    (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun) (n : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF)) (hk : meanKonst env b k = some n) (hcd : CodePure cod env b)
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p) (hsp : snd p NeedOrd.none = true)
    (hC : ∀ nex4 g1 nex5 g2, simpleNextL goal gs.g = some (nex4, g1) → pastIfL snd nex4 q region g1 = some (nex5, g2) →
      CmRest MS (runLCS2 env snd msup) ctx X Y p q (Pole.hcp n body) region Need.none nex5.laz g2.bo
        ⟨cfEmitG (cmEpil (Pole.hce n body) nex5.th) g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.mean p b q body k) goal region gs :=
  comp_run_mean_no MS h7 hcode env snd hXm p q b body k (some n) NeedOrd.none goal region gs hk (fun _ => hcd)
    (fun h => by cases h) (fun x _ _ hx _ => ⟨x, (yOkM_S hYk).refl x, hx, rfl, rfl⟩)
    (by simp only [runLCS2, hk, hsp, if_true]; rfl) hsq hs hsp (yOkM_S hYk)
    (fun subNed ga nex4 g1 nex5 g2 ea e0 e1 => by
      simp only [needOrdAllocRegs, pure_apply, Option.some.injEq, Prod.mk.injEq] at ea
      obtain ⟨rfl, rfl⟩ := ea
      exact hC nex4 g1 nex5 g2 e0 e1)

/-- **The push of `nex-arg` at `+sound` NO, on the soft state** (track K45; the twin of
`cm_arg_yes`, `CompRunHintMeanNo.lean`): `+lazy-from-need` of `sub-ned`, the test `+sound p b-ned`
(`|` by `hsp`), `+soft-new` of kind `%mean` at the prologue's block with `aux` `[epil body]`
(`comp_soft_new`), then `+soft-bond` of `[(lazy-from-need sub-ned) ~ prol]` (`comp_soft_bond`).
The model's two steps are the text of `runLCS2` at a `%mean` whose trap is not sound.  This is the
`hA` of `cm_n10` at `MS` with `fx := MS.out · x`. -/
theorem cm_arg_no (h7 : slot? 7 ctx = some compK) {snd : Nomm → NeedOrd → Bool} (p q : Nomm)
    (b : Bell) (body : Noun) (k : Option Noun) (region : List Nat) (x : GenRest) (gs : GenSf (TreapMap mugF))
    (hx : x.soft = softMapNoun gs.soft)
    (mono goalN sup KV nF1N n5N n4N opsN subvN : Noun) (ned : Need) (bned : NeedOrd) (nF2 : NextL CSet)
    (epil prol : Nat) (hs : SoundAt ctx snd p) (hsp : snd p bned = false) :
    nock (cmSubjA prol nF2.goal.toNoun nF1N (A epil) n5N n4N opsN subvN ned.toNoun bned.toNoun KV
        mono (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup gs.g x ctx) cmArg
      = ((softNew prol 2 b Option.none ned NeedOrd.none 0 nF2.th.there (some (epil, body)) >>= fun _ =>
          softBond (cmArg0 ned prol) region) gs).map fun r =>
            C r.1.goal.toNoun (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  have hsn := hs gs.g x bned
  rw [hsp] at hsn
  have hS := comp_sound_at
  have hnew := comp_soft_new hc gs x hx prol 2 b Option.none ned NeedOrd.none 0 nF2.th.there (A 0x6e61656d) b.toNoun
    (A 0) ned.toNoun (C (A 0x656e6f6e) (A 0)) (some (epil, body)) rfl
  cases e1 : softNew prol 2 b Option.none ned NeedOrd.none 0 nF2.th.there (some (epil, body)) gs with
  | none => simp [softNew] at e1
  | some r1 =>
    obtain ⟨u, gs1⟩ := r1
    rw [e1] at hnew
    simp only [Option.map_some] at hnew
    have hbond := comp_soft_bond hc gs1 { x with soft := softMapNoun gs1.soft } rfl (cmArg0 ned prol) region
    have hD2 := comp_sn_at
    have hD3 := comp_sb_at
    have hU := sn_arm
    have hV := sb_arm
    simp only [cmSubjA, crSubj, compCore, cmSubj, Nomm.toNoun, NextL.goal, cm_goal_noun, snSample, auxNoun,
      CGoalL.toNoun, Jmp.toNoun] at hsn hnew hbond ⊢
    generalize comp.door = Dr at hsn hS hnew hbond hD2 hD3 ⊢
    generalize snArm = SA at hD2 hU
    generalize sbArm = SB at hD3 hV
    obtain ⟨U, hU⟩ := hU (C Dr (C (genNoun gs.g x) ctx))
    obtain ⟨V, hV⟩ := hV (C Dr (C (genNoun gs1.g { x with soft := softMapNoun gs1.soft }) ctx))
    nock_open cmArg
    simp [nock_exec, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hS, snd_arm, hsn, loob, hD2, hU, hnew, hD3, hV,
      bind, StateT.bind, e1]
    simpa [Lazy.toNoun_ofSure, lazyNoun, Sure.toNoun, HoonSet.toNoun_empty, jmp0, listNoun] using hbond

end Compiler
end Formalization

#check @Formalization.Compiler.cm_arg_no
#print axioms Formalization.Compiler.cm_arg_no
