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
and `q`, the code entry of `b`, and what the part from the run of `q` takes at `MS` (`CmRest`).
Track K46: at either answer of `+sound p [%none ~]` (the hypothesis `snd p [%none ~] = true` is
gone: the push of `nex-arg` is the step `cmArgS`, `cmArgOk_S`). -/
theorem crxts_mean_konst (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop}
    {Y : GenRest → GenRest → Prop} (hXm : ∀ {x mono sup}, X x mono sup → mono = A 0 ∨ mono = A 1) (hYk : YOkS X Y)
    (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun) (n : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF)) (hk : meanKonst env b k = some n) (hcd : CodePure cod env b)
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p)
    (hC : ∀ nex4 g1 nex5 g2, simpleNextL goal gs.g = some (nex4, g1) → pastIfL snd nex4 q region g1 = some (nex5, g2) →
      CmRest MS (runLCS2 env snd msup) ctx X Y p q (Pole.hcp n body) (cmArgS snd p b body NeedOrd.none region) region
        Need.none nex5.laz g2.bo ⟨cfEmitG (cmEpil (Pole.hce n body) nex5.th) g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.mean p b q body k) goal region gs :=
  comp_run_mean_no MS h7 hcode env snd hXm p q b body k (some n) NeedOrd.none (cmArgS snd p b body NeedOrd.none region)
    goal region gs hk (fun _ => hcd)
    (fun h => by cases h) (fun x _ _ hx _ => ⟨x, (yOkM_S hYk).refl x, hx, rfl, rfl⟩)
    (by rw [runLCS2_mean env snd msup (by rw [hk]) goal region, hk]) hsq (yOkM_S hYk)
    (cmArgOk_S h7 (yOkM_S hYk) p q b body k region NeedOrd.none hs)
    (fun subNed ga nex4 g1 nex5 g2 ea e0 e1 => by
      simp only [needOrdAllocRegs, pure_apply, Option.some.injEq, Prod.mk.injEq] at ea
      obtain ⟨rfl, rfl⟩ := ea
      exact hC nex4 g1 nex5 g2 e0 e1)

end Compiler
end Formalization

#check @Formalization.Compiler.crxts_mean_konst
#print axioms Formalization.Compiler.crxts_mean_konst
