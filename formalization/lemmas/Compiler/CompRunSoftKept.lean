import lemmas.Compiler.CompRunSoftChain2
import lemmas.Compiler.CompRunHintMeanP

/-! # The kept dynamic tag and the constant `%mean` on `runLCS2` (track K16, LEDGER 10 row 7)

Two more cases of the table at the head of `CompRunSoftChain2.lean` in the soft shape
`CompRunAtXTS (runLCS2 env snd msup)`: each is ONE application, at the run state `MS`, of the
lemma that also gives the `CompRunAtXT` case (`CompRunHintKD.lean`, `CompRunHintMeanP.lean`,
stated over `M : RunSt`), with the model equation proved by unfolding `runLCS2`.

* **`crxts_n11d_kept`**: `[11 [tag h] q]` with `tag` `hint-dynamic` (`%hde` / `%hdp`, `toke`),
  every goal, every soft map, the runs of `q` and `h` free to change the soft map;
* **`crxts_mean_konst`**: `%mean` with a constant of `+mean-konst` (`%hcp` / `%hce`, no soft call:
  `+sound p [%none ~]` is `&`), every goal, every soft map, either `mono`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **`%11` with a kept cell tag (`%spot`, `%slog`, ..: `%hde` / `%hdp`) on `runLCS2`**, every
goal, every soft map: from `SoundAt` of `q` and what the part from the run of `q` takes at `MS`
(`CdRest`: the links of `q` and `h` at the goals they get, the `CopyH` of the `+copy`). -/
theorem crxts_n11d_kept (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    {tag : Nat} (hdy : hintDynamic tag = true) (h q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF)) (hs : SoundAt ctx snd q)
    (hC : ∀ nex0 g1 nex1 g2, simpleNextL goal gs.g = some (nex0, g1) → pastIfL snd nex0 q region g1 = some (nex1, g2) →
      CdRest MS (runLCS2 env snd msup) ctx X Y q h tag body region nex1.laz g2.re g2.bo
        ⟨cdG4 tag body nex1.th g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11d tag h q body) goal region gs :=
  comp_run_n11d_kept MS h7 snd (yOkM_S hYk) hdy h q body goal region gs
    (by simp only [runLCS2, hdy, Bool.not_true, Bool.false_eq_true, if_false]; rfl) hs hC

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
      CmRest MS (runLCS2 env snd msup) ctx X Y p q n body region Need.none nex5.laz g2.bo
        ⟨cfEmitG (cmEpil n body nex5.th) g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.mean p b q body k) goal region gs :=
  comp_run_mean_no MS h7 hcode env snd hXm p q b body k n goal region gs hk hcd
    (by simp only [runLCS2, hk, hsp, if_true]; rfl) hsq hs hsp (yOkM_S hYk) hC

end Compiler
end Formalization
