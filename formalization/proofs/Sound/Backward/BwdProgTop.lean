import proofs.Sound.Backward.BwdBridge
import proofs.Sound.Backward.BwdDef
import proofs.Sound.Backward.BwdNeed
import proofs.Sound.Backward.BwdEnvTab
import proofs.Sound.Backward.BwdFol
import proofs.Sound.Compile.FinInline
import proofs.Sound.Compile.FinQRet
import proofs.Sound.Compile.FinQRetTab
import proofs.Sound.Compile.FinProgTop
import proofs.Sound.Interpreter.Statements
import proofs.Sound.Compile.FinAdapt
import proofs.Sound.Compile.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): the converse of a function from the ONE-DIRECTIONAL laws of the pieces, and at the table

Route (B) reads the converse off a forward law at two totalizations of the answers (`ret_of_totL`, `BwdLift.lean`): it
takes of the run only that it grows with its oracle and that the forward law over answers describes it.  The closed
code behind `+run` would need the two-directional (COERCE) and (SOFT-EMIT) at the root, neither of which is a theorem.
Here it is applied to the code of the FUNCTION (the block code behind the load of the baked registers): the forward
law over answers of that run is the forward composition (`fin_tail1`, `FinOpen.lean`) with the open law of the walk
over answers in the place of the open law over `nommF`.  So the converse takes of the pieces what (FIN) takes, in the
direction (FIN) has them: the one-directional (COERCE) (`CoerceLaw1`), (BAKE), (STRAIGHT), (SOFT), all theorems of
`proofs/Sound/Compile` from `Cls` and (CAPE-NORM).

* `runS_done_enterO`: the open law at the root over answers, from `RunEqO`.
* `MemberSteps.pieces_of_cls`: the leaves behind `+run` and `CoerceLaw1` from `Cls` and (CAPE-NORM), by the chain
  (`sim_T_of`, `s1Pre_of`, `walk_s3`, `doneAt_of_preR`, `coerceLaw1_of_sim`), as `fin_of_cls` composes it.
* `MonoOKB`, `NaryOKB`: an entry is the model's compile (`MonoOK`, `NaryOK`, word for word, with the table `rts` of
  shapes), in an environment that has (PURE-T) and (SURE-READ-T).

-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The converse of the function from the forward laws of the pieces -/

/-- **The open law at the root, over answers**: the shape of the adapter `runS_done_enter` (`FinOpen.lean`), from the
abstract law of the walk.  No law 5.7: the code is the open code.  The code returns its product in the shape
`env.mine` of the function (`doneK`), so the law is at the runs whose reference returns a product with the pairs of
that shape (`hmine`). -/
theorem runS_done_enterO {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {s1 : GenSf TM}
    {nex : NextL LS} (h : RunEqO (gul := gul) env code nm CGoalL.done (GenSf.ofGen gen0) s1 nex (mine := env.mine))
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone) (f : Form)
    (hA : AskOK (gul := gul) env code ask mk0) (hO : OracleO (gul := gul) O code env.need env.rets ask mk0) (hF : Fits (gul := gul) code nm subj)
    (hs : (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true)
    (hmine : ∀ v, nommO libT gul ask (mkOf mk0) trace subj nm = some (Tone.zero v) →
      (env.mine.parts v).isSome = true) :
    RunSpec.blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) =
      RunSpec.blur (nommO libT gul ask (mkOf mk0) trace subj nm) := by
  obtain ⟨f', he⟩ := h (World.enter O st trace) subj [] ask mk0 f
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hA hO hF
    (fun _ hx => by cases hx) hs
  have he' : RunSpec.blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th
        (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      RunSpec.blur (match nommO libT gul ask (mkOf mk0) trace subj nm with
        | some (Tone.zero v) =>
          KS (gul := gul) (World.enter O st trace) (GenSf.ofGen gen0) CGoalL.done v f' [] (mine := env.mine)
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  rw [he']
  cases hn : nommO libT gul ask (mkOf mk0) trace subj nm with
  | none => rfl
  | some r =>
    cases r with
    | zero v =>
      show RunSpec.blur (doneK (World.enter O st trace) env.mine v) = RunSpec.blur (some (Tone.zero v))
      rw [doneK_fits (World.enter O st trace) (hmine v hn)]
    | one p => rfl
    | two t => rfl

/-- **The leaves of the compile behind `+run` and the one-directional (COERCE)**, from `Cls` and (CAPE-NORM) of the
cape of the bell: the chain of `fin_of_cls`, stopped where the laws of the pieces take it. -/
theorem MemberSteps.pieces_of_cls {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) (hcn : capeNorm S.cape = true) :
    S.runLeaves ∧ CoerceLaw1 (gul := gul) env.mine b.less S.s1 S.nex S.nedF S.s3 := by
  have h := S.sim_T_of hc hen hsr hcl hcn
  have h1 := s1Pre_of (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl) (S.reqN_of hc hen hsr hcl)
    (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
    (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  obtain ⟨P', h'⟩ := walk_s3 S hw.1 h.2 hw.2.1 hw.2.2
  have hD := doneAt_of_preR h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  exact ⟨⟨S.runLeaves_of hc hen hsr hcl, S.d6_of_doneAt hD⟩, coerceLaw1_of_sim h.1 h'.1.ok hD⟩

/-! ## 2. An entry that is the model's compile -/

/-- **An entry by subject is the model's compile, with what the converse takes**: `MonoOK` (`FinProgTop.lean`), word
for word, and (PURE-T), (SURE-READ-T) of the environment. -/
def MonoOKB (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ unaryDone env snd nm = some str ∧
    (∀ a r, env.rets a = some r → rts a = some r) ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code

/-- **An entry by arguments is the model's compile, with what the converse takes**: `NaryOK`, word for word, and
(PURE-T), (SURE-READ-T) of the environment.  Nothing more is asked of the code behind `+run`. -/
def NaryOKB (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (hel fre : Cape) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ SureRead (gul := gul) env code ∧
    Cls (gul := gul) env snd code false sf nm ∧
    memberDone env snd b nm hel fre keep was prev topB = some out ∧ out.str = str ∧
    (∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)) ∧
    (∀ a r, env.rets a = some r → rts a = some r) ∧
    RetsAt (libS := libS) code b env.mine gul ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code

theorem MonoOKB.toMonoOK {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm} {str : Straight TM} (h : MonoOKB (gul := gul) need rts code nm str) :
    MonoOK (gul := gul) need rts code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hrl, -, -⟩ := h
  exact ⟨env, snd, hle, hen, hu, hrl⟩

theorem NaryOKB.toNaryOK {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} {str : Straight TM} (h : NaryOKB (gul := gul) need rts code b nm str) :
    NaryOK (gul := gul) need rts code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen, hsr, hcl, hm, hstr, hOw, hrl, hRA, -, -⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen, hsr, hcl, hm, hstr, hOw, hrl, hRA⟩

/-! ## 3. The table -/

section Top

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

end Top

/-! ## 3b. The converse of (PROG) at the code of a `%full` poke -/

section Poke

variable {poke : σ → Ovum → Option (SkaModel.Prod TM × σ)} {Inv : σ → Prop} {PG : σ → Prog}

end Poke

/-! ## 4. At the compiles of the driver -/

namespace Drv

end Drv

end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec
end Axioms
