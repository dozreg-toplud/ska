import lemmas.Compiler.CompRunSoftChain
import lemmas.Compiler.CompRunHintMeanP
import lemmas.Ska.SccLoopSoft2
import lemmas.Compiler.CompKernSoft
import lemmas.Ska.SoftRunRes

/-! # `%mean` on the soft model: the push of `nex-arg` as a step of the chain (tracks K45, K46)

The chain of `%mean` (`CompRunHintMeanNo.lean`, `CompRunHintMeanP.lean`: `cmCase`, `comp_run_mean_no`,
`cmRest_of`, `res_cmFrom`) takes the push of `nex-arg` as a step `arg` of the model with two facts,
`CmArgOk` (the generated noun `cmArg` runs as the step) and `CmArgRes` (the step keeps the
invariant).  This file gives the step of the soft model and the two facts at the run state `MS`:

* `cmArgS`: the step of `runLCS2`'s text: `[(lazy-from-need sub-ned) ~ prol]` where `+sound p b-ned`,
  else `+soft-new` of kind `%mean` at the prologue's block, then `+soft-bond`;
* `cm_arg_no` (K45, moved here from `CompRunSoftKept.lean`): the push at `+sound` NO;
* **`cmArgOk_S`**, **`cmArgRes_S`**: the two facts, by cases on `snd p b-ned` (`cm_arg_yes` /
  `cm_arg_no`; `softNew_g`, `softBond_res`);
* **`runLCS2_mean`**: the soft model at a `%mean` is `cmCase MS` with that step, constant or not. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **The push of `nex-arg` in the soft model** (the text of `runLCS2`), as the step of `cmCase`:
of `sub-ned`, `epil`, `there.then.nex-fol2`, `prol`. -/
noncomputable def cmArgS (snd : Nomm → NeedOrd → Bool) (p : Nomm) (b : Bell) (body : Noun) (bned : NeedOrd)
    (region : List Nat) : Need → Nat → Nat → Nat → MS.M (NextL CSet) :=
  fun ned epil there prol => (if snd p bned then pure (cmArg0 ned prol) else do
    softNew prol 2 b Option.none ned NeedOrd.none 0 there (some (epil, body))
    softBond (cmArg0 ned prol) region : CMS (TreapMap mugF) (NextL CSet))

theorem cmArgS_yes {snd : Nomm → NeedOrd → Bool} {p : Nomm} {bned : NeedOrd} (hsp : snd p bned = true) (b : Bell)
    (body : Noun) (region : List Nat) :
    cmArgS snd p b body bned region = fun ned _ _ prol => pure (cmArg0 ned prol) := by
  funext ned epil there prol
  simp only [cmArgS, hsp, if_true]

theorem cmArgS_no {snd : Nomm → NeedOrd → Bool} {p : Nomm} {bned : NeedOrd} (hsp : snd p bned = false) (b : Bell)
    (body : Noun) (region : List Nat) :
    cmArgS snd p b body bned region = fun ned epil there prol =>
      softNew prol 2 b Option.none ned NeedOrd.none 0 there (some (epil, body)) >>= fun _ =>
        softBond (cmArg0 ned prol) region := by
  funext ned epil there prol
  simp only [cmArgS, hsp, Bool.false_eq_true, if_false]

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

/-- **The step of the soft model is what the push `cmArg` runs as** (`CmArgOk` at `MS`), at either
answer of `+sound p b-ned`: `cm_arg_yes` (the state and the rest stay), `cm_arg_no` (the rest after
the step holds the noun of the new soft map). -/
theorem cmArgOk_S (h7 : slot? 7 ctx = some compK) {snd : Nomm → NeedOrd → Bool}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MS X Y) (p q : Nomm) (b : Bell)
    (body : Noun) (k : Option Noun) (region : List Nat) (bned : NeedOrd) (hs : SoundAt ctx snd p) :
    CmArgOk MS ctx X Y (Nomm.mean p b q body k).toNoun bned.toNoun region (cmArgS snd p b body bned region) := by
  cases hsp : snd p bned with
  | true =>
    rw [cmArgS_yes hsp]
    exact cmArgOk_yes MS h7 hYk p q b body k region bned hs hsp
  | false =>
    rw [cmArgS_no hsp]
    intro ned epil prol nF2 gs x mono goalN sup KV nF1N n5N n4N opsN subvN hx hX
    exact ⟨fun s' => MS.out s' x,
      cm_arg_no h7 p q b body k region x gs hx mono goalN sup KV nF1N n5N n4N opsN subvN ned bned nF2 epil prol hs hsp,
      fun ga s' e => ⟨rfl, hYk.outX s' hX, hYk.outY s' (hYk.refl x)⟩⟩

/-- **The step of the soft model keeps the invariant** (`CmArgRes` at `MS`): at `+sound` yes nothing
moves; at `+sound` no `+soft-new` leaves the `Gen` (`softNew_g`) and `+soft-bond` returns one bond
around the sure need, with the same registers (`softBond_res`). -/
theorem cmArgRes_S (snd : Nomm → NeedOrd → Bool) (p : Nomm) (b : Bell) (body : Noun) (bned : NeedOrd)
    (region : List Nat) : CmArgRes MS (cmArgS snd p b body bned region) := by
  cases hsp : snd p bned with
  | true =>
    rw [cmArgS_yes hsp]
    exact cmArgRes_pure MS
  | false =>
    rw [cmArgS_no hsp]
    intro ned epil there prol t na t' hi e
    obtain ⟨u, t1, e1, e2⟩ := st_bind e
    have hg : t1.g = t.g := softNew_g e1
    obtain ⟨i, d, j⟩ := hi
    obtain ⟨r, b', d', j', l', rg⟩ := softBond_res (nex := cmArg0 ned prol) (by rw [hg]; exact i) e2
    rw [hg] at r b' d'
    exact ⟨r, b', ⟨l', d'.trans d, j'⟩, rg⟩

/-- **The soft model at a `%mean` is `cmCase` at `MS`** with the step `cmArgS`, constant or not:
`b-ned` is `[%none ~]` on a constant, else the need of the trap's bell (`hb`: the model's own match). -/
theorem runLCS2_mean (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun} {bned : NeedOrd}
    (hb : (match meanKonst env b k with | some _ => some NeedOrd.none | Option.none => env.need b) = some bned)
    (goal : CGoalL CSet) (region : List Nat) :
    (runLCS2 env snd msup (Nomm.mean p b q body k) goal region : CMS (TreapMap mugF) (NextL CSet)) =
      cmCase MS (runLCS2 env snd msup) snd p q b body (meanKonst env b k) bned (cmArgS snd p b body bned region)
        goal region := by
  cases hk : meanKonst env b k with
  | none =>
    rw [hk] at hb
    simp only [runLCS2, hk, hb]
    rfl
  | some n =>
    rw [hk] at hb
    simp only [runLCS2, hk, hb]
    rfl

/-- **What the soft class asks at the trap's bell of a `%mean`** (track K46; the twin of
`SoftCallOk` at a direct call): the code entry of the bell where the node has a constant `k`
(`+mean-konst` reads it); the `b-ned` of the model's own match, `[%none ~]` on a constant, else the
need of the trap's bell; and with no constant, `+callee-need` of the bell: the bell's `call.cole`
entry with no hot driver (`RinAt`) and, at every rest with `E`, a step to a rest `x0` (`NeedStep`: a
read, or a miss of `nary.cache` that compiles the callee), as `SoftCallOk` asks at a direct call.
The soft field is unchanged across the step by `NeedStep` itself (a read keeps the rest, a miss
returns `[cache' soft sofs]`), so it is not asked. -/
def SoftMeanOk (env : CallEnv) (cod ctx : Noun) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) (b : Bell)
    (k : Option Noun) : Prop :=
  (k.isSome = true → CodePure cod env b) ∧
  ∃ bned, (match meanKonst env b k with | some _ => some NeedOrd.none | Option.none => env.need b) = some bned ∧
    (meanKonst env b k = Option.none → (∃ rin, RinAt ctx b rin) ∧
      ∀ x, E x → ∃ x0, Y x x0 ∧ NeedStep ctx x b bned x0)

/-- **The head of the case from `SoftMeanOk`** (`hne` of `comp_run_mean_no` at `MS`): on a constant
nothing is read; with none `+callee-need` returns `b-ned` and the rest of the step (`cne_stepR`),
whose soft field is the start's. -/
theorem softMeanOk_need (h7 : slot? 7 ctx = some compK) {env : CallEnv} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} (hrefl : ∀ x, Y x x) {b : Bell} {k : Option Noun} {bned : NeedOrd}
    (hb : (match meanKonst env b k with | some _ => some NeedOrd.none | Option.none => env.need b) = some bned)
    (hst : meanKonst env b k = Option.none → (∃ rin, RinAt ctx b rin) ∧
      ∀ x, E x → ∃ x0, Y x x0 ∧ NeedStep ctx x b bned x0)
    (gs : GenSf (TreapMap mugF)) (x : GenRest) (hx : MS.pre gs x) (hE : E x) :
    ∃ x0, Y x x0 ∧ MS.pre gs x0 ∧ CmNeed ctx (meanKonst env b k) b bned gs.g x x0 := by
  cases hk : meanKonst env b k with
  | some n =>
    rw [hk] at hb
    obtain rfl : NeedOrd.none = bned := Option.some.inj hb
    exact ⟨x, hrefl x, hx, rfl, rfl⟩
  | none =>
    obtain ⟨⟨rin, hra⟩, hst'⟩ := hst hk
    obtain ⟨x0, hy, hn⟩ := hst' x hE
    have hsf : x0.soft = x.soft := by cases hn <;> rfl
    exact ⟨x0, hy, hsf.trans hx, cne_stepR h7 b bned x x0 rin hra hn gs.g⟩

end Compiler
end Formalization

#check @Formalization.Compiler.SoftMeanOk
#check @Formalization.Compiler.softMeanOk_need

#check @Formalization.Compiler.cmArgS
#check @Formalization.Compiler.cm_arg_no
#check @Formalization.Compiler.cmArgOk_S
#check @Formalization.Compiler.cmArgRes_S
#check @Formalization.Compiler.runLCS2_mean
#print axioms Formalization.Compiler.cm_arg_no
#print axioms Formalization.Compiler.cmArgOk_S
#print axioms Formalization.Compiler.cmArgRes_S
#print axioms Formalization.Compiler.runLCS2_mean
