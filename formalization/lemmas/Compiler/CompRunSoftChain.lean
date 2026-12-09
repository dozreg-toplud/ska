import lemmas.Compiler.CompRunSoftClass
import lemmas.Compiler.CompRunSoftTail
import lemmas.Compiler.CompRingNeedStep

/-! # The corpus's soft members: a chain of `%7`s ending in the soft tail call (README Gaps 19 (g))

Five of the six `%done` compiles with a soft call (`swap` twice, `fld` twice, `rot3`; dumps of
`Ska/SccLoopRealData.lean`) are `[7 p1 [7 p2 .. [7 pk [2 [0 1] [1 f] [~ b ~]]]]]` with every
`pi` soft-free (cons, `%0`, `%1`, `%10`).  `+run` runs the call first (under the member's
`%done`), then each `pi` from the last to the first, at the soft map the call left.

* `SoftCallOk`: what the call takes, SOFT OR NOT since track K34 (code entry, the callee's ring a
  ring noun, the need, and at every rest with `E` the call's nouns `CallNounMTG` at the ring: the
  `call.cole` entry and no hot driver (`RinAt`), the need step, `sure.cache`, and the pill's `sof`
  the loobean of the model's `env.sof`); `softCallOk_of_noRing`: the form before track K31 (no
  ring, `CallNounMT`, `sof` `&`) is an instance;
* `SoftChainOk`: the chain, with at each `%7` the `GInv` of the goal the run of `q` returns (a
  fact of the model `runLCS`, the result invariant not yet proved for a soft call);
* `yOkQ_of_S`: `YOkS` gives `YOkQ` at a fixed soft map for `Y` with `soft` kept;
* **`comp_run_softChain`**: the chain in the soft shape `CompRunAtXTS (runLCS env snd msup)`
  under `%done`, at every soft map, given the leaves `LeafQ` at every soft map. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **What the direct call `[%2 [%0 1] [%1 f] [~ b ~]]` takes, soft or not**, at `msup`, for the
rests with `E`: the code entry, the callee's ring a ring noun (`RinOkN`: none, or the noun of a
ring), the need in the model, and at every rest `x` with `E` the call's nouns `CallNounMTG` from `x`
to the rest `x0` that `+callee-need` returns (`Y x x0`, `soft` kept), THROUGH THE RING
`env.ring b`: the callee's `call.cole` entry is that unit and a ring has no `jets-hot` entry
(`RinAt`), and the push of `sof`, on the subject that holds the ring, gives the loobean of the
model's `env.sof` on the same arguments.

K34 (aim 0, `tools/hoon/regsoft.txt`: 18 of the 22 one-bell compiles of the registered corpus with
a soft event hold a direct call that is NOT soft, 1,486 calls against 32 soft ones, 71 of them
compiled at a soft map that is not empty): the record asked `env.sof .. = true` and the pill's
`sof` `&`.  It now asks the pill's `sof` to be the model's, whatever it is (`=?  gen  sof` and the
test `(~(has by soft.gen) call-block)` of the Hoon are in the model `callLS`), so the same record
and the same clause of the class serve the call that is not soft at any soft map.  The old form is
`softCallOk_of_noRing` / `softCallOk_of_read` (their `hsof`).

K26, FINDING (executed, `tools/hoon/softcall.txt`): the old last conjunct asked the read-only
`NeedRead ctx x b nb` at EVERY rest with `E`.  At 11 of the 20 soft calls of the corpus the callee
is missing in `nary.cache` and `+callee-compiled` compiles its SCC, so that conjunct was false
there.  The rest relation `Y` is a parameter with the default `Eq`: at `Eq` the conjunct is the
old one (a read, `softCallOk_of_read`), and the old classes `SoftChainOk`, `SoftChainG` keep their
text.

K31, F7 (I18's finding, executed: 22 of 606 soft direct calls of `+run` go to a REGISTERED bell):
the record asked `env.ring b = none` and `CallNounMT` (no `call.cole` entry).  The Hoon reads
`rin` (line 3977) before the test `sof` (line 4001); `sof` itself does not read `rin` (only `b-sur`
does, through `(biff rin ~(get by jets-hot))`, which is `~` with no hot driver); the soft branch
hands `rin` to `jump-op` / `call-op` (`%jmf` / `%caf`) and to `+soft-new` (the entry holds it).
The record is now through the ring, as `CallOkTNG` is for the call that is not soft; the old form
is the instance `softCallOk_of_noRing`.  A callee with a HOT driver is outside (`RinAt` asks no
`jets-hot` entry at the ring).

K49: THE RECORD IS OVER `p`, `q` AND THE MEMO KEY (it was at `[%0 1]`, `[%1 f]`, no key: the instance
at those values, by `rfl`).  The need is `b-ned` by the key (`memoNeed`: `this` on a cell key, lines
3956 to 3960), the nouns are `CallNounMTG` at the key (`KeyNeed`: no `+callee-need` at a cell key),
and the push of `sof` gives `|` at a key (`?=(~ key)` is its first conjunct, line 4002).

Track K52: AT A MEMO KEY `b-sur` IS ANY NEED (`∃ sur`; with no key it is `env.sure b`).  The Hoon
reads `(callee-sure b)` at every call (line 3997), but uses it in `sof` and `+soft-new` only, and
`sof` is `|` at a key; the model's block at a key (`keyBlockS`) does not read it.  At a CELL key
`+callee-need` is not called, so the callee may never have been compiled and `sure.cache` may hold
no entry of it: the pill reads `[%none ~]` there, whatever `env.sure b` is.  So the record with
`env.sure b` at a key asked more than the link reads (the hinted record `CallOkTNG` has had the
existential since K36). -/
def SoftCallOk (env : CallEnv) (cod ctx : Noun) (E : GenRest → Prop) (msup : Option Nomm) (p q : Nomm) (b : Bell)
    (key : Option Noun) (Y : GenRest → GenRest → Prop := Eq) : Prop :=
  CodePure cod env b ∧ RinOkN (env.ring b) ∧ ∃ nb, memoNeed key (env.need b) = some nb ∧
    ∀ x, E x → ∃ x0, Y x x0 ∧ x0.soft = x.soft ∧ ∃ sur : NeedOrd, (key = Option.none → sur = env.sure b) ∧
      CallNounMTG msup ctx p q b nb sur.toNoun x x0 (A 1)
        (loob (key.isNone && env.sof (made p msup) p q b nb)) (env.ring b) key

/-- **The record before track K31 is an instance**: a callee with NO ring (`env.ring b = none`)
whose nouns are `CallNounMT` (the `~` entry of `call.cole`, any `jets-hot`) meets `SoftCallOk`
(`callNounMTG_of_mt`).  The hypotheses are the conjuncts of the old definition, in their order. -/
theorem softCallOk_of_noRing {env : CallEnv} {cod : Noun} {E : GenRest → Prop} {msup : Option Nomm} {f : Noun}
    {b : Bell} {Y : GenRest → GenRest → Prop}
    (hcd : CodePure cod env b) (hri : env.ring b = Option.none) {nb : NeedOrd} (hnb : env.need b = some nb)
    (hsof : env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb = true)
    (hx : ∀ x, E x → ∃ x0, Y x x0 ∧ x0.soft = x.soft ∧
      CallNounMT msup ctx (Nomm.n0 1) (Nomm.n1 f) b nb (env.sure b).toNoun x x0 (A 1) (A 0)) :
    SoftCallOk env cod ctx E msup (Nomm.n0 1) (Nomm.n1 f) b Option.none Y := by
  refine ⟨hcd, by rw [hri]; trivial, nb, hnb, fun x hE => ?_⟩
  obtain ⟨x0, hy, hs, hn⟩ := hx x hE
  exact ⟨x0, hy, hs, env.sure b, fun _ => rfl, by rw [hri, hsof]; exact callNounMTG_of_mt hn⟩

/-- **The step of `b-ned` at a memo key** (lines 3982 to 3986): at a CELL key `+callee-need` is not
called and the rest stays; else the need step of `+callee-need`. -/
def KeyStep (ctx : Noun) (key : Option Noun) (x : GenRest) (b : Bell) (nb : NeedOrd) (x0 : GenRest) : Prop :=
  match key with
  | some (Noun.cell _ _) => x0 = x
  | _ => NeedStep ctx x b nb x0

/-- **`SoftCallOk` THROUGH A RING, from a need step at every rest** (track K31): the callee's ring
is a ring noun with its `call.cole` entry and no hot driver (`RinOkN`, `RinAt`), and at every rest
`x` with `E` `+callee-need` steps to a rest `x0` (`NeedStep`: a read, or a miss of `nary.cache`
that compiles the callee; through a ring it is `cne_stepR`) where `sure.cache` is read
(`SureNoun`) and the push of `sof`, on the subject that holds the ring, gives the loobean of the
model's `sof` (`SofRetS` at the ring and at that value; track K34: it was `&` with the hypothesis
`env.sof .. = true`, which is the instance at `&`).  So the record at a registered callee asks what
it asked at a callee with no ring, and the record of a call that is not soft asks what the record
of a soft call asks.
Track K50: AT A MEMO KEY THAT IS NOT A CELL (`hk`; no key is the old statement,
`softCallOk_of_step`).  At an atom key `b-ned` is `+callee-need` as with no key (`memoNeed`,
`KeyNeed`), so the need step is the same, and the push of `sof` is `|` with nothing asked
(`sof_key`): `SofRetS` is asked with no key only.
Track K52: AT ANY MEMO KEY, A CELL TOO (the hypothesis `hk` is gone).  The need is `b-ned` by the
key (`hnb` is through `memoNeed`: `this` at a cell key), the step is `KeyStep` (at a cell key
`+callee-need` is not called: the rest stays), and `sure.cache` is read for SOME environment's
`sure` (`SureNoun envS b x0`), which is `env`'s where there is no key: at a key the value read is
not used (`SoftCallOk`'s `∃ sur`), so a callee that was never compiled, whose `sure.cache` entry is
missing, is inside (`sureNoun_agreeIP`). -/
theorem softCallOk_of_stepK (h7 : slot? 7 ctx = some compK) {env : CallEnv} {cod : Noun} {E : GenRest → Prop}
    {msup : Option Nomm} {p q : Nomm} {b : Bell} {Y : GenRest → GenRest → Prop} {key : Option Noun}
    (hcd : CodePure cod env b) (hro : RinOkN (env.ring b)) (hra : RinAt ctx b (env.ring b))
    {nb : NeedOrd} (hnb : memoNeed key (env.need b) = some nb)
    (hx : ∀ x, E x → ∃ x0, Y x x0 ∧ x0.soft = x.soft ∧ KeyStep ctx key x b nb x0 ∧
      (∃ envS : CallEnv, (key = Option.none → envS.sure b = env.sure b) ∧ SureNoun envS b x0) ∧
      (key = Option.none → SofRetS env msup ctx p q b nb x0 (env.ring b)
        (env.sof (made p msup) p q b nb))) :
    SoftCallOk env cod ctx E msup p q b key Y := by
  refine ⟨hcd, hro, nb, hnb, fun x hE => ?_⟩
  obtain ⟨x0, hy, hs, hst, ⟨envS, hes, hsu⟩, hso⟩ := hx x hE
  refine ⟨x0, hy, hs, envS.sure b, hes, hra, ?_, csu_gate (comp_ctx_pill ctx h7).1 envS b x0 hsu, ?_⟩
  · rcases key with _ | (a | ⟨c, d⟩)
    · exact fun g => cne_stepR h7 b nb x x0 (env.ring b) hra hst g
    · exact fun g => cne_stepR h7 b nb x x0 (env.ring b) hra hst g
    · exact ⟨(Option.some.inj hnb).symm, hst⟩
  · rcases key with _ | k
    · rw [hes rfl]; exact hso rfl
    · exact fun g => sof_key k _ _ _ nb msup p q b g x0

/-- The record with no memo key (track K31's statement): the instance of `softCallOk_of_stepK`. -/
theorem softCallOk_of_step (h7 : slot? 7 ctx = some compK) {env : CallEnv} {cod : Noun} {E : GenRest → Prop}
    {msup : Option Nomm} {p q : Nomm} {b : Bell} {Y : GenRest → GenRest → Prop}
    (hcd : CodePure cod env b) (hro : RinOkN (env.ring b)) (hra : RinAt ctx b (env.ring b))
    {nb : NeedOrd} (hnb : env.need b = some nb)
    (hx : ∀ x, E x → ∃ x0, Y x x0 ∧ x0.soft = x.soft ∧ NeedStep ctx x b nb x0 ∧ SureNoun env b x0 ∧
      SofRetS env msup ctx p q b nb x0 (env.ring b)
        (env.sof (made p msup) p q b nb)) :
    SoftCallOk env cod ctx E msup p q b Option.none Y :=
  softCallOk_of_stepK h7 hcd hro hra hnb fun x hE => by
    obtain ⟨x0, hy, hs, hst, hsu, hso⟩ := hx x hE
    exact ⟨x0, hy, hs, hst, ⟨env, fun _ => rfl, hsu⟩, fun _ => hso⟩

/-- **`SoftCallOk` of a call that reads** (the oldest statement of `SoftCallOk`, a hit of
`nary.cache` or a member of `scc`): no entry of `call.cole`, and at every rest with `E` the
read-only `NeedRead`, `SureNoun` and the push of `sof` giving `&`. -/
theorem softCallOk_of_read (h7 : slot? 7 ctx = some compK) {env : CallEnv} {cod : Noun} {E : GenRest → Prop}
    {msup : Option Nomm} {f : Noun} {b : Bell} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x)
    (hcd : CodePure cod env b) (hri : env.ring b = Option.none) {nb : NeedOrd} (hnb : env.need b = some nb)
    (hsof : env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb = true)
    (hcole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0))
    (hhot : ∃ jh, slot? 54 ctx = some jh)
    (hx : ∀ x, E x → NeedRead ctx x b nb ∧ SureNoun env b x ∧ SofRetS env msup ctx (Nomm.n0 1) (Nomm.n1 f) b nb x) :
    SoftCallOk env cod ctx E msup (Nomm.n0 1) (Nomm.n1 f) b Option.none Y :=
  softCallOk_of_noRing hcd hri hnb hsof fun x hE => ⟨x, hYr x, rfl,
    callNounMT_of_m (callNounS_of_read h7 hcole hhot (hx x hE).1 (hx x hE).2.1 (hx x hE).2.2)⟩

/-- **The chain of `%7`s ending in the soft tail call**, with the `GInv` of the goal each `q`
returns. -/
def SoftChainOk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (cod ctx : Noun) (E : GenRest → Prop)
    (region : List Nat) : Option Nomm → Nomm → Prop
  | msup, Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)) => SoftCallOk env cod ctx E msup (Nomm.n0 1) (Nomm.n1 f) b Option.none
  | _, Nomm.n7 p q => SoftFree p = true ∧ SoftChainOk env snd cod ctx E region (some p) q ∧
      ∀ gs nex gs1, runLCS (S := CSet) (Map := TreapMap mugF) env snd (some p) q CGoalL.done region gs
        = some (nex, gs1) → GInv gs1.g nex.goal
  | _, _ => False

/-! ## `%7` with soft calls: the instance of `linkM_seven` at `MS` (track M23)

`linkM_S`, `yOkM_S`: the soft shape as a run state (moved here from `CompRunSoftChain2.lean`);
`comp_run_n7TS`: moved here from `CompRunSoftDefs.lean`, now the instance of `linkM_seven`
(`CompRunLinkM.lean`) at `MS`. -/

theorem linkM_S {R : Nomm → CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {gs : GenSf (TreapMap mugF)} :
    LinkM MS R ctx X Y n goal region gs ↔ CompRunAtXTS R ctx X Y n goal region gs := Iff.rfl

theorem yOkM_S {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkS X Y) : YOkM MS X Y :=
  ⟨h.refl, h.trans, h.pres, fun _ _ _ => rfl, fun _ hy => h.softY _ hy, fun _ hX => h.softX _ hX⟩

/-- **The case `%7` of `+run` with soft calls**: `q` with `sup` set to `p` from the rest `x`
(whose soft map is the model's), giving `x1` and the model's map `gs1.soft`, then `p` from
`{x1 with soft := softMapNoun gs1.soft}` with the goal `q` returned: the instance of `linkM_seven`
at `MS`. -/
theorem comp_run_n7TS {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (gs : GenSf (TreapMap mugF)) {Xq : GenRest → Noun → Noun → Prop}
    (hq : CompRunAtXTS (runLCS env snd (some p)) ctx Xq Y q goal region gs)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex gs1, runLCS env snd (some p) q goal region gs = some (nex, gs1) →
      CompRunAtXTS (runLCS env snd msup) ctx X Y p nex.goal region gs1) :
    CompRunAtXTS (runLCS env snd msup) ctx X Y (Nomm.n7 p q) goal region gs :=
  linkM_S.1 (linkM_seven MS (yOkM_S hYk) (runLCS env snd msup) (runLCS env snd (some p)) p q goal region gs
    (by simp only [runLCS]) (linkM_S.2 hq) hXq fun nex gs1 e => linkM_S.2 (hp nex gs1 e))

/-- `YOkS` gives `YOkQ` at a fixed soft map, for `Y` with `soft` kept. -/
theorem yOkQ_of_S {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkS X Y) (M : Noun) :
    YOkQ (fun x => x.soft = M) X (fun a c => Y a c ∧ c.soft = a.soft) :=
  ⟨fun x => ⟨h.refl x, rfl⟩, fun h1 h2 => ⟨h.trans h1.1 h2.1, h2.2.trans h1.2⟩,
    fun hx hy => hy.2.trans hx, fun hX hy => h.pres hX hy.1⟩

/-- **The corpus's soft members in the soft shape**: a `SoftChainOk` nomm under `%done` at every
soft map, against `runLCS env snd msup`, at `XN E msup` and any `Y` with `YOkS`, given the leaves
`%0` / `%1` at every soft map (`LeafQ`). -/
theorem comp_run_softChain (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (hYS : ∀ msup, YOkS (XN E msup) Y)
    (L : ∀ sm : TreapMap mugF SoftCall,
      LeafQ (fun x => x.soft = softMapNoun sm) env ctx (XN E) (fun a c => Y a c ∧ c.soft = a.soft))
    (region : List Nat) :
    ∀ (n : Nomm) (msup : Option Nomm), SoftChainOk env snd cod ctx E region msup n →
      ∀ gs, CompRunAtXTS (runLCS env snd msup) ctx (XN E msup) Y n CGoalL.done region gs
  | Nomm.n7 p q, msup, ⟨hp, hq, hres⟩, gs => by
    have IH := comp_run_softChain h7 hcode env snd E Y hYS L region q (some p) hq
    exact comp_run_n7TS (hYS msup) env snd msup p q CGoalL.done region gs (IH gs)
      (fun x mono sup hX => ⟨hX.1, hX.2.1, rfl⟩)
      (fun nex gs1 e => crxts_softFree h7 hcode env snd (XN E) Y gs1 (fun ms => yOkQ_of_S (hYS ms) _)
        (fun ms p' x mono sup hX => ⟨hX.1, hX.2.1, rfl⟩) (L gs1.soft) p hp msup region nex.goal (hres gs nex gs1 e))
  | Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)), msup, hok, gs => by
    obtain ⟨hcd, hrin, nb, hnb, hx⟩ := hok
    rintro x mono sup hs ⟨hE, rfl, rfl⟩
    obtain ⟨x0, rfl, hs0, sur, hsur, hn⟩ := hx x hE
    obtain rfl := hsur rfl
    exact comp_run_n2_softTailR h7 hcode env snd msup f (pastAt_nd h7 hcode env.cod trivial) b hcd nb CGoalL.done region gs
      (fun h => absurd rfl h) rfl hrin hnb (hYS msup).refl (hYS msup).trans (fun s h => (hYS msup).softY s h) x x ((hYS msup).refl x) hs hn

end Compiler
end Formalization
