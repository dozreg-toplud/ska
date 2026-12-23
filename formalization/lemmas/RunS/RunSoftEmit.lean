import lemmas.RunS.RunClose
import lemmas.RunS.RunRef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SOFT-EMIT), law 5.7 of SPEC-SOFT: the statement, and the tops at `mono` `|` for the CLOSED code

Track RN1, item B of the plan of 2026-12-17 (Fable 5.2, sixteenth run).

At `mono` `|` the tops of `RunClose.lean` speak of the OPEN code: `cls_lawRUNSP` runs the state with the soft
calls still open (`RunS`), and `cls_lawRUNP` asks `softFree s1`.  The code that a function body really gets is
closed by `+soft-done` (Hoon line 5411), which calls `+soft-emit` (5436).  `Run` is that code: it records the
requests at soft labels as `+kern` would (`softRecord`), closes the state (`softDone softEmit`) and runs the
blocks.  LawA 5.7 says that the two are the same, up to the content of mean frames.

1. `SoftEmit w s t rq`: law 5.7 at one state, one jump and one list of requests, for an oracle that does not
   see the content of mean frames (`OracleTrace`: clause (b) of `OracleBlind`).  NOT PROVED HERE.  The pieces of its proof are in
   `RunSoftEmitCut.lean` (`+soft-cut`) and the files after it.
2. `K_closed`: the right side of (RUN), `K` of the closed code against `KS` of the open code.
3. `cls_lawRUNP_closed`, `cls_lawRUNP_closed_doneA`: `cls_lawRUNP` WITHOUT `softFree s1`, for the state after
   `+soft-done`, FROM law 5.7 at the states `s1` and `s0`.  The premises beyond those of `cls_lawRUNSP` are
   exactly: `+soft-done` closes the state under the requests (`Closes`), and law 5.7 there (`SoftEmit`).

The premise of the old `SoftEmitLaw` (`Run/RunSoft.lean`, 2026-12-15) is `SoftBlind`, which has no clause about
traces.  A deferred `%mean` (kind 2) pushes the subject of a failed try as its trap, and the closed code and
`RunS` build two subjects that differ where the need names nothing, so the two runs go on with two traces that
are the same only up to the content of mean frames.  The law therefore needs clause (b) of `OracleBlind`.

Since the round of 2026-12-20 (track RL2, run two) the closed code and `RunS` build the SAME subject at a fall
(the walks of `+soft-cons`; `KonOK` of `RunSoftWalkRun.lean`), so clause (a) of `OracleBlind` (`OracleSame`) is
asked nowhere: `SoftEmit` takes clause (b) alone, `OracleTrace`, which `OracleAt` holds (`OracleAt.trace`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

section blurGen

variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-- **The oracle does not see the content of mean frames**: clause (b) of `OracleBlind` (`Run/LawRun.lean`)
alone.  On two traces that are the same up to that content it answers the same, up to that content.  It is the
field `trace` of `OracleAt`. -/
def OracleTrace (O : Oracle σ) : Prop :=
  ∀ st b m vals t t' gul, t.map blurT = t'.map blurT →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- The record of every open call (kind 0 or 1) against `env`: its need is the need of its callee.  This ties
the open calls of a state to `OracleBlind`, which speaks of `env` alone (row `stEnvCall` of the harness; for a
call that a live label names it is `EnvQ`). -/
def SoftEnvOK (need : Bell → Option NeedOrd) (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → c.kin ≠ 2 → need c.b = some (needToOrd c.ned)

/-- **(SOFT-EMIT), law 5.7 of SPEC-SOFT, at one state, one jump and one list of requests**: when `+soft-done`
closes the state under the requests without a crash, the closed code (`Run`) runs as the open code with the
soft steps (`RunS`), up to the content of mean frames, for an oracle that does not see that content.  The
executed forms are the rows
`emitSoft`, `emitFree` (every sub-run) and `closedDone` (against the plain interpreter) of the harness. -/
def SoftEmit (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (gul : Noun := A 0) : Prop :=
  Closes w s rq = true → OracleTrace w.O → blur (Run (gul := gul) w s t rq) = blur (RunS (gul := gul) w s t rq)

/-- The runs that `K` makes at a goal: the jump and the requests of each. -/
def kRuns (goal : CGoalL LS) (v : Noun) (f : Form) (rs : List Rider) : List (Jmp × List Req) :=
  match goal with
  | CGoalL.next laz th => [(th, about v th.there laz f ++ riders th.there rs)]
  | CGoalL.done => []
  | CGoalL.pick z o => [(z, riders z.there rs), (o, riders o.there rs)]

/-- **`K` of the closed code is `KS` of the open code**, up to the content of mean frames, from law 5.7 at
the runs that `K` makes. -/
theorem K_closed {w : World σ} {s : GenSf TM} (hB : OracleTrace w.O)
    (goal : CGoalL LS) (v : Noun) (f : Form) (rs : List Rider)
    (hE : ∀ x ∈ kRuns goal v f rs, Closes w s x.2 = true ∧ SoftEmit (gul := gul) w s x.1 x.2) :
    blur (K (gul := gul) w s goal v f rs) = blur (KS (gul := gul) w s goal v f rs) := by
  cases goal with
  | done => rfl
  | next laz th =>
    obtain ⟨hc, he⟩ := hE (th, about v th.there laz f ++ riders th.there rs) (by simp [kRuns])
    exact he hc hB
  | pick z o =>
    show blur (if v = A 0 then Run (gul := gul) w s z (riders z.there rs) else if v = A 1 then Run (gul := gul) w s o (riders o.there rs)
        else crash w) =
      blur (if v = A 0 then RunS (gul := gul) w s z (riders z.there rs) else if v = A 1 then RunS (gul := gul) w s o (riders o.there rs)
        else crash w)
    by_cases h0 : v = A 0
    · rw [if_pos h0, if_pos h0]
      obtain ⟨hc, he⟩ := hE (z, riders z.there rs) (by simp [kRuns])
      exact he hc hB
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : v = A 1
      · rw [if_pos h1, if_pos h1]
        obtain ⟨hc, he⟩ := hE (o, riders o.there rs) (by simp [kRuns])
        exact he hc hB
      · rw [if_neg h1, if_neg h1]

/-- **(RUN) for the CLOSED code at `mono` `|`, the soft direct call included**: `cls_lawRUNP` without
`softFree s1`.  On the left is `Run` of the state `s1` as `+soft-done` closes it, on the right the plain
interpreter and `K` of the closed state `s0`.  Beyond the premises of `cls_lawRUNSP` it takes: `+soft-done`
closes `s1` under the requests of the need handed back and of the riders (`hC1`), law 5.7 there (`hE1`), and
the same two at the runs that `K` makes at `s0` (`hE0`). -/
theorem cls_lawRUNP_closed (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hG : ∀ laz ∈ goalNeeds goal, Ents (PieceE env.need) s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj) (hSup : SupOK (gul := gul) code sup subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hC1 : Closes w s1 (about subj nex.th.there nex.laz f ++ riders nex.th.there rs) = true)
    (hE1 : SoftEmit (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f ++ riders nex.th.there rs))
    (hE0 : ∀ v f', ∀ x ∈ kRuns goal v f' rs, Closes w s0 x.2 = true ∧ SoftEmit (gul := gul) w s0 x.1 x.2)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds := by
  obtain ⟨f', he⟩ := cls_lawRUNSP (gul := gul) env snd code sup nm hc hen hsr hcl s0 s1 goal region nex h hok hg hG hpre w
    subj rs fuel f hw hA hD hLA hO hF hSup hrd hs
  refine ⟨f', ?_⟩
  have hB : OracleTrace w.O := hO.trace
  have hL : blur (RunNex (gul := gul) w s1 nex subj f (riders nex.th.there rs)) =
      blur (RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs)) := hE1 hC1 hB
  have hR : blur (match nommA libT gul ans fuel w.trace subj nm with
        | some (Tone.zero v) => K (gul := gul) w s0 goal v f' rs
        | r => r) =
      blur (match nommA libT gul ans fuel w.trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
        | r => r) := by
    split
    · exact K_closed (gul := gul) hB goal _ f' rs (hE0 _ f')
    · rfl
  show blur (RunNex (gul := gul) w s1 nex subj f (riders nex.th.there rs)) = blur (match nommA libT gul ans fuel w.trace subj nm with
        | some (Tone.zero v) => K (gul := gul) w s0 goal v f' rs
        | r => r)
  rw [hL, hR]
  exact he

/-- **The body of a function at `mono` `|`, CLOSED** (`cls_lawRUNP_closed` toward `%done`, under `sup` `~`,
with no rider): the code that `+soft-done` makes of the state after `+run` gives what the plain interpreter
gives, up to the content of mean frames.  Beyond the premises of `cls_lawRUNSP_doneA` it takes: `+soft-done`
closes `s1` under the requests of the need handed back, and law 5.7 there. -/
theorem cls_lawRUNP_closed_doneA (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hC1 : Closes w s1 (about subj nex.th.there nex.laz f) = true)
    (hE1 : SoftEmit (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f))
    (hGt : traceG w.trace := by wold_good) :
    blur (Run (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f)) =
      blur (nommA libT gul ans fuel w.trace subj nm) := by
  obtain ⟨f', he⟩ := cls_lawRUNP_closed (gul := gul) env snd code none nm hc hen hsr hcl s0 s1 CGoalL.done region nex h hok
    trivial (fun _ hl => by cases hl) hpre w subj [] fuel f hw List.Pairwise.nil (fun _ _ hr => by cases hr)
    (fun _ hl => by cases hl) hO hF (fun _ e => by cases e) (fun _ hx => by cases hx) hs
    (by simpa [riders] using hC1) (by simpa [riders] using hE1) (fun _ _ x hx => by simp [kRuns] at hx)
  have he' : blur (Run (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      blur (match nommA libT gul ans fuel w.trace subj nm with
        | some (Tone.zero v) => K (gul := gul) w s0 CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  rw [he']
  cases hn : nommA libT gul ans fuel w.trace subj nm with
  | none => rfl
  | some r => cases r <;> rfl

/-! ## The roots at the answers of the reference, under their names -/

end blurGen

/-- `cls_lawRUNP_closed_doneA` at the answers of the reference itself (`CallAns.ref`, `RunRef.lean`): the statement as it
was before the answers were a parameter, which `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read. -/
theorem cls_lawRUNP_closed_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAt (gul := gul) w.O code env.need fuel 0)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommF libT gul code fuel w.trace subj nm).isSome = true)
    (hC1 : Closes w s1 (about subj nex.th.there nex.laz f) = true)
    (hE1 : SoftEmit (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f)) :
    blur (Run (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f)) =
      blur (nommF libT gul code fuel w.trace subj nm) :=
  by
  have he := cls_lawRUNP_closed_doneA (gul := gul) (ans := CallAns.ref code gul) env snd code nm hc hen hsr hcl s0 s1
    region nex h hok hpre w subj fuel f hw (OracleAtA.ofRef hO) hF (by rw [nommA_ref]; exact hs) hC1 hE1
  rw [nommA_ref] at he
  exact he

end Formalization.SkaModel.RunSpec
