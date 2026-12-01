import lemmas.Ska.CompRingRunHEq
import lemmas.Ska.SccLoopSoftTry
import lemmas.Ska.CompHintCls
import lemmas.Ska.CompRingSem

/-!
# The runs read the environment at the direct callees only (track G5, 2026-12-01)

A run of the compiler model on a nomm `nm` reads its environment `env : CallEnv`

* at the bell `b` of a direct call `[%2 p q `[b key]]` of `nm` (`callBells`): `env.need b`,
  `env.pure b`, `env.ring b`, and, when `mono` is `|` (the n-ary run), `env.sof .. b ..` and (the
  soft run) `env.sure b`; the unary run (`mono` `&`: `callDMR`) reads neither `sof` nor `sure`;
* `env.cod` through `+hinted` (`pastL`, `pastFork`), which reads it at the same bells;
* `env.pure` at the trap of a `%mean` with a constant (`meanBells`, `meanKonst`).

`EnvAt mono env env' b` says two environments agree in that at `b`, `EnvOnC mono env env' nm` that
they do at every direct callee of `nm`, `EnvOn` that they also agree on the purity of the traps.
**The congruence**: under `EnvOnC` the runs without hint cases are equal, `runLCMR_congr`,
`runLCS2_congr` (the soft run), and under `EnvOn` the hinted run through rings, `runLCHR_congr`
(`runLCH` is its no-ring instance), each ONE induction on the nomm whose cases are one tactic
(`env_case`: the `%2` case is `callLMR_congr` / `callLS_congr`, generic in the run of the parts,
the `%6` case `sixNextLC_congr` / `sixNextLCS_congr`).  Hence the finishers:
`finishLUR_congr` (any of the unary runs), `finishLUCMR_congr`, `finishLUCH_congr`,
`finishLFCR_congr`, `finishLFCS2_congr`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **Two environments agree at the callee `b`** in what a run with the flag `mono` reads there:
the need, the purity, the ring, the code entry, and at `mono` `|` also `sure` and `sof`. -/
structure EnvAt (mono : Bool) (env env' : CallEnv) (b : Bell) : Prop where
  need : env.need b = env'.need b
  pure : env.pure b = env'.pure b
  ring : env.ring b = env'.ring b
  cod : env.cod b = env'.cod b
  nary : mono = false → env.sure b = env'.sure b ∧ ∀ x p q nd, env.sof x p q b nd = env'.sof x p q b nd

/-- **Two environments agree at the direct callees of `nm`** (`callBells`, under hints too):
all that a run without hint cases reads (`runLCMR`, `runLCS2`). -/
def EnvOnC (mono : Bool) (env env' : CallEnv) (nm : Nomm) : Prop :=
  ∀ b ∈ callBells nm, EnvAt mono env env' b

/-- **Two environments agree where a hinted run on `nm` reads them**: at the direct callees of
`nm` and, for the purity, at the traps of its constant `%mean`s. -/
def EnvOn (mono : Bool) (env env' : CallEnv) (nm : Nomm) : Prop :=
  EnvOnC mono env env' nm ∧ (∀ b ∈ meanBells nm, env.pure b = env'.pure b)

theorem EnvAt.refl (mono : Bool) (env : CallEnv) (b : Bell) : EnvAt mono env env b :=
  ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ _ _ _ => rfl⟩⟩

theorem EnvAt.symm {mono : Bool} {env env' : CallEnv} {b : Bell} (h : EnvAt mono env env' b) : EnvAt mono env' env b :=
  ⟨h.need.symm, h.pure.symm, h.ring.symm, h.cod.symm, fun hm => ⟨(h.nary hm).1.symm, fun x p q nd => ((h.nary hm).2 x p q nd).symm⟩⟩

theorem EnvAt.trans {mono : Bool} {e1 e2 e3 : CallEnv} {b : Bell} (h : EnvAt mono e1 e2 b) (h' : EnvAt mono e2 e3 b) :
    EnvAt mono e1 e3 b :=
  ⟨h.need.trans h'.need, h.pure.trans h'.pure, h.ring.trans h'.ring, h.cod.trans h'.cod,
    fun hm => ⟨(h.nary hm).1.trans (h'.nary hm).1, fun x p q nd => ((h.nary hm).2 x p q nd).trans ((h'.nary hm).2 x p q nd)⟩⟩

/-- Agreement at a callee survives dropping the rings. -/
theorem EnvAt.noRing {mono : Bool} {env env' : CallEnv} {b : Bell} (h : EnvAt mono env env' b) :
    EnvAt mono env.noRing env'.noRing b :=
  ⟨h.need, h.pure, rfl, h.cod, h.nary⟩

theorem EnvOnC.symm {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) : EnvOnC mono env' env nm :=
  fun b hb => (h b hb).symm

theorem EnvOnC.noRing {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) :
    EnvOnC mono env.noRing env'.noRing nm :=
  fun b hb => (h b hb).noRing

theorem EnvOn.symm {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm) : EnvOn mono env' env nm :=
  ⟨fun b hb => (h.1 b hb).symm, fun b hb => (h.2 b hb).symm⟩

/-- A nomm with no hint has no trap: there `EnvOnC` is `EnvOn`. -/
theorem meanBells_noHint : ∀ nm : Nomm, nm.noHint = true → meanBells nm = [] := by
  intro nm
  induction nm with
  | cons p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [meanBells, ihp h.1, ihq h.2]
  | n2 p q _ ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [meanBells, ihp h.1, ihq h.2]
  | n3 p ihp => intro h; simp only [Nomm.noHint] at h; simp [meanBells, ihp h]
  | n4 p ihp => intro h; simp only [Nomm.noHint] at h; simp [meanBells, ihp h]
  | n5 p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [meanBells, ihp h.1, ihq h.2]
  | n6 p q r ihp ihq ihr =>
    intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [meanBells, ihp h.1.1, ihq h.1.2, ihr h.2]
  | n7 p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [meanBells, ihp h.1, ihq h.2]
  | n10 _ p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [meanBells, ihp h.1, ihq h.2]
  | n0 _ => intro _; rfl
  | n1 _ => intro _; rfl
  | _ => intro h; simp [Nomm.noHint] at h

theorem EnvOnC.on {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) (hn : nm.noHint = true) :
    EnvOn mono env env' nm :=
  ⟨h, fun b hb => by rw [meanBells_noHint nm hn] at hb; cases hb⟩

theorem EnvOn.noRing {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm) :
    EnvOn mono env.noRing env'.noRing nm :=
  ⟨fun b hb => (h.1 b hb).noRing, h.2⟩

/-- `EnvOn` of a nomm gives `EnvOn` of a part (the lists of the part are sublists). -/
local macro "esub% " h:term : term =>
  `(⟨fun b hb => ($h).1 b (by simp [callBells, hb]), fun b hb => ($h).2 b (by simp [meanBells, hb])⟩)

/-- **`+hinted` reads the code table at the direct callees.** -/
theorem hinted_congr {cod cod' : Bell → Option Bool} :
    ∀ nm : Nomm, (∀ b ∈ callBells nm, cod b = cod' b) → hinted cod nm = hinted cod' nm := by
  intro nm
  induction nm with
  | n0 _ => intro _; rfl
  | n1 _ => intro _; rfl
  | n12 _ _ _ _ => intro _; rfl
  | mean _ _ _ _ _ _ _ => intro _; rfl
  | n3 p ihp => intro h; simpa only [hinted] using ihp h
  | n4 p ihp => intro h; simpa only [hinted] using ihp h
  | n11s _ q _ ihq => intro h; simp only [hinted, ihq h]
  | cons p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun b hb => h b (by simp [callBells, hb]), ihq fun b hb => h b (by simp [callBells, hb])]
  | n5 p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun b hb => h b (by simp [callBells, hb]), ihq fun b hb => h b (by simp [callBells, hb])]
  | n7 p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun b hb => h b (by simp [callBells, hb]), ihq fun b hb => h b (by simp [callBells, hb])]
  | n10 _ p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun b hb => h b (by simp [callBells, hb]), ihq fun b hb => h b (by simp [callBells, hb])]
  | n11d _ p q _ ihp ihq =>
    intro h
    simp only [hinted, ihp fun b hb => h b (by simp [callBells, hb]), ihq fun b hb => h b (by simp [callBells, hb])]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [hinted, ihp fun b hb => h b (by simp [callBells, hb]), ihq fun b hb => h b (by simp [callBells, hb]),
      ihr fun b hb => h b (by simp [callBells, hb])]
  | n2 p q info ihp ihq =>
    intro h
    have ep := ihp fun b hb => h b (by simp [callBells, hb])
    have eq := ihq fun b hb => h b (by simp [callBells, hb])
    rcases info with _ | ⟨b, k⟩
    · rfl
    · simp only [hinted, ep, eq, h b (by simp [callBells])]

theorem EnvOnC.hinted {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) :
    hinted env.cod nm = hinted env'.cod nm :=
  hinted_congr nm fun b hb => (h b hb).cod

theorem EnvOn.hinted {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm) :
    hinted env.cod nm = hinted env'.cod nm := h.1.hinted

/-- `EnvOnC` of a nomm gives `EnvOnC` of a part. -/
local macro "csub% " h:term : term => `(fun b hb => $h b (by simp [callBells, hb]))

/-! ## The cases generic in the run of the parts -/

/-- **The `%6` under `%next` reads the code table through `+hinted` of the test.** -/
theorem sixNextLC_congr [HoonMapKeys Map] {cod cod' : Bell → Option Bool} {p : Nomm} (hp : hinted cod p = hinted cod' p)
    (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
      sixNextLC cod rp rq rr p q r fuel laz th region = sixNextLC cod' rp rq rr p q r fuel laz th region := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ n ih => intro laz th region; simp only [sixNextLC, sixNextForkC, sixNextSimpleC, pastFork, hp, ih]

/-- The same for the soft run. -/
theorem sixNextLCS_congr [HoonMapKeys Map] {cod cod' : Bell → Option Bool} {p : Nomm} (hp : hinted cod p = hinted cod' p)
    (snd : Nomm → NeedOrd → Bool) (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
      sixNextLCS cod snd rp rq rr p q r fuel laz th region = sixNextLCS cod' snd rp rq rr p q r fuel laz th region := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ n ih => intro laz th region; simp only [sixNextLCS, sixNextForkCS, sixNextSimpleCS, pastFork, hp, ih]

/-- **The case `%2` reads the environment at its callee** (and `+hinted` of the subject part),
for any runs `rp`, `rq` of the parts. -/
theorem callLMR_congr {env env' : CallEnv} {mono : Bool} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hi : ∀ b k, info = some (b, k) → EnvAt mono env env' b) (hp : hinted env.cod p = hinted env'.cod p)
    (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) =
      callLMR env' mono rp rq p q info sup goal region := by
  rcases info with _ | ⟨b, key⟩
  · cases mono <;> simp only [callLMR, callLR, pastL, hp]
  · obtain ⟨hn, hpu, hr, -, hs⟩ := hi b key rfl
    cases mono
    · obtain ⟨-, hs⟩ := hs rfl
      simp only [callLMR, callLR, pastL, hp, hn, hpu, hr, hs]
    · simp only [callLMR, callDMR, pastL, hp, hn, hpu, hr]

/-- The same for the soft call (`mono` `|`: it reads `sure` and `sof` too). -/
theorem callLS_congr {env env' : CallEnv} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hi : ∀ b k, info = some (b, k) → EnvAt false env env' b) (hp : hinted env.cod p = hinted env'.cod p)
    (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLS env rp rq p q info sup goal region : CMS Map (NextL S)) = callLS env' rp rq p q info sup goal region := by
  rcases info with _ | ⟨b, key⟩
  · simp only [callLS, pastL, hp]
  · obtain ⟨hn, hpu, hr, -, hs⟩ := hi b key rfl
    obtain ⟨hsu, hs⟩ := hs rfl
    simp only [callLS, pastL, hp, hn, hpu, hr, hs, hsu]

/-! ## The runs -/

/-- One case of the inductions below: the parts by the induction hypotheses (in the context, as
equations of functions), `+hinted` of the parts, then both sides are the same text. -/
local macro "env_case" : tactic =>
  `(tactic| (simp only [runLCMR, runLCHR, runLCS2, runLC, pastL, pastFork, *] <;> rfl))

/-- **THE CONGRUENCE of the run with rings**: two environments that agree at the direct callees
of the nomm give the same run, for every `mono`, `sup`, goal and region. -/
theorem runLCMR_congr [HoonMapKeys Map] {env env' : CallEnv} (mono : Bool) : ∀ (nm : Nomm), EnvOnC mono env env' nm →
    ∀ (sup : Option Nomm), (runLCMR env mono sup nm : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env' mono sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    have cp := EnvOnC.hinted (nm := p) (csub% h); have cq := EnvOnC.hinted (nm := q) (csub% h)
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    funext goal region
    simp only [runLCMR, ep, eq]
    exact callLMR_congr (fun b k e => h b (by simp [callBells, e])) (EnvOnC.hinted (nm := p) (csub% h)) _ _ sup goal region
  | n3 p ihp => intro h sup; have ep := ihp (csub% h); funext goal region; env_case
  | n4 p ihp => intro h sup; have ep := ihp (csub% h); funext goal region; env_case
  | n5 p q ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    have cp := EnvOnC.hinted (nm := p) (csub% h)
    funext goal region; env_case
  | n6 p q r ihp ihq ihr =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h); have er := ihr (csub% h)
    have cp := EnvOnC.hinted (nm := p) (csub% h)
    have s6 := fun rp rq rr => sixNextLC_congr (S := S) (Map := Map) cp rp rq rr q r
    funext goal region; env_case
  | n7 p q ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    funext goal region; env_case
  | n10 a v q ihv ihq =>
    intro h sup
    have ev := ihv (csub% h); have eq := ihq (csub% h)
    have cv := EnvOnC.hinted (nm := v) (csub% h); have cq := EnvOnC.hinted (nm := q) (csub% h)
    funext goal region; env_case
  | _ => intro _ sup; funext goal region; simp only [runLCMR] <;> rfl

/-- **THE CONGRUENCE of the hinted run through rings** (`runLCH` is its instance without
rings, `runLCHR_noRing`). -/
theorem runLCHR_congr [HoonMapKeys Map] {env env' : CallEnv} (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm), EnvOn mono env env' nm → ∀ (sup : Option Nomm),
      (runLCHR env snd mono sup nm : CGoalL S → List Nat → CM Map (NextL S)) = runLCHR env' snd mono sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h)
    have cp := EnvOn.hinted (nm := p) (esub% h); have cq := EnvOn.hinted (nm := q) (esub% h)
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h)
    funext goal region
    simp only [runLCHR, ep, eq]
    exact callLMR_congr (fun b k e => h.1 b (by simp [callBells, e])) (EnvOn.hinted (nm := p) (esub% h)) _ _ sup goal region
  | n3 p ihp => intro h sup; have ep := ihp (esub% h); funext goal region; env_case
  | n4 p ihp => intro h sup; have ep := ihp (esub% h); funext goal region; env_case
  | n5 p q ihp ihq =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h)
    have cp := EnvOn.hinted (nm := p) (esub% h)
    funext goal region; env_case
  | n6 p q r ihp ihq ihr =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h); have er := ihr (esub% h)
    have cp := EnvOn.hinted (nm := p) (esub% h)
    have s6 := fun rp rq rr => sixNextLC_congr (S := S) (Map := Map) cp rp rq rr q r
    funext goal region; env_case
  | n7 p q ihp ihq =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h)
    funext goal region; env_case
  | n10 a v q ihv ihq =>
    intro h sup
    have ev := ihv (esub% h); have eq := ihq (esub% h)
    have cv := EnvOn.hinted (nm := v) (esub% h); have cq := EnvOn.hinted (nm := q) (esub% h)
    funext goal region; env_case
  | n11s tag q body ihq => intro h sup; have eq := ihq (esub% h); funext goal region; env_case
  | n11d tag hn q body ihh ihq =>
    intro h sup
    have eh := ihh (esub% h); have eq := ihq (esub% h)
    have ch := EnvOn.hinted (nm := hn) (esub% h)
    funext goal region; env_case
  | n12 p q ihp ihq =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h)
    have cp := EnvOn.hinted (nm := p) (esub% h)
    funext goal region; env_case
  | mean p b q body k ihp ihq =>
    intro h sup
    have ep := ihp (esub% h); have eq := ihq (esub% h)
    have mk : meanKonst env b k = meanKonst env' b k := by
      rcases k with _ | n
      · rfl
      · simp only [meanKonst, h.2 b (by simp [meanBells])]
    funext goal region; env_case
  | _ => intro _ sup; funext goal region; simp only [runLCHR] <;> rfl

/-- **THE CONGRUENCE of the soft run** (`mono` `|`). -/
theorem runLCS2_congr [HoonMapKeys Map] {env env' : CallEnv} (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm), EnvOnC false env env' nm → ∀ (sup : Option Nomm),
      (runLCS2 env snd sup nm : CGoalL S → List Nat → CMS Map (NextL S)) = runLCS2 env' snd sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    have cp := EnvOnC.hinted (nm := p) (csub% h); have cq := EnvOnC.hinted (nm := q) (csub% h)
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    funext goal region
    simp only [runLCS2, ep, eq]
    exact callLS_congr (fun b k e => h b (by simp [callBells, e])) (EnvOnC.hinted (nm := p) (csub% h)) _ _ sup goal region
  | n3 p ihp => intro h sup; have ep := ihp (csub% h); funext goal region; env_case
  | n4 p ihp => intro h sup; have ep := ihp (csub% h); funext goal region; env_case
  | n5 p q ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    have cp := EnvOnC.hinted (nm := p) (csub% h)
    funext goal region; env_case
  | n6 p q r ihp ihq ihr =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h); have er := ihr (csub% h)
    have cp := EnvOnC.hinted (nm := p) (csub% h)
    have s6 := fun rp rq rr => sixNextLCS_congr (S := S) (Map := Map) cp snd rp rq rr q r
    funext goal region; env_case
  | n7 p q ihp ihq =>
    intro h sup
    have ep := ihp (csub% h); have eq := ihq (csub% h)
    funext goal region; env_case
  | n10 a v q ihv ihq =>
    intro h sup
    have ev := ihv (csub% h); have eq := ihq (csub% h)
    have cv := EnvOnC.hinted (nm := v) (csub% h); have cq := EnvOnC.hinted (nm := q) (csub% h)
    funext goal region; env_case
  | _ => intro _ sup; funext goal region; simp only [runLCS2, runLC] <;> rfl

/-! ## The finishers -/

variable [HoonMapKeys Map]

/-- **`+compile-unary` with rings reads the environment at the direct callees of the nomm.** -/
theorem finishLUCMR_congr {env env' : CallEnv} {nm : Nomm} (h : EnvOnC true env env' nm) :
    finishLUCMR (S := S) (Map := Map) env nm = finishLUCMR (S := S) env' nm := by
  unfold finishLUCMR
  rw [runLCMR_congr true nm h]

/-- **The hinted `+compile-unary` through rings** (`finishLUR` of `runLCHR`), the same. -/
theorem finishLUR_congr {env env' : CallEnv} (snd : Nomm → NeedOrd → Bool) {nm : Nomm} (h : EnvOn true env env' nm) :
    finishLUR (S := S) (Map := Map) (runLCHR env snd true Option.none) nm =
      finishLUR (S := S) (runLCHR env' snd true Option.none) nm := by
  unfold finishLUR
  rw [runLCHR_congr snd true nm h]

/-- **The hinted `+compile-unary` without rings** (`finishLUCH` at `env.noRing`, the reference
of the hinted keys): agreement of the rings is not asked. -/
theorem finishLUCH_congr {env env' : CallEnv} (snd : Nomm → NeedOrd → Bool) {nm : Nomm}
    (h : EnvOn true env.noRing env'.noRing nm) :
    finishLUCH (S := S) (Map := Map) env.noRing snd nm = finishLUCH (S := S) env'.noRing snd nm := by
  rw [← finishLUR_noRing env.noRing (fun _ => rfl), ← finishLUR_noRing env'.noRing (fun _ => rfl)]
  exact finishLUR_congr snd h

/-- **The final pass of `+compile-scc-in` with rings**, the same at `mono` `|`. -/
theorem finishLFCR_congr {env env' : CallEnv} {nm : Nomm} (h : EnvOnC false env env' nm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) :
    finishLFCR (S := S) (Map := Map) env nm ord less bake = finishLFCR (S := S) env' nm ord less bake := by
  unfold finishLFCR runLCR
  rw [runLCMR_congr false nm h]

/-- **The final pass with soft calls**, the same. -/
theorem finishLFCS2_congr {env env' : CallEnv} (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    {nm : Nomm} (h : EnvOnC false env env' nm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun)) :
    finishLFCS2 (S := S) (Map := Map) env snd tapS nm ord less bake = finishLFCS2 (S := S) env' snd tapS nm ord less bake := by
  unfold finishLFCS2
  rw [runLCS2_congr snd nm h]

end Comp
end SkaModel
end Formalization
