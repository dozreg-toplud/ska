import lemmas.Ska.CompRingRunHEq
import lemmas.Ska.SccLoopSoftTry
import lemmas.Ska.CompHintCls
import lemmas.Ska.CompRingSem

/-!
# The runs read the environment at the direct calls only (track G5, 2026-12-01)

A run of the compiler model on a nomm `nm` reads its environment `env : CallEnv`

* at a direct call `[%2 p q `[b key]]` of `nm` (`callInfos`): `env.pure b`, `env.ring b`, the
  need `env.need b` UNLESS THE KEY IS A CELL (`memoNeed`: `b-ned` is `this` there, and the callee
  of such a call is not compiled), and, when `mono` is `|` (the n-ary run) and there is no key,
  `env.sof .. b ..` and (the soft run) `env.sure b`; the unary run (`mono` `&`: `callDMR`) reads
  neither `sof` nor `sure`;
* `env.cod` through `+hinted` (`pastL`, `pastFork`), which reads it at the same bells;
* `env.pure` at the trap of a `%mean` with a constant (`meanBells`, `meanKonst`).

`EnvAt mono env env' b key` says two environments agree in that at a call, `EnvOnC mono env env'
nm` that they do at every direct call of `nm`, `EnvOn` that they also agree on the purity of the
traps.
**The congruence**: under `EnvOnC` the runs without hint cases are equal, `runLCMR_congr`,
`runLCS2_congr` (the soft run), and under `EnvOn` the hinted run through rings, `runLCHR_congr`
(`runLCH` is its no-ring instance), each ONE induction on the nomm whose structural cases are
the tactics `env1` / `env2` (shared by the three runs; they end in `env_case`), the `%2` case
`callLMR_congr` / `callLS_congr`, generic in the run of the parts, the `%6` case
`sixNextLC_congr` / `sixNextLCS_congr`.  The two runs that take `+sound` (`runLCHR`, `runLCS2`)
are congruent in it too, where two `+sound`s agree at the parts of the nomm (`SndOn`, track V1:
they ask it at parts only).  Hence the finishers:
`finishLUR_congr` (any of the unary runs), `finishLUCMR_congr`, `finishLUCH_congr` (by
`runLCH_congr`: the hinted run with no ring reads the rings too, a ring with no key giving no run),
`finishLFCR_congr`, `finishLFCS2_congr`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The direct calls of a nomm**, under hints too: the callee and the memo key. -/
def callInfos : Nomm → List (Bell × Option Noun)
  | Nomm.cons p q => callInfos p ++ callInfos q
  | Nomm.n2 p q info => (match info with | some i => [(i.1, i.2.1)] | Option.none => []) ++ callInfos p ++ callInfos q
  | Nomm.n3 p => callInfos p
  | Nomm.n4 p => callInfos p
  | Nomm.n5 p q => callInfos p ++ callInfos q
  | Nomm.n6 p q r => callInfos p ++ callInfos q ++ callInfos r
  | Nomm.n7 p q => callInfos p ++ callInfos q
  | Nomm.n10 _ v q => callInfos v ++ callInfos q
  | Nomm.n11s _ q _ => callInfos q
  | Nomm.n11d _ h q _ => callInfos h ++ callInfos q
  | Nomm.n12 p q => callInfos p ++ callInfos q
  | Nomm.mean p _ q _ _ => callInfos p ++ callInfos q
  | _ => []

/-- **Two environments agree at the direct call of `b` with the memo key `key`** in what a run
with the flag `mono` reads there: the need unless the key is a cell (`memoNeed`), the purity,
the ring, the code entry, and at `mono` `|` with no key also `sure` and `sof`. -/
structure EnvAt (mono : Bool) (env env' : CallEnv) (b : Bell) (key : Option Noun) : Prop where
  need : memoNeed key (env.need b) = memoNeed key (env'.need b)
  pure : env.pure b = env'.pure b
  ring : env.ring b = env'.ring b
  cod : env.cod b = env'.cod b
  nary : mono = false → key = Option.none →
    env.sure b = env'.sure b ∧ ∀ x p q nd, env.sof x p q b nd = env'.sof x p q b nd

/-- **Two environments agree at the direct calls of `nm`** (`callInfos`, under hints too): all
that a run without hint cases reads (`runLCMR`). -/
def EnvOnC (mono : Bool) (env env' : CallEnv) (nm : Nomm) : Prop :=
  ∀ i ∈ callInfos nm, EnvAt mono env env' i.1 i.2

/-- The bell of the trap of every `%mean` of a nomm, with a constant or not (`meanBells` holds
those with a constant only). -/
def trapBells : Nomm → List Bell
  | Nomm.cons p q => trapBells p ++ trapBells q
  | Nomm.n2 p q _ => trapBells p ++ trapBells q
  | Nomm.n3 p => trapBells p
  | Nomm.n4 p => trapBells p
  | Nomm.n5 p q => trapBells p ++ trapBells q
  | Nomm.n6 p q r => trapBells p ++ trapBells q ++ trapBells r
  | Nomm.n7 p q => trapBells p ++ trapBells q
  | Nomm.n10 _ v q => trapBells v ++ trapBells q
  | Nomm.n11s _ q _ => trapBells q
  | Nomm.n11d _ h q _ => trapBells h ++ trapBells q
  | Nomm.n12 p q => trapBells p ++ trapBells q
  | Nomm.mean p b q _ _ => b :: (trapBells p ++ trapBells q)
  | _ => []

/-- **Two environments agree where a hinted run on `nm` reads them**: at the direct calls of
`nm`, for the purity at the traps of its constant `%mean`s, and at `mono` `|` for the need at the
traps of all its `%mean`s (track I9: the deferred `%mean` of the n-ary run pushes the trap with the
need of its arm, `+callee-need`, line 4326). -/
def EnvOn (mono : Bool) (env env' : CallEnv) (nm : Nomm) : Prop :=
  EnvOnC mono env env' nm ∧ (∀ b ∈ meanBells nm, env.pure b = env'.pure b) ∧
    (mono = false → ∀ b ∈ trapBells nm, env.need b = env'.need b)

theorem EnvAt.refl (mono : Bool) (env : CallEnv) (b : Bell) (key : Option Noun) : EnvAt mono env env b key :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩⟩

theorem EnvAt.symm {mono : Bool} {env env' : CallEnv} {b : Bell} {key : Option Noun} (h : EnvAt mono env env' b key) :
    EnvAt mono env' env b key :=
  ⟨h.need.symm, h.pure.symm, h.ring.symm, h.cod.symm,
    fun hm hk => ⟨(h.nary hm hk).1.symm, fun x p q nd => ((h.nary hm hk).2 x p q nd).symm⟩⟩

theorem EnvAt.trans {mono : Bool} {e1 e2 e3 : CallEnv} {b : Bell} {key : Option Noun} (h : EnvAt mono e1 e2 b key)
    (h' : EnvAt mono e2 e3 b key) : EnvAt mono e1 e3 b key :=
  ⟨h.need.trans h'.need, h.pure.trans h'.pure, h.ring.trans h'.ring, h.cod.trans h'.cod,
    fun hm hk => ⟨(h.nary hm hk).1.trans (h'.nary hm hk).1,
      fun x p q nd => ((h.nary hm hk).2 x p q nd).trans ((h'.nary hm hk).2 x p q nd)⟩⟩

/-- Agreement at a call survives dropping the rings. -/
theorem EnvAt.noRing {mono : Bool} {env env' : CallEnv} {b : Bell} {key : Option Noun} (h : EnvAt mono env env' b key) :
    EnvAt mono env.noRing env'.noRing b key :=
  ⟨h.need, h.pure, rfl, h.cod, h.nary⟩

theorem EnvOnC.symm {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) : EnvOnC mono env' env nm :=
  fun i hi => (h i hi).symm

theorem EnvOnC.noRing {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) :
    EnvOnC mono env.noRing env'.noRing nm :=
  fun i hi => (h i hi).noRing

theorem EnvOn.symm {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm) : EnvOn mono env' env nm :=
  ⟨h.1.symm, fun b hb => (h.2.1 b hb).symm, fun hm b hb => (h.2.2 hm b hb).symm⟩

/-- A nomm with no hint has no trap: there `EnvOnC` is `EnvOn`. -/
theorem trapBells_noHint : ∀ nm : Nomm, nm.noHint = true → trapBells nm = [] := by
  intro nm
  induction nm with
  | cons p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [trapBells, ihp h.1, ihq h.2]
  | n2 p q _ ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [trapBells, ihp h.1, ihq h.2]
  | n3 p ihp => intro h; simp only [Nomm.noHint] at h; simp [trapBells, ihp h]
  | n4 p ihp => intro h; simp only [Nomm.noHint] at h; simp [trapBells, ihp h]
  | n5 p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [trapBells, ihp h.1, ihq h.2]
  | n6 p q r ihp ihq ihr =>
    intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [trapBells, ihp h.1.1, ihq h.1.2, ihr h.2]
  | n7 p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [trapBells, ihp h.1, ihq h.2]
  | n10 _ p q ihp ihq => intro h; simp only [Nomm.noHint, Bool.and_eq_true] at h; simp [trapBells, ihp h.1, ihq h.2]
  | n0 _ => intro _; rfl
  | n1 _ => intro _; rfl
  | _ => intro h; simp [Nomm.noHint] at h

/-- The traps with a constant are traps. -/
theorem meanBells_sub_trap : ∀ (nm : Nomm) (b : Bell), b ∈ meanBells nm → b ∈ trapBells nm := by
  intro nm b
  induction nm with
  | cons p q ihp ihq | n2 p q _ ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n12 p q ihp ihq | n10 _ p q ihp ihq
  | n11d _ p q _ ihp ihq =>
    simp only [meanBells, trapBells, List.mem_append]
    exact fun h => h.elim (fun h => Or.inl (ihp h)) (fun h => Or.inr (ihq h))
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp => simpa only [meanBells, trapBells] using ihp
  | n6 p q r ihp ihq ihr =>
    simp only [meanBells, trapBells, List.mem_append]
    exact fun h => h.elim (fun h => h.elim (fun h => Or.inl (Or.inl (ihp h))) (fun h => Or.inl (Or.inr (ihq h))))
      (fun h => Or.inr (ihr h))
  | mean p c q body k ihp ihq =>
    simp only [meanBells, trapBells, List.mem_append, List.mem_cons]
    rintro ((h | h) | h)
    · left
      split at h
      · simpa using h
      · simp at h
    · exact Or.inr (Or.inl (ihp h))
    · exact Or.inr (Or.inr (ihq h))
  | n0 _ => intro h; simp [meanBells] at h
  | n1 _ => intro h; simp [meanBells] at h

theorem meanBells_noHint (nm : Nomm) (h : nm.noHint = true) : meanBells nm = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun b hb => by
    have := meanBells_sub_trap nm b hb
    rw [trapBells_noHint nm h] at this
    cases this

theorem EnvOnC.on {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) (hn : nm.noHint = true) :
    EnvOn mono env env' nm :=
  ⟨h, fun b hb => (by rw [meanBells_noHint nm hn] at hb; cases hb),
    fun _ b hb => (by rw [trapBells_noHint nm hn] at hb; cases hb)⟩

/-- **Two `+sound`s agree where a run on `nm` asks** (track V1): at every nomm whose direct calls
are among those of `nm`, at every need.  Every part of `nm` is such a nomm, and the runs ask
`+sound` at parts only (`+past-if` at the body of a hint, `+soft-fork` at the branches of a `%6`
under `%next`, the `%mean` at its trap).  Stated over the calls because the table's `+sound`
(`+sound-far`) reads the code table at the calls of the nomm it is asked about. -/
def SndOn (snd snd' : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ m, (∀ i ∈ callInfos m, i ∈ callInfos nm) → ∀ nd, snd m nd = snd' m nd

theorem SndOn.refl (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : SndOn snd snd nm := fun _ _ _ => rfl

theorem SndOn.sub {snd snd' : Nomm → NeedOrd → Bool} {nm m : Nomm} (h : SndOn snd snd' nm)
    (hm : ∀ i ∈ callInfos m, i ∈ callInfos nm) : SndOn snd snd' m :=
  fun m' hm' => h m' fun i hi => hm i (hm' i hi)

theorem SndOn.eq {snd snd' : Nomm → NeedOrd → Bool} {nm m : Nomm} (h : SndOn snd snd' nm)
    (hm : ∀ i ∈ callInfos m, i ∈ callInfos nm) : ∀ nd, snd m nd = snd' m nd :=
  h m hm

theorem EnvOn.noRing {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm) :
    EnvOn mono env.noRing env'.noRing nm :=
  ⟨h.1.noRing, h.2.1, h.2.2⟩

/-- **The arguments at which the soft run reads `sof`** (`callLS`), on `nm` under `sup`: at a
direct call `[%2 p q [~ c ~]]` with no memo key, `(made p sup, p, q, c)`.  `%7` runs its second
part under its first (`sup := some p`); every other case passes `sup` on. -/
def sofArgs : Option Nomm → Nomm → List (Nomm × Nomm × Nomm × Bell)
  | sup, Nomm.cons p q => sofArgs sup p ++ sofArgs sup q
  | sup, Nomm.n2 p q info =>
    (match info with | some (c, Option.none) => [(made p sup, p, q, c)] | _ => []) ++ sofArgs sup p ++ sofArgs sup q
  | sup, Nomm.n3 p => sofArgs sup p
  | sup, Nomm.n4 p => sofArgs sup p
  | sup, Nomm.n5 p q => sofArgs sup p ++ sofArgs sup q
  | sup, Nomm.n6 p q r => sofArgs sup p ++ sofArgs sup q ++ sofArgs sup r
  | sup, Nomm.n7 p q => sofArgs sup p ++ sofArgs (some p) q
  | sup, Nomm.n10 _ v q => sofArgs sup v ++ sofArgs sup q
  | sup, Nomm.n11s _ q _ => sofArgs sup q
  | sup, Nomm.n11d _ h q _ => sofArgs sup h ++ sofArgs sup q
  | sup, Nomm.n12 p q => sofArgs sup p ++ sofArgs sup q
  | sup, Nomm.mean p _ q _ _ => sofArgs sup p ++ sofArgs sup q
  | _, _ => []

/-- **Two tests `sof` agree where the soft run on `nm` under `sup` reads them** (`sofArgs`), at
every need. -/
def SofOn (sof sof' : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm) : Prop :=
  ∀ a ∈ sofArgs sup nm, ∀ nd, sof a.1 a.2.1 a.2.2.1 a.2.2.2 nd = sof' a.1 a.2.1 a.2.2.1 a.2.2.2 nd

/-- An argument of `sofArgs` is a direct call of the nomm with no key, on `(made p ms)`. -/
theorem sofArgs_call : ∀ (nm : Nomm) (sup : Option Nomm) (a : Nomm × Nomm × Nomm × Bell), a ∈ sofArgs sup nm →
    (a.2.2.2, Option.none) ∈ callInfos nm ∧ ∃ ms, a.1 = made a.2.1 ms := by
  intro nm
  induction nm with
  | n2 p q info ihp ihq =>
    intro sup a ha
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · rcases info with _ | ⟨c, _ | k⟩ <;> simp at ha
      subst ha
      exact ⟨by simp [callInfos], sup, rfl⟩
    · obtain ⟨h1, h2⟩ := ihp sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
    · obtain ⟨h1, h2⟩ := ihq sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
  | n7 p q ihp ihq =>
    intro sup a ha
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨h1, h2⟩ := ihp sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
    · obtain ⟨h1, h2⟩ := ihq _ a ha; exact ⟨by simp [callInfos, h1], h2⟩
  | n0 _ | n1 _ => intro sup a ha; simp [sofArgs] at ha
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp =>
    intro sup a ha
    simp only [sofArgs] at ha
    obtain ⟨h1, h2⟩ := ihp sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
  | cons p q ihp ihq | n5 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq | n12 p q ihp ihq
      | mean p _ q _ _ ihp ihq =>
    intro sup a ha
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨h1, h2⟩ := ihp sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
    · obtain ⟨h1, h2⟩ := ihq sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
  | n6 p q r ihp ihq ihr =>
    intro sup a ha
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · obtain ⟨h1, h2⟩ := ihp sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
    · obtain ⟨h1, h2⟩ := ihq sup a ha; exact ⟨by simp [callInfos, h1], h2⟩
    · obtain ⟨h1, h2⟩ := ihr sup a ha; exact ⟨by simp [callInfos, h1], h2⟩

/-- **The nomms of an argument of `sofArgs` call where the nomm or `sup` calls**: a property of
the bells that holds at the direct calls of `nm` and of `sup` holds at those of `made p sup`, `p`
and `q`. -/
theorem sofArgs_bells (R : Bell → Prop) : ∀ (nm : Nomm) (sup : Option Nomm), (∀ c ∈ callBells nm, R c) →
    (∀ s, sup = some s → ∀ c ∈ callBells s, R c) → ∀ a ∈ sofArgs sup nm,
      (∀ c ∈ callBells a.1, R c) ∧ (∀ c ∈ callBells a.2.1, R c) ∧ (∀ c ∈ callBells a.2.2.1, R c) := by
  intro nm
  induction nm with
  | n2 p q info ihp ihq =>
    intro sup hn hs a ha
    have hp : ∀ c ∈ callBells p, R c := fun c hc => hn c (by simp [callBells, hc])
    have hq : ∀ c ∈ callBells q, R c := fun c hc => hn c (by simp [callBells, hc])
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · rcases info with _ | ⟨c, _ | k⟩ <;> simp at ha
      subst ha
      refine ⟨?_, hp, hq⟩
      unfold made
      split
      · exact hs _ rfl
      · exact hp
    · exact ihp sup hp hs a ha
    · exact ihq sup hq hs a ha
  | n7 p q ihp ihq =>
    intro sup hn hs a ha
    have hp : ∀ c ∈ callBells p, R c := fun c hc => hn c (by simp [callBells, hc])
    have hq : ∀ c ∈ callBells q, R c := fun c hc => hn c (by simp [callBells, hc])
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ihp sup hp hs a ha
    · exact ihq _ hq (fun s e => by cases e; exact hp) a ha
  | n0 _ | n1 _ => intro sup _ _ a ha; simp [sofArgs] at ha
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp =>
    intro sup hn hs a ha
    simp only [sofArgs] at ha
    exact ihp sup (fun c hc => hn c (by simp [callBells, hc])) hs a ha
  | cons p q ihp ihq | n5 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq | n12 p q ihp ihq
      | mean p _ q _ _ ihp ihq =>
    intro sup hn hs a ha
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ihp sup (fun c hc => hn c (by simp [callBells, hc])) hs a ha
    · exact ihq sup (fun c hc => hn c (by simp [callBells, hc])) hs a ha
  | n6 p q r ihp ihq ihr =>
    intro sup hn hs a ha
    simp only [sofArgs, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ihp sup (fun c hc => hn c (by simp [callBells, hc])) hs a ha
    · exact ihq sup (fun c hc => hn c (by simp [callBells, hc])) hs a ha
    · exact ihr sup (fun c hc => hn c (by simp [callBells, hc])) hs a ha

/-- `EnvOn` at `mono` `|` gives `SofOn` (it compares `sof` at every argument of a call with no key). -/
theorem SofOn.of_envOn {env env' : CallEnv} {nm : Nomm} (h : EnvOn false env env' nm) (sup : Option Nomm) :
    SofOn env.sof env'.sof sup nm :=
  fun a ha nd => ((h.1 _ (sofArgs_call nm sup a ha).1).nary rfl rfl).2 _ _ _ nd

/-- `EnvOn` with the tests `sof` of both environments replaced by one test `s` (track L3: a
parameter; at `s := env.sof` the second's test is replaced by the first's, `EnvOn mono env
{ env' with sof := env.sof } nm`). -/
theorem EnvOn.sofSelf {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm)
    (s : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) :
    EnvOn mono { env with sof := s } { env' with sof := s } nm :=
  ⟨fun i hi => ⟨(h.1 i hi).need, (h.1 i hi).pure, (h.1 i hi).ring, (h.1 i hi).cod,
    fun hm hk => ⟨((h.1 i hi).nary hm hk).1, fun _ _ _ _ => rfl⟩⟩, h.2.1, h.2.2⟩

/-- **`+hinted` reads the code table at the direct callees.** -/
theorem hinted_congr {cod cod' : Bell → Option Bool} :
    ∀ nm : Nomm, (∀ i ∈ callInfos nm, cod i.1 = cod' i.1) → hinted cod nm = hinted cod' nm := by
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
    simp only [hinted, ihp fun i hi => h i (by simp [callInfos, hi]), ihq fun i hi => h i (by simp [callInfos, hi])]
  | n5 p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun i hi => h i (by simp [callInfos, hi]), ihq fun i hi => h i (by simp [callInfos, hi])]
  | n7 p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun i hi => h i (by simp [callInfos, hi]), ihq fun i hi => h i (by simp [callInfos, hi])]
  | n10 _ p q ihp ihq =>
    intro h
    simp only [hinted, ihp fun i hi => h i (by simp [callInfos, hi]), ihq fun i hi => h i (by simp [callInfos, hi])]
  | n11d _ p q _ ihp ihq =>
    intro h
    simp only [hinted, ihp fun i hi => h i (by simp [callInfos, hi]), ihq fun i hi => h i (by simp [callInfos, hi])]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [hinted, ihp fun i hi => h i (by simp [callInfos, hi]), ihq fun i hi => h i (by simp [callInfos, hi]),
      ihr fun i hi => h i (by simp [callInfos, hi])]
  | n2 p q info ihp ihq =>
    intro h
    have ep := ihp fun i hi => h i (by simp [callInfos, hi])
    have eq := ihq fun i hi => h i (by simp [callInfos, hi])
    rcases info with _ | ⟨b, k⟩
    · rfl
    · simp only [hinted, ep, eq, h (b, k) (by simp [callInfos])]

theorem EnvOnC.hinted {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOnC mono env env' nm) :
    hinted env.cod nm = hinted env'.cod nm :=
  hinted_congr nm fun i hi => (h i hi).cod

theorem EnvOn.hinted {mono : Bool} {env env' : CallEnv} {nm : Nomm} (h : EnvOn mono env env' nm) :
    hinted env.cod nm = hinted env'.cod nm := h.1.hinted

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

/-- The same for the soft run, which also reads `+sound` at the branches (`unsoundQR`, the test
of `+soft-fork`). -/
theorem sixNextLCS_congr [HoonMapKeys Map] {cod cod' : Bell → Option Bool} {p : Nomm} (hp : hinted cod p = hinted cod' p)
    {snd snd' : Nomm → NeedOrd → Bool} (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (q r : Nomm)
    (hs : unsoundQR snd q r = unsoundQR snd' q r) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
      sixNextLCS cod snd rp rq rr p q r fuel laz th region = sixNextLCS cod' snd' rp rq rr p q r fuel laz th region := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ n ih => intro laz th region; simp only [sixNextLCS, sixNextForkCS, sixNextSimpleCS, pastFork, hp, hs, ih]

/-- **The case `%2` reads the environment at its call** (and `+hinted` of the subject part),
for any runs `rp`, `rq` of the parts. -/
theorem callLMR_congr {env env' : CallEnv} {mono : Bool} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hi : ∀ b k, info = some (b, k) → EnvAt mono env env' b k) (hp : hinted env.cod p = hinted env'.cod p)
    (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) =
      callLMR env' mono rp rq p q info sup goal region := by
  rcases info with _ | ⟨b, key⟩
  · cases mono <;> simp only [callLMR, callLR, pastL, hp]
  · obtain ⟨hn, hpu, hr, -, hs⟩ := hi b key rfl
    cases mono
    · rcases key with _ | k
      · obtain ⟨-, hs⟩ := hs rfl rfl
        simp only [callLMR, callLR, pastL, hp, hn, hpu, hr, hs]
      · simp only [callLMR, callLR, pastL, hp, hn, hpu, hr, Option.isNone_some, Bool.false_and]
    · simp only [callLMR, callDMR, pastL, hp, hn, hpu, hr]

/-- The same for the soft call (`mono` `|`: with no key it reads `sure` and `sof` too). -/
theorem callLS_congr {env env' : CallEnv} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hi : ∀ b k, info = some (b, k) → EnvAt false env env' b k) (hp : hinted env.cod p = hinted env'.cod p)
    (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLS env rp rq p q info sup goal region : CMS Map (NextL S)) = callLS env' rp rq p q info sup goal region := by
  rcases info with _ | ⟨b, key⟩
  · simp only [callLS, pastL, hp]
  · obtain ⟨hn, hpu, hr, -, hs⟩ := hi b key rfl
    rcases key with _ | k
    · obtain ⟨hsu, hs⟩ := hs rfl rfl
      simp only [memoNeed_none] at hn
      simp only [callLS, pastL, hp, hn, hpu, hr, hs, hsu]
    · simp only [callLS, pastL, hp, hn, hpu, hr]

/-- **The soft call reads `sof` at its call only**: at `(made p sup) p q c` when `info` is
`[~ c ~]` (no memo key), nowhere else. -/
theorem callLS_sof {env : CallEnv} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {p q : Nomm}
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hf : ∀ c, info = some (c, Option.none) → ∀ nd, sof (made p sup) p q c nd = env.sof (made p sup) p q c nd)
    (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (goal : CGoalL S) (region : List Nat) :
    (callLS { env with sof := sof } rp rq p q info sup goal region : CMS Map (NextL S)) =
      callLS env rp rq p q info sup goal region := by
  rcases info with _ | ⟨c, _ | k⟩
  · rfl
  · simp only [callLS, hf c rfl]
  · rfl

/-- The same for the call of the hinted run with no ring (`callLM`: `callL`, or `callDM` at
`mono` `&`; a ring with no key gives no run, so the rings are read too). -/
theorem callLM_congr {env env' : CallEnv} {mono : Bool} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hi : ∀ b k, info = some (b, k) → EnvAt mono env env' b k) (hp : hinted env.cod p = hinted env'.cod p)
    (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    (callLM env mono rp rq p q info sup goal region : CM Map (NextL S)) =
      callLM env' mono rp rq p q info sup goal region := by
  rcases info with _ | ⟨b, key⟩
  · cases mono <;> simp only [callLM, callL, pastL, hp]
  · obtain ⟨hn, hpu, hr, -, hs⟩ := hi b key rfl
    rcases key with _ | k
    · simp only [memoNeed_none] at hn
      cases mono
      · obtain ⟨-, hs⟩ := hs rfl rfl
        simp only [callLM, callL, callPathL, pastL, hp, hn, hpu, hr, hs]
      · simp only [callLM, callDM, callPathDM, pastL, hp, hn, hpu, hr]
    · cases mono
      · simp only [callLM, callL, callPathL, pastL, hp, hn, hpu, hr]
      · simp only [callLM, callDM, callPathDM, pastL, hp, hn, hpu, hr]

/-! ## The runs -/

/-- `EnvOnC` or `EnvOn` of a part from that of the nomm. -/
local macro "sub% " h:term : term =>
  `(by first
      | exact fun i hi => $h i (by simp [callInfos, hi])
      | exact ⟨fun i hi => ($h).1 i (by simp [callInfos, hi]), fun b hb => ($h).2.1 b (by simp [meanBells, hb]),
          fun hm b hb => ($h).2.2 hm b (by simp [trapBells, hb])⟩)

/-- `EnvOnC` of a part from `EnvOnC` or `EnvOn` of the nomm. -/
local macro "subc% " h:term : term =>
  `(by first
      | exact fun i hi => $h i (by simp [callInfos, hi])
      | exact fun i hi => ($h).1 i (by simp [callInfos, hi]))

/-- `SndOn` of a part from that of the nomm. -/
local macro "subs% " hs:term : term =>
  `(SndOn.sub $hs fun i hi => by simp [callInfos, hi])

/-- `SofOn` of a part from that of the nomm (the part run under the same `sup`, or `%7`'s second
part under `some p`). -/
local macro "sofs% " hf:term : term =>
  `(fun a ha => $hf a (by simp [sofArgs, ha]))

/-- `+sound` of a part `p`: the two agree there. -/
local macro "snd% " hs:term:max p:term:max : term =>
  `(SndOn.eq (m := $p) $hs fun i hi => by simp [callInfos, hi])

/-- The end of every case of the inductions below: the parts by the induction hypotheses (in
the context, as equations of functions), `+hinted` of the parts, `+sound` of the parts (through
`+past-if`, unfolded), then both sides are the same text. -/
local macro "env_case" : tactic =>
  `(tactic| (simp only [runLCMR, runLCG, runLCX, runLCHR, runLCH, runLCHG, runLCS2, runLC, pastL, pastFork, pastIfL, *] <;> rfl))

/-- A case with one part `p` (induction hypothesis `ihp`); in the runs that take `+sound`
(`runLCHR`, `runLCS2`) the hypothesis `SndOn` comes after `EnvOn`. -/
local macro "env1 " ihp:ident p:ident : tactic => `(tactic| (
  first
  | (intro h hs sup hf
     have ep := $ihp (sub% h) (subs% hs) sup (sofs% hf)
     have sp := snd% hs $p
     have cp := EnvOnC.hinted (nm := $p) (subc% h)
     funext goal region; env_case)
  | (intro h hs sup
     have ep := $ihp (sub% h) (subs% hs)
     have sp := snd% hs $p
     have cp := EnvOnC.hinted (nm := $p) (subc% h)
     funext goal region; env_case)
  | (intro h sup
     have ep := $ihp (sub% h)
     have cp := EnvOnC.hinted (nm := $p) (subc% h)
     funext goal region; env_case)))

/-- A case with two parts. -/
local macro "env2 " ihp:ident ihq:ident p:ident q:ident : tactic => `(tactic| (
  first
  | (intro h hs sup hf
     have ep := $ihp (sub% h) (subs% hs) sup (sofs% hf); have eq := $ihq (sub% h) (subs% hs) sup (sofs% hf)
     have sp := snd% hs $p; have sq := snd% hs $q
     have cp := EnvOnC.hinted (nm := $p) (subc% h); have cq := EnvOnC.hinted (nm := $q) (subc% h)
     funext goal region; env_case)
  | (intro h hs sup
     have ep := $ihp (sub% h) (subs% hs); have eq := $ihq (sub% h) (subs% hs)
     have sp := snd% hs $p; have sq := snd% hs $q
     have cp := EnvOnC.hinted (nm := $p) (subc% h); have cq := EnvOnC.hinted (nm := $q) (subc% h)
     funext goal region; env_case)
  | (intro h sup
     have ep := $ihp (sub% h); have eq := $ihq (sub% h)
     have cp := EnvOnC.hinted (nm := $p) (subc% h); have cq := EnvOnC.hinted (nm := $q) (subc% h)
     funext goal region; env_case)))

/-- **THE CONGRUENCE of the run with rings**: two environments that agree at the direct calls
of the nomm give the same run, for every `mono`, `sup`, goal and region. -/
theorem runLCMR_congr [HoonMapKeys Map] {env env' : CallEnv} (mono : Bool) : ∀ (nm : Nomm), EnvOnC mono env env' nm →
    ∀ (sup : Option Nomm), (runLCMR env mono sup nm : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env' mono sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => env2 ihp ihq p q
  | n3 p ihp => env1 ihp p
  | n4 p ihp => env1 ihp p
  | n5 p q ihp ihq => env2 ihp ihq p q
  | n7 p q ihp ihq => env2 ihp ihq p q
  | n10 a v q ihv ihq => env2 ihv ihq v q
  | n6 p q r ihp ihq ihr =>
    intro h sup
    have ep := ihp (sub% h); have eq := ihq (sub% h); have er := ihr (sub% h)
    have cp := EnvOnC.hinted (nm := p) (subc% h)
    have s6 := fun rp rq rr => sixNextLC_congr (S := S) (Map := Map) cp rp rq rr q r
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h sup
    have ep := ihp (sub% h); have eq := ihq (sub% h)
    funext goal region
    simp only [runLCMR, runLCG, runLCX, ep, eq]
    exact callLMR_congr (fun b k e => h (b, k) (by simp [callInfos, e])) (EnvOnC.hinted (nm := p) (subc% h)) _ _ sup goal region
  | _ => intro _ sup; funext goal region; simp only [runLCMR, runLCG, runLCX] <;> rfl

/-- **THE CONGRUENCE of the hinted run through rings** (`runLCH` is its instance without
rings, `runLCHR_noRing`), in the environment and in `+sound` (`SndOn`, track V1). -/
theorem runLCHR_congr [HoonMapKeys Map] {env env' : CallEnv} (snd snd' : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm), EnvOn mono env env' nm → SndOn snd snd' nm → ∀ (sup : Option Nomm),
      (runLCHR env snd mono sup nm : CGoalL S → List Nat → CM Map (NextL S)) = runLCHR env' snd' mono sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => env2 ihp ihq p q
  | n3 p ihp => env1 ihp p
  | n4 p ihp => env1 ihp p
  | n5 p q ihp ihq => env2 ihp ihq p q
  | n7 p q ihp ihq => env2 ihp ihq p q
  | n10 a v q ihv ihq => env2 ihv ihq v q
  | n11s tag q body ihq => env1 ihq q
  | n11d tag hn q body ihh ihq => env2 ihh ihq hn q
  | n12 p q ihp ihq => env2 ihp ihq p q
  | n6 p q r ihp ihq ihr =>
    intro h hs sup
    have ep := ihp (sub% h) (subs% hs); have eq := ihq (sub% h) (subs% hs); have er := ihr (sub% h) (subs% hs)
    have cp := EnvOnC.hinted (nm := p) (subc% h)
    have s6 := fun rp rq rr => sixNextLC_congr (S := S) (Map := Map) cp rp rq rr q r
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h hs sup
    have ep := ihp (sub% h) (subs% hs); have eq := ihq (sub% h) (subs% hs)
    funext goal region
    simp only [runLCHR, runLCHG, runLCX, ep, eq]
    exact callLMR_congr (fun b k e => h.1 (b, k) (by simp [callInfos, e])) (EnvOnC.hinted (nm := p) (subc% h)) _ _ sup goal region
  | mean p b q body k ihp ihq =>
    intro h hs sup
    have ep := ihp (sub% h) (subs% hs); have eq := ihq (sub% h) (subs% hs)
    have sp := snd% hs p; have sq := snd% hs q
    have mk : meanKonst env b k = meanKonst env' b k := by
      rcases k with _ | n
      · rfl
      · simp only [meanKonst, h.2.1 b (by simp [meanBells])]
    funext goal region; env_case
  | _ => intro _ _ sup; funext goal region; simp only [runLCHR, runLCHG, runLCX] <;> rfl

/-- **THE CONGRUENCE of the hinted run with no ring** (`runLCH`, the run of `finishLUCH`), the
same; at a call it reads the ring too (`callLM_congr`: a ring with no key gives no run), so it is
not an instance of `runLCHR_congr` at an environment with rings. -/
theorem runLCH_congr [HoonMapKeys Map] {env env' : CallEnv} (snd snd' : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm), EnvOn mono env env' nm → SndOn snd snd' nm → ∀ (sup : Option Nomm),
      (runLCH env snd mono sup nm : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env' snd' mono sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => env2 ihp ihq p q
  | n3 p ihp => env1 ihp p
  | n4 p ihp => env1 ihp p
  | n5 p q ihp ihq => env2 ihp ihq p q
  | n7 p q ihp ihq => env2 ihp ihq p q
  | n10 a v q ihv ihq => env2 ihv ihq v q
  | n11s tag q body ihq => env1 ihq q
  | n11d tag hn q body ihh ihq => env2 ihh ihq hn q
  | n12 p q ihp ihq => env2 ihp ihq p q
  | n6 p q r ihp ihq ihr =>
    intro h hs sup
    have ep := ihp (sub% h) (subs% hs); have eq := ihq (sub% h) (subs% hs); have er := ihr (sub% h) (subs% hs)
    have cp := EnvOnC.hinted (nm := p) (subc% h)
    have s6 := fun rp rq rr => sixNextLC_congr (S := S) (Map := Map) cp rp rq rr q r
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h hs sup
    have ep := ihp (sub% h) (subs% hs); have eq := ihq (sub% h) (subs% hs)
    funext goal region
    simp only [runLCH, runLCHG, runLCX, ep, eq]
    exact callLM_congr (fun b k e => h.1 (b, k) (by simp [callInfos, e])) (EnvOnC.hinted (nm := p) (subc% h)) _ _ sup goal region
  | mean p b q body k ihp ihq =>
    intro h hs sup
    have ep := ihp (sub% h) (subs% hs); have eq := ihq (sub% h) (subs% hs)
    have sp := snd% hs p; have sq := snd% hs q
    have mk : meanKonst env b k = meanKonst env' b k := by
      rcases k with _ | n
      · rfl
      · simp only [meanKonst, h.2.1 b (by simp [meanBells])]
    funext goal region; env_case
  | _ => intro _ _ sup; funext goal region; simp only [runLCH, runLCHG, runLCX] <;> rfl

/-- **THE CONGRUENCE of the soft run, with `sof` compared where the run reads it** (track L2): two
environments that agree but for `sof` as `EnvOn` asks (`EnvOn false env { env' with sof := env.sof }`)
and whose tests `sof` agree at the arguments the run passes (`SofOn`, at `(made p sup) p q c` of every
call with no key) give the same run.  `runLCS2_congr` (`EnvOn`, `sof` at every argument) is its
instance. -/
theorem runLCS2_congr_sof [HoonMapKeys Map] {env env' : CallEnv} (snd snd' : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm), EnvOn false env { env' with sof := env.sof } nm → SndOn snd snd' nm → ∀ (sup : Option Nomm),
      SofOn env.sof env'.sof sup nm →
      (runLCS2 env snd sup nm : CGoalL S → List Nat → CMS Map (NextL S)) = runLCS2 env' snd' sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => env2 ihp ihq p q
  | n3 p ihp => env1 ihp p
  | n4 p ihp => env1 ihp p
  | n5 p q ihp ihq => env2 ihp ihq p q
  | n7 p q ihp ihq =>
    intro h hs sup hf
    have ep := ihp (sub% h) (subs% hs) sup (sofs% hf); have eq := ihq (sub% h) (subs% hs) (some p) (sofs% hf)
    funext goal region; env_case
  | n10 a v q ihv ihq => env2 ihv ihq v q
  | n11s tag q body ihq => env1 ihq q
  | n11d tag hn q body ihh ihq => env2 ihh ihq hn q
  | n12 p q ihp ihq => env2 ihp ihq p q
  | n6 p q r ihp ihq ihr =>
    intro h hs sup hf
    have ep := ihp (sub% h) (subs% hs) sup (sofs% hf); have eq := ihq (sub% h) (subs% hs) sup (sofs% hf)
    have er := ihr (sub% h) (subs% hs) sup (sofs% hf)
    have cp := EnvOnC.hinted (nm := p) (subc% h)
    have hu : unsoundQR snd q r = unsoundQR snd' q r := funext fun n => by
      simp only [unsoundQR, snd% hs q, snd% hs r]
    have s6 := fun rp rq rr => sixNextLCS_congr (S := S) (Map := Map) cp rp rq rr q r hu
    funext goal region; env_case
  | n2 p q info ihp ihq =>
    intro h hs sup hf
    have ep := ihp (sub% h) (subs% hs) sup (sofs% hf); have eq := ihq (sub% h) (subs% hs) sup (sofs% hf)
    funext goal region
    simp only [runLCS2, ep, eq]
    rw [callLS_congr (fun b k e => h.1 (b, k) (by simp [callInfos, e])) (EnvOnC.hinted (nm := p) (subc% h)) _ _ sup
      goal region]
    exact callLS_sof (fun c e nd => hf (made p sup, p, q, c) (by subst e; simp [sofArgs]) nd) _ _ goal region
  | mean p b q body k ihp ihq =>
    intro h hs sup hf
    have ep := ihp (sub% h) (subs% hs) sup (sofs% hf); have eq := ihq (sub% h) (subs% hs) sup (sofs% hf)
    have sp := snd% hs p; have sq := snd% hs q
    have mk : meanKonst env b k = meanKonst env' b k := by
      rcases k with _ | n
      · rfl
      · have hp : env.pure b = env'.pure b := h.2.1 b (by simp [meanBells])
        simp only [meanKonst, hp]
    have nb : env.need b = env'.need b := h.2.2 rfl b (by simp [trapBells])
    funext goal region; env_case
  | _ => intro _ _ sup _; funext goal region; simp only [runLCS2, runLC, runLCG, runLCX] <;> rfl

/-- **THE CONGRUENCE of the soft run** (`mono` `|`), under `EnvOn` and `SndOn`: since track I8
`runLCS2` has the hint cases of `+run`, so it reads the purity at the traps of the constant
`%mean`s too; it reads `+sound` at parts of the nomm (track V1).  The instance of
`runLCS2_congr_sof` where `sof` agrees at every argument. -/
theorem runLCS2_congr [HoonMapKeys Map] {env env' : CallEnv} (snd snd' : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm), EnvOn false env env' nm → SndOn snd snd' nm → ∀ (sup : Option Nomm),
      (runLCS2 env snd sup nm : CGoalL S → List Nat → CMS Map (NextL S)) = runLCS2 env' snd' sup nm :=
  fun nm h hs sup => runLCS2_congr_sof snd snd' nm (h.sofSelf env.sof) hs sup (SofOn.of_envOn h sup)

/-! ## The finishers -/

variable [HoonMapKeys Map]

/-- **`+compile-unary` with rings reads the environment at the direct calls of the nomm.** -/
theorem finishLUCMR_congr {env env' : CallEnv} {nm : Nomm} (h : EnvOnC true env env' nm) :
    finishLUCMR (S := S) (Map := Map) env nm = finishLUCMR (S := S) env' nm := by
  unfold finishLUCMR
  rw [runLCMR_congr true nm h]

/-- **The hinted `+compile-unary` through rings** (`finishLUR` of `runLCHR`), the same. -/
theorem finishLUR_congr {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool} {nm : Nomm} (h : EnvOn true env env' nm)
    (hs : SndOn snd snd' nm) :
    finishLUR (S := S) (Map := Map) (runLCHR env snd true Option.none) nm =
      finishLUR (S := S) (runLCHR env' snd' true Option.none) nm := by
  unfold finishLUR
  rw [runLCHR_congr snd snd' true nm h hs]

/-- **The hinted `+compile-unary` with no ring** (`finishLUCH`, the reference of the hinted keys,
there at `env.noRing`, where agreement of the rings is not asked), in the environment and in
`+sound` (`runLCH_congr`). -/
theorem finishLUCH_congr {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool} {nm : Nomm}
    (h : EnvOn true env env' nm) (hs : SndOn snd snd' nm) :
    finishLUCH (S := S) (Map := Map) env snd nm = finishLUCH (S := S) env' snd' nm := by
  unfold finishLUCH
  rw [runLCH_congr snd snd' true nm h hs]

/-- `finPes` reads the rings at the pessimized bell only. -/
theorem finPes_ring_congr {ring ring' : Bell → Option Noun} (pes : Option (Bell × NeedOrd))
    (hp : ∀ x ∈ pes, ring x.1 = ring' x.1) : finPes (Map := Map) ring pes = finPes ring' pes := by
  funext ned o g
  rcases pes with _ | ⟨b, np⟩
  · rfl
  · simp only [finPes, hp (b, np) rfl]

/-- **The n-ary finish**, the same; at a pessimized finish (`pes`) it also reads the ring of the
bell itself (`finPes`: the jump of `+coerce-soft` to the bell's own subject version). -/
theorem finishLFCR_congr {env env' : CallEnv} {nm : Nomm} (h : EnvOnC false env env' nm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) (pes : Option (Bell × NeedOrd))
    (hp : ∀ x ∈ pes, env.ring x.1 = env'.ring x.1) :
    finishLFCR (S := S) (Map := Map) env nm ord less bake pes = finishLFCR (S := S) env' nm ord less bake pes := by
  unfold finishLFCR runLCR
  rw [runLCMR_congr false nm h, finPes_ring_congr pes hp]

/-- **The final pass with soft calls**, the same, in the environment and in `+sound`; since track
L3 with `sof` compared only where the run reads it (`runLCS2_congr_sof` at `sup := ~`): the
environments agree but for `sof` as `EnvOn` asks (`h`), and their tests at `sofArgs ~ nm` (`hf`).
Under `EnvOn false env env' nm` the two are `h.sofSelf env.sof` and `SofOn.of_envOn h ~`. -/
theorem finishLFCS2_congr {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool} (tapS : Map SoftCall → List (Nat × SoftCall))
    {nm : Nomm} (h : EnvOn false env { env' with sof := env.sof } nm) (hf : SofOn env.sof env'.sof Option.none nm)
    (hs : SndOn snd snd' nm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) (hp : ∀ x ∈ pes, env.ring x.1 = env'.ring x.1) :
    finishLFCS2 (S := S) (Map := Map) env snd tapS nm ord less bake pes =
      finishLFCS2 (S := S) env' snd' tapS nm ord less bake pes := by
  unfold finishLFCS2
  rw [runLCS2_congr_sof snd snd' nm h hs Option.none hf, finPes_ring_congr pes hp]

/-- **Two environments agree where the final pass on `nm` reads them** (track L3, the agreement the
fields `fix` and `loop.fdata` of `LinkedLeft` ask): as `EnvOn false` asks but for the test `sof`
(`env`'s own test on both sides), the tests at the arguments the soft run passes (`SofOn` at
`sofArgs ~ nm`), and the ring at the bell `b` when the finish is pessimized (`finPes`). -/
def FinOn (env env' : CallEnv) (nm : Nomm) (b : Bell) (pes : Option NeedOrd) : Prop :=
  EnvOn false env { env' with sof := env.sof } nm ∧ SofOn env.sof env'.sof Option.none nm ∧
    (pes ≠ Option.none → env.ring b = env'.ring b)

/-- `EnvOn false` and the rings at the bell give `FinOn`. -/
theorem FinOn.of_envOn {env env' : CallEnv} {nm : Nomm} {b : Bell} {pes : Option NeedOrd}
    (h : EnvOn false env env' nm) (hr : pes ≠ Option.none → env.ring b = env'.ring b) : FinOn env env' nm b pes :=
  ⟨h.sofSelf env.sof, SofOn.of_envOn h Option.none, hr⟩

/-- **The final pass is the same at two environments that agree where it reads them.** -/
theorem FinOn.finish {env env' : CallEnv} {nm : Nomm} {b : Bell} {pes : Option NeedOrd} (h : FinOn env env' nm b pes)
    (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall)) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) :
    finishLFCS2 (S := S) (Map := Map) env snd tapS nm ord less bake (pes.map fun np => (b, np)) =
      finishLFCS2 (S := S) env' snd tapS nm ord less bake (pes.map fun np => (b, np)) := by
  refine finishLFCS2_congr tapS h.1 h.2.1 (SndOn.refl snd nm) ord less bake _ fun x hx => ?_
  cases pes with
  | none => cases hx
  | some np =>
    obtain rfl : (b, np) = x := Option.some.inj hx
    exact h.2.2 (Option.some_ne_none np)

end Comp
end SkaModel
end Formalization
