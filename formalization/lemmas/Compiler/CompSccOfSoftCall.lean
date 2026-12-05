import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompSofValue
import lemmas.Compiler.CompSccOfSoftOneRunSoft
import lemmas.Ska.SoftRunRes
import lemmas.Ska.SoftShape
import lemmas.Ska.ScanNomm
import lemmas.Compiler.CompSccOfSoftMem

/-! # `OneRunS` at a one-bell callee WITH a direct call (track K25, LEDGER 10 row 7)

`oneRunS_of_step` (`CompSccOfSoftOneRun.lean`, K21) takes the per-call step at `mono` `|` as a
hypothesis.  Here the step is a theorem, from STATIC facts of the call and the induction
hypothesis of the height induction (`CCBelowD`, which `OneCalleeS` passes since K21's aim 4):

* `OneCallOk`: the static facts of a direct callee `c` of the one-bell callee `b` (K21's 5.3): its
  code entry, no hot driver for its ring, `c` in the domain of the table and BELOW `b`, and the
  callee's own environment `envb` reading at `c` what the callers' `env` reads.
* `SofAtTest .. v`: at a direct call with no memo key, the model's `sof` is `v` AND is the test
  (`SofIsTest`, K22): at `false` they make the pill's push of `sof` return `|` (`sof_off_ana`), at
  `true` `&` (`sofRetS_of_test`).
* (K28, K30) **`softChainOk2_of_shape`**: the soft class `SoftChainOk2` from the shape `softForm kp`
  of the nomm and a static fact per soft call; `softChain_static`: its instance with kept `%11` cell
  tags.  `SoftCallStat`, **`softCallOk_one`**, **`oneRunS_of_soft`** (K32: at the shape
  `softForm true true`, through `softChain_static`): `OneRunS` at a callee of the soft class with NO
  model-only hypothesis; `OneStat`: the static facts of either class, the premise of
  `oneRunS_of_calls` and `oneCalleeS_of_calls`.
* **`callOkTNG_one`**: `CallOkTNG` of one direct call at the rest predicate `EMD` of the one-bell
  loop: `callOkTNG_of_IP` (`CompSccOfAnyK.lean`) with the nested compile from `CCBelowD`.
* **`oneRunS_of_calls`**: `OneRunS` from `InlGateSt`, `CodeAna`, the class `HintOkM` and those
  facts, at every `(P, Pf)` above the bell and under `CCBelowD`.
* **`oneCalleeS_of_calls`**: the disjunct `OneCalleeS` of the table from the model's facts of the
  compile (at `+sound` `sfSnd CODE`) and the static facts: its last conjunct is no hypothesis.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp SkaModel.SccLoop SkaModel.Glue

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The static facts of a direct callee `c` of a member run** of the loop on the SCC `S` (of
height `h`, at the loop state `st`; K21's 5.3 for the one-bell loop, where `S` is `[b ~ ~]`, `h` the
height of `b` and `st` the empty state): the code entry with the flag `envb` reads, a ring (if any)
with no hot driver, and ONE OF TWO CASES:
* `c` is in the domain `D` of the table and of height BELOW `h` (so `c` is no member and not in
  progress), and the run's environment `envb` reads at `c` the need and the sure need the callers'
  `env` reads;
* (track K36; until then the record had the first case only, so no call of a member) `c` is a
  MEMBER of `S`, and `envb` reads at `c` the two views of the loop state: the need of `map-local`
  or `[%none ~]`, the entry of `sure.cache` or `[%none ~]` (what `envDoneS2` reads at a member by
  definition: `envDoneS2_mem`). -/
def OneCallOk (env envb : CallEnv) (CODE JH : Noun) (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (S : Noun)
    (st : St Noun NeedOrd) (c : Bell) : Prop :=
  CodePure CODE envb c ∧ envb.cod c = some (envb.pure c) ∧
    (∀ u, envb.ring c = some u → getF mugF u JH = some (A 0)) ∧
    ((D c ∧ ht c.toNoun < h ∧ envb.need c = env.need c ∧ envb.sure c = env.sure c) ∨
      (c.toNoun ∈ tapList S ∧ envb.need c = some ((st.ml c.toNoun).getD NeedOrd.none) ∧
        envb.sure c = (st.sure c.toNoun).getD NeedOrd.none))

/-- **`sof` has the value `v` and is the test, at one direct call**: with no memo key, at the
callee's need, the model's `sof` is `v` and is `sofTest` (`SofIsTest`: `CallEnv.sof` is a free
function, K22's 5.1).  At `v = false` (no soft event; K25's `SofOffTest`)
`HintAll (SofAtTest env CODE false) ..` is `HintNoSoft` with `SofIsTest` at every call; at
`v = true` it is the soft call (K28). -/
def SofAtTest (env : CallEnv) (CODE : Noun) (v : Bool) (ms : Option Nomm) (p q : Nomm) (c : Bell)
    (k : Option Noun) : Prop :=
  k = Option.none → ∀ nb, env.need c = some nb →
    env.sof (made p ms) p q c nb = v ∧ SofIsTest env CODE ms p q c nb

/-- The flag of a code entry (`codeOf`) from `CodePure`. -/
theorem codeOf_of_pure {CODE : Noun} {env : CallEnv} {b : Bell} (h : CodePure CODE env b) :
    codeOf CODE b = some (env.pure b) := by
  obtain ⟨V, hg, hs⟩ := h
  unfold codeOf
  rw [hg]
  simp only [hs, Option.bind]
  cases env.pure b <;> rfl

/-- A bell that is not `b` is not in the one-bell set of `b`. -/
theorem hasInF_setOne_ne {k b : Noun} (h : k ≠ b) : hasInF mugF k (setOne b) = some false := by
  simp [setOne, hasInF, h]

/-- **The facts of the one-bell loop on `b` that a member run asks of its SCC** (the instance
`S := [b ~ ~]` of the hypotheses `hS`, `hbell`, `hset` of `callOkTNG_one` / `softCallOk_one`). -/
theorem setOne_loop (b : Bell) (ht : Noun → Nat) :
    (∀ k ∈ tapList (setOne b.toNoun), ht k = ht b.toNoun) ∧
      (∀ k ∈ tapList (setOne b.toNoun), ∃ b' : Bell, b'.toNoun = k) ∧
      ∀ k, hasInF mugF k (setOne b.toNoun) = some (decide (k ∈ tapList (setOne b.toNoun))) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk]
  · rw [tapList_setOne] at hk; exact ⟨b, (List.mem_singleton.1 hk).symm⟩
  · rw [tapList_setOne]
    by_cases e : k = b.toNoun
    · subst e; simp [setOne, hasInF]
    · simp [setOne, hasInF, e]

/-- **What a call of a member run of the loop on `S` (height `h`) to a callee `c` below it gets
from the height induction**, for the direct call (`callOkTNG_one`) and the soft call
(`softCallOk_one`) alike: `c` is no member, `c` is not in progress, and the nested compile of `c` is
the induction hypothesis `CCBelowD` at the bells in progress of the member run (`above_memS`), at
every need `env` reads at `c`.  Track K36: at any SCC `S` (it was the one-bell loop `[b ~ ~]`). -/
theorem oneCall_facts {env : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun} {c : Bell} {P Pf : Noun → Prop} (st : St Noun NeedOrd)
    (ML B : Noun) (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hD : D c) (hlt : ht c.toNoun < h) :
    c.toNoun ∉ tapList S ∧ ¬ PfS Pf S c.toNoun ∧
      ∀ nb, env.need c = some nb →
        CalleeCompiledP env (RKD SC0 MO0 inl (PfS Pf S)) (PeS P S st)
          (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B) c nb := by
  have hcS : c.toNoun ∉ tapList S := fun hm => by have := hS _ hm; omega
  refine ⟨hcS, ?_, fun nb hnb => hIH c _ _ _ nb hD hlt (above_memS hab hS hlt) (ctxK_memD _ _ _ _ _ _ _ _) hnb⟩
  rintro (h' | h')
  · exact Nat.lt_asymm hlt (hab.2 _ h')
  · exact hcS h'

/-- No member of an SCC of height `h` is in progress above it. -/
theorem notP_of_above {ht : Noun → Nat} {h : Nat} {P Pf : Noun → Prop} {S : Noun} (hab : Above ht h P Pf)
    (hS : ∀ k ∈ tapList S, ht k = h) : ∀ k ∈ tapList S, ¬ P k :=
  fun k hk hp => by have := hab.2 k (hab.1 k hp); have := hS k hk; omega

/-- **The per-call step at `mono` `|` of a member run** (`hstep` of `oneRunS_of_step`):
`CallOkTNG` of one direct call `[%2 p q [~ c k]]` at the rest predicate `EMD` of the loop on `S`
(any loop state `st` with `MlExact` of its `ml`, any start `xs`), through the callee's ring.  A
callee BELOW the SCC: `callOkTNG_of_IP` at `envR := envb`, `envA := env`, `Pe := PeS P S st`,
`Pf := PfS Pf S`; the nested compile of `c` is the induction hypothesis `CCBelowD` at the bells in
progress of the member run (`above_memS`).  A callee that is a MEMBER (track K36): it is read
(`callOkTNG_of_read`: `needRead_member`, `sureNoun_mem`), nothing is compiled.  In both the push of
`sof` returns `|` by `sof_off_ana` from `SofAtTest .. false`.  The one-bell loop is the instance
`S := [b ~ ~]`, `ML := ~` (`setOne_loop`, `mlExact_none`). -/
theorem callOkTNG_one {env envb : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S ML B : Noun} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hana : CodeAna CODE) (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hset : ∀ k, hasInF mugF k S = some (decide (k ∈ tapList S))) (hml : MlExact st.ml ML)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {ms : Option Nomm} {p q : Nomm} {c : Bell} {k : Option Noun}
    (hro : RinOk (envb.ring c)) (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hok : OneCallOk env envb CODE JH ht D h S st c)
    (hkn : (∀ u v, k ≠ some (C u v)) → ∃ nb, envb.need c = some nb)
    (hcp : CallCode CODE envb p) (hcq : CallCode CODE envb q) (hsf : ∀ nb, SoundFarRet (made p ms) nb CODE)
    (hso : SofAtTest envb CODE false ms p q c k) :
    CallOkTNG envb CODE (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B)
      (EMD env SC0 MO0 inl P Pf S st xs) (ExtE (EMD env SC0 MO0 inl P Pf S st xs)) ms p q c k := by
  obtain ⟨hcd, hc, hhot, hcase⟩ := hok
  have hPS := notP_of_above hab hS
  obtain ⟨nb, hnb⟩ : ∃ nb, memoNeed k (envb.need c) = some nb := by
    by_cases hkc : ∃ u v, k = some (C u v)
    · obtain ⟨u, v, rfl⟩ := hkc; exact ⟨_, rfl⟩
    · have hk' : ∀ u v, k ≠ some (C u v) := fun u v e => hkc ⟨u, v, e⟩
      obtain ⟨nb, h⟩ := hkn hk'
      exact ⟨nb, by rw [memoNeed_cne hk', h]⟩
  have hro' : RinOkN (envb.ring c) := by
    cases h : envb.ring c with
    | none => trivial
    | some u => rw [h] at hro; exact hro
  have hra : RinAt (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B) c (envb.ring c) :=
    ⟨COLE, JH, slot6846_memD hcs, by simp [memDCtx, nock_exec], hcole, hhot⟩
  have hcd' := hcd
  obtain ⟨V, hg, -⟩ := hcd'
  have hsof : k = Option.none → ∀ (x : GenRest) (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun),
      nock (C (envb.sure c).toNoun (C SV (C SN (C nb.toNoun (C (unitNoun id (envb.ring c)) (C PV (crSubj (A 1)
        (crdN p q c) goalN regionN (unitNoun Nomm.toNoun ms)
        (compCore g x (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B))))))))) crDKc6 = some (A 1) :=
    fun e x g SV SN PV goalN regionN => by
      subst e
      exact sof_off_ana rfl (by simp [memDCtx, nock_exec]) hana envb ms p q c nb x _ (key := Option.none) hg hcp hcq
        (hsf nb) (fun _ => ⟨(hso rfl nb hnb).2, (hso rfl nb hnb).1⟩) g SV SN PV goalN regionN
  rcases hcase with ⟨hD, hlt, hne, hsu⟩ | ⟨hmem, hne, hsu⟩
  · obtain ⟨hcS, hnpf, hcc⟩ := oneCall_facts st ML B hab hS hIH hD hlt
    exact (callOkTNG_of_IP (envA := env) (Pe := PeS P S st) (Pf := PfS Pf S)
      (R := RKD SC0 MO0 inl (PfS Pf S)) rfl hcd hc hro' hra hnb
      (fun e => by subst e; exact (hso rfl nb hnb).1) hsof
      (SCC := S) (by simp [memDCtx, nock_exec]) (by rw [hset]; simp [hcS]) (fun _ => ⟨hne, hsu⟩) (fun x h => h.1)
      (fun x h => h.2.1)
      (fun x h => h.2.1.1.2)
      (fun k hk => hk.elim (fun h => Or.inl (hab.1 k h)) (fun h => Or.inr h.1))
      (fun x x' h he hA hR => eMD_step hPS hbell h he hA hR)
      (fun hk' => hcc nb (by rw [← hne]; rwa [memoNeed_cne hk'] at hnb))
      (fun _ => hnpf)).1
  · refine callOkTNG_of_read rfl (fun x => ⟨ext_refl x, id⟩) hcd hc hro' hra hnb
      (fun e => by subst e; exact (hso rfl nb hnb).1) hsof fun x hE => ⟨fun hk' => ?_, sureNoun_mem hsu hmem hE.2.2.2⟩
    have hnb' := hnb
    rw [memoNeed_cne hk', hne] at hnb'
    obtain rfl := Option.some.inj hnb'
    exact needRead_member hml (by rw [hset]; simp [hmem]) x

/-! ## The soft class from static facts (track K28) -/

/-- **The clause of the soft class at the direct call**, from `SoftCallOk` and the callee's code
flag.  Since track K27 the class holds no model-only part there (`res_softTail2` is used inside
`comp_run_softChain2`).  Track K38: at either flag, and with the code flag (the clause was
`dn = true ∨ env.cod b = some (env.pure b)`, this lemma its first disjunct; it is the code flag
now, because a call may be the test of a `%6`, where `+past-fork` reads it). -/
theorem softChain_call {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} {msup : Option Nomm} {p q : Nomm} {b : Bell} {key : Option Noun}
    {dn : Bool} (hok : SoftCallOk env cod ctx E msup p q b key Y) (hc : env.cod b = some (env.pure b))
    (hp : SoftChainOk2 env snd cod ctx E Y false msup p) (hq : SoftChainOk2 env snd cod ctx E Y false msup q) :
    SoftChainOk2 env snd cod ctx E Y dn msup (Nomm.n2 p q (some (b, key))) := by
  simp only [SoftChainOk2]
  exact ⟨hok, hc, hp, hq⟩

/-- **The clause of the soft class at a `%1`**: its model-only part (`MedeKeepS k`) is the theorem
`medeKeepS_all`.  (The alternative is the clause without it.) -/
theorem softChain_n1 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} {dn : Bool} {msup : Option Nomm} {k : Noun} :
    SoftChainOk2 env snd cod ctx E Y dn msup (Nomm.n1 k) := by
  first
    | exact Or.inr (medeKeepS_all k)
    | exact trivial

/-- **The callees on the product path of a nomm are direct calls of it** (track K30; track K38:
of ANY nomm, it was of a nomm of the soft shape, whose parts had no call): what the per-call fact
`Q` gives of a callee holds at every bell `+sound-far` looks up.  This stands where
`softShape_sf` said "no callee on the product path at the flag `false`". -/
theorem softChain_bells {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop} {M : Bell → Option Noun → Prop}
    {P : Bell → Prop} (hP : ∀ ms p q b k, Q ms p q b k → P b) :
    ∀ (n : Nomm) (ms : Option Nomm), HintAll Q M ms n → ∀ b ∈ sfBells n, P b
  | Nomm.n2 p q (some (c, k)), ms, hq, b, hb => by
    simp only [sfBells, List.mem_singleton] at hb
    subst hb
    exact hP _ _ _ _ _ hq.1
  | Nomm.n2 p q Option.none, ms, hq, b, hb => by cases hb
  | Nomm.n7 p q, ms, hq, b, hb => softChain_bells hP q (some p) hq.2 b hb
  | Nomm.n11s tag q _, ms, hq, b, hb => softChain_bells hP q ms hq b hb
  | Nomm.n11d tag hh q _, ms, hq, b, hb => softChain_bells hP q ms hq.2 b hb
  | Nomm.mean p t q _ k, ms, hq, b, hb => softChain_bells hP q ms hq.2.2 b hb
  | Nomm.n6 p q r, ms, hq, b, hb => by
    simp only [sfBells, List.mem_append] at hb
    rcases hb with hb | hb
    · exact softChain_bells hP q ms hq.2.1 b hb
    · exact softChain_bells hP r ms hq.2.2 b hb
  | Nomm.cons p q, ms, hq, b, hb => by
    simp only [sfBells, List.mem_append] at hb
    rcases hb with hb | hb
    · exact softChain_bells hP p ms hq.1 b hb
    · exact softChain_bells hP q ms hq.2 b hb
  | Nomm.n10 a v q, ms, hq, b, hb => by
    simp only [sfBells, List.mem_append] at hb
    rcases hb with hb | hb
    · exact softChain_bells hP v ms hq.1 b hb
    · exact softChain_bells hP q ms hq.2 b hb
  | Nomm.n0 _, _, _, b, hb => by cases hb
  | Nomm.n1 _, _, _, b, hb => by cases hb
  | Nomm.n3 _, _, _, b, hb => by cases hb
  | Nomm.n4 _, _, _, b, hb => by cases hb
  | Nomm.n5 _ _, _, _, b, hb => by cases hb
  | Nomm.n12 _ _, _, _, b, hb => by cases hb

/-- **What a direct call asks of the `sup` its run gets** (track K38), for the push of `sof` to
return on `(made [%0 1] sup)`: no `%10` at axis `0` on the product path of the subject of the `%7`
above, and `P` (a code entry) at each callee there.  Until K38 it was "`sup` is of the shape at the
flag `false`", which then had no callee. -/
def SupOk (P : Bell → Prop) (ms : Option Nomm) : Prop :=
  ∀ s, ms = some s → SfNoAx0 s ∧ ∀ b ∈ sfBells s, P b

/-- **The recursion of `softChainOk2_of_shape`** (track K30).  One case per clause of the class.
Track K38: ONE flag, the class's `dn` (the shape's flag is the class's since the call does not read
it: beneath a kept hint both are `false`); the direct call is a member at either flag, with the
code entry `hK` at EVERY call (it was asked at `kp = true` only, where a call could stand under
`%next`); and the `sup` of a call is `SupOk P`, where `P` is what the per-call fact gives of a
callee (`hP`): the subject of a `%7` may hold calls. -/
theorem softChain_form {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop}
    {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop} {M : Bell → Option Noun → Prop} {P : Bell → Prop}
    {kp : Bool} (hP : ∀ ms p q b k, Q ms p q b k → P b)
    (hQ : ∀ ms p q c k, SupOk P ms → SfNoAx0 p → (∀ b ∈ sfBells p, P b) → CallCode cod env p → CallCode cod env q →
      Q ms p q c k → SoftCallOk env cod ctx E ms p q c k Y)
    (hK : ∀ ms p q c k, Q ms p q c k → env.cod c = some (env.pure c))
    (hS : kp = true → ∀ ms c q, softForm kp c q = true → HintAll Q M ms q → SoundAt ctx snd q)
    (hM : ∀ b k, M b k → SoftMeanOk env cod ctx E Y b k)
    (hN : ∀ p, snd p NeedOrd.none = true) :
    ∀ (n : Nomm) (dn : Bool) (msup : Option Nomm), SupOk P msup →
      softForm kp dn n = true → HintAll Q M msup n → SoftChainOk2 env snd cod ctx E Y dn msup n
  | Nomm.n2 p q info, dn, msup, hs, h, hq => by
    obtain ⟨h1, h2⟩ := softShape_n2 h
    rcases info with _ | ⟨b, k⟩
    · simp only [SoftChainOk2]
      exact And.intro (softChain_form hP hQ hK hS hM hN p false msup hs h1 hq.1)
        (softChain_form hP hQ hK hS hM hN q false msup hs h2 hq.2)
    · -- track K50: the direct call at any `p`, `q`; track K52: at ANY memo key (a cell too), one case
      have hp := softChain_form hP hQ hK hS hM hN p false msup hs h1 hq.2.1
      have hq' := softChain_form hP hQ hK hS hM hN q false msup hs h2 hq.2.2
      exact softChain_call (hQ msup p q b k hs (softShape_sf kp false p h1)
        (softChain_bells hP p msup hq.2.1) (callCode_softChain p false msup hp) (callCode_softChain q false msup hq')
        hq.1) (hK _ _ _ _ _ hq.1) hp hq'
  | Nomm.n7 p q, dn, msup, hs, h, hq => by
    simp only [softForm, Bool.and_eq_true] at h
    exact And.intro (softChain_form hP hQ hK hS hM hN q dn (some p)
        (fun s e => by cases e; exact ⟨softShape_sf kp false _ h.2, softChain_bells hP _ msup hq.1⟩) h.1 hq.2)
      (softChain_form hP hQ hK hS hM hN p false msup hs h.2 hq.1)
  | Nomm.n11s tag q _, dn, msup, hs, h, hq => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact Or.inl (And.intro h.1 (softChain_form hP hQ hK hS hM hN q dn msup hs h.2 hq))
    · -- K51: the kept atom tag: `q` runs under a `%next` goal, at the flag `false`, with `+sound` (`hS`)
      have hk : kp = true := h.1.1
      exact Or.inr (And.intro h.1.2 (And.intro (hS hk msup false q h.2 hq)
        (softChain_form hP hQ hK hS hM hN q false msup hs h.2 hq)))
  | Nomm.n11d tag hh q _, dn, msup, hs, h, hq => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · -- K43: the clue of a dropped hint is `safe-nomm` or of the shape at the flag `false`
      exact Or.inl (And.intro h.1.1 (And.intro
        (h.1.2.elim Or.inl fun hf => Or.inr (softChain_form hP hQ hK hS hM hN hh false msup hs hf hq.1))
        (softChain_form hP hQ hK hS hM hN q dn msup hs h.2 hq.2)))
    · -- the kept tag: `q` and the clue run under `%next` goals, at the flag `false`
      have hk : kp = true := h.1.1.1
      exact Or.inr (And.intro h.1.1.2 (And.intro (hS hk msup false q h.1.2 hq.2)
        (And.intro (softChain_form hP hQ hK hS hM hN q false msup hs h.1.2 hq.2)
          (softChain_form hP hQ hK hS hM hN hh false msup hs h.2 hq.1))))
  | Nomm.n6 p q r, dn, msup, hs, h, hq => by
    -- K37: `%6` of the shape at the flag `true`: not under `%next`; K43: at the flag `false` where `kp`
    -- holds, with `+sound` on the two branches (`hS`); the three parts at the flag of the whole
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true] at h
    exact And.intro
      (h.1.1.1.elim Or.inl fun hk => Or.inr (And.intro (hS hk msup dn q h.1.2 hq.2.1) (hS hk msup dn r h.2 hq.2.2)))
      (And.intro (softChain_form hP hQ hK hS hM hN p dn msup hs h.1.1.2 hq.1) (And.intro
      (softChain_form hP hQ hK hS hM hN q dn msup hs h.1.2 hq.2.1)
      (softChain_form hP hQ hK hS hM hN r dn msup hs h.2 hq.2.2)))
  | Nomm.cons p q, dn, msup, hs, h, hq => by
    simp only [softForm, Bool.and_eq_true] at h
    exact And.intro (softChain_form hP hQ hK hS hM hN p false msup hs h.1 hq.1)
      (softChain_form hP hQ hK hS hM hN q false msup hs h.2 hq.2)
  | Nomm.n10 a v q, dn, msup, hs, h, hq => by
    simp only [softForm, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact And.intro h.1.1 (And.intro (softChain_form hP hQ hK hS hM hN v false msup hs h.1.2 hq.1)
      (softChain_form hP hQ hK hS hM hN q false msup hs h.2 hq.2))
  | Nomm.n0 _, _, _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _, _, _ => softChain_n1
  | Nomm.n3 p, dn, msup, hs, h, hq => by
    -- K39, K41: `%3` of the shape stands at either flag, its part at `false`
    simp only [softForm] at h
    exact softChain_form hP hQ hK hS hM hN p false msup hs h hq
  | Nomm.n4 p, dn, msup, hs, h, hq => by
    -- K40: `%4` of the shape stands at either flag (under `%next` `+collapse-lazy-atom` at the soft map)
    simp only [softForm] at h
    exact softChain_form hP hQ hK hS hM hN p false msup hs h hq
  | Nomm.n5 p q, dn, msup, hs, h, hq => by
    -- K38, K41: `%5` of the shape stands at either flag, its parts at `false`
    simp only [softForm, Bool.and_eq_true] at h
    exact And.intro (softChain_form hP hQ hK hS hM hN p false msup hs h.1 hq.1)
      (softChain_form hP hQ hK hS hM hN q false msup hs h.2 hq.2)
  | Nomm.n12 p q, dn, msup, hs, h, hq => by
    -- K51: `%12` of the shape stands at either flag, its parts at `false`
    simp only [softForm, Bool.and_eq_true] at h
    exact And.intro (softChain_form hP hQ hK hS hM hN p false msup hs h.1 hq.1)
      (softChain_form hP hQ hK hS hM hN q false msup hs h.2 hq.2)
  | Nomm.mean p b q _ k, dn, msup, hs, h, hq => by
    -- K44, K46: `%mean`, constant or not: `SoftMeanOk` at the trap's bell from `M`, `+sound` on the trap and
    -- the formula from `kp`, the two parts at the flag `false`
    simp only [softForm, Bool.and_eq_true] at h
    have hk : kp = true := h.1.1
    exact And.intro (hM b k hq.1) (And.intro (fun _ => hN p) (And.intro (hS hk msup false q h.2 hq.2.2)
      (And.intro (hS hk msup false p h.1.2 hq.2.1)
        (And.intro (softChain_form hP hQ hK hS hM hN p false msup hs h.1.2 hq.2.1)
          (softChain_form hP hQ hK hS hM hN q false msup hs h.2 hq.2.2)))))

/-- **The soft class from the shape of the nomm and a static fact per direct call** (K28): on a nomm
of the shape `softForm kp dn n` (`Ska/SoftShape.lean`, the function the corpus check evaluates;
`softShape` is its instance at `kp = false`), the class `SoftChainOk2 .. dn msup n` holds where each
direct call `[%2 [%0 1] [%1 f] [~ c ~]]`, soft or not, meets `SoftCallOk` at the `sup` its run gets;
that is asked through the per-call recursion `HintAll Q` (`hQ`: the fact `Q` of a call gives its
`SoftCallOk`, where `sup` is nothing or the subject of a `%7`, `SupOk P`).  Two more static facts:
`hK`, the code entry of the callee of a call holds the flag the model reads
(`env.cod c = some (env.pure c)`: the clause of the class for a call under another goal than
`%done`, where since K31 a PURE callee's call is dropped and is in the class; track K38: asked at
either `kp`, since a call may stand in a part with no kept hint above), and `hS`, `+sound` on the
formula under a kept hint is `snd` (`SoundAt`; vacuous at `kp = false`).  It is `softChain_form`. -/
theorem softChainOk2_of_shape {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop}
    {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop} {M : Bell → Option Noun → Prop} {P : Bell → Prop}
    {kp : Bool} (hP : ∀ ms p q b k, Q ms p q b k → P b)
    (hQ : ∀ ms p q c k, SupOk P ms → SfNoAx0 p → (∀ b ∈ sfBells p, P b) → CallCode cod env p → CallCode cod env q →
      Q ms p q c k → SoftCallOk env cod ctx E ms p q c k Y)
    (n : Nomm) (dn : Bool) (msup : Option Nomm) (hs : SupOk P msup)
    (h : softForm kp dn n = true) (hq : HintAll Q M msup n)
    (hK : ∀ ms p q c k, Q ms p q c k → env.cod c = some (env.pure c))
    (hS : kp = true → ∀ ms c q, softForm kp c q = true → HintAll Q M ms q → SoundAt ctx snd q)
    (hM : ∀ b k, M b k → SoftMeanOk env cod ctx E Y b k)
    (hN : ∀ p, snd p NeedOrd.none = true) :
    SoftChainOk2 env snd cod ctx E Y dn msup n :=
  softChain_form hP hQ hK hS hM hN n dn msup hs h hq

/-- A `%mean` whose `+mean-konst` is a constant has a constant. -/
theorem meanKonst_konst {env : CallEnv} {b : Bell} {k : Option Noun} (h : (meanKonst env b k).isSome = true) :
    k.isSome = true := by
  cases k with
  | none => simp [meanKonst] at h
  | some n => rfl

/-- **A fact `R` of the trap bell of every constant `%mean` (`meanBells`) and a fact `T` of the
trap bell of every `%mean` (`trapBells`) go into the predicate `M` of `HintAll`** (track K44; track
K46: `M` may hold at a `%mean` with no constant, so `R` is given where the node has a constant, and
the second list was added; one of the two facts may be `True`).  So the static conjuncts of a class
"`CodePure` at `meanBells`" and "`HintAll Q M`" give the one recursion that `softChain_form` reads.
The new predicate `M'` is anything the three facts give at a node (`hM`). -/
theorem hintAll_meanBells {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    {M M' : Bell → Option Noun → Prop} {R T : Bell → Prop}
    (hM : ∀ c k, M c k → (k.isSome = true → R c) → T c → M' c k) :
    ∀ (n : Nomm) (ms : Option Nomm), (∀ c ∈ meanBells n, R c) → (∀ c ∈ trapBells n, T c) → HintAll Q M ms n →
      HintAll Q M' ms n
  | Nomm.cons p q, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.n2 p q Option.none, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.n2 p q (some (b, k)), ms, hm, ht, h =>
    And.intro h.1 (And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2.2))
  | Nomm.n3 p, ms, hm, ht, h =>
    (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h)
  | Nomm.n4 p, ms, hm, ht, h =>
    (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h)
  | Nomm.n5 p q, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.n6 p q r, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (And.intro (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2.1)
      (hintAll_meanBells hM r ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2.2))
  | Nomm.n7 p q, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q (some p) (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.n10 _ v q, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM v ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.n11s _ q _, ms, hm, ht, h =>
    (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h)
  | Nomm.n11d _ hh q _, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM hh ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.n12 p q, ms, hm, ht, h =>
    And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2)
  | Nomm.mean p b q _ k, ms, hm, ht, h =>
    And.intro (hM b k h.1 (fun hk => hm b (by simp [meanBells, hk])) (ht b (by simp [trapBells])))
      (And.intro (hintAll_meanBells hM p ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2.1)
      (hintAll_meanBells hM q ms (fun c hc => hm c (by simp [meanBells, hc])) (fun c hc => ht c (by simp [trapBells, hc])) h.2.2))
  | Nomm.n0 _, _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _, _ => trivial

/-- **`+sound` on a formula of the soft shape is `sfSnd CODE`, from `CodeAna`** (track K30: the
static fact `hS` of `softChainOk2_of_shape` at `kp = true`, at `snd := sfSnd CODE`): the shape has
no `%10` at axis `0` on the product path (`softShape_sf`), the callees there are the soft calls
(`softChain_bells`), whose code entries the per-call fact gives (`hb`), and the table is closed for
`+sound-far` (`sfTable_code`). -/
theorem softChain_sound {ctx : Noun} (h7 : slot? 7 ctx = some compK) {CODE : Noun} (hcode : slot? 52 ctx = some CODE)
    (hana : CodeAna CODE) {kp c : Bool} {q : Nomm} (hq : softForm kp c q = true)
    (hb : ∀ b ∈ sfBells q, ∃ V, getF mugF b.toNoun CODE = some (C (A 0) V)) :
    SoundAt ctx (sfSnd CODE) q :=
  soundAt_sf h7 hcode (sfClosed_of_table (sfTable_code hana) 3 q (softShape_sf kp c q hq) fun b mem => by
    obtain ⟨V, hg⟩ := hb b mem
    obtain ⟨m, hv, -⟩ := hana b V hg
    exact ⟨m, nommOf_eq hg hv⟩)

/-- **The soft class WITH kept `%11` cell tags from static facts** (track K30: the instance of
`softChainOk2_of_shape` at `kp = true`, `snd := sfSnd cod`, that the 2 compiles of `hs1` need): the
shape `softForm true true n`, per direct call the fact `Q` giving `SoftCallOk` (`hQ`, at a `sup`
whose callees on the product path have code entries), the callee's code entry (`hE`) with the flag
the model reads (`hK`, K35: the call may run under `%next`, where a pure callee is dropped, which
the class holds since K31), and `CodeAna` of the code table (`SoundAt` under each kept hint is then
`softChain_sound`). -/
theorem softChain_static {env : CallEnv} {cod ctx : Noun} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop}
    {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop} {M : Bell → Option Noun → Prop}
    (h7 : slot? 7 ctx = some compK) (hcode : slot? 52 ctx = some cod) (hana : CodeAna cod)
    (hQ : ∀ ms p q c k, SupOk (fun b => ∃ V, getF mugF b.toNoun cod = some (C (A 0) V)) ms → SfNoAx0 p →
      (∀ b ∈ sfBells p, ∃ V, getF mugF b.toNoun cod = some (C (A 0) V)) → CallCode cod env p → CallCode cod env q →
      Q ms p q c k → SoftCallOk env cod ctx E ms p q c k Y)
    (hE : ∀ ms p q c k, Q ms p q c k → ∃ V, getF mugF c.toNoun cod = some (C (A 0) V))
    (hK : ∀ ms p q c k, Q ms p q c k → env.cod c = some (env.pure c))
    (n : Nomm) (msup : Option Nomm) (hs : SupOk (fun b => ∃ V, getF mugF b.toNoun cod = some (C (A 0) V)) msup)
    (h : softForm true true n = true) (hq : HintAll Q M msup n)
    (hM : ∀ b k, M b k → SoftMeanOk env cod ctx E Y b k) :
    SoftChainOk2 env (sfSnd cod) cod ctx E Y true msup n :=
  softChainOk2_of_shape hE hQ n true msup hs h hq hK
    (fun _ ms c q hf ha => softChain_sound h7 hcode hana hf (softChain_bells hE q ms ha)) hM (sfSnd_none cod)

/-- **The static facts of one direct call `[%2 p q [~ c k]]` of a callee of the soft class** (K26's
5.2; the soft twin of what `oneRunS_of_calls` asks of a direct call): `OneCallOk` (the code entry with
its flag, `c` in the table and below `b`, `envb` reading at `c` what `env` reads, a ring (if any) with
no hot driver), a need, and `sof` IS THE TEST (`SofIsTest`).  EXECUTED at the soft call of each of the
22 corpus compiles of the class (`Ska/SccLoopHintCheck.lean`, `softCls`, the columns of `callConj`).
Track K35, two conjuncts are GONE.  (1) The SCC side of F7: `envb.ring c = none`; the callee may be
a registered bell, its ring is `RinOk` by the hypothesis `hring` of `oneRunS_of_soft`, as at a direct
call.  (2) With K31's `hK-weaken.patch`: `envb.pure c = false` (K32, K30's 7.1); since K31 the class
holds the dropped call of a pure callee under `%next`, and asks only `envb.cod c = some (envb.pure c)`,
which is in `OneCallOk`.
Track K36: of a member run of the loop on `S` at the state `st` (`OneCallOk`'s two cases: the callee
below the SCC, or a member of it).
Track K38: THE VALUE OF `sof` IS NOT ASKED (the record asked `SofAtTest envb CODE true ..`: `sof` is
`&` and is the test).  The link of the call holds at either value since K34 (`SoftCallOk` asks the
pill's `sof` to be the model's), so a direct call with `sof` `|` beside a soft call meets the same
record; `SofAtTest envb CODE v ..` at any `v` implies the third conjunct.
Track K50: THE RECORD OF A DIRECT CALL AT ANY `p`, `q` AND AT AN ATOM MEMO KEY (the shape `softForm`
has both).  One conjunct more, the last: THE CALLEE OF A CALL THAT IS NOT `[%2 [%0 1] [%1 f]]` IS NOT
PURE.  It keeps out the one combination the link does not have and nothing executed: the DROPPED
call (a pure callee under `%next` with a none-equivalent need) at other `p`, `q`.  At `[%0 1]`,
`[%1 f]` it asks nothing, with a key or without (the dropped call at a key is linked and executed,
K50).  The need is `envb.need c` at an atom key too (`memoNeed` is the identity off a cell key, and
`softForm` has no cell key); `SofIsTest` is asked with no key only (at a key the push is `|`).
Track K52: K50'S CONJUNCT IS GONE.  The dropped call is linked at any `p`, `q`
(`comp_run_n2_softDrop` over the parts, `linkM_callTail` at the flag `true`), so the record asks
nothing of the purity of a callee: three conjuncts.
Track K53: THE NEED IS THE ONE THE CALL READS, `memoNeed k (envb.need c)` (`b-ned`, lines 3956 to
3960): at a CELL memo key it is `this` whatever the table holds (`+callee-need` is not called
there and the callee may never have been compiled), so the second conjunct asks nothing at a cell
key; off a cell key it is `envb.need c`, as before.  `softCallOk_one` never read the need at a cell
key (K52).  With it the hinted class, which asked a need only where the call reads one
(`hintKeyBells`), implies the soft class: `softStat_of_hinted`. -/
def SoftCallStat (env envb : CallEnv) (CODE JH : Noun) (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (S : Noun)
    (st : St Noun NeedOrd) (ms : Option Nomm) (p q : Nomm) (c : Bell) (k : Option Noun) : Prop :=
  OneCallOk env envb CODE JH ht D h S st c ∧ (∃ nb, memoNeed k (envb.need c) = some nb) ∧
    (k = Option.none → ∀ nb, envb.need c = some nb → SofIsTest envb CODE ms p q c nb)

/-- Membership in the callee lists of a part (`hintBells`, `hintKeyBells`). -/
local macro "hb_sub " hr:ident : term =>
  `(fun c hc => $hr c (by simp [hintBells, hintKeyBells, hc]))

/-- **`HintAll` is monotone in both predicates, and the new per-call fact may use what holds at the
callees** (track K53): a fact `R` of the callee of every direct call (`hintBells`) and a fact `K`
of every callee whose need the call reads (`hintKeyBells`: the callees of the calls that are not
at a cell memo key).  `hintAll_bells` of `Glue/OneStatTab.lean` is its twin over
`Comp.callBells`, with the bells of the parts and no key. -/
theorem hintAll_hintBells {R K : Bell → Prop} {Q Q' : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    {M M' : Bell → Option Noun → Prop}
    (hQ : ∀ ms p q c k, R c → ((∀ a d, k ≠ some (Noun.cell a d)) → K c) → Q ms p q c k → Q' ms p q c k)
    (hM : ∀ c k, M c k → M' c k) :
    ∀ (n : Nomm) (ms : Option Nomm), (∀ c ∈ hintBells n, R c) → (∀ c ∈ hintKeyBells n, K c) →
      HintAll Q M ms n → HintAll Q' M' ms n := by
  intro n
  induction n with
  | n0 _ => intro ms _ _ _; simp [HintAll]
  | n1 _ => intro ms _ _ _; simp [HintAll]
  | n3 p ihp => intro ms hr hk h; simp only [HintAll] at h ⊢; exact ihp ms (hb_sub hr) (hb_sub hk) h
  | n4 p ihp => intro ms hr hk h; simp only [HintAll] at h ⊢; exact ihp ms (hb_sub hr) (hb_sub hk) h
  | n11s _ q _ ihq => intro ms hr hk h; simp only [HintAll] at h ⊢; exact ihq ms (hb_sub hr) (hb_sub hk) h
  | cons p q ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2⟩
  | n5 p q ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2⟩
  | n7 p q ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq (some p) (hb_sub hr) (hb_sub hk) h.2⟩
  | n10 _ p q ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2⟩
  | n11d _ p q _ ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2⟩
  | n12 p q ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2⟩
  | mean p b q _ k ihp ihq =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨hM b k h.1, ihp ms (hb_sub hr) (hb_sub hk) h.2.1, ihq ms (hb_sub hr) (hb_sub hk) h.2.2⟩
  | n6 p q r ihp ihq ihr =>
    intro ms hr hk h; simp only [HintAll] at h ⊢
    exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2.1,
      ihr ms (hb_sub hr) (hb_sub hk) h.2.2⟩
  | n2 p q info ihp ihq =>
    intro ms hr hk h
    rcases info with _ | ⟨c, k⟩
    · simp only [HintAll] at h ⊢
      exact ⟨ihp ms (hb_sub hr) (hb_sub hk) h.1, ihq ms (hb_sub hr) (hb_sub hk) h.2⟩
    · simp only [HintAll] at h ⊢
      refine ⟨hQ ms p q c k (hr c (by simp [hintBells])) (fun hk0 => hk c ?_) h.1,
        ihp ms (hb_sub hr) (hb_sub hk) h.2.1, ihq ms (hb_sub hr) (hb_sub hk) h.2.2⟩
      rcases k with _ | (a | ⟨a, d⟩)
      · simp [hintKeyBells, keyHead]
      · simp [hintKeyBells, keyHead]
      · exact absurd rfl (hk0 a d)

/-- **The per-call facts of the hinted class give those of the soft class** (track K53; K52's 4.1
(c), "the disjunction"): `OneCallOk` at every callee of a direct call, a need where the call reads
one (`hintKeyBells`), and at every keyless direct call `SofAtTest .. false`, at every `%mean` a
constant, give `SoftCallStat` at every direct call and the soft class's fact at every `%mean`.  The
value `|` of `sof` and the constant are simply forgotten; the need at a cell key is `this`
(`memoNeed`). -/
theorem softStat_of_hinted {env envb : CallEnv} {CODE JH : Noun} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {S : Noun} {st : St Noun NeedOrd} {nm : Nomm}
    (hb : ∀ c ∈ hintBells nm, OneCallOk env envb CODE JH ht D h S st c)
    (hk : ∀ c ∈ hintKeyBells nm, ∃ nb, envb.need c = some nb)
    (hns : HintAll (SofAtTest envb CODE false) (fun c k => (meanKonst envb c k).isSome = true) Option.none nm) :
    HintAll (SoftCallStat env envb CODE JH ht D h S st)
      (fun c k => (meanKonst envb c k).isSome = true ∨
        (OneCallOk env envb CODE JH ht D h S st c ∧ ∃ nb, envb.need c = some nb)) Option.none nm :=
  hintAll_hintBells (R := OneCallOk env envb CODE JH ht D h S st) (K := fun c => ∃ nb, envb.need c = some nb)
    (fun ms p q c k hr hkc hq => ⟨hr, by
      rcases k with _ | (a | ⟨a, d⟩)
      · exact hkc (fun _ _ e => by cases e)
      · exact hkc (fun _ _ e => by cases e)
      · exact ⟨NeedOrd.this, rfl⟩, fun hk0 nb hnb => (hq hk0 nb hnb).2⟩)
    (fun c k hm => Or.inl hm) nm Option.none hb hk hns

/-- **The step of `+callee-need` at a callee of a member run, from static facts** (track K46: the
part of `softCallOk_one` that does not read the call, so that the trap's bell of a `%mean` takes it
too, `softMeanOk_one`): `needStep_mem` at the rest predicate `EMDS` of the loop on `S`, its case
from `OneCallOk` (a callee below the SCC: the nested compile is `CCBelowD`, `oneCall_facts`; or a
member: a read). -/
theorem needStep_one {env envb : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S ML B : Noun} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hset : ∀ k, hasInF mugF k S = some (decide (k ∈ tapList S))) (hml : MlExact st.ml ML)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    {c : Bell} {nb : NeedOrd} (hok : OneCallOk env envb CODE JH ht D h S st c) (hnb : envb.need c = some nb) :
    ∀ x, EMDS env SC0 MO0 inl P Pf S st xs x → ∃ x0, ExtSE (EMDS env SC0 MO0 inl P Pf S st xs) x x0 ∧
      x0.soft = x.soft ∧ NeedStep (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B) x c nb x0 ∧ SureNoun envb c x0 := by
  obtain ⟨-, -, -, hcase⟩ := hok
  refine needStep_mem env envb (notP_of_above hab hS) hbell hab.1 hnb ?_ (ctxK_memD _ _ _ _ _ _ _ _).2.2.2
  rcases hcase with ⟨hD, hlt, hne, hsu⟩ | ⟨hmem, hne, hsu⟩
  · obtain ⟨hcS, -, hcc⟩ := oneCall_facts st ML B hab hS hIH hD hlt
    exact Or.inl ⟨by rw [hset]; simp [hcS], fun _ => ⟨hne, hsu⟩, hcc nb (hne ▸ hnb)⟩
  · exact Or.inr ⟨by rw [hset]; simp [hmem], hmem, hml, Option.some.inj (hnb.symm.trans hne), hsu⟩

/-- **`SoftCallOk` of one direct call (soft or not) of a member run, from static facts** (the soft
twin of `callOkTNG_one`): `softCallOk_mem` at the rest predicate `EMDS` of the loop on `S`.  A callee
below the SCC: the nested compile of `c` is the induction hypothesis `CCBelowD` (`oneCall_facts`).
A callee that is a MEMBER (track K36): the second case of `softCallOk_mem`, a read.  The push of
`sof` returns the loobean of the model's `sof` by `sofRetS_test` (track K38: it was `&` by
`sofRetS_of_test`, from `sof` `&` in the record), where `+sound-far` returns on `(made [%0 1] sup)`
because `sup` is nothing or a nomm with no `%10` at axis `0` on its product path whose callees there
have code entries (`SupOk`; track K38: it was "of the shape at the flag `false`", which had no
callee), closed on the table by `CodeAna` (`sfClosed_of_table`), and `less.c` is not `%void` by
`CodeAna`.  Track K35: through the callee's ring (`hro`, and `RinAt` from the `call.cole` entry
`hcole` and `OneCallOk`'s "a ring has no hot driver", as in `callOkTNG_one`).  The one-bell loop is
the instance `S := [b ~ ~]`, `ML := ~`. -/
theorem softCallOk_one {env envb : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S ML B : Noun} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hana : CodeAna CODE) (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hset : ∀ k, hasInF mugF k S = some (decide (k ∈ tapList S))) (hml : MlExact st.ml ML)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {ms : Option Nomm} {p q : Nomm} {c : Bell} {k : Option Noun}
    (hms : SupOk (fun b => ∃ V, getF mugF b.toNoun CODE = some (C (A 0) V)) ms)
    (hp0 : SfNoAx0 p) (hpb : ∀ b ∈ sfBells p, ∃ V, getF mugF b.toNoun CODE = some (C (A 0) V))
    (hcp : CallCode CODE envb p) (hcq : CallCode CODE envb q)
    (hro : RinOk (envb.ring c)) (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : SoftCallStat env envb CODE JH ht D h S st ms p q c k) :
    SoftCallOk envb CODE (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B)
      (EMDS env SC0 MO0 inl P Pf S st xs) ms p q c k
      (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs)) := by
  obtain ⟨⟨hcd, hc, hhot, hcase⟩, ⟨nb, hnb0⟩, hso⟩ := hst
  have hcd' := hcd
  obtain ⟨V, hg, -⟩ := hcd'
  have hless : c.less ≠ Sock.void := by
    obtain ⟨m, -, -, -, h⟩ := hana c V hg
    exact h
  have hcl : ∀ s : Nomm, SfNoAx0 s → (∀ b ∈ sfBells s, ∃ V, getF mugF b.toNoun CODE = some (C (A 0) V)) →
      SfClosed (nommOf CODE) 3 s := fun s h1 h2 =>
    sfClosed_of_table (sfTable_code hana) 3 s h1 fun b mem => by
      obtain ⟨V', hg'⟩ := h2 b mem
      obtain ⟨m, hv, -⟩ := hana b V' hg'
      exact ⟨m, nommOf_eq hg' hv⟩
  -- track K50: `(made p sup)` is `sup`'s nomm at `p = [%0 1]` under a `%7`, else `p` itself
  have hclosed : SfClosed (nommOf CODE) 3 (made p ms) := by
    have hm : made p ms = p ∨ ∃ s, ms = some s ∧ made p ms = s := by
      unfold made
      split
      · exact Or.inr ⟨_, rfl, rfl⟩
      · exact Or.inl rfl
    rcases hm with hm | ⟨s, rfl, hm⟩
    · rw [hm]; exact hcl p hp0 hpb
    · rw [hm]; exact hcl s (hms s rfl).1 (hms s rfl).2
  have hro' : RinOkN (envb.ring c) := by
    cases h : envb.ring c with
    | none => trivial
    | some u => rw [h] at hro; exact hro
  have hra : RinAt (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B) c (envb.ring c) :=
    ⟨COLE, JH, slot6846_memD hcs, by simp [memDCtx, nock_exec], hcole, hhot⟩
  have key3 : (∀ a d, k ≠ some (C a d)) ∨ ∃ kc kd, k = some (C kc kd) := by
    rcases k with _ | (a | ⟨kc, kd⟩)
    · exact Or.inl fun _ _ e => by cases e
    · exact Or.inl fun _ _ e => by cases e
    · exact Or.inr ⟨kc, kd, rfl⟩
  rcases key3 with hk | ⟨kc, kd, rfl⟩
  · -- no key, or an atom key: `+callee-need` steps (K50)
    have hnb' : memoNeed k (envb.need c) = some nb := hnb0
    have hnb : envb.need c = some nb := by
      rcases k with _ | (a | ⟨kc, kd⟩)
      · exact hnb0
      · exact hnb0
      · exact absurd rfl (hk kc kd)
    refine softCallOk_of_stepK rfl hcd hro' hra hnb' fun x hE => ?_
    obtain ⟨x0, hy, hsf, hn, hsu⟩ := needStep_one hab hS hbell hset hml hIH ⟨hcd, hc, hhot, hcase⟩ hnb x hE
    refine ⟨x0, hy, hsf, ?_, ⟨envb, fun _ => rfl, hsu⟩, fun hk0 => sofRetS_test rfl (by simp [memDCtx, nock_exec]) envb
      ms p q c nb hcp hcq hclosed hless (hso hk0 nb hnb) x0 (envb.ring c)⟩
    rcases k with _ | (a | ⟨kc, kd⟩)
    · exact hn
    · exact hn
    · exact absurd rfl (hk kc kd)
  · -- track K52: a CELL key.  `+callee-need` is not called: the rest stays, and `sure.cache` is read as it
    -- is, an entry of a callee below (`sureNoun_agreeIP`: the entry, or `[%none ~]` where `c` was never
    -- compiled) or the loop's entry of a member (`sureNoun_mem`)
    refine softCallOk_of_stepK rfl hcd hro' hra (nb := NeedOrd.this) rfl fun x hE => ?_
    refine ⟨x, ⟨extS_refl x, id⟩, rfl, rfl, ?_, fun e => by cases e⟩
    rcases hcase with ⟨hD, hlt, -, -⟩ | ⟨hmem, -, hsu⟩
    · obtain ⟨-, hnpf, -⟩ := oneCall_facts st ML B hab hS hIH hD hlt
      obtain ⟨env', hsn⟩ := sureNoun_agreeIP (env := env) (b := c) (x := ⟨x.cache, A 0, x.sofs⟩)
        ⟨noSoft_of_nil rfl, hE.1⟩
        (fun h => hnpf (h.elim (fun hp => Or.inl (hab.1 _ hp)) (fun hm => Or.inr hm.1)))
      exact ⟨env', (fun e => by cases e), sureNoun_cache rfl hsn⟩
    · exact ⟨envb, fun _ => rfl, sureNoun_mem hsu hmem hE.2.2.2⟩

/-- **`SoftMeanOk` at the trap's bell of a `%mean` of a member run, from static facts** (track K46;
the twin of `softCallOk_one`): the code entry where the node has a constant, and EITHER a constant
(`+mean-konst`: nothing is read) OR the static facts of a callee at the trap's bell (`OneCallOk`)
and a need: `+callee-need` then steps as at a direct call (`needStep_one`), through the bell's
`call.cole` entry (`RinAt`). -/
theorem softMeanOk_one {env envb : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S ML B : Noun} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hset : ∀ k, hasInF mugF k S = some (decide (k ∈ tapList S))) (hml : MlExact st.ml ML)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {c : Bell} {k : Option Noun} (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hcd : k.isSome = true → CodePure CODE envb c)
    (hst : (meanKonst envb c k).isSome = true ∨
      (OneCallOk env envb CODE JH ht D h S st c ∧ ∃ nb, envb.need c = some nb)) :
    SoftMeanOk envb CODE (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B)
      (EMDS env SC0 MO0 inl P Pf S st xs) (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs)) c k := by
  refine ⟨hcd, ?_⟩
  cases hk : meanKonst envb c k with
  | some n => exact ⟨NeedOrd.none, rfl, fun e => by cases e⟩
  | none =>
    rw [hk] at hst
    rcases hst with h0 | ⟨hok, nb, hnb⟩
    · cases h0
    · refine ⟨nb, hnb, fun _ => ⟨⟨envb.ring c, COLE, JH, slot6846_memD hcs, by simp [memDCtx, nock_exec], hcole,
        hok.2.2.1⟩, fun x hE => ?_⟩⟩
      obtain ⟨x0, hy, -, hn, -⟩ := needStep_one hab hS hbell hset hml hIH hok hnb x hE
      exact ⟨x0, hy, hn⟩

/-- **`OneRunS` at a one-bell callee of the soft class, from static facts** (K28: `hcls` of
`oneRunS_of_softChain` discharged), at every `(P, Pf)` above the bell and under `CCBelowD`: from the
state facts (`InlGateSt`, `CodeAna`), the rings of `envb` those of `call.cole`, the SHAPE of the
nomm (`softForm true true`: K30's shape with kept `%11` cell tags, which holds at all 22 soft
one-bell compiles of the corpus) and `SoftCallStat` at its soft call.  The class is
`softChain_static` at the context `memDCtx ..`: `SoftCallOk` is `softCallOk_one`, the code entry of
the callee is the first conjunct of `OneCallOk`, and `hK` is `OneCallOk`'s
`envb.cod c = some (envb.pure c)` (track K35, with K31's patch: "the callee is not pure" is no
longer asked; the rings are `hring`, as in `oneRunS_of_calls`).  No model-only hypothesis is left. -/
theorem oneRunS_of_soft {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) {ht : Noun → Nat} {D : Bell → Prop} (P Pf : Noun → Prop)
    (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm) (hana : CodeAna CODE)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hsh : softForm true true nm = true) (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hq : HintAll (SoftCallStat env envb CODE JH ht D (ht b.toNoun) (setOne b.toNoun) St.empty)
      (fun c k => (meanKonst envb c k).isSome = true ∨
        (OneCallOk env envb CODE JH ht D (ht b.toNoun) (setOne b.toNoun) St.empty c ∧ ∃ nb, envb.need c = some nb))
      Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf :=
  oneRunS_of_softChain G env envb (sfSnd CODE) b nm P Pf (fun hp => Nat.lt_irrefl _ (hab.2 _ (hab.1 _ hp))) hsc hinl
    (St.empty : St Noun NeedOrd) rfl
    (fun x hA hR => softChain_static (ctxK_memD _ _ _ _ _ _ _ _).1 (by simp [memDCtx, nock_exec]) hana
      (fun ms p q c k hms hp0 hpb hcp hcq h => softCallOk_one hana hab (setOne_loop b ht).1 (setOne_loop b ht).2.1
        (setOne_loop b ht).2.2 mlExact_none hIH hcs hms hp0 hpb hcp hcq (hring c) (hcole c) h)
      (fun ms p q c k h => h.1.1.imp fun V hV => hV.1)
      (fun ms p q c k h => h.1.2.1)
      nm Option.none (fun s e => by cases e) hsh
      (hintAll_meanBells (T := fun _ => True) (fun c k hm hr _ => And.intro hm hr) nm Option.none hmean
        (fun _ _ => trivial) hq)
      (fun c k h => softMeanOk_one hab (setOne_loop b ht).1 (setOne_loop b ht).2.1 (setOne_loop b ht).2.2
        mlExact_none hIH hcs (hcole c) h.2 h.1))

/-- **The static facts of the nomm of a one-bell callee** under which `OneRunS` is a theorem
(`oneRunS_of_calls`): THE SOFT CLASS (K28, K30): the shape `softForm true true`, the code entry of
the trap of every constant `%mean` (`meanBells`, K44), `SoftCallStat` at each direct call, and at
each `%mean` "a constant, OR the static facts of a callee at the trap's bell (`OneCallOk`) and a
need" (K46).  `SoftCallStat` asks no value of `sof` (K38), so a nomm with a direct call with `sof`
`|` beside a soft call, or with a soft call in a part, is inside where its shape is.
Track K53: ONE CLASS, NO DISJUNCTION.  Until then the definition was "the hinted class OR the soft
class", the hinted one (K25) being `HintOkM`, `OneCallOk` at every callee, a need where the call
reads one, the code entry of every constant trap, `sof` `|` and the test at every keyless direct
call, a constant at every `%mean`.  Since K52 both shapes are `Bake.NoAx0`, and with
`SoftCallStat`'s need in the form `memoNeed k ..` the hinted class IMPLIES the soft one:
`oneStat_of_hinted` (a theorem; the hinted disjunct was redundant, and is gone from the
definition: the value of `sof` and `hintKeyBells` leave the class).  The class is not narrower at
any nomm, and wider at a call with a cell memo key whose callee has no need.
Track K36: of a member run of the loop on `S` (height `h`, state `st`); the one-bell callee `b` is
the instance `h := ht b`, `S := [b ~ ~]`, `st := St.empty`. -/
def OneStat (env envb : CallEnv) (CODE JH : Noun) (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (S : Noun)
    (st : St Noun NeedOrd) (nm : Nomm) : Prop :=
  softForm true true nm = true ∧ (∀ c ∈ meanBells nm, CodePure CODE envb c) ∧
    HintAll (SoftCallStat env envb CODE JH ht D h S st)
      (fun c k => (meanKonst envb c k).isSome = true ∨
        (OneCallOk env envb CODE JH ht D h S st c ∧ ∃ nb, envb.need c = some nb)) Option.none nm

/-- **The hinted class is inside `OneStat`** (track K53: what was the first disjunct of the
definition, as a theorem): `HintOkM` is `Bake.NoAx0` (`noAx0_of_hintM`), which gives the soft shape
(`softForm_of_scan`); the per-call facts are `softStat_of_hinted`. -/
theorem oneStat_of_hinted {env envb : CallEnv} {CODE JH : Noun} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {S : Noun} {st : St Noun NeedOrd} {nm : Nomm} (hn : HintOkM nm = true)
    (hb : ∀ c ∈ hintBells nm, OneCallOk env envb CODE JH ht D h S st c)
    (hk : ∀ c ∈ hintKeyBells nm, ∃ nb, envb.need c = some nb)
    (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hns : HintAll (SofAtTest envb CODE false) (fun c k => (meanKonst envb c k).isSome = true) Option.none nm) :
    OneStat env envb CODE JH ht D h S st nm :=
  ⟨softForm_of_scan nm true (noAx0_of_hintM nm hn), hmean, softStat_of_hinted hb hk hns⟩

/-- **`OneStat` from `Bake.NoAx0` of the nomm** (track K53, K52's 4.0 for this class): the shape
conjunct is `softForm_of_scan`; what is left of the class is the code entry of every constant trap
and the per-call facts. -/
theorem oneStat_of_noAx0 {env envb : CallEnv} {CODE JH : Noun} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {S : Noun} {st : St Noun NeedOrd} {nm : Nomm} (hn : Bake.NoAx0 nm)
    (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hq : HintAll (SoftCallStat env envb CODE JH ht D h S st)
      (fun c k => (meanKonst envb c k).isSome = true ∨
        (OneCallOk env envb CODE JH ht D h S st c ∧ ∃ nb, envb.need c = some nb)) Option.none nm) :
    OneStat env envb CODE JH ht D h S st nm :=
  ⟨softForm_of_scan nm true hn, hmean, hq⟩

/-- **`OneRunS` at a one-bell callee whose nomm holds direct calls or a soft call** (K25: `hstep`
of `oneRunS_of_step` discharged; K28: the soft class too), at every `(P, Pf)` above the bell and
under the induction hypothesis `CCBelowD` (the two premises of the last conjunct of `OneCalleeS`):
from the state facts (`InlGateSt`, `CodeAna`), the rings of `envb` those of `call.cole` (conjuncts
of `OneCalleeS`), and the STATIC facts `OneStat` of the nomm.  It is `oneRunS_of_soft` at the three
conjuncts of `OneStat` (track K53: the class is the soft class; the hinted class is inside it,
`oneStat_of_hinted`, and its own link `oneRunS_of_step` with `callOkTNG_one` is no longer on the
path).  `+sound` is `sfSnd CODE`.  With no direct call it is `oneRunS_of_noCall`. -/
theorem oneRunS_of_calls {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) {ht : Noun → Nat} {D : Bell → Prop} (P Pf : Noun → Prop)
    (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm) (hana : CodeAna CODE)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : OneStat env envb CODE JH ht D (ht b.toNoun) (setOne b.toNoun) St.empty nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf := by
  obtain ⟨hsh, hmean, hq⟩ := hst
  exact oneRunS_of_soft G env envb b nm P Pf hab hIH hsc hinl hana hring hcs hcole hsh hmean hq

/-- **The table's disjunct `OneCalleeS` from the model's facts and the static facts of the calls**
(K25; K28: the soft class too): every conjunct of `OneCalleeS` but the last is taken as it stands
(at `+sound` `sfSnd CODE`), and the last, `OneRunS` at every `(P, Pf)` above the bell under
`CCBelowD`, is `oneRunS_of_calls`.  So for a one-bell callee whose nomm is in the hinted class with
no soft event, or in the soft class, the table asks: the state facts `InlGateSt` and `CodeAna`, the
model's compile, and the static facts `OneStat` of the nomm. -/
theorem oneCalleeS_of_calls {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (hana : CodeAna CODE) (env envb : CallEnv)
    (ht : Noun → Nat) (D : Bell → Prop) (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (fuel : Nat)
    (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd) (nedF : Need) (g2 : Gen (TreapMap mugF))
    (st : Straight (TreapMap mugF))
    (hsc : getF mugF (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩) SC0
      = some (C (A 0) (setOne (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩))))
    (hinl : inl (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩) = some nm)
    (hcalls : NoSelfCall (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩) CALLS)
    (hrunL : runLCS2 envb (sfSnd CODE) Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0)
      = some (nex, g1))
    (hcol : shapeCol fuel nex.laz cape = some ord) (hargs : nex.th.args = [])
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some (env.sure ⟨Sock.mk cape DATA, FOL⟩))
    (hfin : finishLFCS2 (S := CSet) (Map := TreapMap mugF) envb (sfSnd CODE) TreapMap.tap nm ord cape
      (fun n => bakeNeed n (Sock.mk cape DATA)) = some st)
    (hneed : env.need ⟨Sock.mk cape DATA, FOL⟩ = some st.need)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : OneStat env envb CODE JH ht D (ht (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩))
      (setOne (Bell.toNoun ⟨Sock.mk cape DATA, FOL⟩)) St.empty nm) :
    OneCalleeS env SC0 MO0 CODE JETS CALLS JH inl ht D ⟨Sock.mk cape DATA, FOL⟩ :=
  ⟨cape, DATA, FOL, nm, envb, sfSnd CODE, fuel, nex, g1, ord, nedF, g2, st, rfl, hsc, hinl, hcalls, hrunL, hcol,
    hargs, hnoar, hsur, hfin, hneed, hring, ⟨COLE, hcs, hcole⟩, fun P Pf hab hIH =>
      oneRunS_of_calls G env envb _ nm P Pf hab hIH ⟨_, hsc⟩ hinl hana hring hcs hcole hst⟩

/-! ## The `%done` run of a LOOP MEMBER from static facts (track K36) -/

/-- **`envDoneS2` reads at a member the two views of the loop state** (the second case of
`OneCallOk`, by definition of `envView`). -/
theorem envDoneS2_mem {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun} {kids : Noun → List Noun}
    {st : St Noun NeedOrd} {c : Bell} (hc : c.toNoun ∈ r.scc) :
    (envDoneS2 r snd order kids st).need c = some ((st.ml c.toNoun).getD NeedOrd.none) ∧
      (envDoneS2 r snd order kids st).sure c = (st.sure c.toNoun).getD NeedOrd.none := by
  simp [envDoneS2, envView, hc, viewN, viewS, cfgRealS2]

/-- **THE LEAF `doneCall` OF THE LOOP FROM STATIC FACTS** (track K36; I25 3.1, K35 9.2):
`MemDoneCallS2` of the `%done` compile of a member `b` of the loop on `S`, at the tower's rest
predicate `RKD SC0 MO0 inl Pf` with the bells `(P, Pf)` in progress above the height `h` of `S`,
on the fixed soft model `runLCS2` at `+sound` `sfSnd CODE` (the `snP st.long` of `LoopOwn`), with
kept hints.  From:
* the loop's relation `LoopR` at the cache of the call (the premise of the leaf);
* the state facts `InlGateSt`, `CodeAna`, the entry of `call.cole`, the SCC entry of `b`, and the
  chain's `inl` at `b` (`+inlined` then returns that nomm and keeps the cache: `inlKeep_closed`);
* the induction hypothesis `CCBelowD` at the height of the SCC (the nested compiles of the callees
  below);
* the STATIC facts `OneStat` of the nomm at the model's environment `envDoneS2` of the pass: the
  soft class (`softCallOk_one`), which holds the hinted class with direct calls of members and of
  callees below (track K53, `oneStat_of_hinted`);
* what stays a FACT OF THE MODEL: the run answers (`hrunL`) and `MemFinS2`.
The link is `memDoneCallS2_of_softChain` (`softChain_static`); until track K53 the hinted class
had its own (`memDoneCallS2_of_link`: `hrun_hint` carried to the soft model by `runLCS2_simH`). -/
theorem memDoneCallS2_of_stat {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (hana : CodeAna CODE)
    (r : RealCfg) (order : List Noun) (kids : Noun → List Noun) (nout : Noun → NeedOrd) (env : CallEnv)
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} (P Pf : Noun → Prop) (S : Noun) (xs : GenRest)
    (hrs : r.scc = tapList S) (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hset : ∀ k, hasInF mugF k S = some (decide (k ∈ tapList S)))
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (st : St Noun NeedOrd) (keep : Bool) (DN KIDS ML0 CB CACHE0 ML CACHE : Noun) (b : Bell)
    (hR : LoopR r.scc (fun _ => []) nout (QK env (RKD SC0 MO0 inl Pf) P S xs) st.ml st.sure ML CACHE)
    (hsc : SccsHas SC0 b) (nm : Nomm) (hinl : inl b.toNoun = some nm)
    (cape : Cape) (DATA FOL : Noun) (fuel : Nat) (hb : b.toNoun = C (C cape.toNoun DATA) FOL)
    (hinfo : r.info b.toNoun = ⟨nm, cape, DATA, fuel⟩)
    (hring : ∀ c, RinOk ((envDoneS2 r (sfSnd CODE) order kids st).ring c))
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id ((envDoneS2 r (sfSnd CODE) order kids st).ring c)))
    (hst : OneStat env (envDoneS2 r (sfSnd CODE) order kids st) CODE JH ht D h S st nm)
    (nex : NextL CSet) (g1 : GenSf (TreapMap mugF))
    (hrunL : runLCS2 (envDoneS2 r (sfSnd CODE) order kids st) (sfSnd CODE) Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hfin : MemFinS2 r (sfSnd CODE) order kids st b.toNoun cape DATA FOL nm fuel nex g1) :
    MemDoneCallS2 r (sfSnd CODE) order kids (fun _ => []) nout env (RKD SC0 MO0 inl Pf) P S xs st keep DN KIDS ML0 CB
      S CODE (C JETS CALLS) JH CACHE0 b.toNoun ML CACHE := by
  obtain ⟨hml, hsh, -, hQ⟩ := hR
  have hRx := hQ.2.2.1
  have hI := hcoh_of_entries G _ hRx
  obtain ⟨⟨⟨⟨NR1, MO1, INL1, SU1, hc2, -, -⟩, -⟩, -⟩, -⟩ := hRx
  have hc2' : CACHE = cacheN NR1 MO1 SC0 INL1 SU1 := hc2
  subst hc2'
  obtain ⟨CA1, hn, hik, -⟩ := inlKeep_closed G hI hsc hinl
  have hPS := notP_of_above hab hS
  have h52 : slot? 52 (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) b.toNoun) = some CODE := by
    simp [memDCtx, nock_exec]
  obtain ⟨hshp, hmean, hq⟩ := hst
  exact memDoneCallS2_of_softChain r (sfSnd CODE) order kids nout env SC0 MO0 inl P Pf S xs hrs hPS st keep DN KIDS
    ML0 CB S CODE (C JETS CALLS) JH CACHE0 _ ML _ hQ hsh cape DATA FOL nm fuel hb hinfo CA1 hn hik
    (softChain_static (ctxK_memD _ _ _ _ _ _ _ _).1 h52 hana
      (fun ms p q c k hms hp0 hpb hcp hcq hh =>
        softCallOk_one hana hab hS hbell hset hml hIH hcs hms hp0 hpb hcp hcq (hring c) (hcole c) hh)
      (fun ms p q c k hh => hh.1.1.imp fun V hV => hV.1)
      (fun ms p q c k hh => hh.1.2.1)
      nm Option.none (fun s e => by cases e) hshp
      (hintAll_meanBells (T := fun _ => True) (fun c k hm hr _ => And.intro hm hr) nm Option.none hmean
        (fun _ _ => trivial) hq)
      (fun c k hh => softMeanOk_one hab hS hbell hset hml hIH hcs (hcole c) hh.2 hh.1)) nex g1 hrunL hfin

end Compiler
end Formalization

#check @Formalization.Compiler.OneCallOk
#check @Formalization.Compiler.callOkTNG_one
#check @Formalization.Compiler.softCallOk_one
#check @Formalization.Compiler.SupOk
#check @Formalization.Compiler.SoftCallStat
#check @Formalization.Compiler.softChain_bells
#check @Formalization.Compiler.meanKonst_konst
#check @Formalization.Compiler.hintAll_meanBells
#check @Formalization.Compiler.oneRunS_of_soft
#check @Formalization.Compiler.softChain_form
#check @Formalization.Compiler.needStep_one
#check @Formalization.Compiler.softMeanOk_one
#check @Formalization.Compiler.softChain_static
#check @Formalization.Compiler.oneRunS_of_soft
#check @Formalization.Compiler.OneStat
#check @Formalization.Compiler.memDoneCallS2_of_stat
#check @Formalization.Compiler.softChainOk2_of_shape
#check @Formalization.Compiler.softChain_static
#check @Formalization.Compiler.OneStat
#check @Formalization.Compiler.oneRunS_of_calls
#check @Formalization.Compiler.oneCalleeS_of_calls
#check @Formalization.Compiler.envDoneS2_mem
#check @Formalization.Compiler.memDoneCallS2_of_stat
#print axioms Formalization.Compiler.memDoneCallS2_of_stat
#print axioms Formalization.Compiler.oneCalleeS_of_calls
#check @Formalization.Compiler.hintAll_hintBells
#check @Formalization.Compiler.softStat_of_hinted
#check @Formalization.Compiler.oneStat_of_hinted
#check @Formalization.Compiler.oneStat_of_noAx0
#print axioms Formalization.Compiler.oneStat_of_hinted
#print axioms Formalization.Compiler.memDoneCallS2_of_stat
