import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompSofValue
import lemmas.Compiler.CompSccOfSoftOneRunSoft
import lemmas.Ska.SoftRunRes
import lemmas.Ska.SoftShape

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
* (K28) **`softChainOk2_of_shape`**: the soft class `SoftChainOk2` from the shape `softShape` of the
  nomm and a static fact per soft call; `SoftCallStat`, **`softCallOk_one`**, **`oneRunS_of_soft`**:
  `OneRunS` at a callee of the soft class with NO model-only hypothesis; `OneStat`: the static
  facts of either class, the premise of `oneRunS_of_calls` and `oneCalleeS_of_calls`.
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

/-- **The static facts of a direct callee `c` of a one-bell callee `b`** (K21's 5.3; `MemCallOk` of
`CompSccOfHeightS.lean` holds the same for a call of a loop member): the code entry with the flag
`envb` reads, a ring (if any) with no hot driver, `c` in the domain `D` of the table and of
height below `b` (so `c` is not `b` and not in progress), and the callee's environment `envb`
reading at `c` the need and the sure need the callers' `env` reads. -/
def OneCallOk (env envb : CallEnv) (CODE JH : Noun) (ht : Noun → Nat) (D : Bell → Prop) (b c : Bell) : Prop :=
  CodePure CODE envb c ∧ envb.cod c = some (envb.pure c) ∧
    (∀ u, envb.ring c = some u → getF mugF u JH = some (A 0)) ∧
    D c ∧ ht c.toNoun < ht b.toNoun ∧ envb.need c = env.need c ∧ envb.sure c = env.sure c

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

/-- **What a call of a one-bell callee `b` to a callee `c` below it gets from the height
induction**, for the direct call (`callOkTNG_one`) and the soft call (`softCallOk_one`) alike: `c`
is not `b`, the member run of `[b ~ ~]` has no bell in progress among its members and `c` is not
in progress, and the nested compile of `c` is the induction hypothesis `CCBelowD` at the bells in
progress of the member run (`above_memS`), at every need `env` reads at `c`. -/
theorem oneCall_facts {env : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {b c : Bell} {P Pf : Noun → Prop} (st : St Noun NeedOrd)
    (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hD : D c) (hlt : ht c.toNoun < ht b.toNoun) :
    c.toNoun ≠ b.toNoun ∧ (∀ k ∈ tapList (setOne b.toNoun), ¬ P k) ∧
      (∀ k ∈ tapList (setOne b.toNoun), ∃ b' : Bell, b'.toNoun = k) ∧ ¬ PfS Pf (setOne b.toNoun) c.toNoun ∧
      ∀ nb, env.need c = some nb →
        CalleeCompiledP env (RKD SC0 MO0 inl (PfS Pf (setOne b.toNoun))) (PeS P (setOne b.toNoun) st)
          (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun) c nb := by
  have hcb : c.toNoun ≠ b.toNoun := fun e => Nat.lt_irrefl _ (e ▸ hlt)
  have hS : ∀ k ∈ tapList (setOne b.toNoun), ht k = ht b.toNoun := by
    intro k hk; rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk]
  refine ⟨hcb, ?_, ?_, ?_, fun nb hnb => hIH c _ _ _ nb hD hlt (above_memS hab hS hlt) (ctxK_memD _ _ _ _ _ _ _ _) hnb⟩
  · intro k hk hp; rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk] at hp
    exact Nat.lt_irrefl _ (hab.2 _ (hab.1 _ hp))
  · intro k hk; rw [tapList_setOne] at hk; exact ⟨b, (List.mem_singleton.1 hk).symm⟩
  · rintro (h | h)
    · exact Nat.lt_asymm hlt (hab.2 _ h)
    · rw [tapList_setOne] at h; exact hcb (List.mem_singleton.1 h)

/-- **The per-call step at `mono` `|` of a one-bell callee** (`hstep` of `oneRunS_of_step`):
`CallOkTNG` of one direct call `[%2 p q [~ c k]]` at the rest predicate `EMD` of the one-bell loop
on `b` (any loop state `st`, any start `xs`), through the callee's ring.  It is `callOkTNG_of_IP`
at `envR := envb`, `envA := env`, `Pe := PeS P [b ~ ~] st`, `Pf := PfS Pf [b ~ ~]`: the nested
compile of `c` is the induction hypothesis `CCBelowD` at the bells in progress of the member run
(`above_memS`), and the push of `sof` returns `|` by `sof_off_ana` from `SofOffTest`. -/
theorem callOkTNG_one {env envb : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {b : Bell} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hana : CodeAna CODE) (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {ms : Option Nomm} {p q : Nomm} {c : Bell} {k : Option Noun}
    (hro : RinOk (envb.ring c)) (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hok : OneCallOk env envb CODE JH ht D b c)
    (hkn : (∀ u v, k ≠ some (C u v)) → ∃ nb, envb.need c = some nb)
    (hcp : CallCode CODE envb p) (hcq : CallCode CODE envb q) (hsf : ∀ nb, SoundFarRet (made p ms) nb CODE)
    (hso : SofAtTest envb CODE false ms p q c k) :
    CallOkTNG envb CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
      (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st xs)
      (ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st xs)) ms p q c k := by
  obtain ⟨hcd, hc, hhot, hD, hlt, hne, hsu⟩ := hok
  obtain ⟨hcb, hPS, hbell, hnpf, hcc⟩ := oneCall_facts st hab hIH hD hlt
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
  have hra : RinAt (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun) c (envb.ring c) :=
    ⟨COLE, JH, slot6846_memD hcs, by simp [memDCtx, nock_exec], hcole, hhot⟩
  have hcd' := hcd
  obtain ⟨V, hg, -⟩ := hcd'
  exact (callOkTNG_of_IP (envA := env) (Pe := PeS P (setOne b.toNoun) st) (Pf := PfS Pf (setOne b.toNoun))
    (R := RKD SC0 MO0 inl (PfS Pf (setOne b.toNoun))) rfl hcd hc hro' hra hnb
    (fun e => by subst e; exact (hso rfl nb hnb).1)
    (fun e x g SV SN PV goalN regionN => by
      subst e
      exact sof_off_ana rfl (by simp [memDCtx, nock_exec]) hana envb ms p q c nb x _ (key := Option.none) hg hcp hcq
        (hsf nb) (fun _ => ⟨(hso rfl nb hnb).2, (hso rfl nb hnb).1⟩) g SV SN PV goalN regionN)
    (by simp [memDCtx, nock_exec]) (hasInF_setOne_ne hcb) (fun _ => ⟨hne, hsu⟩) (fun x h => h.1) (fun x h => h.2.1)
    (fun x h => h.2.1.1.2)
    (fun k hk => hk.elim (fun h => Or.inl (hab.1 k h)) (fun h => Or.inr h.1))
    (fun x x' h he hA hR => eMD_step hPS hbell h he hA hR)
    (fun hk' => hcc nb (by rw [← hne]; rwa [memoNeed_cne hk'] at hnb))
    (fun _ => hnpf)).1

/-! ## The soft class from static facts (track K28) -/

/-- **The clause of the soft class at the soft tail call**, from `SoftCallOk` alone.  Since track
K27 the class holds no model-only part there (`res_softTail2` is used inside
`comp_run_softChain2`), and the call is a member under `%done` (`dn = true`) by the first
disjunct of its clause; the second is the call under another goal, where the callee is not pure. -/
theorem softChain_call {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} {region : List Nat} {msup : Option Nomm} {f : Noun} {b : Bell}
    (hok : SoftCallOk env cod ctx E msup f b Y) :
    SoftChainOk2 env snd cod ctx E Y region true msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) :=
  And.intro hok (Or.inl rfl)

/-- **The clause of the soft class at a `%1`**: its model-only part (`MedeKeepS k`) is the theorem
`medeKeepS_all`.  (The alternative is the clause without it.) -/
theorem softChain_n1 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} {region : List Nat} {dn : Bool} {msup : Option Nomm} {k : Noun} :
    SoftChainOk2 env snd cod ctx E Y region dn msup (Nomm.n1 k) := by
  first
    | exact Or.inr (medeKeepS_all k)
    | exact trivial

/-- **The soft class from the shape of the nomm and a static fact per soft call** (K28): on a nomm
of the shape `softShape dn n` (`Ska/SoftShape.lean`, the function the corpus check evaluates), the
class `SoftChainOk2 .. dn msup n` holds where each soft tail call `[%2 [%0 1] [%1 f] [~ c ~]]`
meets `SoftCallOk` at the `sup` its run gets; that is asked through the per-call recursion
`HintAll Q` (`hQ`: the fact `Q` of a call gives its `SoftCallOk`, where `sup` is nothing or a nomm
of the shape under any goal, which is what the shape says of the subject of a `%7`).  One case per
clause of the class; the two model-only clauses are `softChain_call`, `softChain_n1`. -/
theorem softChainOk2_of_shape {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} {region : List Nat}
    {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop} {M : Bell → Option Noun → Prop}
    (hQ : ∀ ms f c, (∀ s, ms = some s → softShape false s = true) → Q ms (Nomm.n0 1) (Nomm.n1 f) c Option.none →
      SoftCallOk env cod ctx E ms f c Y) :
    ∀ (n : Nomm) (dn : Bool) (msup : Option Nomm), (∀ s, msup = some s → softShape false s = true) →
      softShape dn n = true → HintAll Q M msup n → SoftChainOk2 env snd cod ctx E Y region dn msup n
  | Nomm.n2 p q info, dn, msup, hs, h, hq => by
    obtain ⟨rfl, rfl, f, c, rfl, rfl⟩ := softShape_n2 h
    exact softChain_call (hQ msup f c hs hq.1)
  | Nomm.n7 p q, dn, msup, hs, h, hq => by
    simp only [softShape, Bool.and_eq_true] at h
    exact And.intro (softChainOk2_of_shape hQ q dn (some p) (fun s e => by cases e; exact h.2) h.1 hq.2)
      (softChainOk2_of_shape hQ p false msup hs h.2 hq.1)
  | Nomm.n11s tag q _, dn, msup, hs, h, hq => by
    simp only [softShape, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact And.intro h.1 (softChainOk2_of_shape hQ q dn msup hs h.2 hq)
  | Nomm.n11d tag hh q _, dn, msup, hs, h, hq => by
    simp only [softShape, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact And.intro h.1.1 (And.intro h.1.2 (softChainOk2_of_shape hQ q dn msup hs h.2 hq.2))
  | Nomm.cons p q, dn, msup, hs, h, hq => by
    simp only [softShape, Bool.and_eq_true] at h
    exact And.intro (softChainOk2_of_shape hQ p false msup hs h.1 hq.1)
      (softChainOk2_of_shape hQ q false msup hs h.2 hq.2)
  | Nomm.n10 a v q, dn, msup, hs, h, hq => by
    simp only [softShape, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact And.intro h.1.1 (And.intro (softChainOk2_of_shape hQ v false msup hs h.1.2 hq.1)
      (softChainOk2_of_shape hQ q false msup hs h.2 hq.2))
  | Nomm.n0 _, _, _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _, _, _ => softChain_n1
  | Nomm.n3 _, _, _, _, h, _ => by simp [softShape] at h
  | Nomm.n4 _, _, _, _, h, _ => by simp [softShape] at h
  | Nomm.n5 _ _, _, _, _, h, _ => by simp [softShape] at h
  | Nomm.n6 _ _ _, _, _, _, h, _ => by simp [softShape] at h
  | Nomm.n12 _ _, _, _, _, h, _ => by simp [softShape] at h
  | Nomm.mean _ _ _ _ _, _, _, _, h, _ => by simp [softShape] at h

/-- **The static facts of one soft call `[%2 p q [~ c k]]` of a one-bell callee `b`** (K26's 5.2;
the soft twin of what `oneRunS_of_calls` asks of a direct call): `OneCallOk` (the code entry with
its flag, `c` in the table and below `b`, `envb` reading at `c` what `env` reads), no ring, a need,
and `sof` is `&` and is the test.  EXECUTED at the soft call of each of the 20 corpus compiles of
the class (`Ska/SccLoopHintCheck.lean`, `softCls`; the last conjunct of `OneCallOk` by
`tools/hoon/softcall.py`). -/
def SoftCallStat (env envb : CallEnv) (CODE JH : Noun) (ht : Noun → Nat) (D : Bell → Prop) (b : Bell)
    (ms : Option Nomm) (p q : Nomm) (c : Bell) (k : Option Noun) : Prop :=
  OneCallOk env envb CODE JH ht D b c ∧ envb.ring c = Option.none ∧ (∃ nb, envb.need c = some nb) ∧
    SofAtTest envb CODE true ms p q c k

/-- **`SoftCallOk` of one soft tail call of a one-bell callee, from static facts** (the soft twin
of `callOkTNG_one`): `softCallOk_mem` at the rest predicate `EMDS` of the one-bell loop on `b`.
The nested compile of `c` is the induction hypothesis `CCBelowD` (`oneCall_facts`); the push of
`sof` returns `&` by `sofRetS_of_test`, where `+sound-far` returns on `(made [%0 1] sup)` because
`sup` is nothing or a nomm of the shape under any goal (`sfClosed_softShape`), and `less.c` is not
`%void` by `CodeAna`. -/
theorem softCallOk_one {env envb : CallEnv} {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {b : Bell} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hana : CodeAna CODE) (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {ms : Option Nomm} {f : Noun} {c : Bell} (hms : ∀ s, ms = some s → softShape false s = true)
    (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : SoftCallStat env envb CODE JH ht D b ms (Nomm.n0 1) (Nomm.n1 f) c Option.none) :
    SoftCallOk envb CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
      (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st xs) ms f c
      (ExtSE (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st xs)) := by
  obtain ⟨⟨hcd, hc, hhot, hD, hlt, hne, hsu⟩, hri, ⟨nb, hnb⟩, hso⟩ := hst
  obtain ⟨hcb, hPS, hbell, hnpf, hcc⟩ := oneCall_facts st hab hIH hD hlt
  obtain ⟨hsf, hte⟩ := hso rfl nb hnb
  have hcd' := hcd
  obtain ⟨V, hg, -⟩ := hcd'
  have hless : c.less ≠ Sock.void := by
    obtain ⟨m, -, -, -, h⟩ := hana c V hg
    exact h
  have hclosed : SfClosed (nommOf CODE) 3 (made (Nomm.n0 1) ms) := by
    cases ms with
    | none => exact sfClosed_softShape _ (n := Nomm.n0 1) rfl 3
    | some s => exact sfClosed_softShape _ (hms s rfl) 3
  exact softCallOk_mem env envb hPS hbell hab.1 hcd hri hnb hsf
    ⟨COLE, slot6846_memD hcs, by rw [hcole, hri]; rfl⟩
    (sofRetS_of_test rfl (by simp [memDCtx, nock_exec]) envb ms _ _ c nb trivial trivial hclosed hless hte hsf)
    (hasInF_setOne_ne hcb) (fun _ => ⟨hne, hsu⟩) (hcc nb (hne ▸ hnb)) (ctxK_memD _ _ _ _ _ _ _ _).2.2.2

/-- **`OneRunS` at a one-bell callee of the soft class, from static facts** (K28: `hcls` of
`oneRunS_of_softChain` discharged), at every `(P, Pf)` above the bell and under `CCBelowD`: from the
state facts (`InlGateSt`, `CodeAna`), the rings of `envb` those of `call.cole`, the SHAPE of the
nomm (`softShape true`) and `SoftCallStat` at its soft call.  No model-only hypothesis is left. -/
theorem oneRunS_of_soft {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) {ht : Noun → Nat} {D : Bell → Prop} (P Pf : Noun → Prop)
    (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm) (hana : CodeAna CODE)
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hsh : softShape true nm = true)
    (hq : HintAll (SoftCallStat env envb CODE JH ht D b) (fun _ _ => True) Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf :=
  oneRunS_of_softChain G env envb (sfSnd CODE) b nm P Pf (fun hp => Nat.lt_irrefl _ (hab.2 _ (hab.1 _ hp))) hsc hinl
    (St.empty : St Noun NeedOrd) rfl
    (fun x hA hR => softChainOk2_of_shape
      (fun ms f c hms h => softCallOk_one hana hab hIH hcs hms (hcole c) h)
      nm true Option.none (fun s e => by cases e) hsh hq)

/-- **The static facts of the nomm of a one-bell callee** under which `OneRunS` is a theorem
(`oneRunS_of_calls`): EITHER the hinted class with direct calls and no soft event (K25: `HintOkM`,
`OneCallOk` at every callee, a need where the call reads one, the code entry of every constant
trap, `sof` `|` and the test at every direct call, a constant at every `%mean`), OR the soft class
(K28: the shape `softShape true` and `SoftCallStat` at its soft call).  A nomm that holds a direct
call with `sof` `|` AND a soft call is in neither: the direct call has no link at a soft map yet. -/
def OneStat (env envb : CallEnv) (CODE JH : Noun) (ht : Noun → Nat) (D : Bell → Prop) (b : Bell) (nm : Nomm) :
    Prop :=
  (HintOkM nm = true ∧ (∀ c ∈ hintBells nm, OneCallOk env envb CODE JH ht D b c) ∧
      (∀ c ∈ hintKeyBells nm, ∃ nb, envb.need c = some nb) ∧ (∀ c ∈ meanBells nm, CodePure CODE envb c) ∧
      HintAll (SofAtTest envb CODE false) (fun c k => (meanKonst envb c k).isSome = true) Option.none nm) ∨
    (softShape true nm = true ∧ HintAll (SoftCallStat env envb CODE JH ht D b) (fun _ _ => True) Option.none nm)

/-- **`OneRunS` at a one-bell callee whose nomm holds direct calls or a soft call** (K25: `hstep`
of `oneRunS_of_step` discharged; K28: the soft class too), at every `(P, Pf)` above the bell and
under the induction hypothesis `CCBelowD` (the two premises of the last conjunct of `OneCalleeS`):
from the state facts (`InlGateSt`, `CodeAna`), the rings of `envb` those of `call.cole` (conjuncts
of `OneCalleeS`), and the STATIC facts `OneStat` of the nomm.  In the hinted class with no soft
event: `HintOkM`, `OneCallOk` at every callee (`hintBells`), a need at every callee whose need the
call reads (`hintKeyBells`), the code entry of the trap of every constant `%mean`, and at every
direct call `SofAtTest .. false`, at every `%mean` a constant (`HintAll`); the step is
`callOkTNG_one`.  In the soft class it is `oneRunS_of_soft`.  `+sound` is `sfSnd CODE`.  With no
direct call it is `oneRunS_of_noCall`. -/
theorem oneRunS_of_calls {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) {ht : Noun → Nat} {D : Bell → Prop} (P Pf : Noun → Prop)
    (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm) (hana : CodeAna CODE)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : OneStat env envb CODE JH ht D b nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf := by
  rcases hst with ⟨hn, hb, hk, hmean, hns⟩ | ⟨hsh, hq⟩
  · exact oneRunS_of_step G env envb b nm P Pf (fun hp => Nat.lt_irrefl _ (hab.2 _ (hab.1 _ hp))) hsc hinl
      (St.empty : St Noun NeedOrd) rfl hn hana
      (F := OneCallOk env envb CODE JH ht D b) (K := fun c => ∃ nb, envb.need c = some nb)
      (Q := SofAtTest envb CODE false) (fun c h => ⟨_, codeOf_of_pure h.1⟩)
      (fun x hA hR ms p q c k hf hkk hcp hcq hsf hq =>
        callOkTNG_one hana hab hIH hcs (hring c) (hcole c) hf hkk hcp hcq hsf hq)
      hb hk hmean hns
  · exact oneRunS_of_soft G env envb b nm P Pf hab hIH hsc hinl hana hcs hcole hsh hq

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
    (hst : OneStat env envb CODE JH ht D ⟨Sock.mk cape DATA, FOL⟩ nm) :
    OneCalleeS env SC0 MO0 CODE JETS CALLS JH inl ht D ⟨Sock.mk cape DATA, FOL⟩ :=
  ⟨cape, DATA, FOL, nm, envb, sfSnd CODE, fuel, nex, g1, ord, nedF, g2, st, rfl, hsc, hinl, hcalls, hrunL, hcol,
    hargs, hnoar, hsur, hfin, hneed, hring, ⟨COLE, hcs, hcole⟩, fun P Pf hab hIH =>
      oneRunS_of_calls G env envb _ nm P Pf hab hIH ⟨_, hsc⟩ hinl hana hring hcs hcole hst⟩

end Compiler
end Formalization
