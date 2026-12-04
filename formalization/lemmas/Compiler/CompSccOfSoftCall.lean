import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompSofValue

/-! # `OneRunS` at a one-bell callee WITH a direct call (track K25, LEDGER 10 row 7)

`oneRunS_of_step` (`CompSccOfSoftOneRun.lean`, K21) takes the per-call step at `mono` `|` as a
hypothesis.  Here the step is a theorem, from STATIC facts of the call and the induction
hypothesis of the height induction (`CCBelowD`, which `OneCalleeS` passes since K21's aim 4):

* `OneCallOk`: the static facts of a direct callee `c` of the one-bell callee `b` (K21's 5.3): its
  code entry, no hot driver for its ring, `c` in the domain of the table and BELOW `b`, and the
  callee's own environment `envb` reading at `c` what the callers' `env` reads.
* `SofOffTest`: at a direct call with no memo key, the model's `sof` is `false` AND is the test
  (`SofIsTest`, K22): together they make the pill's push of `sof` return `|` (`sof_off_ana`).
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

/-- **No soft event and `sof` is the test, at one direct call**: with no memo key, at the callee's
need, the model's `sof` is `false` and is `sofTest` (`SofIsTest`: `CallEnv.sof` is a free function,
K22's 5.1).  `HintAll (SofOffTest env CODE) ..` is `HintNoSoft` with `SofIsTest` at every call. -/
def SofOffTest (env : CallEnv) (CODE : Noun) (ms : Option Nomm) (p q : Nomm) (c : Bell) (k : Option Noun) : Prop :=
  k = Option.none → ∀ nb, env.need c = some nb →
    env.sof (made p ms) p q c nb = false ∧ SofIsTest env CODE ms p q c nb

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

/-- **The per-call step at `mono` `|` of a one-bell callee** (`hstep` of `oneRunS_of_step`):
`CallOkTNG` of one direct call `[%2 p q [~ c k]]` at the rest predicate `EMD` of the one-bell loop
on `b` (any loop state `st`, any start `xs`), through the callee's ring.  It is `callOkTNG_of_IP`
at `envR := envb`, `envA := env`, `Pe := PeS P [b ~ ~] st`, `Pf := PfS Pf [b ~ ~]`: the nested
compile of `c` is the induction hypothesis `CCBelowD` at the bells in progress of the member run
(`above_memS`), and the push of `sof` returns `|` by `sof_off_ana` from `SofOffTest`. -/
theorem callOkTNG_one {env envb : CallEnv} {SC0 MO0 CODE JETS CALLS JH COLE : Noun} {inl : Noun → Option Nomm}
    {ht : Noun → Nat} {D : Bell → Prop} {b : Bell} {P Pf : Noun → Prop} {st : St Noun NeedOrd} {xs : GenRest}
    (hana : CodeAna CODE) (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {ms : Option Nomm} {p q : Nomm} {c : Bell} {k : Option Noun}
    (hro : RinOk (envb.ring c)) (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hok : OneCallOk env envb CODE JH ht D b c)
    (hkn : (∀ u v, k ≠ some (C u v)) → ∃ nb, envb.need c = some nb)
    (hcp : CallCode CODE envb p) (hcq : CallCode CODE envb q) (hsf : ∀ nb, SoundFarRet (made p ms) nb CODE)
    (hso : SofOffTest envb CODE ms p q c k) :
    CallOkTNG envb CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
      (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st xs)
      (ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st xs)) ms p q c k := by
  obtain ⟨hcd, hc, hhot, hD, hlt, hne, hsu⟩ := hok
  have hcb : c.toNoun ≠ b.toNoun := fun e => Nat.lt_irrefl _ (e ▸ hlt)
  have hS : ∀ k ∈ tapList (setOne b.toNoun), ht k = ht b.toNoun := by
    intro k hk; rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk]
  have hPS : ∀ k ∈ tapList (setOne b.toNoun), ¬ P k := by
    intro k hk hp; rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk] at hp
    exact Nat.lt_irrefl _ (hab.2 _ (hab.1 _ hp))
  have hbell : ∀ k ∈ tapList (setOne b.toNoun), ∃ b' : Bell, b'.toNoun = k := by
    intro k hk; rw [tapList_setOne] at hk; exact ⟨b, (List.mem_singleton.1 hk).symm⟩
  have hnpf : ¬ PfS Pf (setOne b.toNoun) c.toNoun := by
    rintro (h | h)
    · exact Nat.lt_asymm hlt (hab.2 _ h)
    · rw [tapList_setOne] at h; exact hcb (List.mem_singleton.1 h)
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
    (fun hk' => hIH c _ _ _ nb hD hlt (above_memS hab hS hlt) (ctxK_memD _ _ _ _ _ _ _ _)
      (by rw [← hne]; rwa [memoNeed_cne hk'] at hnb))
    (fun _ => hnpf)).1

/-- **`OneRunS` at a one-bell callee whose nomm holds direct calls** (K25: `hstep` of
`oneRunS_of_step` discharged), at every `(P, Pf)` above the bell and under the induction hypothesis
`CCBelowD` (the two premises of the last conjunct of `OneCalleeS`): from the state facts
(`InlGateSt`, `CodeAna`), the class `HintOkM` of the nomm, the rings of `envb` those of `call.cole`
(conjuncts of `OneCalleeS`), and the STATIC facts of the calls: `OneCallOk` at every callee
(`hintBells`), a need at every callee whose need the call reads (`hintKeyBells`), the code entry of
the trap of every constant `%mean`, and at every direct call `SofOffTest`, at every `%mean` a
constant (`HintAll`).  `+sound` is `sfSnd CODE`.  With no direct call it is `oneRunS_of_noCall`. -/
theorem oneRunS_of_calls {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 MO0 COLE : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) {ht : Noun → Nat} {D : Bell → Prop} (P Pf : Noun → Prop)
    (hab : Above ht (ht b.toNoun) P Pf)
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D (ht b.toNoun))
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm) (hn : HintOkM nm = true) (hana : CodeAna CODE)
    (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hb : ∀ c ∈ hintBells nm, OneCallOk env envb CODE JH ht D b c)
    (hk : ∀ c ∈ hintKeyBells nm, ∃ nb, envb.need c = some nb)
    (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hns : HintAll (SofOffTest envb CODE) (fun c k => (meanKonst envb c k).isSome = true) Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf :=
  oneRunS_of_step G env envb b nm P Pf (fun hp => Nat.lt_irrefl _ (hab.2 _ (hab.1 _ hp))) hsc hinl
    (St.empty : St Noun NeedOrd) rfl hn hana
    (F := OneCallOk env envb CODE JH ht D b) (K := fun c => ∃ nb, envb.need c = some nb)
    (Q := SofOffTest envb CODE) (fun c h => ⟨_, codeOf_of_pure h.1⟩)
    (fun x hA hR ms p q c k hf hkk hcp hcq hsf hq =>
      callOkTNG_one hana hab hIH hcs (hring c) (hcole c) hf hkk hcp hcq hsf hq)
    hb hk hmean hns

/-- **The table's disjunct `OneCalleeS` from the model's facts and the static facts of the calls**
(K25): every conjunct of `OneCalleeS` but the last is taken as it stands (at `+sound`
`sfSnd CODE`), and the last, `OneRunS` at every `(P, Pf)` above the bell under `CCBelowD`, is
`oneRunS_of_calls`.  So for a one-bell callee with no soft event the table asks: the state facts
`InlGateSt` and `CodeAna`, the model's compile, and the static facts `OneCallOk` / `SofOffTest` of
its direct calls. -/
theorem oneCalleeS_of_calls {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 MO0 COLE : Noun} {inl : Noun → Option Nomm}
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
    (hn : HintOkM nm = true)
    (hb : ∀ c ∈ hintBells nm, OneCallOk env envb CODE JH ht D ⟨Sock.mk cape DATA, FOL⟩ c)
    (hk : ∀ c ∈ hintKeyBells nm, ∃ nb, envb.need c = some nb)
    (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hns : HintAll (SofOffTest envb CODE) (fun c k => (meanKonst envb c k).isSome = true) Option.none nm) :
    OneCalleeS env SC0 MO0 CODE JETS CALLS JH inl ht D ⟨Sock.mk cape DATA, FOL⟩ :=
  ⟨cape, DATA, FOL, nm, envb, sfSnd CODE, fuel, nex, g1, ord, nedF, g2, st, rfl, hsc, hinl, hcalls, hrunL, hcol,
    hargs, hnoar, hsur, hfin, hneed, hring, ⟨COLE, hcs, hcole⟩, fun P Pf hab hIH =>
      oneRunS_of_calls G env envb _ nm P Pf hab hIH ⟨_, hsc⟩ hinl hn hana hring hcs hcole hb hk hmean hns⟩

end Compiler
end Formalization
