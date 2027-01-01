import proofs.Sound.Backward.BwdHyb
import proofs.Sound.Run.RunSeven
import proofs.Sound.Compile.FinCompose
import proofs.Sound.Compile.FinMono
import proofs.Sound.Backward.BwdArgs
import proofs.Sound.Backward.BwdSure
import proofs.Sound.Backward.BwdPure
import proofs.Sound.Run.RunBlurTrace
import proofs.Sound.Run.RunSoftEmit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): route (B), the converse from a forward law over abstract call answers

(RUN) (`RunEq`, `proofs/Sound/Run/RunLaw.lean`) compares the code with the reference `nommF libT (A 0) code fuel`,
which answers a direct call by the reference of the callee with less fuel.  Here the SAME law is stated over the
reference `nommO libT (A 0) ask (mkOf mk0)` (`BwdRet.lean`), whose direct calls are answered by an abstract `ask` and
whose indirect calls by an abstract `mk0`:

* `AskOK env code ask mk0`: **what the law takes of the answers**.  `prod`, `prodN`: a product of an answer is a
  product of the reference (so `Fits` and `SoundAt`, which speak of the products of the reference, stay as
  they are); `pure`: (PURE) of the answers; `sure`: (SURE) of the answers; `read`: (SURE-READ) of the answers;
  `tr`: an answer does not read the content of mean frames (`nommF_blur`).
* `OracleO O code need rts ask mk0`: **the oracle answers what `ask` and `mk0` answer**: the clauses of `OracleAt`
  with "`ask t x b = some r`" in the place of "the reference returns `r` with less than `n` fuel", and the oracle
  reads the shapes of the table `rts` at every state (`OracleRetsLe`, `BwdMono.lean`).
* `RunEqO`: **the abstract forward law at one call of `$`**: `RunEq` with no fuel; it is indexed by the answers.
* `askT code fk`, `mkT fk0`, `totO fk fk0 O`: **a totalization**: the limit of the reference where it returns, the
  fake answer `fk t` (`fk0`) where it does not; and the oracle that answers as `O` where `O` answers and the fake
  elsewhere.  `askOK_tot`: a totalization has `AskOK` when the facts of the analysis hold in their TOTAL form:
  (PURE-T), (SURE-T), (SURE-READ-T).  `oracleO_tot`: the totalization of an exact oracle is right for the
  totalized answers (no hypothesis but exactness).

The proof of `RunEqO` is not in this file: it is `runEqO_of_runEqA` of `BwdBridge.lean`, from the law of `+run`
over a table of answers. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The abstract law -/

/-- An indirect call answered at the empty trace, seen from the trace `t` (`minkF_trace`). -/
def mkOf (mk0 : Noun → Noun → Option Tone) : Trace → Noun → Noun → Option Tone :=
  fun t u f => (mk0 u f).map (Tone.app t)

/-- **What the abstract law takes of the answers.** -/
structure AskOK (env : CallEnv) (code : Bell → Option Nomm) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone) (gul : Noun := A 0) : Prop where
  prod : ∀ t x b v, ask t x b = some (Tone.zero v) →
    ∃ nb m, code b = some nb ∧ nommF libT gul code m t x nb = some (Tone.zero v)
  prodN : ∀ u f v, mk0 u f = some (Tone.zero v) → ∃ m, minkF libT gul m [] u f = some (Tone.zero v)
  pure : ∀ b nb, (env.pure b = true ∨ env.cod b = some true) → code b = some nb → ∀ x, SkaModel.Fits b.less x →
    ∀ t r, ask t x b = some r → ∃ v, r = Tone.zero v
  sure : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
    ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → hasPartsOrd ned x = false →
    ∀ t r, ask t x b = some r → r = Tone.two t
  read : ∀ b nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ z a,
    sureAt z (env.sure b) b.less = some true → slot? z x = some (Noun.atom a) →
    ∀ t r, ask t x b = some r → r = Tone.two t
  tr : ∀ b x t t', t.map blurFrame = t'.map blurFrame → RunSpec.blur (ask t x b) = RunSpec.blur (ask t' x b)

/-- **The oracle answers what `ask` and `mk0` answer**: `OracleAt` with no fuel. -/
structure OracleO (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd)
    (rts : Bell → Option Rets)
    (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone) (gul : Noun := A 0) : Prop where
  args : ∀ st b nm x vals t r, code b = some nm → SkaModel.Fits b.less x →
    (need b).bind (fun nd => split nd x) = some vals → ask t x b = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r, code b = some nm → SkaModel.Fits b.less x → ask t x b = some r →
    sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r, code b = some nm → need b = some nd → SkaModel.Fits b.less x →
    Reb nd b.less x y → ask t x b = some r → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r, mk0 u f = some r → O.nok st u f gul = some (r, st)
  trace : ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)
  /-- the oracle reads the shapes of the table `rts` (the shapes the code was compiled against) -/
  rets : OracleRetsLe O rts

/-- `eqRUNS` over the abstract reference.  `mine` is the shape the function returns in (`KS` toward `%done` is
`doneK w mine v`), as in `eqRUNSA` (`proofs/Sound/Run/RunSoft.lean`). -/
def eqRUNSO (w : World σ) (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone)
    (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form)
    (rs : List Rider) (gul : Noun := A 0) (mine : Rets := Rets.one) : Eqn :=
  RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommO libT gul ask (mkOf mk0) w.trace subj nm with
  | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs (mine := mine)
  | r => r

/-- **(RUN) at one call of `$`, over abstract call answers**: `RunEq` (`proofs/Sound/Run/RunLaw.lean`) with the fuel
gone. Indexed by the answers `ask`, `mk0`; scoped by "the abstract reference returns". -/
def RunEqO (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (sa sb : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) (mine : Rets := Rets.one) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    AskOK (gul := gul) env code ask mk0 → OracleO (gul := gul) w.O code env.need env.rets ask mk0 → Fits (gul := gul) code nm subj →
    (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommO libT gul ask (mkOf mk0) w.trace subj nm).isSome = true →
    ∃ f', (eqRUNSO (gul := gul) w ask mk0 sa sb nm goal nex subj f f' rs (mine := mine)).blur.holds

/-! ## 2. The present law is an instance -/

theorem mkOf_fuel (n : Nat) : mkOf (fun u f => minkF libT gul n [] u f) = minkF libT gul n := by
  funext t u f
  exact (minkF_trace libT gul n t u f).symm

/-! ## 3. Two references that differ by answers that are no products -/

theorem tbind_bad {Bad : Tone → Prop} (hB : ∀ v, ¬ Bad (Tone.zero v)) {o o' : Option Tone}
    {k k' : Noun → Option Tone} {r : Tone} (ho : ∀ r, o' = some r → o = some r ∨ Bad r)
    (hk : ∀ a r, k' a = some r → k a = some r ∨ Bad r) (h : tbind o' k' = some r) :
    tbind o k = some r ∨ Bad r := by
  cases ho' : o' with
  | none => rw [ho'] at h; cases h
  | some w =>
    rw [ho'] at h
    rcases ho w ho' with e | b
    · rw [e]
      cases w with
      | zero a => exact hk a r h
      | one x => exact Or.inl h
      | two x => exact Or.inl h
    · cases w with
      | zero a => exact (hB a b).elim
      | one x => cases h; exact Or.inr b
      | two x => cases h; exact Or.inr b

/-! ## 4. The limit of the reference and its totalizations -/

/-- The answers of the limit of the reference: what the callee returns with some fuel. -/
noncomputable def askL (code : Bell → Option Nomm) (gul : Noun := A 0) : Trace → Noun → Bell → Option Tone :=
  fun t x b => refS (gul := gul) code b x t

/-- **What the reference over the limit answers returns, the reference returns.** -/
theorem nommF_of_askL (code : Bell → Option Nomm) {nm : Nomm} {t : Trace} {s : Noun} {r : Tone}
    (h : nommO libT gul (askL (gul := gul) code) (mkOf (refN (gul := gul))) t s nm = some r) :
    ∃ m, nommF libT gul code m t s nm = some r := by
  refine (nommO_ev code gul (fun t s b r h => ?_) (fun t s f r h => ?_) nm t s r h).exists
  · obtain ⟨nb, m, hb, hr⟩ := refS_some (gul := gul) h
    obtain ⟨m0, h0⟩ := Ev.nommF (lib := libT) hr
    exact ⟨m0, fun k hk => by
      show ((code b).bind fun nb => nommF libT gul code k t s nb) = some r
      rw [hb]; exact h0 k hk⟩
  · have h' : (refN (gul := gul) s f).map (Tone.app t) = some r := h
    obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨m, hm⟩ := refN_some (gul := gul) hr0
    exact Ev.minkF (by rw [minkF_trace, hm]; rfl)

/-- **A totalization of the direct calls**: the limit of the reference where it returns, the fake `fk t`
elsewhere. -/
noncomputable def askT (code : Bell → Option Nomm) (fk : Trace → Tone) (gul : Noun := A 0) : Trace → Noun → Bell → Option Tone :=
  fun t x b =>
    match refS (gul := gul) code b x t with
    | some r => some r
    | none => some (fk t)

/-- **A totalization of the indirect calls.** -/
noncomputable def mkTAt (gul : Noun) (fk0 : Tone) : Noun → Noun → Option Tone :=
  fun u f =>
    match refN (gul := gul) u f with
    | some r => some r
    | none => some fk0

theorem askT_some {code : Bell → Option Nomm} {fk : Trace → Tone} {t : Trace} {x : Noun} {b : Bell} {r : Tone}
    (h : refS (gul := gul) code b x t = some r) : askT (gul := gul) code fk t x b = some r := by
  unfold askT; rw [h]

theorem askT_none {code : Bell → Option Nomm} {fk : Trace → Tone} {t : Trace} {x : Noun} {b : Bell}
    (h : refS (gul := gul) code b x t = none) : askT (gul := gul) code fk t x b = some (fk t) := by
  unfold askT; rw [h]

theorem mkT_some {fk0 : Tone} {u f : Noun} {r : Tone} (h : refN (gul := gul) u f = some r) : mkTAt gul fk0 u f = some r := by
  unfold mkTAt; rw [h]

theorem mkT_none {fk0 : Tone} {u f : Noun} (h : refN (gul := gul) u f = none) : mkTAt gul fk0 u f = some fk0 := by
  unfold mkTAt; rw [h]

/-- **A fake answer**: a class `Bad` of outcomes that holds no product, holds the fakes, and fakes that do not
read the content of mean frames. -/
structure FakeOK (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop) : Prop where
  np : ∀ v, ¬ Bad (Tone.zero v)
  bad : ∀ t, Bad (fk t)
  bad0 : ∀ t, Bad (Tone.app t fk0)
  tr : ∀ t t', t.map blurFrame = t'.map blurFrame → RunSpec.blur (some (fk t)) = RunSpec.blur (some (fk t'))

/-- The totalization that fakes a crash with the trace of the call. -/
theorem fakeCrash : FakeOK Tone.two (Tone.two []) (fun r => ∃ x, r = Tone.two x) where
  np := fun v h => by obtain ⟨x, hx⟩ := h; cases hx
  bad := fun t => ⟨t, rfl⟩
  bad0 := fun t => ⟨_, rfl⟩
  tr := fun t t' h => blur_two h

/-- The totalization that fakes a block. -/
theorem fakeBlock : FakeOK (fun _ => Tone.one (A 0)) (Tone.one (A 0)) (fun r => ∃ x, r = Tone.one x) where
  np := fun v h => by obtain ⟨x, hx⟩ := h; cases hx
  bad := fun _ => ⟨_, rfl⟩
  bad0 := fun _ => ⟨_, rfl⟩
  tr := fun _ _ _ => rfl

/-- **A totalization has what the abstract law takes of the answers, when the facts of the analysis hold in
their TOTAL form**: (PURE-T), (SURE-T), (SURE-READ-T).  This is where they enter route (B). -/
theorem askOK_tot {env : CallEnv} {code : Bell → Option Nomm} {fk : Trace → Tone} {fk0 : Tone}
    {Bad : Tone → Prop} (hf : FakeOK fk fk0 Bad) (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b)) :
    AskOK (gul := gul) env code (askT (gul := gul) code fk) (mkTAt gul fk0) where
  prod := fun t x b v h => by
    cases hS : refS (gul := gul) code b x t with
    | some r =>
      rw [askT_some hS] at h
      cases h
      exact refS_some (gul := gul) hS
    | none =>
      rw [askT_none hS] at h
      have e : fk t = Tone.zero v := Option.some.inj h
      exact (hf.np v (e ▸ hf.bad t)).elim
  prodN := fun u f v h => by
    cases hN : refN (gul := gul) u f with
    | some r =>
      rw [mkT_some hN] at h
      cases h
      exact refN_some (gul := gul) hN
    | none =>
      rw [mkT_none hN] at h
      have e : fk0 = Tone.zero v := Option.some.inj h
      have hb := hf.bad0 []
      rw [e] at hb
      exact (hf.np v hb).elim
  pure := fun b nb hp hb x hx t r h => by
    obtain ⟨m, v, hv⟩ := hpT b nb hp hb x hx t
    rw [askT_some (refS_eq hb hv)] at h
    exact ⟨v, (Option.some.inj h).symm⟩
  sure := fun b ned hn hs nb hb x hx hp t r h => by
    obtain ⟨m, hm⟩ := hsT b ned hn hs nb hb x hx hp t
    rw [askT_some (refS_eq hb hm)] at h
    exact (Option.some.inj h).symm
  read := fun b nb hb x hx z a h1 h2 t r h => by
    obtain ⟨m, hm⟩ := hrT b nb hb x hx z a h1 h2 t
    rw [askT_some (refS_eq hb hm)] at h
    exact (Option.some.inj h).symm
  tr := fun b x t t' ht => by
    have hb := refS_blur (gul := gul) code b x ht
    cases h1 : refS (gul := gul) code b x t with
    | some r =>
      cases h2 : refS (gul := gul) code b x t' with
      | some r' =>
        rw [askT_some h1, askT_some h2]
        rw [h1, h2] at hb
        exact hb
      | none =>
        rw [h1, h2] at hb
        have := blur_isSome hb
        cases this
    | none =>
      cases h2 : refS (gul := gul) code b x t' with
      | some r' =>
        rw [h1, h2] at hb
        have := blur_isSome hb
        cases this
      | none =>
        rw [askT_none h1, askT_none h2]
        exact hf.tr t t' ht

/-- **The totalization of an oracle**: `O` where it answers, the fake elsewhere (at the scry gate `0`). -/
noncomputable def totO (fk : Trace → Tone) (fk0 : Tone) (O : Oracle σ) (gul : Noun := A 0) : Oracle σ :=
  ⟨fun st b m vals t g =>
    match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then some (fk t, st) else none,
   fun st u f g =>
    match O.nok st u f g with
    | some a => some a
    | none => if g = gul then some (fk0, st) else none,
   O.rets⟩

section Tot

variable {fk : Trace → Tone} {fk0 : Tone} {O : Oracle σ}

theorem totO_call_some {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} {a : Tone × σ}
    (h : O.call st b m vals t g = some a) : (totO (gul := gul) fk fk0 O).call st b m vals t g = some a := by
  show (match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then some (fk t, st) else none) = some a
  rw [h]

theorem totO_call_none {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun}
    (h : O.call st b m vals t g = none) :
    (totO (gul := gul) fk fk0 O).call st b m vals t g = if g = gul then some (fk t, st) else none := by
  show (match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then some (fk t, st) else none) = _
  rw [h]

theorem totO_nok_some {st : σ} {u f g : Noun} {a : Tone × σ} (h : O.nok st u f g = some a) :
    (totO (gul := gul) fk fk0 O).nok st u f g = some a := by
  show (match O.nok st u f g with
    | some a => some a
    | none => if g = gul then some (fk0, st) else none) = some a
  rw [h]

theorem totO_nok_none {st : σ} {u f g : Noun} (h : O.nok st u f g = none) :
    (totO (gul := gul) fk fk0 O).nok st u f g = if g = gul then some (fk0, st) else none := by
  show (match O.nok st u f g with
    | some a => some a
    | none => if g = gul then some (fk0, st) else none) = _
  rw [h]

/-- **An oracle is below its totalization.** -/
theorem totO_le (fk : Trace → Tone) (fk0 : Tone) (O : Oracle σ) : OracleLe O (totO (gul := gul) fk fk0 O) :=
  ⟨fun _ _ _ _ _ _ _ h => totO_call_some (gul := gul) h, fun _ _ _ _ _ h => totO_nok_some (gul := gul) h,
    fun _ => rfl⟩

theorem not_sameAnswer_none {a : Tone × σ} (h : sameAnswer (none : Option (Tone × σ)) (some a)) : False := by
  have := blur_isSome h.1
  cases this

theorem not_sameAnswer_some {a : Tone × σ} (h : sameAnswer (some a) (none : Option (Tone × σ))) : False := by
  have := blur_isSome h.1
  cases this

/-- **The totalization of an exact oracle is right for the totalized answers.**  Where `O` answers, the answer
is a return of the reference (backward), which the totalized answers repeat; where `O` does not answer, the
reference does not return (forward, at every fuel), so the totalized answer is the fake, which is what the
totalized oracle gives. -/
theorem oracleO_tot {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {rts : Bell → Option Rets}
    {Bad : Tone → Prop}
    (hO : OracleX (gul := gul) O code need rts) (hf : FakeOK fk fk0 Bad) :
    OracleO (gul := gul) (totO (gul := gul) fk fk0 O) code need rts (askT (gul := gul) code fk) (mkTAt gul fk0) where
  rets := hO.bwd.rets.of_rets fun _ => rfl
  args := fun st b nm x vals t r hb hx hv hask => by
    cases hc : O.call st b false vals t gul with
    | some a =>
      obtain ⟨m, r', hr', hsa⟩ := hO.bwd.args st b nm x vals t a hb hx hv hc
      rw [askT_some (refS_eq hb hr')] at hask
      cases hask
      rw [totO_call_some hc]
      exact hsa
    | none =>
      have hS : refS (gul := gul) code b x t = none := by
        cases hS : refS (gul := gul) code b x t with
        | none => rfl
        | some r'' =>
          obtain ⟨nm', m, hb', hr⟩ := refS_some (gul := gul) hS
          rw [hb] at hb'
          cases hb'
          have h1 := (hO.fwd (m + 1)).args st b nm x vals t r'' m (Nat.lt_succ_self m) hb hx hv hr
          rw [hc] at h1
          exact (not_sameAnswer_none h1).elim
      rw [askT_none hS] at hask
      cases hask
      rw [totO_call_none hc, ite_eq_left rfl]
      exact ⟨rfl, rfl⟩
  subj := fun st b nm x t r hb hx hask => by
    cases hc : O.call st b true [x] t gul with
    | some a =>
      obtain ⟨m, r', hr', hsa⟩ := hO.bwd.subj st b nm x t a hb hx hc
      rw [askT_some (refS_eq hb hr')] at hask
      cases hask
      rw [totO_call_some hc]
      exact hsa
    | none =>
      have hS : refS (gul := gul) code b x t = none := by
        cases hS : refS (gul := gul) code b x t with
        | none => rfl
        | some r'' =>
          obtain ⟨nm', m, hb', hr⟩ := refS_some (gul := gul) hS
          rw [hb] at hb'
          cases hb'
          have h1 := (hO.fwd (m + 1)).subj st b nm x t r'' m (by omega) hb hx hr
          rw [hc] at h1
          exact (not_sameAnswer_none h1).elim
      rw [askT_none hS] at hask
      cases hask
      rw [totO_call_none hc, ite_eq_left rfl]
      exact ⟨rfl, rfl⟩
  soft := fun st b nm nd x y t r hb hn hx hreb hask => by
    cases hc : O.call st b true [y] t gul with
    | some a =>
      obtain ⟨m, r', hr', hsa⟩ := hO.bwd.soft st b nm nd x y t a hb hn hx hreb hc
      rw [askT_some (refS_eq hb hr')] at hask
      cases hask
      rw [totO_call_some hc]
      exact hsa
    | none =>
      have hS : refS (gul := gul) code b x t = none := by
        cases hS : refS (gul := gul) code b x t with
        | none => rfl
        | some r'' =>
          obtain ⟨nm', m, hb', hr⟩ := refS_some (gul := gul) hS
          rw [hb] at hb'
          cases hb'
          have h1 := (hO.fwd (m + 1)).soft st b nm nd x y t r'' m (by omega) hb hn hx hreb hr
          rw [hc] at h1
          exact (not_sameAnswer_none h1).elim
      rw [askT_none hS] at hask
      cases hask
      rw [totO_call_none hc, ite_eq_left rfl]
      exact ⟨rfl, rfl⟩
  nok := fun st u f r hmk => by
    cases hc : O.nok st u f gul with
    | some a =>
      obtain ⟨m, r', hr', ha⟩ := hO.bwd.nok st u f a hc
      rw [mkT_some (refN_eq hr')] at hmk
      cases hmk
      rw [totO_nok_some hc, ha]
    | none =>
      have hN : refN (gul := gul) u f = none := by
        cases hN : refN (gul := gul) u f with
        | none => rfl
        | some r'' =>
          obtain ⟨m, hr⟩ := refN_some (gul := gul) hN
          have h1 := (hO.fwd (m + 1)).nok st u f r'' m (Nat.lt_succ_self m) hr
          rw [hc] at h1
          cases h1
      rw [mkT_none hN] at hmk
      cases hmk
      rw [totO_nok_none hc, ite_eq_left rfl]
  trace := fun st b m vals t t' g ht => by
    have h := (hO.fwd 0).trace st b m vals t t' g ht
    cases h1 : O.call st b m vals t g with
    | some a =>
      cases h2 : O.call st b m vals t' g with
      | some a' =>
        rw [totO_call_some h1, totO_call_some h2]
        rw [h1, h2] at h
        exact h
      | none =>
        rw [h1, h2] at h
        exact (not_sameAnswer_some h).elim
    | none =>
      cases h2 : O.call st b m vals t' g with
      | some a' =>
        rw [h1, h2] at h
        exact (not_sameAnswer_none h).elim
      | none =>
        rw [totO_call_none h1, totO_call_none h2]
        by_cases hg : g = gul
        · rw [ite_eq_left hg, ite_eq_left hg]
          exact ⟨hf.tr t t' ht, rfl⟩
        · rw [ite_eq_right hg, ite_eq_right hg]
          exact ⟨rfl, rfl⟩

end Tot

/-! ## 5. The converse from the forward law at two totalizations -/

/-- **The closed code that returns under an oracle returns the same under a larger one.** -/
theorem Run_mono {O O' : Oracle σ} (hle : OracleLe O O') (st : σ) (trace : Trace) (s : GenSf TM) (t : Jmp)
    (rq : List Req) (r : Tone) (h : Run (gul := gul) (World.enter O st trace) s t rq = some r) :
    Run (gul := gul) (World.enter O' st trace) s t rq = some r := by
  unfold Run at h ⊢
  obtain ⟨⟨s1, rq1, store1⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨g1, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Option.bind_eq_some_iff.2 ⟨(s1, rq1, store1), hx, Option.bind_eq_some_iff.2 ⟨g1, hg,
    Option.map_eq_some_iff.2 ⟨y, runFrom_mono hle _ _ _ _ _ _ _ y hy, rfl⟩⟩⟩

/-- **The abstract law at the root call toward `%done`, `mono` `&`**: the closed code is the code of `+run`
itself (no soft call is open), so no law 5.7 is taken. -/
def RunDoneOH (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone),
    AskOK (gul := gul) env code ask mk0 → OracleO (gul := gul) O code env.need env.rets ask mk0 → Fits (gul := gul) code nm subj →
    (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
    RunSpec.blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)) =
      RunSpec.blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-- The root form at `mono` `&` from the law at one call of `$`. -/
theorem runDoneOH_of_runEqO {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {s1 : GenSf TM} {nex : NextL LS}
    (hr : runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (h : RunEqO (gul := gul) env code nm CGoalL.done (GenSf.ofGen gen0) s1 nex) :
    RunDoneOH (gul := gul) env code nm s1 nex := by
  have hP := post_gen0_mono (gul := gul) env snd code nm hc hen nex s1 hr
  have hok1 := hP.ok
  obtain ⟨hsoft1, _⟩ := liftS_soft (m := runLCHR env snd true nm CGoalL.done [])
    (s := GenSf.ofGen gen0) (s' := s1) (a := nex) hr
  have hsn1 : SoftNone s1 := fun x => by rw [hsoft1]; exact HoonMap.get_empty x
  have hsf1 : softFree s1 = true := softFree_of_none hsn1
  intro σ O st trace subj ask mk0 hA hO hF hs
  obtain ⟨f', he⟩ := h (World.enter O st trace) subj [] ask mk0 whole
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hA hO hF
    (fun _ hx => by cases hx) hs
  have he' : RunSpec.blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th
        (about subj nex.th.there nex.laz whole ++ riders nex.th.there [])) =
      RunSpec.blur (match nommO libT gul ask (mkOf mk0) trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) (World.enter O st trace) (GenSf.ofGen gen0) CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz whole ++ riders nex.th.there [] =
      about subj nex.th.there nex.laz whole := by
    simp [riders]
  rw [e1, RunS_free _ hok1 hsf1] at he'
  rw [he']
  cases hn : nommO libT gul ask (mkOf mk0) trace subj nm with
  | none => rfl
  | some r => cases r <;> rfl

end Formalization.SkaModel.RunSpec
