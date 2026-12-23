import lemmas.Bwd.BwdTop
import lemmas.Bwd.BwdSure
import lemmas.Bwd.BwdPure
import lemmas.RunS.RunBlurTrace
import lemmas.RunS.RunSoftEmit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part nineteen: route (B), the converse from a forward law over abstract call answers (track BWD, run two, 2026-12-22)

Finding 7.3 of run one, made formal.  RN1's (RUN) (`RunEq`, `RunS/RunLaw.lean`) compares the code with the
reference `nommF libT (A 0) code fuel`, which answers a direct call by the reference of the callee with less
fuel.  Here the SAME law is stated over the reference `nommO libT (A 0) ask (mkOf mk0)` (`BwdRet.lean`), whose
direct calls are answered by an abstract `ask` and whose indirect calls by an abstract `mk0`:

* `AskOK env code ask mk0`: **what the law takes of the answers**.  `prod`, `prodN`: a product of an answer is a
  product of the reference (so `Fits`, `SupOK`, `SoundAt`, which speak of the products of the reference, stay as
  they are); `pure`: (PURE) of the answers; `sure`: (SURE) of the answers; `read`: (SURE-READ) of the answers;
  `tr`: an answer does not read the content of mean frames (`nommF_blur`).
* `OracleO O code need ask mk0`: **the oracle answers what `ask` and `mk0` answer**: the clauses of `OracleAt`
  with "`ask t x b = some r`" in the place of "the reference returns `r` with less than `n` fuel".
* `RunEqO`: **the abstract forward law at one call of `$`**: `RunEq` with no fuel; it is indexed by the answers.
  `RunDoneO`: the same at the root call toward `%done`, for the closed code (the shape of `run_done_enter`).
* `runEq_of_runEqO`: **the present law is an instance**: at the fuel `n + 1` take `ask := askF code (A 0) n` and
  `mk0 := minkF libT (A 0) n []`.  The premises about the answers are then `EnvOK.pure`, `EnvOK.sure` and
  `SureRead` as RN1 has them, and the oracle premise is `OracleAt` at `n + 1`.  So a walk that proves `RunEqO`
  gives track FIN what it reads today.
* `askT code fk`, `mkT fk0`, `totO fk fk0 O`: **a totalization**: the limit of the reference where it returns, the
  fake answer `fk t` (`fk0`) where it does not; and the oracle that answers as `O` where `O` answers and the fake
  elsewhere.  `askOK_tot`: a totalization has `AskOK` when the facts of the analysis hold in their TOTAL form:
  (PURE-T), (SURE-T), (SURE-READ-T).  `oracleO_tot`: the totalization of an exact oracle is right for the
  totalized answers (no hypothesis but exactness).
* **`runBwdDone_of_abs`**: (RUN-BWD) at the root (`RunBwdDone`, the premise of `finBwdX_of_steps`) from
  `RunDoneO` at TWO totalizations, the one that fakes a crash and the one that fakes a block: the code returns
  the same `a` under both totalized oracles (they are above `O`, `Run_mono`), the forward law makes `a` the
  outcome of both totalized references, and where the true reference does not return those are a crash and a
  block (`nommO_bad`), which no `a` is at once.
* `finBwd_of_abs`: (BWD) of a function by arguments, `FinBwd`, from the abstract law at the root, the three total
  facts, track FIN's laws of the pieces, and (NEED-DET) in its two directions.

NOT here: a proof of `RunEqO`.  It is RN1's walk restated (the price is measured on a scratch copy, report
section 11). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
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

/-- `eqRUNS` over the abstract reference. -/
def eqRUNSO (w : World σ) (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone)
    (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form)
    (rs : List Rider) (gul : Noun := A 0) : Eqn :=
  RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommO libT gul ask (mkOf mk0) w.trace subj nm with
  | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
  | r => r

/-- **(RUN) at one call of `$`, over abstract call answers**: `RunEq` (`RunS/RunLaw.lean`) with the fuel gone.
Indexed by the answers `ask`, `mk0`; scoped by "the abstract reference returns". -/
def RunEqO (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (sa sb : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    AskOK (gul := gul) env code ask mk0 → OracleO (gul := gul) w.O code env.need ask mk0 → FitsS (gul := gul) code sup nm subj →
    (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommO libT gul ask (mkOf mk0) w.trace subj nm).isSome = true →
    ∃ f', (eqRUNSO (gul := gul) w ask mk0 sa sb nm goal nex subj f f' rs).blur.holds

/-- **The abstract law at the root call toward `%done`, for the closed code** (the shape of `run_done_enter`,
`Fin/FinCompose.lean`). -/
def RunDoneO (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone) (f : Form),
    AskOK (gul := gul) env code ask mk0 → OracleO (gul := gul) O code env.need ask mk0 → Fits (gul := gul) code nm subj →
    (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
    Closes (World.enter O st trace) s1 (about subj nex.th.there nex.laz f) = true →
    SoftEmit (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f) →
    RunSpec.blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) =
      RunSpec.blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-- The root form from the law at one call of `$` and law 5.7 (`SoftEmit`, a premise of the root form). -/
theorem runDoneO_of_runEqO {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {s1 : GenSf TM}
    {nex : NextL LS} (h : RunEqO (gul := gul) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex) :
    RunDoneO (gul := gul) env code nm s1 nex := by
  intro σ O st trace subj ask mk0 f hA hO hF hs hC1 hE1
  have hL := hE1 hC1 hO.trace
  obtain ⟨f', he⟩ := h (World.enter O st trace) subj [] ask mk0 f
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hA hO (FitsS.ofNone hF)
    (fun _ hx => by cases hx) hs
  have he' : RunSpec.blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th
        (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      RunSpec.blur (match nommO libT gul ask (mkOf mk0) trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) (World.enter O st trace) (GenSf.ofGen gen0) CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  rw [hL, he']
  cases hn : nommO libT gul ask (mkOf mk0) trace subj nm with
  | none => rfl
  | some r => cases r <;> rfl

/-! ## 2. The present law is an instance -/

theorem mkOf_fuel (n : Nat) : mkOf (fun u f => minkF libT gul n [] u f) = minkF libT gul n := by
  funext t u f
  exact (minkF_trace libT gul n t u f).symm

/-- The answers of the reference with the fuel `n` have what the abstract law takes, by the premises of RN1's
law as they are. -/
theorem askOK_fuel {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) (n : Nat) :
    AskOK (gul := gul) env code (askF code gul n) (fun u f => minkF libT gul n [] u f) where
  prod := fun t x b v h => by
    have h' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some (Tone.zero v) := h
    cases hb : code b with
    | none => rw [hb] at h'; cases h'
    | some nb => rw [hb] at h'; exact ⟨nb, n, rfl, h'⟩
  prodN := fun u f v h => ⟨n, h⟩
  pure := fun b nb hp hb x hx t r h => by
    have h' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some r := h
    rw [hb] at h'
    exact hen.pure b nb hp hb x hx n t r h'
  sure := fun b ned hn hs nb hb x hx hp t r h => by
    have h' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some r := h
    rw [hb] at h'
    exact hen.sure b ned hn hs nb hb x hx hp n t r h'
  read := fun b nb hb x hx z a h1 h2 t r h => by
    have h' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some r := h
    rw [hb] at h'
    exact hsr b nb hb x hx z a h1 h2 n t r h'
  tr := fun b x t t' ht => by
    show RunSpec.blur ((code b).bind fun nb => nommF libT gul code n t x nb) =
      RunSpec.blur ((code b).bind fun nb => nommF libT gul code n t' x nb)
    cases code b with
    | none => rfl
    | some nb => exact nommF_blur code gul n t t' x nb ht

/-- The oracle by fuel at `n + 1` is right for the answers of the reference with the fuel `n`. -/
theorem oracleO_fuel {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {n : Nat}
    (h : OracleAt (gul := gul) O code need (n + 1) 0) :
    OracleO (gul := gul) O code need (askF code gul n) (fun u f => minkF libT gul n [] u f) where
  args := fun st b nm x vals t r hb hx hv h' => by
    have h'' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some r := h'
    rw [hb] at h''
    exact h.args st b nm x vals t r n (Nat.lt_succ_self n) hb hx hv h''
  subj := fun st b nm x t r hb hx h' => by
    have h'' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some r := h'
    rw [hb] at h''
    exact h.subj st b nm x t r n (by omega) hb hx h''
  soft := fun st b nm nd x y t r hb hn hx hreb h' => by
    have h'' : ((code b).bind fun nb => nommF libT gul code n t x nb) = some r := h'
    rw [hb] at h''
    exact h.soft st b nm nd x y t r n (by omega) hb hn hx hreb h''
  nok := fun st u f r hr => h.nok st u f r n (Nat.lt_succ_self n) hr
  trace := h.trace

/-- **RN1's law is the abstract law at the answers of the reference with one fuel less.** -/
theorem runEq_of_runEqO {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS}
    {sa sb : GenSf TM} {nex : NextL LS} (h : RunEqO (gul := gul) env code sup nm goal sa sb nex) :
    RunEq (gul := gul) env code sup nm goal sa sb nex := by
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hs
  cases fuel with
  | zero => cases hs
  | succ n =>
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    have hr' : nommO libT gul (askF code gul n) (mkOf fun u f => minkF libT gul n [] u f) w.trace subj nm =
        some r := by
      rw [mkOf_fuel]
      exact nommO_of_nommF code gul n w.trace subj nm r hr
    obtain ⟨f', he⟩ := h w subj rs _ _ f hW hN hRA hD (askOK_fuel hen hsr n) (oracleO_fuel hO) hF hR
      (by rw [hr']; rfl)
    refine ⟨f', ?_⟩
    have he' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommO libT gul (askF code gul n) (mkOf fun u f => minkF libT gul n [] u f)
            w.trace subj nm with
          | some (Tone.zero v) => KS (gul := gul) w sa goal v f' rs
          | r => r) := he
    show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT gul code (n + 1) w.trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) w sa goal v f' rs
        | r => r)
    rw [hr]
    rw [hr'] at he'
    exact he'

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

/-- **Where the answers of `ask'`, `mk'` are those of `ask`, `mk` or are `Bad`** (a class of outcomes that holds
no product), **the outcome of the reference over `ask'`, `mk'` is that of the reference over `ask`, `mk`, or is
`Bad`**: an answer that is no product is the outcome of the whole run. -/
theorem nommO_bad (lib : Lib) (gul : Noun) {Bad : Tone → Prop} (hB : ∀ v, ¬ Bad (Tone.zero v))
    {ask ask' : Trace → Noun → Bell → Option Tone} {mk mk' : Trace → Noun → Noun → Option Tone}
    (ha : ∀ t s b r, ask' t s b = some r → ask t s b = some r ∨ Bad r)
    (hm : ∀ t s f r, mk' t s f = some r → mk t s f = some r ∨ Bad r) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun) (r : Tone), nommO lib gul ask' mk' t s nm = some r →
      nommO lib gul ask mk t s nm = some r ∨ Bad r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun b r h => Or.inl h) h) h
  | n0 ax => intro t s r h; simp only [nommO] at h ⊢; exact Or.inl h
  | n1 k => intro t s r h; simp only [nommO] at h ⊢; exact Or.inl h
  | n2 p q info ihp ihq =>
    intro t s r h
    cases info with
    | none =>
      simp only [nommO] at h ⊢
      exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun f' r h => hm t a f' r h) h) h
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO] at h ⊢
      exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun _ r h => ha t a b r h) h) h
  | n3 p ih =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ih t s) (fun a r h => Or.inl h) h
  | n4 p ih =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ih t s) (fun a r h => Or.inl h) h
  | n5 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun b r h => Or.inl h) h) h
  | n6 p q r0 ihp ihq ihr =>
    intro t s r h
    simp only [nommO] at h ⊢
    refine tbind_bad hB (ihp t s) (fun v r h => ?_) h
    cases v with
    | cell a b => exact Or.inl h
    | atom n =>
      cases n with
      | zero => exact ihq t s r h
      | succ n =>
        cases n with
        | zero => exact ihr t s r h
        | succ n => exact Or.inl h
  | n7 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => ihq t a r h) h
  | n10 a v q ihv ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    by_cases h0 : a = 0
    · simp only [if_pos h0] at h ⊢
      exact Or.inl h
    · simp only [if_neg h0] at h ⊢
      exact tbind_bad hB (ihq t s) (fun tt r h => tbind_bad hB (ihv t s) (fun x r h => Or.inl h) h) h
  | n11s tag q body ih =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ih t s) (fun a r h => Or.inl h) h
  | n11d tag hh q body ihh ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihh t s) (fun c r h => tbind_bad hB (ihq _ s) (fun b r h => Or.inl h) h) h
  | n12 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun b r h => Or.inl h) h) h
  | mean p b q body k ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun c r h => tbind_bad hB (ihq _ s) (fun b r h => Or.inl h) h) h

/-- **Over answers that always return, the reference returns** (at the scry gate `0`). -/
theorem nommO_ret (lib : Lib) {ask : Trace → Noun → Bell → Option Tone} {mk : Trace → Noun → Noun → Option Tone}
    (ha : ∀ t s b, ∃ r, ask t s b = some r) (hm : ∀ t s f, ∃ r, mk t s f = some r) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun), ∃ r, nommO lib (A 0) ask mk t s nm = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq t s) fun _ => ⟨_, rfl⟩
  | n0 ax =>
    intro t s
    simp only [nommO]
    cases slot? ax s <;> exact ⟨_, rfl⟩
  | n1 k => intro t s; exact ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro t s
    cases info with
    | none =>
      simp only [nommO]
      exact tbind_returns (ihp t s) fun s' => tbind_returns (ihq t s) fun f' => hm t s' f'
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO]
      exact tbind_returns (ihp t s) fun s' => tbind_returns (ihq t s) fun _ => ha t s' b
  | n3 p ih =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ih t s) fun _ => ⟨_, rfl⟩
  | n4 p ih =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ih t s) fun x => by cases x <;> exact ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq t s) fun _ => ⟨_, rfl⟩
  | n6 p q r ihp ihq ihr =>
    intro t s
    simp only [nommO]
    refine tbind_returns (ihp t s) fun v => ?_
    cases v with
    | cell a b => exact ⟨_, rfl⟩
    | atom n =>
      cases n with
      | zero => exact ihq t s
      | succ n =>
        cases n with
        | zero => exact ihr t s
        | succ n => exact ⟨_, rfl⟩
  | n7 p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun s' => ihq t s'
  | n10 a v q ihv ihq =>
    intro t s
    simp only [nommO]
    split
    · exact ⟨_, rfl⟩
    · exact tbind_returns (ihq t s) fun tt => tbind_returns (ihv t s) fun x => by
        cases edit? a x tt <;> exact ⟨_, rfl⟩
  | n11s tag q body ih =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ih t s) fun _ => ⟨_, rfl⟩
  | n11d tag hh q body ihh ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihh t s) fun _ => tbind_returns (ihq _ s) fun _ => ⟨_, rfl⟩
  | n12 p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq t s) fun _ => by
      exact ⟨_, if_pos trivial⟩
  | mean p b q body k ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq _ s) fun _ => ⟨_, rfl⟩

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

/-- **`mkT` is `mkTAt` at the scry gate `A 0`**: the form that the files read which name no gate.  (The gate
is not a default parameter here: the next argument is a noun.) -/
@[reducible] noncomputable def mkT (fk0 : Tone) : Noun → Noun → Option Tone := mkTAt (A 0) fk0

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
    | none => if g = gul then some (fk0, st) else none⟩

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
  ⟨fun _ _ _ _ _ _ _ h => totO_call_some (gul := gul) h, fun _ _ _ _ _ h => totO_nok_some (gul := gul) h⟩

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
theorem oracleO_tot {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {Bad : Tone → Prop}
    (hO : OracleX (gul := gul) O code need) (hf : FakeOK fk fk0 Bad) :
    OracleO (gul := gul) (totO (gul := gul) fk fk0 O) code need (askT (gul := gul) code fk) (mkTAt gul fk0) where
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
      rw [totO_call_none hc, if_pos rfl]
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
      rw [totO_call_none hc, if_pos rfl]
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
      rw [totO_call_none hc, if_pos rfl]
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
      rw [totO_nok_none hc, if_pos rfl]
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
        · rw [if_pos hg, if_pos hg]
          exact ⟨hf.tr t t' ht, rfl⟩
        · rw [if_neg hg, if_neg hg]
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

/-- The reference over totalized answers returns. -/
theorem nommO_tot_ret (code : Bell → Option Nomm) (fk : Trace → Tone) (fk0 : Tone) (nm : Nomm) (trace : Trace)
    (subj : Noun) : ∃ r, nommO libT (A 0) (askT (gul := (A 0)) code fk) (mkOf (mkTAt (A 0) fk0)) trace subj nm = some r :=
  nommO_ret libT (ask := askT (gul := (A 0)) code fk) (mk := mkOf (mkTAt (A 0) fk0))
    (fun t s b => by unfold askT; cases refS (gul := (A 0)) code b s t <;> exact ⟨_, rfl⟩)
    (fun t s f => by
      show ∃ r, (mkTAt (A 0) fk0 s f).map (Tone.app t) = some r
      unfold mkTAt
      cases refN (gul := (A 0)) s f <;> exact ⟨_, rfl⟩) nm trace subj

/-- **The two fakes** (the argument of route (B), by itself): an outcome `a` that is, up to the content of mean
frames, what the reference over the totalized answers returns AT EVERY FAKE, is no fake, so the reference
returns.  (The reference over totalized answers returns what the reference returns, or an outcome of the class
of the fake, `nommO_bad`; a crash and a block are two classes that no outcome is in at once.) -/
theorem ret_of_fakes (code : Bell → Option Nomm) (nm : Nomm) (trace : Trace) (subj : Noun) (a : Tone)
    (h : ∀ (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      RunSpec.blur (some a) = RunSpec.blur (nommO libT (A 0) (askT (gul := (A 0)) code fk) (mkOf (mkTAt (A 0) fk0)) trace subj nm)) :
    ∃ fuel, (nommF libT (A 0) code fuel trace subj nm).isSome = true := by
  have key : ∀ (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      (∃ fuel, (nommF libT (A 0) code fuel trace subj nm).isSome = true) ∨
        ∃ r, Bad r ∧ RunSpec.blur (some a) = RunSpec.blur (some r) := by
    intro fk fk0 Bad hf
    obtain ⟨r, hr⟩ := nommO_tot_ret code fk fk0 nm trace subj
    have e := h fk fk0 Bad hf
    rw [hr] at e
    rcases nommO_bad libT (A 0) hf.np (ask := askL (gul := (A 0)) code) (mk := mkOf refN)
        (fun t s b r h => by
          cases hS : refS (gul := (A 0)) code b s t with
          | some r0 =>
            rw [askT_some hS] at h
            cases h
            exact Or.inl hS
          | none =>
            rw [askT_none hS] at h
            cases h
            exact Or.inr (hf.bad t))
        (fun t s f r h => by
          have h' : (mkTAt (A 0) fk0 s f).map (Tone.app t) = some r := h
          cases hN : refN (gul := (A 0)) s f with
          | some r0 =>
            rw [mkT_some hN] at h'
            cases h'
            exact Or.inl (by show (refN (gul := (A 0)) s f).map (Tone.app t) = _; rw [hN]; rfl)
          | none =>
            rw [mkT_none hN] at h'
            cases h'
            exact Or.inr (hf.bad0 t)) nm trace subj r hr with h | h
    · obtain ⟨m, hm⟩ := nommF_of_askL (gul := A 0) code h
      exact Or.inl ⟨m, by rw [hm]; rfl⟩
    · exact Or.inr ⟨r, h, e⟩
  rcases key Tone.two (Tone.two []) (fun r => ∃ x, r = Tone.two x) fakeCrash with h | ⟨r1, ⟨x1, rfl⟩, e1⟩
  · exact h
  rcases key (fun _ => Tone.one (A 0)) (Tone.one (A 0)) (fun r => ∃ x, r = Tone.one x) fakeBlock with
    h | ⟨r2, ⟨x2, rfl⟩, e2⟩
  · exact h
  have e3 : RunSpec.blur (some (Tone.two x1)) = RunSpec.blur (some (Tone.one x2)) := e1.symm.trans e2
  simp [RunSpec.blur] at e3

/-- **The converse at a run that the forward law over answers describes** (route (B), the argument itself).
`X O'` is a run of closed code as a function of its oracle: it grows with the oracle (`hmono`), and the forward law
over answers equates it, up to the content of mean frames, with the reference over the answers `ask`, `mk0` at
every oracle that is right for them (`hL`).  Then where it returns under an exact oracle, the reference returns:
at the two totalizations of the limit answers the law gives outcomes that cannot both be fakes
(`ret_of_fakes`). -/
theorem ret_of_tot (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) {O : Oracle σ} (trace : Trace)
    (subj : Noun) (X : Oracle σ → Option Tone) (hO : OracleX (gul := (A 0)) O code env.need)
    (hmono : ∀ O' a, OracleLe O O' → X O = some a → X O' = some a)
    (hL : ∀ (O' : Oracle σ) (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
      AskOK (gul := (A 0)) env code ask mk0 → OracleO (gul := (A 0)) O' code env.need ask mk0 →
      (nommO libT (A 0) ask (mkOf mk0) trace subj nm).isSome = true →
      RunSpec.blur (X O') = RunSpec.blur (nommO libT (A 0) ask (mkOf mk0) trace subj nm))
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hrun : (X O).isSome = true) :
    ∃ fuel, (nommF libT (A 0) code fuel trace subj nm).isSome = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hrun
  refine ret_of_fakes code nm trace subj a fun fk fk0 Bad hf => ?_
  obtain ⟨r, hr⟩ := nommO_tot_ret code fk fk0 nm trace subj
  have e := hL (totO (gul := (A 0)) fk fk0 O) _ _ (askOK_tot hf hpT hsT hrT) (oracleO_tot hO hf) (by rw [hr]; rfl)
  rw [hmono _ a (totO_le fk fk0 O) ha] at e
  exact e

/-- **(RUN-BWD) at the root from the abstract forward law at two totalizations** (route (B)), `mono` `|`.  The
hypotheses beyond the forward law: law 5.7 at every world (`SoftEmitAt`, as track FIN's composition takes it),
and the three facts of the analysis in their total form. -/
theorem runBwdDone_of_abs (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM)
    (nex : NextL LS) (hL : RunDoneO (gul := (A 0)) env code nm s1 nex) (hE : SoftEmitAt (gul := (A 0)) env s1 nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b)) :
    RunBwdDone (gul := (A 0)) env code nm s1 nex := by
  intro σ O st trace subj f hO hF hC1 _ hrun
  exact ret_of_tot env code nm trace subj
    (fun O' => Run (gul := (A 0)) (World.enter O' st trace) s1 nex.th (about subj nex.th.there nex.laz f)) hO
    (fun O' a hle ha => Run_mono (gul := A 0) hle st trace s1 nex.th _ a ha)
    (fun O' ask mk0 hA hOO hs => hL O' st trace subj ask mk0 f hA hOO hF hs hC1 (hE _ subj f)) hpT hsT hrT hrun

/-- **The abstract law at the root call toward `%done`, `mono` `&`**: the closed code is the code of `+run`
itself (no soft call is open), so no law 5.7 is taken. -/
def RunDoneOH (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone),
    AskOK (gul := gul) env code ask mk0 → OracleO (gul := gul) O code env.need ask mk0 → Fits (gul := gul) code nm subj →
    (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
    RunSpec.blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)) =
      RunSpec.blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-- The root form at `mono` `&` from the law at one call of `$`. -/
theorem runDoneOH_of_runEqO {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {s1 : GenSf TM} {nex : NextL LS}
    (hr : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (h : RunEqO (gul := gul) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex) :
    RunDoneOH (gul := gul) env code nm s1 nex := by
  have hP := post_gen0_mono (gul := gul) env snd code nm hc hen nex s1 hr
  have hok1 := hP.ok
  obtain ⟨hsoft1, _⟩ := liftS_soft (m := runLCHR env snd true Option.none nm CGoalL.done [])
    (s := GenSf.ofGen gen0) (s' := s1) (a := nex) hr
  have hsn1 : SoftNone s1 := fun x => by rw [hsoft1]; exact HoonMap.get_empty x
  have hsf1 : softFree s1 = true := softFree_of_none hsn1
  intro σ O st trace subj ask mk0 hA hO hF hs
  obtain ⟨f', he⟩ := h (World.enter O st trace) subj [] ask mk0 whole
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hA hO (FitsS.ofNone hF)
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

/-- **(RUN-BWD) at the root from the abstract forward law at two totalizations**, `mono` `&`. -/
theorem runBwdDoneH_of_abs (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM)
    (nex : NextL LS) (hL : RunDoneOH (gul := (A 0)) env code nm s1 nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b)) :
    RunBwdDoneH (gul := (A 0)) env code nm s1 nex := by
  intro σ O st trace subj hO hF hrun
  exact ret_of_tot env code nm trace subj
    (fun O' => Run (gul := (A 0)) (World.enter O' st trace) s1 nex.th (about subj nex.th.there nex.laz whole)) hO
    (fun O' a hle ha => Run_mono (gul := A 0) hle st trace s1 nex.th _ a ha)
    (fun O' ask mk0 hA hOO hs => hL O' st trace subj ask mk0 hA hOO hF hs) hpT hsT hrT hrun

/-- **(BWD) of a function by arguments at a shape that is not pessimized, by route (B)**: from the abstract
forward law at the root call of `+run`, the three total facts, track FIN's laws of the pieces at the states of
the compile, and (NEED-DET) in its two directions.  No backward walk over the nomm. -/
theorem finBwd_of_abs (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hL : RunEqO (gul := (A 0)) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : SoftEmitAt (gul := (A 0)) env S.s1 S.nex)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinBwd (gul := (A 0)) env.need code b nm str :=
  finBwd_of_exactN (gul := A 0) h1 h2
    (finBwdX_of_steps env snd code b nm S
      (runBwdDone_of_abs env code nm S.s1 S.nex (runDoneO_of_runEqO hL) hE hpT hsT hrT) hCo hBa hSt hE)

/-- **(BWD) of a function by arguments at a pessimized shape, by route (B)**: from the same and (SOFT). -/
theorem finBwd_of_abs_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hL : RunEqO (gul := (A 0)) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt (gul := (A 0)) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinBwd (gul := (A 0)) env.need code b nm str :=
  finBwd_of_exactN (gul := A 0) h1 h2
    (finBwdX_of_steps_pes env snd code b nm S
      (runBwdDone_of_abs env code nm S.s1 S.nex (runDoneO_of_runEqO hL) hE hpT hsT hrT) hCo hBa hSo hE hcb hnb)

/-- **(BWD) of the code by subject, by route (B)**: from the abstract forward law at the root call of `+run` at
`mono` `&`, the three total facts, and (NEED-DET) in its two directions. -/
theorem finMonoBwd_of_abs (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hL : ∀ nex s1, runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      RunEqO (gul := (A 0)) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinMonoBwd (gul := (A 0)) env.need code nm str :=
  finMonoBwd_of_exactN (gul := A 0) h1 h2
    (finMonoBwdX_of_run env snd code nm hc hen h
      (fun nex s1 hr => runBwdDoneH_of_abs env code nm s1 nex (runDoneOH_of_runEqO hc hen hr (hL nex s1 hr))
        hpT hsT hrT))

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms runEq_of_runEqO
open Formalization.SkaModel.RunSpec in
#print axioms runBwdDone_of_abs
open Formalization.SkaModel.RunSpec in
#print axioms finBwd_of_abs
open Formalization.SkaModel.RunSpec in
#print axioms finBwd_of_abs_pes
open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwd_of_abs
