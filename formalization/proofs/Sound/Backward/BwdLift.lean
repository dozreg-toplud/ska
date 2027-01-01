import proofs.Sound.Backward.BwdLib

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Route (B) at every scry gate: the two fakes over a library whose scry call is total

`BwdAbs.lean` has route (B) at the scry gate `A 0`: there "the reference over total answers returns"
(`nommO_retL` of `BwdLib.lean`).  At another gate the reference makes the scry call of `%12`, which need not return.  Here the two
fakes also totalize that call, in a library (`totL k`, `BwdLib.lean`): a fake hunk with the fake crash, a fake
block with the fake block.

* `AskOK.lib`: what the abstract law takes of the answers, at a library that answers more scry calls.
* `nommO_fakesL`, `nommO_fakes_zeroL`: an outcome over the fakes is an outcome of the reference or a fake.
* `ret_of_fakesL`: the two fakes at a gate.
* `ret_of_totL`: the converse at a run `X lib' O'` that the forward law over answers describes AT EVERY LIBRARY:
  it grows with the library and the oracle (`hmono`), and the law equates it with the reference over the answers
  at every library and every oracle that is right for them (`hL`).  Then where it returns at the section's
  library under an exact oracle, the reference returns there.

The law is taken at every library (`∀ lib'`): it is used at the two total libraries, which no fact of the
section's library reaches by monotony (the hypotheses of the law read the reference on both sides).  The three
total facts of the environment are taken at the section's library only: the answers are its limit answers. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **What the abstract law takes of the answers holds at every library that answers more scry calls**: the
products of the answers are products of the reference there (`nommF_lib`, `minkF_lib`); the other clauses do not
read the library. -/
theorem AskOK.lib {lib' : Lib} (hl : ScryLe libS lib') {env : CallEnv} {code : Bell → Option Nomm}
    {ask : Trace → Noun → Bell → Option Tone} {mk0 : Noun → Noun → Option Tone}
    (h : AskOK (gul := gul) env code ask mk0) : @AskOK lib' ⟨⟩ env code ask mk0 gul :=
  @AskOK.mk lib' ⟨⟩ env code ask mk0 gul
    (fun t x b v e => by
      obtain ⟨nb, m, hb, hr⟩ := h.prod t x b v e
      exact ⟨nb, m, hb, nommF_lib hl gul code m t x nb _ hr⟩)
    (fun u f v e => by
      obtain ⟨m, hm⟩ := h.prodN u f v e
      exact ⟨m, minkF_lib hl gul m [] u f _ hm⟩)
    h.pure h.sure h.read h.tr

/-- The reference over totalized answers returns at a library whose scry call is total, at every gate. -/
theorem nommO_tot_retL (k : Bool) (code : Bell → Option Nomm) (fk : Trace → Tone) (fk0 : Tone) (nm : Nomm)
    (trace : Trace) (subj : Noun) :
    ∃ r, nommO (totL k libS) gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) trace subj nm = some r :=
  nommO_retL (totL k libS) gul (totL_total k libS gul) (ask := askT (gul := gul) code fk)
    (mk := mkOf (mkTAt gul fk0))
    (fun t s b => by unfold askT; cases refS (gul := gul) code b s t <;> exact ⟨_, rfl⟩)
    (fun t s f => by
      show ∃ r, (mkTAt gul fk0 s f).map (Tone.app t) = some r
      unfold mkTAt
      cases refN (gul := gul) s f <;> exact ⟨_, rfl⟩) nm trace subj

/-- **An outcome of the reference over the totalized answers** at the total library is an outcome of the
reference at the section's library, or a fake: the fakes are told apart from the real answers by `Bad`, at the
calls and at the scry gate (`hl`, which `totL_fake_crash` and `totL_fake_block` give for the two fakes). -/
theorem nommO_fakesL (code : Bell → Option Nomm) (nm : Nomm) (trace : Trace) (subj : Noun)
    {k : Bool} {fk : Trace → Tone} {fk0 : Tone} {Bad : Tone → Prop} (hf : FakeOK fk fk0 Bad)
    (hl : ∀ x, scryAt (totL k libS) gul x = scryAt libS gul x ∨ (scryAt libS gul x = none ∧
      ((scryAt (totL k libS) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
        (scryAt (totL k libS) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t)))))
    {r : Tone}
    (hr : nommO (totL k libS) gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) trace subj nm = some r) :
    (∃ m, nommF libT gul code m trace subj nm = some r) ∨ Bad r := by
  rcases nommO_badL libS (totL k libS) gul hf.np hl (ask := askL (gul := gul) code)
      (mk := mkOf (refN (gul := gul)))
      (fun t s b r h => by
        cases hS : refS (gul := gul) code b s t with
        | some r0 =>
          rw [askT_some hS] at h
          cases h
          exact Or.inl hS
        | none =>
          rw [askT_none hS] at h
          cases h
          exact Or.inr (hf.bad t))
      (fun t s f r h => by
        have h' : (mkTAt gul fk0 s f).map (Tone.app t) = some r := h
        cases hN : refN (gul := gul) s f with
        | some r0 =>
          rw [mkT_some hN] at h'
          cases h'
          exact Or.inl (by show (refN (gul := gul) s f).map (Tone.app t) = _; rw [hN]; rfl)
        | none =>
          rw [mkT_none hN] at h'
          cases h'
          exact Or.inr (hf.bad0 t)) nm trace subj r hr with h | h
  · exact Or.inl (nommF_of_askL (gul := gul) code h)
  · exact Or.inr h

/-- **A product of the reference over the totalized answers is a product of the reference**: no fake is a
product. -/
theorem nommO_fakes_zeroL (code : Bell → Option Nomm) (nm : Nomm) (trace : Trace) (subj : Noun)
    {k : Bool} {fk : Trace → Tone} {fk0 : Tone} {Bad : Tone → Prop} (hf : FakeOK fk fk0 Bad)
    (hl : ∀ x, scryAt (totL k libS) gul x = scryAt libS gul x ∨ (scryAt libS gul x = none ∧
      ((scryAt (totL k libS) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
        (scryAt (totL k libS) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t)))))
    {v : Noun}
    (hr : nommO (totL k libS) gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) trace subj nm =
      some (Tone.zero v)) :
    ∃ m, nommF libT gul code m trace subj nm = some (Tone.zero v) :=
  (nommO_fakesL (gul := gul) code nm trace subj hf hl hr).resolve_right (hf.np v)

/-- **The two fakes at a gate**: an outcome `a` that is, up to the content of mean frames, what the reference
over the totalized answers returns at the total library, AT BOTH FAKES (a crash with a hunk, a block with a
block), is no fake, so the reference returns at the section's library.  The caller has, of each fake, that the
scry gate of the total library answers as the gate of the section or with a fake (`hl`), so that it can read
the products of the reference over the fakes as products of the reference (`nommO_fakes_zeroL`). -/
theorem ret_of_fakesL (code : Bell → Option Nomm) (nm : Nomm) (trace : Trace) (subj : Noun) (a : Tone)
    (h : ∀ (k : Bool) (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      (∀ x, scryAt (totL k libS) gul x = scryAt libS gul x ∨ (scryAt libS gul x = none ∧
        ((scryAt (totL k libS) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
          (scryAt (totL k libS) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t))))) →
      RunSpec.blur (some a) =
        RunSpec.blur (nommO (totL k libS) gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) trace subj nm)) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  have key : ∀ (k : Bool) (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      (∀ x, scryAt (totL k libS) gul x = scryAt libS gul x ∨ (scryAt libS gul x = none ∧
        ((scryAt (totL k libS) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
          (scryAt (totL k libS) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t))))) →
      (∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true) ∨
        ∃ r, Bad r ∧ RunSpec.blur (some a) = RunSpec.blur (some r) := by
    intro k fk fk0 Bad hf hl
    obtain ⟨r, hr⟩ := nommO_tot_retL (gul := gul) k code fk fk0 nm trace subj
    have e := h k fk fk0 Bad hf hl
    rw [hr] at e
    rcases nommO_fakesL (gul := gul) code nm trace subj hf hl hr with ⟨m, hm⟩ | h
    · exact Or.inl ⟨m, by rw [hm]; rfl⟩
    · exact Or.inr ⟨r, h, e⟩
  rcases key true Tone.two (Tone.two []) (fun r => ∃ x, r = Tone.two x) fakeCrash
      (totL_fake_crash libS gul (Bad := fun r => ∃ x, r = Tone.two x) fun t => ⟨t, rfl⟩) with h | ⟨r1, ⟨x1, rfl⟩, e1⟩
  · exact h
  rcases key false (fun _ => Tone.one (A 0)) (Tone.one (A 0)) (fun r => ∃ x, r = Tone.one x) fakeBlock
      (totL_fake_block libS gul (Bad := fun r => ∃ x, r = Tone.one x) fun p => ⟨p, rfl⟩) with h | ⟨r2, ⟨x2, rfl⟩, e2⟩
  · exact h
  have e3 : RunSpec.blur (some (Tone.two x1)) = RunSpec.blur (some (Tone.one x2)) := e1.symm.trans e2
  simp [RunSpec.blur] at e3

/-- **The converse at a run that the forward law over answers describes, at every scry gate** (route (B), the
argument itself, over libraries).  `X lib' O'` is a run of closed code as a function of the library and of its
oracle: it grows with both (`hmono`), and the forward law over answers equates it, up to the content of mean
frames, with the reference over the answers `ask`, `mk0` at every library and every oracle that is right for
them (`hL`).  Then where it returns at the section's library under an exact oracle, the reference returns there:
at the two totalizations (of the limit answers, and of the scry call) the law gives outcomes that cannot both be
fakes (`ret_of_fakesL`).

The law may ask of the run that the PRODUCTS of its reference have a property `Z` (the pairs of the shape the
code returns in): `Z` is true of the products of the reference at the section's library (`hz`), and a product
of the reference over the fakes is one of those (`nommO_fakes_zeroL`). -/
theorem ret_of_totL (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) {O : Oracle σ} (trace : Trace)
    (subj : Noun) (X : Lib → Oracle σ → Option Tone) (hO : OracleX (gul := gul) O code env.need env.rets)
    (hmono : ∀ lib' O' a, ScryLe libS lib' → OracleLe O O' → X libS O = some a → X lib' O' = some a)
    {Z : Noun → Prop} (hz : ∀ m v, nommF libT gul code m trace subj nm = some (Tone.zero v) → Z v)
    (hL : ∀ (lib' : Lib) (O' : Oracle σ) (ask : Trace → Noun → Bell → Option Tone)
      (mk0 : Noun → Noun → Option Tone),
      @AskOK lib' ⟨⟩ env code ask mk0 gul → OracleO (gul := gul) O' code env.need env.rets ask mk0 →
      (nommO lib' gul ask (mkOf mk0) trace subj nm).isSome = true →
      (∀ v, nommO lib' gul ask (mkOf mk0) trace subj nm = some (Tone.zero v) → Z v) →
      RunSpec.blur (X lib' O') = RunSpec.blur (nommO lib' gul ask (mkOf mk0) trace subj nm))
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hrun : (X libS O).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hrun
  refine ret_of_fakesL code nm trace subj a fun k fk fk0 Bad hf hl => ?_
  obtain ⟨r, hr⟩ := nommO_tot_retL (gul := gul) k code fk fk0 nm trace subj
  have e := hL (totL k libS) (totO (gul := gul) fk fk0 O) _ _
    ((askOK_tot hf hpT hsT hrT).lib (scryLe_totL k libS)) (oracleO_tot hO hf) (by rw [hr]; rfl)
    (fun v hv => by
      obtain ⟨m, hm⟩ := nommO_fakes_zeroL (gul := gul) code nm trace subj hf hl hv
      exact hz m v hm)
  rw [hmono _ _ a (scryLe_totL k libS) (totO_le fk fk0 O) ha] at e
  exact e

end Formalization.SkaModel.RunSpec
