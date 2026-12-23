import lemmas.Bwd.BwdToneContract
import lemmas.Bwd.BwdFinA
import lemmas.RunS.RunRef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The forward law at the hybrid instance, under the oracle of the converse (track BWD, run seven)

`contractBwdT_mono` (`BwdToneContract.lean`) takes `FinMonoAtS`: the run of a code by subject under the oracle of
the converse (`escH`) is alike to the reference AS AN OUTCOME OF THE HYBRID INSTANCE (`blurStandH`).  Here it is a
theorem, from the law over answers (`finMonoAtA`, `BwdFinA.lean`, generic in the class) at the answers of the
reference:

* `blurO_opt`, `isSome_of_blurO`, `sameAnswer_of_blurO`: the likeness of options at an explicit outcome function.
* `nommF_blurH`: the reference does not tell apart two traces alike at the hybrid instance (`nommF_blur`).
* `fallL_blurH`: nor does the answer of the oracle of the converse, FROM `ArgsDetS` (a call by arguments is
  answered by the reference on some subject with the split, chosen per trace).
* **`escH_atA`**: the oracle of the converse is the oracle of the law over answers, at the answers of the
  reference and at the hybrid instance.  INPUTS: `NeedDetS` (NAMED, owner FIN; clauses `args`, `soft`, `trace`),
  `NeedDetT`, and the node facts `MeanFrames` at the instance.
* `KonstE` ((K) at one library: the conjunct `KonstL` of `NaryOKBL` / `MonoOKBL`, `BwdLiftTop.lean`, gives it),
  `HotT` (the field `hot` at `standT`, NAMED until track RN1's follow-up gives the field its premise of a cell formula), `meanFrames_standH`: the
  node facts at the hybrid instance from (K), `HotT` and (C).
* **`finMonoAtS_of_unary`**: `FinMonoAtS` of a compile by subject.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. Likeness of options at an explicit outcome function -/

theorem blurO_some_ne_none {bO : Frame → Frame} {x : Tone} : blurO bO (some x) ≠ none := by
  cases x <;> (intro h; cases h)

theorem blurO_opt {bO : Frame → Frame} {o o' : Option Tone}
    (h1 : ∀ r, o = some r → ∃ r', o' = some r' ∧ blurO bO (some r) = blurO bO (some r'))
    (h2 : ∀ r', o' = some r' → ∃ r, o = some r) : blurO bO o = blurO bO o' := by
  cases ho : o with
  | some r =>
    obtain ⟨r', hr', hb⟩ := h1 r ho
    rw [hr']; exact hb
  | none =>
    cases ho' : o' with
    | none => rfl
    | some r' =>
      obtain ⟨r, hr⟩ := h2 r' ho'
      rw [ho] at hr; cases hr

theorem isSome_of_blurO {bO : Frame → Frame} {o o' : Option Tone} {r : Tone} (h : blurO bO o = blurO bO o')
    (ho : o = some r) : ∃ r', o' = some r' ∧ blurO bO (some r) = blurO bO (some r') := by
  subst ho
  cases o' with
  | none => exact absurd h blurO_some_ne_none
  | some r' => exact ⟨r', rfl, h⟩

/-- The likeness of answers at an instance, from the likeness of the outcomes at its outcome function. -/
theorem sameAnswer_of_blurO {Q : Type} {bT : Frame → Q} {bO : Frame → Frame} {G : Trace → Prop}
    (I : BlurAt bT bO G) (st : σ) {o o' : Option Tone} (h : blurO bO o = blurO bO o') :
    @sameAnswer σ Q bT bO G I (o.map fun r => (r, st)) (o'.map fun r => (r, st)) := by
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨rfl, rfl⟩
    | some x => exact absurd h.symm blurO_some_ne_none
  | some y =>
    cases o' with
    | none => exact absurd h blurO_some_ne_none
    | some x =>
      exact ⟨(congrFun (@blur_eq_blurO Q bT bO G I) (some y)).trans
        (h.trans (congrFun (@blur_eq_blurO Q bT bO G I) (some x)).symm), rfl⟩

/-! ## 2. The reference and the oracle of the converse at two traces alike at the hybrid instance -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {N0 : Needs}

theorem nommF_blurH (N0 : Needs) (code : Bell → Option Nomm) (gul : Noun) (n : Nat) (t t' : Trace) (s : Noun)
    (nm : Nomm) (ht : t.map (standH libT N0) = t'.map (standH libT N0)) :
    blurO (standHO libT N0) (nommF libT gul code n t s nm) =
      blurO (standHO libT N0) (nommF libT gul code n t' s nm) := by
  haveI I := blurStandH libT N0
  have h := nommF_blur code gul n t t' s nm ht
  rw [blur_eq_blurO] at h
  exact h

theorem refS_blurH (code : Bell → Option Nomm) (b : Bell) (y : Noun) {t t' : Trace}
    (ht : t.map (standH libT N0) = t'.map (standH libT N0)) :
    blurO (standHO libT N0) (refS (gul := gul) code b y t) =
      blurO (standHO libT N0) (refS (gul := gul) code b y t') := by
  have key : ∀ {t t' : Trace}, t.map (standH libT N0) = t'.map (standH libT N0) → ∀ r,
      refS (gul := gul) code b y t = some r →
      ∃ r', refS (gul := gul) code b y t' = some r' ∧
        blurO (standHO libT N0) (some r) = blurO (standHO libT N0) (some r') := by
    intro t t' ht r h
    obtain ⟨nm, m, hb, hr⟩ := refS_some (gul := gul) h
    obtain ⟨r', hr', hbl⟩ := isSome_of_blurO (nommF_blurH N0 code gul m t t' y nm ht) hr
    exact ⟨r', refS_eq hb hr', hbl⟩
  exact blurO_opt (key ht) (fun r' h' => by obtain ⟨r, hr, _⟩ := key ht.symm r' h'; exact ⟨r, hr⟩)

theorem refA_blurH (hargs : ArgsDetS (gul := gul) code need) (b : Bell) (vals : List Noun) {t t' : Trace}
    (ht : t.map (standH libT N0) = t'.map (standH libT N0)) :
    blurO (standHO libT N0) (refA (gul := gul) code need b vals t) =
      blurO (standHO libT N0) (refA (gul := gul) code need b vals t') := by
  have key : ∀ {t t' : Trace}, t.map (standH libT N0) = t'.map (standH libT N0) → ∀ r,
      refA (gul := gul) code need b vals t = some r →
      ∃ r', refA (gul := gul) code need b vals t' = some r' ∧
        blurO (standHO libT N0) (some r) = blurO (standHO libT N0) (some r') := by
    intro t t' ht r h
    obtain ⟨nm, x, m, hb, hx, hv, hr⟩ := refA_some (gul := gul) h
    obtain ⟨r1, hr1, hbl1⟩ := isSome_of_blurO (nommF_blurH N0 code gul m t t' x nm ht) hr
    obtain ⟨r0, h0⟩ := refA_of (gul := gul) hb hx hv hr1
    obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
    rw [hb] at hb0
    cases hb0
    obtain ⟨m', r', hr', hsame⟩ := hargs b nm x x0 vals t' m r1 hb hx hx0 hv hv0 hr1
    have e : r' = r0 := nommF_det code gul hr' hr0
    subst e
    exact ⟨r', h0, hbl1.trans (alike_of_toneSame hsame).symm⟩
  exact blurO_opt (key ht) (fun r' h' => by obtain ⟨r, hr, _⟩ := key ht.symm r' h'; exact ⟨r, hr⟩)

theorem fallL_blurH (hargs : ArgsDetS (gul := gul) code need) (b : Bell) (m : Bool) (vals : List Noun)
    {t t' : Trace} (ht : t.map (standH libT N0) = t'.map (standH libT N0)) :
    blurO (standHO libT N0) (fallL (gul := gul) code need b m vals t) =
      blurO (standHO libT N0) (fallL (gul := gul) code need b m vals t') := by
  unfold fallL
  cases m with
  | false => exact refA_blurH (gul := gul) hargs b vals ht
  | true =>
    cases vals with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => exact refS_blurH (gul := gul) code b y ht
      | cons _ _ => rfl

/-! ## 3. The node facts at the hybrid instance -/

/-- **(K) at one library**: the constant of `+mean-konst` is `+mack` of the trap.  The conjunct `KonstL` of
`NaryOKBL` / `MonoOKBL` (`BwdLiftTop.lean`) is this at every library (`KonstL.here`). -/
def KonstE (lib : Lib) (env : CallEnv) (code : Bell → Option Nomm) : Prop :=
  ∀ b n trap, meanKonst env b = some n → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → MackRel lib trap n

theorem KonstL.here {env : CallEnv} (h : KonstL env code) : KonstE libT env code := h libT

/-- **The field `hot` of `MeanFrames` at `standT`**, NAMED (until track RN1's follow-up gives the field the
premise of a cell formula; then it is `standT_hotE`, `BwdMackNode.lean`). -/
def HotT (lib : Lib) (N : Needs) (env : CallEnv) (code : Bell → Option Nomm) : Prop :=
  ∀ b nd trap vals, env.need b = some nd → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → split nd trap = some vals →
    standT lib N (Tag.meaf, C b.toNoun (listNoun id vals)) = standT lib N (Tag.mean, trap)

/-- **The node facts at the hybrid instance**, from (K), `HotT` and (C) in the form of `standT_coldE`. -/
theorem meanFrames_standH {lib : Lib} {env : CallEnv} (hk : KonstE lib env code) (hot : HotT lib N0 env code)
    (hcold : ∀ b nd trap S, env.need b = some nd → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
      (∃ t, trap = C b.fol t) → Reb nd b.less trap S → (∃ t', S = C b.fol t') →
      standT lib N0 (Tag.mean, S) = standT lib N0 (Tag.mean, trap)) :
    @MeanFrames _ (standH lib N0) (standHO lib N0) (Stands lib N0) (blurStandH lib N0) env code :=
  @MeanFrames.mk _ (standH lib N0) (standHO lib N0) (Stands lib N0) (blurStandH lib N0) env code
    (fun b n trap h1 h2 h3 h4 => standH_of_standT rfl (standT_konst (hk b n trap h1 h2 h3 h4)))
    (fun b nd trap vals h1 h2 _ h3 h4 h5 => standH_of_standT rfl (hot b nd trap vals h1 h2 h3 h4 h5))
    (fun b nd trap S h1 h2 h3 h4 h5 h6 => standH_of_standT rfl (hcold b nd trap S h1 h2 h3 h4 h5 h6))

/-! ## 4. The oracle of the converse at the hybrid instance -/

/-- **The oracle of the converse is the oracle of the law over answers, at the answers of the reference and at
the hybrid instance.**  `NeedDetS` (NAMED) is read at the clauses `args`, `soft`, `trace`. -/
theorem escH_atA {env : CallEnv} {e : Tone} (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hS : NeedDetS (gul := gul) code need) (hT : NeedDetT (gul := gul) code need)
    (hmean : @MeanFrames _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0) env code)
    (n k : Nat) :
    @OracleAtA libS _ σ _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0)
      (escH (gul := gul) (σ := σ) code need e) (CallAns.ref code gul) gul code env n k := by
  haveI I := blurStandH libT N0
  have hargs := argsDetS_of_needDetS hS hT
  have up : ∀ {b : Bell} {x : Noun} {vals : List Noun}, (env.need b).bind (fun nd => split nd x) = some vals →
      (need b).bind (fun nd => split nd x) = some vals := by
    intro b x vals hv
    cases hn : env.need b with
    | none => rw [hn] at hv; cases hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv
  exact
    { args := fun st b nm x vals t r m _ hb hx hv hr _ => by
        have hr' : nommF libT gul code m t x nm = some r := by rw [← ref_ask hb]; exact hr
        have hv' := up hv
        have hL : LegitCall code need b false vals :=
          ⟨by rw [hb]; rfl, by rw [if_neg (by decide)]; exact ⟨x, hx, hv'⟩⟩
        rw [escH_call_legit hL]
        obtain ⟨r0, h0⟩ := refA_of (gul := gul) hb hx hv' hr'
        obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
        rw [hb] at hb0
        cases hb0
        obtain ⟨m', r', hr'', hsame⟩ := hargs b nm x x0 vals t m r hb hx hx0 hv' hv0 hr'
        have e1 : r' = r0 := nommF_det code gul hr'' hr0
        subst e1
        have e3 : fallL (gul := gul) code need b false vals t = some r' := h0
        rw [e3]
        exact sameAnswer_of_blurO I st (o := some r') (o' := some r) (alike_of_toneSame hsame)
      subj := fun st b nm x t r m _ hb hx hr _ => by
        have hr' : nommF libT gul code m t x nm = some r := by rw [← ref_ask hb]; exact hr
        have hL : LegitCall code need b true [x] := ⟨by rw [hb]; rfl, by rw [if_pos rfl]; exact ⟨x, rfl, hx⟩⟩
        rw [escH_call_legit hL]
        have e3 : fallL (gul := gul) code need b true [x] t = some r := refS_eq (gul := gul) hb hr'
        rw [e3]
        exact sameAnswer_of_blurO I st (o := some r) (o' := some r) rfl
      soft := fun st b nm nd x y t r m _ hb hn hx hy hr _ => by
        have hr' : nommF libT gul code m t x nm = some r := by rw [← ref_ask hb]; exact hr
        obtain ⟨m', r', hr'', hsame⟩ := hS b nm nd x y t m r hb (hle b nd hn) hx hy hr'
        have hL : LegitCall code need b true [y] :=
          ⟨by rw [hb]; rfl, by rw [if_pos rfl]; exact ⟨y, rfl, Reb.fits hx hy⟩⟩
        rw [escH_call_legit hL]
        have e3 : fallL (gul := gul) code need b true [y] t = some r' := refS_eq (gul := gul) hb hr''
        rw [e3]
        exact sameAnswer_of_blurO I st (o := some r') (o' := some r) (alike_of_toneSame hsame)
      nok := fun st u f r m _ hr => by
        have hr' : minkF libT gul m [] u f = some r := hr
        rw [escH_nok, refN_eq hr']
        rfl
      trace := fun st b m vals t t' g ht => by
        by_cases hL : LegitCall code need b m vals
        · rw [escH, hybL_call_none (escO_call_legit hL), hybL_call_none (escO_call_legit hL)]
          by_cases hg : g = gul
          · rw [if_pos hg, if_pos hg]
            exact sameAnswer_of_blurO I st (fallL_blurH hargs b m vals ht)
          · rw [if_neg hg, if_neg hg]
            exact ⟨rfl, rfl⟩
        · rw [escH_call_esc hL, escH_call_esc hL]
          exact ⟨rfl, rfl⟩
      mean := hmean
      mono := fun m t x b r hr => by
        obtain ⟨nb, hb, hr'⟩ := ref_ask_some hr
        rw [ref_ask hb]
        exact nommF_succ_le libT gul code m t x nb r hr'
      monoN := fun m t u f r hr => minkF_succ libT gul m t u f r hr
      mkTr := fun m t u f => minkF_trace libT gul m t u f
      prod := fun m t x b v hr => by
        obtain ⟨nb, hb, hr'⟩ := ref_ask_some hr
        exact ⟨nb, m, hb, hr'⟩
      prodN := fun m u f v hr => ⟨m, hr⟩
      tr := fun m b x t t' ht => by
        cases hb : code b with
        | none => rw [ref_ask_none hb, ref_ask_none hb]
        | some nb =>
          rw [ref_ask hb, ref_ask hb]
          exact nommF_blur code gul m t t' x nb ht
      frm := fun b k trap => rfl
      pure := fun hp m b nb hpb hb x hx t r hr => hp b nb hpb hb x hx m t r (by rw [← ref_ask hb]; exact hr)
      sure := fun m b ned hn hns hs nb hb x hx hp t r hr =>
        hs nb hb x hx hp m t r (by rw [← ref_ask hb]; exact hr)
      read := fun hrd m b nb hb x hx z a hz hza t r hr =>
        hrd b nb hb x hx z a hz hza m t r (by rw [← ref_ask hb]; exact hr) }

/-! ## 5. `FinMonoAtS` of a compile by subject -/

/-- **The forward law by subject at the hybrid instance, under the oracle of the converse**, of the straight of
a compile by subject in an environment below the table of needs.  Inputs: `NeedDetS` (NAMED), `NeedDetT`, and
the node facts at every table above `N`. -/
theorem finMonoAtS_of_unary {N : Needs} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (hu : unaryDone env snd nm = some str) (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hS : NeedDetS (gul := gul) code need) (hT : NeedDetT (gul := gul) code need)
    (hmean : ∀ N0, N ≤ N0 →
      @MeanFrames _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0) env code) :
    FinMonoAtS (gul := gul) N need code nm str := by
  intro σ N0 e q trace subj fuel hN _ hst hF hfu
  haveI I := blurStandH libT N0
  have h0 : @FinMonoAtA libS _ _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0)
      (CallAns.ref code gul) env code nm str gul := by
    intro σ'
    exact finMonoAtA (ans := CallAns.ref code gul) env snd code nm hc hen hu
  have h := h0 (escH (gul := gul) (σ := σ) code need e) q trace subj fuel hst
    (escH_atA hle hS hT (hmean N0 hN) fuel 0) hF (by rw [nommA_ref]; exact hfu)
  rw [nommA_ref, blur_eq_blurO] at h
  exact h

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.fallL_blurH
#print axioms Formalization.SkaModel.RunSpec.meanFrames_standH
#print axioms Formalization.SkaModel.RunSpec.escH_atA
#print axioms Formalization.SkaModel.RunSpec.finMonoAtS_of_unary
