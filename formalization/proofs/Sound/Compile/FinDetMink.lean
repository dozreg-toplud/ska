import proofs.Sound.Compile.FinDetTree
import proofs.Sound.Interpreter.ToneSame
import proofs.Sound.Analysis.SafeFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET) of `+mink` on the formula, at the same fuel: the walk over `Annot`

`FinDetLaw.lean` / `FinDetTree.lean` walk the reference BY NOMM (`nommF`) on two subjects that agree at a `laze`, at
the same fuel of `nommF`, with outcomes the same up to the content of mean frames.  The forward reader of the fall
(`contractFwd_of_fall`, `FinFallRead.lean`) and `NeedDetS` need more: the reference BY FORMULA (`minkF`), at the same
fuel of `minkF` (the slack of the contract is 0 or 1), with outcomes that are `ToneSame` (a `%mean` frame keeps its
trap up to `MackSame`).  The fuel of `nommF` is not the fuel of `minkF` (they differ at `%8`, `%9` and at every part
that the compiler drops), so this is a walk of its own.

* `RelM g`: `RelO g` with the crash traces `FrameSame` frame by frame.
* `DetM code n P f nm g l`: **the law at a formula with its annotation**: `+mink` with the fuel `n` on the formula
  `f`, on two subjects of `P` that fit the nomm `nm` (for (FOL)) and agree at the `laze` `l`, in two traces that
  are `FrameSame` frame by frame, gives outcomes related at the goal `g`.  The same fuel on both sides.
* The law AT EACH NODE from the law of the parts at one less fuel (`detM_cons` .. `detM_twelve`), the counterparts of
  the step lemmas of `FinDetLaw.lean` over the step of `minkF`; and at the nodes where the nomm DROPS a part that
  `+mink` runs, by the premise (FUEL-SAME) of the constructor of `Annot`: `detM_inline` (the formula part of an
  inlined call), `detM_memo` (the clue), `detM_fold`, `detM_six0`, `detM_six1`, `detM_crash`; `detM_nine`,
  `detM_eight` where the nomm has one node more than the formula.
* At `%mean` (`detM_mean`) the frame needs `MackSame` of the two traps: `mackSame_of_cl`, from the clause
  `MeanCl` of the tree (the arm returns one constant; or the traps agree at the need of the arm's bell, and then
  it is the COARSE law of that bell at the gate `A 0`, `BellAt`, both ways, through `nomm_agree`: a theorem at
  every fuel, so it is no part of the induction on the fuel of this walk).
* `detM_step`, **`detM_all`**: under a tree, the law at every fuel, by cases on `Annot`, `Inl` and `Tr`;
  **`bellM_all`**: every bell with a need, on two fitting subjects that agree at its need, same fuel of `+mink`,
  outcomes `ToneSame`.

**HYPOTHESIS OF THE WALK: (PURE-UM)**, `PureUM PureB`: `+mink` on the formula of a bell flagged pure returns a
product, at the same fuels on every subject that fits the bell.  A DROPPED call (`CallCl`, first branch) meets
two subjects that are not related at all; the coarse walk closes it by (PURE-U), which is about the fuel of the
NOMM, and the fuel of the formula does not follow from it.  At the semantic reading of the flag (`PureS`) it is a
THEOREM: `pureUM_pureS` (`FinDetMinkPoke.lean`), from the conjunct (FUEL-SAME) of `PureBellN`
(`FinPureStatic.lean`: `evalFin_static`, `Bake.annot_pure_fuel`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

variable {S : Type} [HoonSet S]

/-! ## 1. The relation of two outcomes of `+mink` at a goal -/

/-- Two outcomes of `+mink`: `RelO` with the crash traces `FrameSame` frame by frame. -/
def RelM (g : GoalS S) : Tone → Tone → Prop
  | Tone.zero v, Tone.zero v' => RelV g v v'
  | Tone.one p, Tone.one p' => p = p'
  | Tone.two t, Tone.two t' => Forall2 (FrameSame libT) t t'
  | _, _ => False

theorem RelM.goal {g g' : GoalS S} {r r' : Tone} (hg : ∀ v v', RelV g' v v' → RelV g v v') (h : RelM g' r r') :
    RelM g r r' := by
  cases r <;> cases r' <;> first | exact hg _ _ h | exact h

/-- Tones that are `ToneSame` are related at every goal. -/
theorem relM_of_same (g : GoalS S) {r r' : Tone} (h : ToneSame libT r r') : RelM g r r' := by
  cases h with
  | refl r =>
    cases r with
    | zero v => exact relV_refl g v
    | one p => exact rfl
    | two t => exact Forall2.refl' (fun f => FrameSame.refl f) t
  | two hl => exact hl

/-- Outcomes related at `%done` are `ToneSame`. -/
theorem same_of_relM {r r' : Tone} (h : RelM (GoalS.done : GoalS S) r r') : ToneSame libT r r' := by
  cases r with
  | zero v =>
    cases r' with
    | zero v' =>
      have e : v = v' := h
      subst e
      exact ToneSame.refl _
    | one _ => exact False.elim h
    | two _ => exact False.elim h
  | one p =>
    cases r' with
    | zero _ => exact False.elim h
    | one p' =>
      have e : p = p' := h
      subst e
      exact ToneSame.refl _
    | two _ => exact False.elim h
  | two t =>
    cases r' with
    | zero _ => exact False.elim h
    | one _ => exact False.elim h
    | two t' => exact ToneSame.two h

/-- The step of the simulation through `tbind`. -/
theorem sim_bindM {g gp : GoalS S} {o o' : Option Tone} {k k' : Noun → Option Tone} {r : Tone}
    (h : tbind o k = some r) (hp : ∀ rp, o = some rp → ∃ rp', o' = some rp' ∧ RelM gp rp rp')
    (hk : ∀ a a', o = some (Tone.zero a) → o' = some (Tone.zero a') → RelV gp a a' → k a = some r →
      ∃ r', k' a' = some r' ∧ RelM g r r') :
    ∃ r', tbind o' k' = some r' ∧ RelM g r r' := by
  cases o with
  | none => simp [tbind] at h
  | some rp =>
    obtain ⟨rp', e', hrel⟩ := hp rp rfl
    subst e'
    cases rp with
    | zero a =>
      cases rp' with
      | zero a' => exact hk a a' rfl rfl hrel h
      | one _ => exact False.elim hrel
      | two _ => exact False.elim hrel
    | one v =>
      have e : some (Tone.one v) = some r := h
      cases e
      cases rp' with
      | zero _ => exact False.elim hrel
      | one v' => exact ⟨_, rfl, hrel⟩
      | two _ => exact False.elim hrel
    | two tr =>
      have e : some (Tone.two tr) = some r := h
      cases e
      cases rp' with
      | zero _ => exact False.elim hrel
      | one _ => exact False.elim hrel
      | two tr' => exact ⟨_, rfl, hrel⟩

/-- **The same subject and the same formula, two traces that render alike**: the same run (`minkF_trace`). -/
theorem mink_sameM {g : GoalS S} {n : Nat} {t t' : Trace} {s f : Noun} {r : Tone}
    (ht : Forall2 (FrameSame libT) t t') (h : minkF libT gul n t s f = some r) :
    ∃ r', minkF libT gul n t' s f = some r' ∧ RelM g r r' := by
  rw [minkF_trace] at h
  obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨Tone.app t' r0, by rw [minkF_trace, h0]; rfl, ?_⟩
  cases r0 with
  | zero v => exact relV_refl g v
  | one p => exact rfl
  | two tr => exact Forall2.append (Forall2.refl' (fun f => FrameSame.refl f) tr) ht

variable {code : Bell → Option Nomm}

/-! ## 2. From `+mink` on the formula to the reference by nomm (for (FOL), which is said of the nomm) -/

/-- A product of `+mink` on the formula is a product of the reference on its nomm, at some fuel. -/
theorem nomm_of_mink (hc : CodeOK libT code) {P : Noun → Prop} {f : Noun} {nm : Nomm} (hA : Annot libT code P f nm)
    {x : Noun} (px : P x) {n : Nat} {t : Trace} {v : Noun} (h : minkF libT gul n t x f = some (Tone.zero v)) :
    ∃ m, nommF libT gul code m t x nm = some (Tone.zero v) :=
  (nomm_agree libT gul code hc hA px t _).1 ⟨n, h⟩

theorem nommF_n0_one (t : Trace) (x : Noun) :
    nommF libT gul code 1 t x (Nomm.n0 1) = some (Tone.zero x) := by
  show nommStep libT gul code _ _ t x (Nomm.n0 1) = _
  simp only [nommStep, slot?_one]

/-- Two products of two nomms on one subject are the product of their cons. -/
theorem nommF_pair {t : Trace} {x a v : Noun} {p r : Nomm} {m1 m2 : Nat}
    (h1 : nommF libT gul code m1 t x p = some (Tone.zero a))
    (h2 : nommF libT gul code m2 t x r = some (Tone.zero v)) :
    ∃ m, nommF libT gul code m t x (Nomm.cons p r) = some (Tone.zero (C a v)) := by
  refine ⟨max m1 m2 + 1, ?_⟩
  show nommStep libT gul code (nommF libT gul code (max m1 m2)) _ t x (Nomm.cons p r) = _
  simp only [nommStep]
  rw [nommF_le libT gul code (Nat.le_max_left m1 m2) t x p _ h1,
    nommF_le libT gul code (Nat.le_max_right m1 m2) t x r _ h2]
  rfl

/-! ## 3. A formula part that is not walked -/

/-- A `+safe-fol-fol` nomm does not read the scry gate. -/
theorem sff_gate (gul' : Noun) : ∀ (q : Nomm), safeFolFol q = true → ∀ (n : Nat) (t : Trace) (x : Noun),
    nommF libT gul code n t x q = nommF libT gul' code n t x q := by
  intro q
  induction q with
  | cons p q ihp ihq =>
    intro hs n t x
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => rfl
    | succ n =>
      have e1 := ihp hs.1 n
      have e2 := ihq hs.2 n
      show nommStep libT gul code _ _ t x _ = nommStep libT gul' code _ _ t x _
      simp only [nommStep, e1, e2]
  | n0 a => intro _ n t x; cases n <;> rfl
  | n1 k => intro _ n t x; cases n <;> rfl
  | n11s tag q body ih =>
    intro hs n t x
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => rfl
    | succ n =>
      have e1 := ih hs.2 n
      show nommStep libT gul code _ _ t x _ = nommStep libT gul' code _ _ t x _
      simp only [nommStep, e1]
  | n11d tag h q body ihh ihq =>
    intro hs n t x
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => rfl
    | succ n =>
      have e1 := ihh (QRet.safeFolFol_of_safeNomm hs.1.2) n
      have e2 := ihq hs.2 n
      show nommStep libT gul code _ _ t x _ = nommStep libT gul' code _ _ t x _
      simp only [nommStep, e1, e2]
  | mean p b q body k ihp ihq =>
    intro hs n t x
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => rfl
    | succ n =>
      have e1 := ihp (QRet.safeFolFol_of_safeNomm hs.1) n
      have e2 := ihq hs.2 n
      show nommStep libT gul code _ _ t x _ = nommStep libT gul' code _ _ t x _
      simp only [nommStep, e1, e2]
  | n2 _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n3 _ _ => intro hs; simp [safeFolFol] at hs
  | n4 _ _ => intro hs; simp [safeFolFol] at hs
  | n5 _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n6 _ _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n7 _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n10 _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n12 _ _ _ _ => intro hs; simp [safeFolFol] at hs

/-- **The formula part of a direct call whose nomm is `+safe-fol-fol`** (the code does not run it, `+mink`
does): where (FOL) holds of it on two subjects, `+mink` returns a product on both at the same fuel.  (FOL) is
said at one gate; the nomm does not read the gate (`sff_gate`), so it returns at every gate, and
`annot_sff_fuel` gives the fuel. -/
theorem sffM (hc : CodeOK libT code) {P : Noun → Prop} {c : Noun} {q : Nomm} (hA : Annot libT code P c q)
    (hs : safeFolFol q = true) {x y : Noun} (px : P x) (py : P y)
    (hx : ∀ m t r, nommF libT gul code m t x q = some r → ∃ g, r = Tone.zero g)
    (hy : ∀ m t r, nommF libT gul code m t y q = some r → ∃ g, r = Tone.zero g)
    {n : Nat} {t t' : Trace} {rq : Tone} (h : minkF libT gul n t x c = some rq) :
    ∃ g g', rq = Tone.zero g ∧ minkF libT gul n t' y c = some (Tone.zero g') := by
  have ret : ∀ z, P z → (∀ m t r, nommF libT gul code m t z q = some r → ∃ g, r = Tone.zero g) →
      ∀ gul', ∃ v, Mink libT gul' [] z c (Tone.zero v) := by
    intro z pz hz gul'
    obtain ⟨r, hr⟩ := sff_some (gul := gul') (code := code) q hs (sdep q) [] z (Nat.le_refl _)
    have hr' := hr
    rw [← sff_gate (gul := gul) gul' q hs] at hr'
    obtain ⟨g, rfl⟩ := hz _ _ _ hr'
    exact ⟨g, (nomm_agree libT gul' code hc hA pz [] (Tone.zero g)).2 ⟨_, hr⟩⟩
  have hQ : ∀ z, (z = x ∨ z = y) → P z := by
    intro z hz
    rcases hz with e | e
    · rw [e]; exact px
    · rw [e]; exact py
  have hr : RetsOn libT (fun z => z = x ∨ z = y) c := by
    intro z gul' hz
    rcases hz with e | e
    · rw [e]; exact ret x px hx gul'
    · rw [e]; exact ret y py hy gul'
  have hf : FuelSame libT (fun z => z = x ∨ z = y) c := Bake.annot_sff_fuel (hA.mono hQ) hs hr
  obtain ⟨g, -, rfl⟩ := hr.zero (x := x) (Or.inl rfl) h
  obtain ⟨r', hr'⟩ := hf.trace (x := x) (y := y) t' (Or.inl rfl) (Or.inr rfl) h
  obtain ⟨g', -, rfl⟩ := hr.zero (x := y) (Or.inr rfl) hr'
  exact ⟨g, g', rfl, hr'⟩

/-! ## 4. The law of one formula at one fuel -/

/-- **The law**: `+mink` with the fuel `n` on the formula `f`, annotated by the nomm `nm` on `P`, on two subjects
of `P` that fit the nomm and agree at the `laze`, in two traces that render alike. -/
def DetM (code : Bell → Option Nomm) (n : Nat) (P : Noun → Prop) (f : Noun) (nm : Nomm) (g : GoalS S)
    (l : Laze S) (gul : Noun := A 0) : Prop :=
  ∀ (x y : Noun) (t t' : Trace) (r : Tone), P x → P y → Fits (gul := gul) code nm x →
    Fits (gul := gul) code nm y → AgrL l x y → Forall2 (FrameSame libT) t t' →
    minkF libT gul n t x f = some r → ∃ r', minkF libT gul n t' y f = some r' ∧ RelM g r r'

theorem detM_zero (P : Noun → Prop) (f : Noun) (nm : Nomm) (g : GoalS S) (l : Laze S) :
    DetM (gul := gul) code 0 P f nm g l := by
  intro x y t t' r _ _ _ _ _ _ hr
  simp [minkF] at hr

theorem DetM.mono {n : Nat} {P : Noun → Prop} {f : Noun} {nm : Nomm} {g : GoalS S} {l l' : Laze S}
    (hd : DetM (gul := gul) code n P f nm g l') (h : ∀ x y, AgrL l x y → AgrL l' x y) :
    DetM (gul := gul) code n P f nm g l :=
  fun x y t t' r px py fx fy hl ht hr => hd x y t t' r px py fx fy (h x y hl) ht hr

theorem DetM.goal {n : Nat} {P : Noun → Prop} {f : Noun} {nm : Nomm} {g g' : GoalS S} {l : Laze S}
    (hd : DetM (gul := gul) code n P f nm g' l) (hg : ∀ v v', RelV g' v v' → RelV g v v') :
    DetM (gul := gul) code n P f nm g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨r', e, hr'⟩ := hd x y t t' r px py fx fy hl ht hr
  exact ⟨r', e, hr'.goal hg⟩

/-! ## 5. The nodes where the nomm has every part of the formula -/

/-- `[p q]`. -/
theorem detM_cons {n : Nat} {P : Noun → Prop} {a1 a2 b : Noun} {p q : Nomm} {g : GoalS S} {hed tel l : Laze S}
    (hs : ∀ a a' u u', AgrL hed a a' → AgrL tel u u' → RelV g (Noun.cell a u) (Noun.cell a' u'))
    (hp : DetM (gul := gul) code n P (C a1 a2) p (GoalS.next hed) l)
    (hq : DetM (gul := gul) code n P b q (GoalS.next tel) l) :
    DetM (gul := gul) code (n + 1) P (C (C a1 a2) b) (Nomm.cons p q) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.cons
  obtain ⟨fyp, fyq⟩ := fy.cons
  rw [minkF_at_cons] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun a a' _ _ ha hk => ?_)
  refine sim_bindM hk (fun rq e => hq x y t t' rq px py fxq fyq hl ht e) (fun u u' _ _ hu hk2 => ?_)
  cases hk2
  exact ⟨_, rfl, hs a a' u u' ha hu⟩

/-- `[0 ax]`. -/
theorem detM_slot {n : Nat} {P : Noun → Prop} {ax : Nat} {g : GoalS S} {l : Laze S}
    (hf : ∀ x y, AgrL l x y → (slot? ax x = Option.none ∧ slot? ax y = Option.none) ∨
      ∃ v v', slot? ax x = some v ∧ slot? ax y = some v' ∧ RelV g v v') :
    DetM (gul := gul) code (n + 1) P (Nock.slot ax) (Nomm.n0 ax) g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_slot] at hr ⊢
  rcases hf x y hl with ⟨e1, e2⟩ | ⟨v, v', e1, e2, hv⟩
  · simp only [e1] at hr
    simp only [e2]
    cases hr
    exact ⟨_, rfl, ht⟩
  · simp only [e1] at hr
    simp only [e2]
    cases hr
    exact ⟨_, rfl, hv⟩

/-- `[1 k]`. -/
theorem detM_quote {n : Nat} {P : Noun → Prop} {k : Noun} {g : GoalS S} {l : Laze S} :
    DetM (gul := gul) code (n + 1) P (Nock.quote k) (Nomm.n1 k) g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_quote] at hr ⊢
  cases hr
  exact ⟨_, rfl, relV_refl g k⟩

/-- `[2 b c]`, the indirect call: both parts are needed whole, so it is the same run of `+mink`. -/
theorem detM_indirect {n : Nat} {P : Noun → Prop} {b c : Noun} {p q : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetM (gul := gul) code n P b p (GoalS.next thisL) l)
    (hq : DetM (gul := gul) code n P c q (GoalS.next thisL) l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 2) b c) (Nomm.n2 p q Option.none) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.two
  obtain ⟨fyp, fyq⟩ := fy.two
  rw [minkF_at_two] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun s s' _ _ hs hk => ?_)
  refine sim_bindM hk (fun rq e => hq x y t t' rq px py fxq fyq hl ht e) (fun f f' _ _ hf hk2 => ?_)
  cases agrL_this.1 hs
  cases agrL_this.1 hf
  exact mink_sameM ht hk2

/-- `[3 b]`. -/
theorem detM_three {n : Nat} {P : Noun → Prop} {b : Noun} {p : Nomm} {g gp : GoalS S} {l : Laze S}
    (hrel : ∀ v v', RelV gp v v' → RelV g (wut v) (wut v')) (hp : DetM (gul := gul) code n P b p gp l) :
    DetM (gul := gul) code (n + 1) P (n2 (A 3) b) (Nomm.n3 p) g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_three] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fx.three fy.three hl ht e) (fun v v' _ _ hv hk => ?_)
  cases hk
  exact ⟨_, rfl, hrel v v' hv⟩

/-- `[4 b]`. -/
theorem detM_four {n : Nat} {P : Noun → Prop} {b : Noun} {p : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetM (gul := gul) code n P b p (GoalS.next thisL) l) :
    DetM (gul := gul) code (n + 1) P (n2 (A 4) b) (Nomm.n4 p) g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_four] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fx.four fy.four hl ht e) (fun v v' _ _ hv hk => ?_)
  cases agrL_this.1 hv
  cases v with
  | atom a => cases hk; exact ⟨_, rfl, relV_refl g _⟩
  | cell a b => cases hk; exact ⟨_, rfl, ht⟩

/-- `[5 b c]`. -/
theorem detM_five {n : Nat} {P : Noun → Prop} {b c : Noun} {p q : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetM (gul := gul) code n P b p (GoalS.next thisL) l)
    (hq : DetM (gul := gul) code n P c q (GoalS.next thisL) l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 5) b c) (Nomm.n5 p q) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.five
  obtain ⟨fyp, fyq⟩ := fy.five
  rw [minkF_at_five] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun u u' _ _ hu hk => ?_)
  refine sim_bindM hk (fun rq e => hq x y t t' rq px py fxq fyq hl ht e) (fun w w' _ _ hw hk2 => ?_)
  cases agrL_this.1 hu
  cases agrL_this.1 hw
  cases hk2
  exact ⟨_, rfl, relV_refl g _⟩

/-- The step of `+mink` at `[6 b c d]`, its `?+` written with two tests. -/
theorem minkF_at_six' (n : Nat) (t : Trace) (s b c d : Noun) :
    minkF libT gul (n + 1) t s (n4 (A 6) b c d) =
      tbind (minkF libT gul n t s b) fun x =>
        if x = A 0 then minkF libT gul n t s c else if x = A 1 then minkF libT gul n t s d
        else some (Tone.two t) := by
  rw [minkF_at_six]
  congr 1
  funext x
  rcases x with (_ | _ | a) | ⟨a, b⟩ <;> simp [A]

/-- `[6 b c d]`: the test under `%pick`, both branches under one goal. -/
theorem detM_six {n : Nat} {P : Noun → Prop} {b c d : Noun} {p q r : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetM (gul := gul) code n P b p GoalS.pick l) (hq : DetM (gul := gul) code n P c q g l)
    (hr' : DetM (gul := gul) code n P d r g l) :
    DetM (gul := gul) code (n + 1) P (n4 (A 6) b c d) (Nomm.n6 p q r) g l := by
  intro x y t t' res px py fx fy hl ht hr
  obtain ⟨fxp, fxq, fxr⟩ := fx.six
  obtain ⟨fyp, fyq, fyr⟩ := fy.six
  rw [minkF_at_six'] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun u u' _ _ hu hk => ?_)
  obtain ⟨h0, h1⟩ := hu
  by_cases c0 : u = A 0
  · rw [ite_eq_left c0] at hk
    rw [ite_eq_left (h0.1 c0)]
    exact hq x y t t' res px py fxq fyq hl ht hk
  · rw [ite_eq_right c0] at hk
    rw [ite_eq_right (fun e => c0 (h0.2 e))]
    by_cases c1 : u = A 1
    · rw [ite_eq_left c1] at hk
      rw [ite_eq_left (h1.1 c1)]
      exact hr' x y t t' res px py fxr fyr hl ht hk
    · rw [ite_eq_right c1] at hk
      rw [ite_eq_right (fun e => c1 (h1.2 e))]
      cases hk
      exact ⟨_, rfl, ht⟩

/-- `[7 b c]`: the tail on the products of the head, which agree at the `laze` of the tail. -/
theorem detM_seven (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {b c : Noun} {p q : Nomm} {g : GoalS S}
    {lq l : Laze S} (hA1 : Annot libT code P b p) (hp : DetM (gul := gul) code n P b p (GoalS.next lq) l)
    (hq : DetM (gul := gul) code n (Img libT P b) c q g lq) :
    DetM (gul := gul) code (n + 1) P (n3 (A 7) b c) (Nomm.n7 p q) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.seven hc
  obtain ⟨fyp, fyq⟩ := fy.seven hc
  rw [minkF_at_seven] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun s s' es es' hs hk => ?_)
  obtain ⟨m, hm⟩ := nomm_of_mink hc hA1 px es
  obtain ⟨m', hm'⟩ := nomm_of_mink hc hA1 py es'
  exact hq s s' t t' r (img_of px es) (img_of py es') (fxq m t s hm) (fyq m' t' s' hm') hs ht hk

/-- `[10 [a v] tg]`. -/
theorem detM_ten {n : Nat} {P : Noun → Prop} {a : Nat} {v tg : Noun} {p q : Nomm} {g : GoalS S}
    {don rec l : Laze S} (ha : a ≠ 0)
    (hinto : ∀ xv xv' tt tt' e e', edit? a xv tt = some e → edit? a xv' tt' = some e' → AgrL don xv xv' →
      AgrL rec tt tt' → RelV g e e')
    (hslot : ∀ tt tt', AgrL rec tt tt' → (slot? a tt = Option.none ∧ slot? a tt' = Option.none) ∨
      ∃ w w', slot? a tt = some w ∧ slot? a tt' = some w')
    (hv : DetM (gul := gul) code n P v p (GoalS.next don) l)
    (hq : DetM (gul := gul) code n P tg q (GoalS.next rec) l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 10) (n2 (A a) v) tg) (Nomm.n10 a p q) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxv, fxq⟩ := fx.ten
  obtain ⟨fyv, fyq⟩ := fy.ten
  rw [minkF_at_ten] at hr ⊢
  rw [ite_eq_right ha] at hr ⊢
  refine sim_bindM hr (fun rp e => hq x y t t' rp px py fxq fyq hl ht e) (fun tt tt' _ _ htt hk => ?_)
  refine sim_bindM hk (fun rp e => hv x y t t' rp px py fxv fyv hl ht e) (fun xv xv' _ _ hxv hk2 => ?_)
  cases he : edit? a xv tt with
  | none =>
    rw [he] at hk2
    cases hk2
    have hn : edit? a xv' tt' = Option.none := by
      cases he' : edit? a xv' tt' with
      | none => rfl
      | some e' =>
        exfalso
        have s' := (IntoLook.slot_edit he').2
        rcases hslot tt tt' htt with ⟨-, k2⟩ | ⟨w, w', k1, -⟩
        · rw [k2] at s'; cases s'
        · have := IntoLook.edit_isSome (x := xv) (by rw [k1]; rfl : (slot? a tt).isSome)
          rw [he] at this; cases this
    rw [hn]
    exact ⟨_, rfl, ht⟩
  | some e =>
    rw [he] at hk2
    cases hk2
    have s := (IntoLook.slot_edit he).2
    have hs' : (slot? a tt').isSome := by
      rcases hslot tt tt' htt with ⟨k1, -⟩ | ⟨w, w', -, k2⟩
      · rw [k1] at s; cases s
      · rw [k2]; rfl
    have h2 := IntoLook.edit_isSome (x := xv') hs'
    cases he' : edit? a xv' tt' with
    | none => rw [he'] at h2; cases h2
    | some e' => exact ⟨_, rfl, hinto xv xv' tt tt' e e' he he' hxv htt⟩

/-- `[11 tag f]`, a static hint. -/
theorem detM_hintS {n : Nat} {P : Noun → Prop} {tag : Nat} {f : Noun} {q : Nomm} {body : Noun} {g : GoalS S}
    {l : Laze S} (hq : DetM (gul := gul) code n P f q g l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 11) (A tag) f) (Nomm.n11s tag q body) g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_hintS] at hr ⊢
  refine sim_bindM hr (fun rp e => hq x y t t' rp px py fx.hintS fy.hintS hl ht e) (fun v v' _ _ hv hk => ?_)
  cases hk
  exact ⟨_, rfl, hv⟩

/-- `[11 [tag h] f]`, a dynamic hint whose tag is an atom: where the tag puts the clue on the trace, the clues
are the same. -/
theorem detM_hintD {n : Nat} {P : Noun → Prop} {tag : Nat} {h f : Noun} {p q : Nomm} {body : Noun}
    {g gh : GoalS S} {l : Laze S} (htr : ∀ c c', RelV gh c c' → stopTag tag = true → c = c')
    (hh : DetM (gul := gul) code n P h p gh l) (hq : DetM (gul := gul) code n P f q g l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 11) (C (A tag) h) f) (Nomm.n11d tag p q body) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxh, fxq⟩ := fx.hintD
  obtain ⟨fyh, fyq⟩ := fy.hintD
  rw [minkF_at_hintD] at hr ⊢
  refine sim_bindM hr (fun rp e => hh x y t t' rp px py fxh fyh hl ht e) (fun c c' _ _ hcc hk => ?_)
  refine sim_bindM hk (fun rp e => hq x y _ _ rp px py fxq fyq hl ?_ e) (fun v v' _ _ hv hk2 => ?_)
  · by_cases hs : stopTag tag = true
    · rw [ite_eq_left hs, ite_eq_left hs, htr c c' hcc hs]
      exact Forall2.cons (FrameSame.refl _) ht
    · rw [ite_eq_right hs, ite_eq_right hs]; exact ht
  · cases hk2
    exact ⟨_, rfl, hv⟩

/-- `[11 [[a b] h] f]`, a dynamic hint whose tag is a cell: the clue is run and dropped, no frame. -/
theorem detM_hintC {n : Nat} {P : Noun → Prop} {a b h f : Noun} {p q : Nomm} {body : Noun}
    {g gh : GoalS S} {l : Laze S}
    (hh : DetM (gul := gul) code n P h p gh l) (hq : DetM (gul := gul) code n P f q g l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 11) (C (C a b) h) f) (Nomm.n11d 0 p q body) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxh, fxq⟩ := fx.hintD
  obtain ⟨fyh, fyq⟩ := fy.hintD
  rw [minkF_at_hintC] at hr ⊢
  refine sim_bindM hr (fun rp e => hh x y t t' rp px py fxh fyh hl ht e) (fun c c' _ _ _ hk => ?_)
  refine sim_bindM hk (fun rp e => hq x y t t' rp px py fxq fyq hl ht e) (fun v v' _ _ hv hk2 => ?_)
  cases hk2
  exact ⟨_, rfl, hv⟩

/-- A `+safe-nomm` clue obeys the law at every `laze`: its formula returns a product, at the same fuels on
every subject (`annot_safe_total`, `annot_safe_fuel`). -/
theorem detM_safe {n : Nat} {P : Noun → Prop} {h : Noun} {p : Nomm} (hA : Annot libT code P h p)
    (hs : safeNomm p = true) {l : Laze S} : DetM (gul := gul) code n P h p (GoalS.next noneL) l := by
  intro x y t t' r px py _ _ _ _ e
  obtain ⟨c, hc⟩ := Bake.annot_safe_total hA hs x gul px
  cases mink_det_zero hc e
  obtain ⟨r', hr'⟩ := (Bake.annot_safe_fuel hA hs).trace t' px py e
  obtain ⟨c', hc'⟩ := Bake.annot_safe_total hA hs y gul py
  cases mink_det_zero hc' hr'
  exact ⟨_, hr', agrL_none c c'⟩

/-- **`[11 [%mean h] f]`.**  The trap goes into a mean frame; the two frames render alike when the traps have
the same `+mack` (`hmk`, which the walk gets from the clause `MeanCl` of the tree, `mackSame_of_cl`). -/
theorem detM_mean {n : Nat} {P : Noun → Prop} {h f : Noun} {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {g gp : GoalS S} {l : Laze S}
    (hfit : ∀ x gul y, P x → Mink libT gul [] x h (Tone.zero y) → SkaModel.Fits b.less y)
    (hhead : ∀ x gul y, P x → Mink libT gul [] x h (Tone.zero y) → ∃ t, y = C b.fol t)
    (hmk : ∀ c c', RelV gp c c' → SkaModel.Fits b.less c → SkaModel.Fits b.less c' → (∃ t0, c = C b.fol t0) →
      (∃ t0, c' = C b.fol t0) → MackSame libT c c')
    (hp : DetM (gul := gul) code n P h p gp l) (hq : DetM (gul := gul) code n P f q g l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 11) (C (A Tag.mean) h) f) (Nomm.mean p b q body k) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.meanDyn.hintD
  obtain ⟨fyp, fyq⟩ := fy.meanDyn.hintD
  rw [minkF_at_mean] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun c c' es es' hcc hk => ?_)
  have mx : Mink libT gul [] x h (Tone.zero c) := ⟨n, mink_nil_of_zero es⟩
  have my : Mink libT gul [] y h (Tone.zero c') := ⟨n, mink_nil_of_zero es'⟩
  have hms := hmk c c' hcc (hfit x gul c px mx) (hfit y gul c' py my) (hhead x gul c px mx) (hhead y gul c' py my)
  refine sim_bindM hk (fun rp e => hq x y _ _ rp px py fxq fyq hl (Forall2.cons (FrameSame.mean hms) ht) e)
    (fun v v' _ _ hv hk2 => ?_)
  cases hk2
  exact ⟨_, rfl, hv⟩

/-- The step of `+mink` at `[12 b c]`. -/
theorem minkF_at_twelve (n : Nat) (t : Trace) (s b c : Noun) :
    minkF libT gul (n + 1) t s (n3 (A 12) b c) =
      tbind (minkF libT gul n t s b) fun r => tbind (minkF libT gul n t s c) fun p =>
        if gul = A 0 then some (Tone.two t) else
        (libT.slam gul (C r p)).bind fun res => (scryDecode res).bind fun d =>
          match d with
          | ScryRes.block => some (Tone.one p)
          | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r p) :: t))
          | ScryRes.val v => some (Tone.zero v) := rfl

/-- `[12 b c]`, at every scry gate: both operands are needed whole. -/
theorem detM_twelve {n : Nat} {P : Noun → Prop} {b c : Noun} {p q : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetM (gul := gul) code n P b p (GoalS.next thisL) l)
    (hq : DetM (gul := gul) code n P c q (GoalS.next thisL) l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 12) b c) (Nomm.n12 p q) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.twelve
  obtain ⟨fyp, fyq⟩ := fy.twelve
  rw [minkF_at_twelve] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun u u' _ _ hu hk => ?_)
  refine sim_bindM hk (fun rq e => hq x y t t' rq px py fxq fyq hl ht e) (fun w w' _ _ hw hk2 => ?_)
  cases agrL_this.1 hu
  cases agrL_this.1 hw
  by_cases hg : gul = A 0
  · simp only [ite_eq_left hg] at hk2 ⊢
    cases hk2
    exact ⟨_, rfl, ht⟩
  · simp only [ite_eq_right hg] at hk2 ⊢
    cases hs : libT.slam gul (C u w) with
    | none => rw [hs] at hk2; cases hk2
    | some res =>
      rw [hs] at hk2
      simp only [Option.bind_some] at hk2 ⊢
      cases hd : scryDecode res with
      | none => rw [hd] at hk2; cases hk2
      | some d =>
        rw [hd] at hk2
        simp only [Option.bind_some] at hk2 ⊢
        cases d with
        | block => cases hk2; exact ⟨_, rfl, rfl⟩
        | hunk => cases hk2; exact ⟨_, rfl, Forall2.cons (FrameSame.refl _) ht⟩
        | val v => cases hk2; exact ⟨_, rfl, relV_refl g v⟩

/-! ## 6. The nodes where the nomm drops a part that `+mink` runs -/

/-- A formula that `+know` folded: the premise (FUEL-SAME) of `Annot.fold`. -/
theorem detM_fold {n : Nat} {P : Noun → Prop} {f v : Noun} {nm : Nomm} {g : GoalS S} {l : Laze S}
    (hv : ∀ x gul, P x → Mink libT gul [] x f (Tone.zero v)) (hfs : FuelSame libT P f) :
    DetM (gul := gul) code n P f nm g l := by
  intro x y t t' r px py _ _ _ _ hr
  cases mink_det_zero (hv x gul px) hr
  obtain ⟨r', hr'⟩ := hfs.trace t' px py hr
  cases mink_det_zero (hv y gul py) hr'
  exact ⟨_, hr', relV_refl g v⟩

/-- A formula that crashes at once: the premise (FUEL-SAME) of `Annot.crash`. -/
theorem detM_crash {n : Nat} {P : Noun → Prop} {f : Noun} {nm : Nomm} {g : GoalS S} {l : Laze S}
    (hcr : CrashesAtOnce libT f) (hfs : FuelSame libT P f) : DetM (gul := gul) code n P f nm g l := by
  intro x y t t' r px py _ _ _ ht hr
  obtain ⟨k, hk⟩ := hcr gul t x
  cases minkF_det libT gul hr hk
  obtain ⟨r', hr'⟩ := hfs.trace t' px py hr
  obtain ⟨k', hk'⟩ := hcr gul t' y
  cases minkF_det libT gul hr' hk'
  exact ⟨_, hr', ht⟩

/-- A `%6` whose test returns `0` on every subject: the dropped test by (FUEL-SAME) of `Annot.six0`. -/
theorem detM_six0 {n : Nat} {P : Noun → Prop} {b c d : Noun} {q : Nomm} {g : GoalS S} {l : Laze S}
    (hb : ∀ x gul, P x → Mink libT gul [] x b (Tone.zero (A 0))) (hfs : FuelSame libT P b)
    (hq : DetM (gul := gul) code n P c q g l) : DetM (gul := gul) code (n + 1) P (n4 (A 6) b c d) q g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_six] at hr ⊢
  cases hbx : minkF libT gul n t x b with
  | none => rw [hbx] at hr; cases hr
  | some rb =>
    cases mink_det_zero (hb x gul px) hbx
    obtain ⟨rb', hby⟩ := hfs.trace t' px py hbx
    cases mink_det_zero (hb y gul py) hby
    rw [hbx] at hr
    rw [hby]
    exact hq x y t t' r px py fx fy hl ht hr

/-- A `%6` whose test returns `1` on every subject. -/
theorem detM_six1 {n : Nat} {P : Noun → Prop} {b c d : Noun} {q : Nomm} {g : GoalS S} {l : Laze S}
    (hb : ∀ x gul, P x → Mink libT gul [] x b (Tone.zero (A 1))) (hfs : FuelSame libT P b)
    (hq : DetM (gul := gul) code n P d q g l) : DetM (gul := gul) code (n + 1) P (n4 (A 6) b c d) q g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_six] at hr ⊢
  cases hbx : minkF libT gul n t x b with
  | none => rw [hbx] at hr; cases hr
  | some rb =>
    cases mink_det_zero (hb x gul px) hbx
    obtain ⟨rb', hby⟩ := hfs.trace t' px py hbx
    cases mink_det_zero (hb y gul py) hby
    rw [hbx] at hr
    rw [hby]
    exact hq x y t t' r px py fx fy hl ht hr

/-- `[11 [%memo h] f]`: the dropped clue by (FUEL-SAME) of `Annot.memo`; the nomm is that of the call
`[2 [0 1] 1 f]`, which costs one level more than `f` (`minkF_at_callSelf`), so the law of the call is taken at
the fuel of the whole. -/
theorem detM_memo {n : Nat} {P : Noun → Prop} {h f : Noun} {nm : Nomm} {g : GoalS S} {l : Laze S}
    (htot : ∀ x gul, P x → ∃ c, Mink libT gul [] x h (Tone.zero c)) (hfs : FuelSame libT P h)
    (hq : DetM (gul := gul) code (n + 1) P (n3 (A 2) (Nock.slot 1) (Nock.quote f)) nm g l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 11) (C (A Tag.memo) h) f) nm g l := by
  intro x y t t' r px py fx fy hl ht hr
  rw [minkF_at_memo] at hr ⊢
  cases hhx : minkF libT gul n t x h with
  | none => rw [hhx] at hr; cases hr
  | some rh =>
    obtain ⟨c0, hc0⟩ := htot x gul px
    cases mink_det_zero hc0 hhx
    obtain ⟨rh', hhy⟩ := hfs.trace t' px py hhx
    obtain ⟨c1, hc1⟩ := htot y gul py
    cases mink_det_zero hc1 hhy
    rw [hhx] at hr
    rw [hhy]
    have hf : tbind (minkF libT gul n t x f) (fun p => some (Tone.zero p)) = some r := hr
    rw [tbind_zero_id] at hf
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
      cases n with
      | zero => simp [minkF] at hf
      | succ k => exact ⟨k, rfl⟩
    obtain ⟨r', e', hrel⟩ := hq x y t t' r px py fx fy hl ht (by rw [minkF_at_callSelf]; exact hf)
    rw [minkF_at_callSelf] at e'
    refine ⟨r', ?_, hrel⟩
    show tbind (minkF libT gul (k + 1) t' y f) (fun p => some (Tone.zero p)) = some r'
    rw [tbind_zero_id]
    exact e'

/-- **`[2 b c]`, an inlined call**: the formula part is dropped (it returns the formula `gf` on every subject,
at the same fuels: (FUEL-SAME) of `Annot.inline`), the inlined nomm on the products of the subject part. -/
theorem detM_inline (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {b c gf : Noun} {p q : Nomm}
    {g : GoalS S} {lq l : Laze S} (hA1 : Annot libT code P b p)
    (htot : ∀ x gul, P x → Mink libT gul [] x c (Tone.zero gf)) (hfs : FuelSame libT P c)
    (hp : DetM (gul := gul) code n P b p (GoalS.next lq) l)
    (hq : DetM (gul := gul) code n (Img libT P b) gf q g lq) :
    DetM (gul := gul) code (n + 1) P (n3 (A 2) b c) (Nomm.n7 p q) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.seven hc
  obtain ⟨fyp, fyq⟩ := fy.seven hc
  rw [minkF_at_two] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun s s' es es' hs hk => ?_)
  cases hcx : minkF libT gul n t x c with
  | none => rw [hcx] at hk; cases hk
  | some rc =>
    cases mink_det_zero (htot x gul px) hcx
    obtain ⟨rc', hcy⟩ := hfs.trace t' px py hcx
    cases mink_det_zero (htot y gul py) hcy
    rw [hcx] at hk
    rw [hcy]
    obtain ⟨m, hm⟩ := nomm_of_mink hc hA1 px es
    obtain ⟨m', hm'⟩ := nomm_of_mink hc hA1 py es'
    exact hq s s' t t' r (img_of px es) (img_of py es') (fxq m t s hm) (fyq m' t' s' hm') hs ht hk

/-- **`[2 b c]`, a fold that keeps its operands**: the two runs of the parts give the formula `gf`, whose run returns
`v` on every product of the subject part, at the same fuels ((FUEL-SAME) of `Annot.foldKeep`). -/
theorem detM_keep (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {b c gf v : Noun} {p q : Nomm}
    {g gp gq : GoalS S} {l : Laze S} (hgf : ∀ x gul y, P x → Mink libT gul [] x c (Tone.zero y) → y = gf)
    (hv : ∀ y gul, Img libT P b y → Mink libT gul [] y gf (Tone.zero v)) (hfs : FuelSame libT (Img libT P b) gf)
    (hp : DetM (gul := gul) code n P b p gp l) (hq : DetM (gul := gul) code n P c q gq l) :
    DetM (gul := gul) code (n + 1) P (n3 (A 2) b c) (Nomm.n7 (Nomm.cons p q) (Nomm.n1 v)) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := (fx.seven hc).1.cons
  obtain ⟨fyp, fyq⟩ := (fy.seven hc).1.cons
  rw [minkF_at_two] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun s s' es es' _ hk => ?_)
  refine sim_bindM hk (fun rq e => hq x y t t' rq px py fxq fyq hl ht e) (fun f f' ef ef' _ hk2 => ?_)
  cases hgf x gul f px ⟨n, mink_nil_of_zero ef⟩
  cases hgf y gul f' py ⟨n, mink_nil_of_zero ef'⟩
  cases mink_det_zero (hv s gul (img_of px es)) hk2
  obtain ⟨r', hr'⟩ := hfs.trace t' (img_of px es) (img_of py es') hk2
  cases mink_det_zero (hv s' gul (img_of py es')) hr'
  exact ⟨_, hr', relV_refl g v⟩

/-- **`[2 b c]`, a direct call kept in the nomm** (the code table's nomm keeps it also where `+inlined` will
inline it).  `hq`: the formula part, walked or `+safe-fol-fol`; `hcal`: the callee's formula, at the fuel of the
parts, on two subjects that fit the bell and are related as the goal of the subject part relates them. -/
theorem detM_direct (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {b c : Noun} {p q : Nomm} {bl : Bell}
    {k : Option Noun} {a : SiteK} {g gp : GoalS S} {l : Laze S}
    (hy : ∀ x gul y, P x → Mink libT gul [] x b (Tone.zero y) → SkaModel.Fits bl.less y)
    (hg : ∀ x gul g, P x → Mink libT gul [] x c (Tone.zero g) → g = bl.fol)
    (hp : DetM (gul := gul) code n P b p gp l)
    (hq : ∀ (x y : Noun) (t t' : Trace) (rq : Tone), P x → P y →
      Fits (gul := gul) code (Nomm.n2 p q (some (bl, k, a))) x →
      Fits (gul := gul) code (Nomm.n2 p q (some (bl, k, a))) y →
      AgrL l x y → Forall2 (FrameSame libT) t t' → minkF libT gul n t x c = some rq →
      ∃ rq', minkF libT gul n t' y c = some rq' ∧ RelM (GoalS.next noneL : GoalS S) rq rq')
    (hcal : ∀ (s s' : Noun) (t t' : Trace) (r : Tone), SkaModel.Fits bl.less s → SkaModel.Fits bl.less s' →
      RelV gp s s' → Forall2 (FrameSame libT) t t' → minkF libT gul n t s bl.fol = some r →
      ∃ r', minkF libT gul n t' s' bl.fol = some r' ∧ RelM g r r') :
    DetM (gul := gul) code (n + 1) P (n3 (A 2) b c) (Nomm.n2 p q (some (bl, k, a))) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, -⟩ := fx.direct hc
  obtain ⟨fyp, -⟩ := fy.direct hc
  rw [minkF_at_two] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun s s' es es' hs hk => ?_)
  refine sim_bindM hk (fun rq e => hq x y t t' rq px py fx fy hl ht e) (fun f f' ef ef' _ hk2 => ?_)
  have e1 := hg x gul f px ⟨n, mink_nil_of_zero ef⟩
  have e2 := hg y gul f' py ⟨n, mink_nil_of_zero ef'⟩
  subst e1
  subst e2
  exact hcal s s' t t' r (hy x gul s px ⟨n, mink_nil_of_zero es⟩) (hy y gul s' py ⟨n, mink_nil_of_zero es'⟩)
    hs ht hk2

/-- **`[8 b c]`**: the nomm is `[%7 [p r] q]`, `r` the nomm of the subject itself (`[%0 1]`, or what `+know`
made of it).  `hr`: the subject part gives the two subjects, which agree at the `laze` of the tail of the pair. -/
theorem detM_eight (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {b c : Noun} {p r q : Nomm} {g : GoalS S}
    {hed tel lq l : Laze S} (hA1 : Annot libT code P b p)
    (hs : ∀ a a' u u', AgrL hed a a' → AgrL tel u u' → RelV (GoalS.next lq) (Noun.cell a u) (Noun.cell a' u'))
    (hp : DetM (gul := gul) code n P b p (GoalS.next hed) l)
    (hr : ∀ x y, P x → P y → Fits (gul := gul) code r x → Fits (gul := gul) code r y → AgrL l x y → 0 < n →
      AgrL tel x y ∧ (∃ m, nommF libT gul code m [] x r = some (Tone.zero x)) ∧
        ∃ m, nommF libT gul code m [] y r = some (Tone.zero y))
    (hq : DetM (gul := gul) code n (Img8 libT P b) c q g lq) :
    DetM (gul := gul) code (n + 1) P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p r) q) g l := by
  intro x y t t' res px py fx fy hl ht hrun
  obtain ⟨fxc, fxq⟩ := fx.seven hc
  obtain ⟨fyc, fyq⟩ := fy.seven hc
  obtain ⟨fxp, fxr⟩ := fxc.cons
  obtain ⟨fyp, fyr⟩ := fyc.cons
  rw [minkF_at_eight] at hrun ⊢
  refine sim_bindM hrun (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun a a' es es' ha hk => ?_)
  have hn : 0 < n := by
    cases n with
    | zero => simp [minkF] at es
    | succ n => exact Nat.succ_pos n
  obtain ⟨hxy, ⟨m2, e2⟩, ⟨m2', e2'⟩⟩ := hr x y px py fxr fyr hl hn
  obtain ⟨m1, e1⟩ := nomm_of_mink hc hA1 px (mink_nil_of_zero es)
  obtain ⟨m1', e1'⟩ := nomm_of_mink hc hA1 py (mink_nil_of_zero es')
  obtain ⟨m, em⟩ := nommF_pair e1 e2
  obtain ⟨m', em'⟩ := nommF_pair e1' e2'
  exact hq (C a x) (C a' y) t t' res ⟨x, a, gul, px, ⟨n, mink_nil_of_zero es⟩, rfl⟩
    ⟨y, a', gul, py, ⟨n, mink_nil_of_zero es'⟩, rfl⟩ (fxq m [] _ em) (fyq m' [] _ em') (hs a a' x y ha hxy) ht hk

/-- **`[9 ax c]`**: the nomm is `[%7 q rr]`, `rr` the nomm of the call `[2 [0 1] 0 ax]` on the core, which
costs one level more than the arm (`minkF_at_callSlot`), so its law is taken at the fuel of the whole. -/
theorem detM_nine (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {c : Noun} {ax : Nat} {q rr : Nomm}
    {g : GoalS S} {lq l : Laze S} (hA1 : Annot libT code P c q)
    (hp : DetM (gul := gul) code n P c q (GoalS.next lq) l)
    (hq : DetM (gul := gul) code (n + 1) (Img libT P c) (n3 (A 2) (Nock.slot 1) (Nock.slot ax)) rr g lq) :
    DetM (gul := gul) code (n + 1) P (n3 (A 9) (A ax) c) (Nomm.n7 q rr) g l := by
  intro x y t t' r px py fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.seven hc
  obtain ⟨fyp, fyq⟩ := fy.seven hc
  rw [minkF_at_nine] at hr ⊢
  refine sim_bindM hr (fun rp e => hp x y t t' rp px py fxp fyp hl ht e) (fun s s' es es' hs hk => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    cases n with
    | zero => simp [minkF] at es
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨m, hm⟩ := nomm_of_mink hc hA1 px es
  obtain ⟨m', hm'⟩ := nomm_of_mink hc hA1 py es'
  have hrun : minkF libT gul (k + 2) t s (n3 (A 2) (Nock.slot 1) (Nock.slot ax)) = some r := by
    rw [minkF_at_callSlot]
    cases hsl : slot? ax s <;> simp only [hsl] at hk ⊢ <;> exact hk
  obtain ⟨r', e', hrel⟩ := hq s s' t t' r (img_of px es) (img_of py es') (fxq m t s hm) (fyq m' t' s' hm') hs ht hrun
  rw [minkF_at_callSlot] at e'
  refine ⟨r', ?_, hrel⟩
  cases hsl : slot? ax s' <;> simp only [hsl] at e' ⊢ <;> exact e'

/-! ## 7. The frame of a `%mean`: `MackSame` of the two traps -/

/-- **`+mack` of two traps of one `%mean` node is the same.**  The traps fit the bell of the arm and have its
formula at the head (`Annot.mean`), and they are related as the goal of the trap relates them.  By the clause
of the tree: the arm returns one constant on every trap that fits; or the traps agree at the need of the bell,
and then the coarse law of the bell at the gate `A 0` (`BellAt`, at every fuel, both ways) gives the same
product or no product on both, and a return on one where there is a return on the other (`nomm_agree`). -/
theorem mackSame_of_cl (hc : CodeOK libT code) {need : Bell → Option NeedOrd}
    (hB : ∀ m, BellAt (gul := A 0) code need m) {b : Bell} {nb : Nomm} (hnb : code b = some nb) {gp : GoalS S}
    (hm : MeanCl need b gp) {c c' : Noun} (hrel : RelV gp c c') (fc : SkaModel.Fits b.less c)
    (fc' : SkaModel.Fits b.less c') (hd : ∃ t0, c = C b.fol t0) (hd' : ∃ t0, c' = C b.fol t0) :
    MackSame libT c c' := by
  obtain ⟨t0, rfl⟩ := hd
  obtain ⟨t0', rfl⟩ := hd'
  rcases hm with ⟨v, hv⟩ | ⟨ned, hned, hag⟩
  · refine ⟨_, _, _, _, rfl, rfl, fun n => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => ⟨_, hv _ fc'⟩, fun _ => ⟨_, hv _ fc⟩⟩⟩
    · cases Mink.det h (hv _ fc)
      exact hv _ fc'
    · cases Mink.det h (hv _ fc')
      exact hv _ fc
  · have step : ∀ s s', SkaModel.Fits b.less s → SkaModel.Fits b.less s' → agO ned s s' → ∀ r,
        Mink libT (A 0) [] s b.fol r →
        ∃ r', Mink libT (A 0) [] s' b.fol r' ∧ RunSpec.blur (some r') = RunSpec.blur (some r) := by
      intro s s' fs fs' hag' r hmk
      obtain ⟨m, hmn⟩ := (nomm_agree libT (A 0) code hc (hc b nb hnb) fs [] r).1 hmk
      obtain ⟨r', hr', hbl⟩ := hB m b nb ned hnb hned s s' [] [] r fs fs' hag' rfl hmn
      exact ⟨r', (nomm_agree libT (A 0) code hc (hc b nb hnb) fs' [] r').2 ⟨m, hr'⟩, hbl⟩
    have zer : ∀ s s', SkaModel.Fits b.less s → SkaModel.Fits b.less s' → agO ned s s' → ∀ n,
        Mink libT (A 0) [] s b.fol (Tone.zero n) → Mink libT (A 0) [] s' b.fol (Tone.zero n) := by
      intro s s' fs fs' hag' n hmk
      obtain ⟨r', hr', hbl⟩ := step s s' fs fs' hag' _ hmk
      rcases blur_cases hbl with ⟨v, e1, e2⟩ | ⟨v, _, e2⟩ | ⟨_, _, _, e2⟩
      · cases e2
        cases e1
        exact hr'
      · cases e2
      · cases e2
    have h1 := hag _ _ hrel
    have h2 := agO_symm ned _ _ h1
    exact ⟨_, _, _, _, rfl, rfl, fun n => ⟨zer _ _ fc fc' h1 n, zer _ _ fc' fc h2 n⟩,
      ⟨fun ⟨r, hr⟩ => let ⟨r', hr', _⟩ := step _ _ fc fc' h1 r hr; ⟨r', hr'⟩,
       fun ⟨r, hr⟩ => let ⟨r', hr', _⟩ := step _ _ fc' fc h2 r hr; ⟨r', hr'⟩⟩⟩

/-! ## 8. The law over a tree -/

/-- **(PURE-UM).**  `+mink` on the formula of a bell flagged pure returns a product on every subject that fits
the bell, at the same fuels on every such subject.  A theorem at `PureS`: `pureUM_pureS`
(`FinDetMinkPoke.lean`). -/
def PureUM (PureB : Bell → Prop) : Prop :=
  ∀ b, PureB b → RetsOn libT (SkaModel.Fits b.less) b.fol ∧ FuelSame libT (SkaModel.Fits b.less) b.fol

/-- **The law of a bell at one fuel of `+mink`**: on two subjects that fit it and agree at its need. -/
def BellM (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (n : Nat) (gul : Noun := A 0) : Prop :=
  ∀ b nb nd, code b = some nb → need b = some nd → ∀ (s s' : Noun) (t t' : Trace) (r : Tone),
    SkaModel.Fits b.less s → SkaModel.Fits b.less s' → agO nd s s' → Forall2 (FrameSame libT) t t' →
    minkF libT gul n t s b.fol = some r →
    ∃ r', minkF libT gul n t' s' b.fol = some r' ∧ ToneSame libT r r'

/-- **The law at one fuel, at every annotated formula, under every tree of its inlined nomm.** -/
def AllM (S : Type) [HoonSet S] (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (PureB : Bell → Prop)
    (n : Nat) (gul : Noun := A 0) : Prop :=
  ∀ (P : Noun → Prop) (f : Noun) (nm nm' : Nomm) (g : GoalS S) (l : Laze S), Annot libT code P f nm →
    Inl code nm nm' → Tr need PureB nm' g l → DetM (gul := gul) code n P f nm g l

variable {need : Bell → Option NeedOrd} {PureB : Bell → Prop}

/-- The clause of a kept call gives what `detM_direct` takes. -/
theorem callCl_hcalM (hpu : PureUM PureB) {n : Nat} (hB : BellM (gul := gul) code need n) {b : Bell} {nb : Nomm}
    (hnb : code b = some nb) {g gp : GoalS S} (hcl : CallCl need PureB b g gp) :
    ∀ (s s' : Noun) (t t' : Trace) (r : Tone), SkaModel.Fits b.less s → SkaModel.Fits b.less s' →
      RelV gp s s' → Forall2 (FrameSame libT) t t' → minkF libT gul n t s b.fol = some r →
      ∃ r', minkF libT gul n t' s' b.fol = some r' ∧ RelM g r r' := by
  intro s s' t t' r fs fs' hrel ht hr
  rcases hcl with ⟨hg, hp⟩ | hsame | ⟨ned, hned, hag⟩
  · obtain ⟨hR, hF⟩ := hpu b hp
    obtain ⟨v, -, rfl⟩ := hR.zero fs hr
    obtain ⟨r', hr'⟩ := hF.trace t' fs fs' hr
    obtain ⟨v', -, rfl⟩ := hR.zero fs' hr'
    exact ⟨_, hr', hg v v'⟩
  · cases hsame s s' hrel
    exact mink_sameM ht hr
  · obtain ⟨r', e, hsm⟩ := hB b nb ned hnb hned s s' t t' r fs fs' (hag s s' hrel) ht hr
    exact ⟨r', e, relM_of_same g hsm⟩

/-- What `[%0 1]` gives under a tree: the two subjects are related at the goal. -/
theorem slot1_rel {g : GoalS S} {l : Laze S}
    (hf : ∀ x y, AgrL l x y → (slot? 1 x = Option.none ∧ slot? 1 y = Option.none) ∨
      ∃ v v', slot? 1 x = some v ∧ slot? 1 y = some v' ∧ RelV g v v') {x y : Noun} (h : AgrL l x y) :
    RelV g x y := by
  rcases hf x y h with ⟨e1, -⟩ | ⟨v, v', e1, e2, hv⟩
  · rw [slot?_one] at e1; cases e1
  · rw [slot?_one] at e1 e2
    cases e1
    cases e2
    exact hv

/-- The subject under the law of `[0 1]` with whatever nomm `+know` gave it. -/
theorem slot1_det (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {r : Nomm} {tel l : Laze S}
    (hA : Annot libT code P (Nock.slot 1) r)
    (hd : DetM (gul := gul) code n P (Nock.slot 1) r (GoalS.next tel) l) {x y : Noun} (px : P x) (py : P y)
    (fx : Fits (gul := gul) code r x) (fy : Fits (gul := gul) code r y) (hl : AgrL l x y) (hn : 0 < n) :
    AgrL tel x y ∧ (∃ m, nommF libT gul code m [] x r = some (Tone.zero x)) ∧
      ∃ m, nommF libT gul code m [] y r = some (Tone.zero y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ex := minkF_slot1' libT gul k [] x
  have ey := minkF_slot1' libT gul k [] y
  obtain ⟨r', e', hrel⟩ := hd x y [] [] _ px py fx fy hl Forall2.nil ex
  rw [ey] at e'
  cases e'
  exact ⟨hrel, nomm_of_mink hc hA px ex, nomm_of_mink hc hA py ey⟩

/-- **A call `[2 b c]` at one more fuel**, by cases on its annotation (the counterpart of `two_fwdC`,
`FinNommCap.lean`): it is also the second part of `[9 a c]` and the whole of a `%memo`. -/
theorem detM_two (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hpu : PureUM PureB) {n : Nat}
    (hD : AllM S code need PureB n gul) (hB : BellM (gul := gul) code need n) :
    ∀ (P : Noun → Prop) (b c : Noun) (nm nm' : Nomm) (g : GoalS S) (l : Laze S),
      Annot libT code P (n3 (A 2) b c) nm → Inl code nm nm' → Tr need PureB nm' g l →
      DetM (gul := gul) code (n + 1) P (n3 (A 2) b c) nm g l := by
  intro P b c nm nm' g l hA hI hT
  cases hA with
  | indirect hA1 hA2 =>
    cases hI with
    | two i1 i2 =>
      cases hT with
      | two h1 h2 t1 t2 =>
        exact detM_indirect ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1) ((hD _ _ _ _ _ _ hA2 i2 h2).mono t2)
  | direct hA1 hA2 hcode hy hg =>
    cases hI with
    | call i1 i2 =>
      cases hT with
      | callS h1 hs t1 hcl =>
        exact detM_direct hc hy hg ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1)
          (fun x y t t' rq px py fx fy _ _ e => by
            obtain ⟨gf, gf', rfl, e'⟩ := sffM hc hA2 (i2.safe.2 hs) px py ((fx.direct hc).2.2.1 (i2.safe.2 hs))
              ((fy.direct hc).2.2.1 (i2.safe.2 hs)) (t' := t') e
            exact ⟨_, e', agrL_none gf gf'⟩)
          (callCl_hcalM hpu hB hcode hcl)
      | callQ h1 h2 t1 t2 hcl =>
        exact detM_direct hc hy hg ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1)
          (fun x y t t' rq px py fx fy hl ht e =>
            (hD _ _ _ _ _ _ hA2 i2 h2).mono t2 x y t t' rq px py (fx.direct hc).2.1 (fy.direct hc).2.1 hl ht e)
          (callCl_hcalM hpu hB hcode hcl)
    | inline i1 hs hnc i2 =>
      cases hT with
      | seven hp hq =>
        rw [hcode] at hnc
        cases hnc
        exact detM_direct hc hy hg (hD _ _ _ _ _ _ hA1 i1 hp)
          (fun x y t t' rq px py fx fy _ _ e => by
            obtain ⟨gf, gf', rfl, e'⟩ := sffM hc hA2 hs px py ((fx.direct hc).2.2.1 hs)
              ((fy.direct hc).2.2.1 hs) (t' := t') e
            exact ⟨_, e', agrL_none gf gf'⟩)
          (fun s s' t t' r fs fs' hrel ht hr =>
            hD _ _ _ _ _ _ (hc _ _ hcode) i2 hq s s' t t' r fs fs' (fits_of_code hc hfol hcode fs)
              (fits_of_code hc hfol hcode fs') hrel ht hr)
  | foldKeep hA1 hA2 hgf hv hfs =>
    cases hI with
    | n7 i1 i2 =>
      cases i1 with
      | cons j1 j2 =>
        cases i2
        cases hT with
        | seven hp _ =>
          cases hp with
          | cons _ h1 h2 t1 t2 =>
            exact detM_keep hc hgf hv hfs ((hD _ _ _ _ _ _ hA1 j1 h1).mono t1) ((hD _ _ _ _ _ _ hA2 j2 h2).mono t2)
  | inline hA1 htot hA2 hfs =>
    cases hI with
    | n7 i1 i2 =>
      cases hT with
      | seven hp hq => exact detM_inline hc hA1 htot hfs (hD _ _ _ _ _ _ hA1 i1 hp) (hD _ _ _ _ _ _ hA2 i2 hq)
  | bare hb => simp [isBare] at hb
  | crash hcr hfs => exact detM_crash hcr hfs
  | fold hv hfs => exact detM_fold hv hfs
  | bareLit hb => simp [isBare] at hb

/-- **One more fuel.** -/
theorem detM_step (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hpu : PureUM PureB)
    (hB0 : ∀ m, BellAt (gul := A 0) code need m) {n : Nat} (hD : AllM S code need PureB n gul)
    (hB : BellM (gul := gul) code need n) : AllM S code need PureB (n + 1) gul := by
  intro P f nm nm' g l hA hI hT
  cases hA with
  | cons hA1 hA2 =>
    cases hI with
    | cons i1 i2 =>
      cases hT with
      | cons hs h1 h2 t1 t2 =>
        exact detM_cons hs ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1) ((hD _ _ _ _ _ _ hA2 i2 h2).mono t2)
  | n0 =>
    cases hI with
    | n0 =>
      cases hT with
      | n0 hf => exact detM_slot hf
  | n1 =>
    cases hI with
    | n1 =>
      cases hT with
      | n1 => exact detM_quote
  | indirect hA1 hA2 => exact detM_two hc hfol hpu hD hB _ _ _ _ _ _ _ (Annot.indirect hA1 hA2) hI hT
  | direct hA1 hA2 hcode hy hg hk =>
    exact detM_two hc hfol hpu hD hB _ _ _ _ _ _ _ (Annot.direct hA1 hA2 hcode hy hg hk) hI hT
  | foldKeep hA1 hA2 hgf hv hfs =>
    exact detM_two hc hfol hpu hD hB _ _ _ _ _ _ _ (Annot.foldKeep hA1 hA2 hgf hv hfs) hI hT
  | inline hA1 htot hA2 hfs =>
    exact detM_two hc hfol hpu hD hB _ _ _ _ _ _ _ (Annot.inline hA1 htot hA2 hfs) hI hT
  | n3 hA1 =>
    cases hI with
    | n3 i1 =>
      cases hT with
      | three hrel h1 t1 => exact detM_three hrel ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1)
  | n4 hA1 =>
    cases hI with
    | n4 i1 =>
      cases hT with
      | four h1 t1 => exact detM_four ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1)
  | n5 hA1 hA2 =>
    cases hI with
    | n5 i1 i2 =>
      cases hT with
      | five h1 h2 t1 t2 =>
        exact detM_five ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1) ((hD _ _ _ _ _ _ hA2 i2 h2).mono t2)
  | n6 hA1 hA2 hA3 =>
    cases hI with
    | n6 i1 i2 i3 =>
      cases hT with
      | six hp hq hr hg tc t0 t1 =>
        exact detM_six ((hD _ _ _ _ _ _ hA1 i1 hp).mono tc) (((hD _ _ _ _ _ _ hA2 i2 hq).mono t0).goal hg)
          (((hD _ _ _ _ _ _ hA3 i3 hr).mono t1).goal hg)
  | n7 hA1 hA2 =>
    cases hI with
    | n7 i1 i2 =>
      cases hT with
      | seven hp hq => exact detM_seven hc hA1 (hD _ _ _ _ _ _ hA1 i1 hp) (hD _ _ _ _ _ _ hA2 i2 hq)
  | n8 hA1 hA2 =>
    cases hI with
    | n7 i1 i2 =>
      cases i1 with
      | cons j1 j2 =>
        cases j2 with
        | n0 =>
          cases hT with
          | seven hp hq =>
            cases hp with
            | cons hs h1 h2 t1 t2 =>
              cases h2 with
              | n0 hf =>
                exact detM_eight hc hA1 hs ((hD _ _ _ _ _ _ hA1 j1 h1).mono t1)
                  (fun x y _ _ _ _ hl _ =>
                    ⟨slot1_rel hf (t2 x y hl), ⟨1, nommF_n0_one [] x⟩, ⟨1, nommF_n0_one [] y⟩⟩)
                  (hD _ _ _ _ _ _ hA2 i2 hq)
  | n9 hA1 hA2 =>
    cases hI with
    | n7 i1 i2 =>
      cases hT with
      | seven hp hq =>
        exact detM_nine hc hA1 (hD _ _ _ _ _ _ hA1 i1 hp) (detM_two hc hfol hpu hD hB _ _ _ _ _ _ _ hA2 i2 hq)
  | n10 hax hA1 hA2 =>
    cases hI with
    | n10 i1 i2 =>
      cases hT with
      | ten hinto hslot hv hq tD tR =>
        exact detM_ten hax hinto hslot ((hD _ _ _ _ _ _ hA1 i1 hv).mono tD) ((hD _ _ _ _ _ _ hA2 i2 hq).mono tR)
  | n11s hA1 =>
    cases hI with
    | n11s i1 =>
      cases hT with
      | hintS hq hg tq => exact detM_hintS (((hD _ _ _ _ _ _ hA1 i1 hq).mono tq).goal hg)
  | n11d hA1 hA2 =>
    cases hI with
    | n11d i1 i2 =>
      cases hT with
      | hintDS hsafe hst hq hg tq =>
        exact detM_hintD (gh := GoalS.next noneL) (fun c c' _ hs => by rw [hst] at hs; cases hs)
          (detM_safe hA1 (i1.safe.1 hsafe)) (((hD _ _ _ _ _ _ hA2 i2 hq).mono tq).goal hg)
      | hintD htr hh hq hg th tq =>
        exact detM_hintD htr ((hD _ _ _ _ _ _ hA1 i1 hh).mono th) (((hD _ _ _ _ _ _ hA2 i2 hq).mono tq).goal hg)
  | n11c hA1 hA2 =>
    cases hI with
    | n11d i1 i2 =>
      cases hT with
      | hintDS hsafe hst hq hg tq =>
        exact detM_hintC (gh := GoalS.next noneL) (detM_safe hA1 (i1.safe.1 hsafe))
          (((hD _ _ _ _ _ _ hA2 i2 hq).mono tq).goal hg)
      | hintD htr hh hq hg th tq =>
        exact detM_hintC ((hD _ _ _ _ _ _ hA1 i1 hh).mono th) (((hD _ _ _ _ _ _ hA2 i2 hq).mono tq).goal hg)
  | mean hA1 hA2 hnb hfit hhead hcell =>
    cases hI with
    | mean i1 i2 =>
      cases hT with
      | mean hp hq hg tp tq hm =>
        obtain ⟨nb, hnb⟩ := hnb
        exact detM_mean hfit hhead
          (fun c c' hrel fc fc' hd hd' => mackSame_of_cl hc hB0 hnb hm hrel fc fc' hd hd')
          ((hD _ _ _ _ _ _ hA1 i1 hp).mono tp) (((hD _ _ _ _ _ _ hA2 i2 hq).mono tq).goal hg)
  | n12 hA1 hA2 =>
    cases hI with
    | n12 i1 i2 =>
      cases hT with
      | twelve h1 h2 t1 t2 =>
        exact detM_twelve ((hD _ _ _ _ _ _ hA1 i1 h1).mono t1) ((hD _ _ _ _ _ _ hA2 i2 h2).mono t2)
  | bare hb =>
    cases hI with
    | two i1 i2 =>
      cases i1 with
      | n0 =>
        cases hT with
        | two h1 h2 t1 t2 =>
          cases h1 with
          | n0 hf =>
            intro x y t t' r px py fx fy hl ht hr
            cases agrL_this.1 (slot1_rel hf (t1 x y hl))
            exact mink_sameM ht hr
  | memo htot hA1 hfs => exact detM_memo htot hfs (detM_two hc hfol hpu hD hB _ _ _ _ _ _ _ hA1 hI hT)
  | crash hcr hfs => exact detM_crash hcr hfs
  | fold hv hfs => exact detM_fold hv hfs
  | six0 hb hA2 hfs => exact detM_six0 hb hfs (hD _ _ _ _ _ _ hA2 hI hT)
  | six1 hb hA2 hfs => exact detM_six1 hb hfs (hD _ _ _ _ _ _ hA2 hI hT)
  | n8g hA1 hAr hA2 =>
    cases hI with
    | n7 i1 i2 =>
      cases i1 with
      | cons j1 j2 =>
        cases hT with
        | seven hp hq =>
          cases hp with
          | cons hs h1 h2 t1 t2 =>
            exact detM_eight hc hA1 hs ((hD _ _ _ _ _ _ hA1 j1 h1).mono t1)
              (fun x y px py fxr fyr hl hn =>
                slot1_det hc hAr ((hD _ _ _ _ _ _ hAr j2 h2).mono t2) px py fxr fyr hl hn)
              (hD _ _ _ _ _ _ hA2 i2 hq)
  | n8l hb hA2 =>
    intro x y t t' r px py fx fy hl ht hr
    obtain ⟨-, e1⟩ := hb x gul px
    obtain ⟨-, e2⟩ := hb y gul py
    rw [e2, ← e1]
    exact mink_sameM ht hr
  | bareLit hb hd =>
    intro x y t t' r px py fx fy hl ht hr
    rw [hd y py, ← hd x px]
    exact mink_sameM ht hr

/-! ## 9. The table -/

theorem bellM_of_det (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code)
    (htab : TreeTab S code need PureB) {n : Nat} (hD : AllM S code need PureB n gul) :
    BellM (gul := gul) code need n := by
  intro b nb nd hnb hnd s s' t t' r fs fs' hag ht hr
  obtain ⟨nmI, lb, hI, hT, hcov⟩ := htab b nb nd hnb hnd
  obtain ⟨r', e, hrel⟩ := hD _ _ _ _ _ _ (hc b nb hnb) hI hT s s' t t' r fs fs' (fits_of_code hc hfol hnb fs)
    (fits_of_code hc hfol hnb fs') (hcov s s' fs fs' hag) ht hr
  exact ⟨r', e, same_of_relM hrel⟩

/-- **The law at every fuel, under every tree.** -/
theorem detM_all (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hpu : PureUM PureB)
    (hB0 : ∀ m, BellAt (gul := A 0) code need m) (htab : TreeTab S code need PureB) :
    ∀ (n : Nat), AllM S code need PureB n gul
  | 0 => fun P f nm _ g l _ _ _ => detM_zero (gul := gul) P f nm g l
  | n + 1 => detM_step hc hfol hpu hB0 (detM_all hc hfol hpu hB0 htab n)
      (bellM_of_det hc hfol htab (detM_all hc hfol hpu hB0 htab n))

/-- **`+mink` does not read a subject outside the need of its bell**: on two subjects that fit the bell and
agree at its need, at the same fuel, in traces that render alike, the outcomes are `ToneSame`.  Under
(PURE-UM). -/
theorem bellM_all (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hpu : PureUM PureB)
    (hB0 : ∀ m, BellAt (gul := A 0) code need m) (htab : TreeTab S code need PureB) (n : Nat) :
    BellM (gul := gul) code need n :=
  bellM_of_det (gul := gul) hc hfol htab (detM_all hc hfol hpu hB0 htab n)

end Drv
end Formalization.SkaModel.RunSpec
