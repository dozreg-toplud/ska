import lemmas.Fin.FinDetSame
import lemmas.RunS.RunBlurTrace
import lemmas.RunS.RunDirect
import lemmas.RunS.RunMeanMono
import lemmas.RunS.RunSpy
import lemmas.RunS.RunTenN
import lemmas.RunS.RunSeven
import lemmas.RunS.RunSix
import lemmas.RunS.RunInc
import lemmas.RunS.RunLoob
import lemmas.RunS.RunCons
import lemmas.RunS.RunTwo
import lemmas.Fin.FinQRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The reference on two subjects that agree at a `laze`: the law at each node (track FIN, run sixteen, task 1)

`DetAt code n nm g l`: the reference interpreter with the fuel `n`, run on the nomm `nm` on two subjects that fit
it (`Fits`, `Run/LawRun.lean`) and AGREE at the `laze` `l` (`AgrL`, `FinDetSame.lean`), in two traces that are the
same up to the content of mean frames, gives outcomes related at the goal `g` (`RelO`): two products that are
related as the goal reads its product (`RelV`: equal under `%done`; the same answer to "is it 0", "is it 1" under
`%pick`; agreeing at the `laze` of `[%next laz]`), or the same block, or two crashes whose traces are the same up
to the content of mean frames.  The same fuel on both sides.

This file has the law AT EACH NODE of a nomm from the law at its parts with ONE LESS fuel: `det_cons`, `det_n0`,
`det_n1`, `det_two`, `det_three`, `det_four`, `det_five`, `det_six`, `det_seven`, `det_ten`, `det_hintS`,
`det_hintD`, `det_mean`, `det_twelve`, and `det_call` for a direct call, kept or inlined.  What the arms of
`+run-shape` do to the `laze`s enters as plain implications between agreements (the conclusions of
`lazeSplit_agr`, `lazeFrom_agr`, `lazeInto_agr`, .. of `FinDetSame.lean`), so no `laze` arithmetic is here.

**The statement at a call** (`det_call`, the nomm `[%2 p q [b k]]` with `code b = some nb`): given the law of `p`
at a goal `gp`, the law of `q` at `[%next none]` or `+safe-fol-fol` of `q`, and

    hcal : ∀ s s' t t' r, Fits b.less s → Fits b.less s' → RelV gp s s' → t ~ t' →
      nommF n t s nb = some r → ∃ r', nommF n t' s' nb = some r' ∧ RelO g r r'

(the callee's nomm, at the fuel of the parts, on two subjects that fit the bell and are related as the goal of `p`
relates them), the law holds at the call.  `hcal` is what the walk owes at a call: from the law of the bell `b`
at smaller fuel where `gp` is the need of `b` (a kept call); from the law of the nomm `nb` itself where the call is
inlined (`gp` is the `laze` of the inlined body); from (PURE-U) where the call is dropped (`b` pure and the goal
asks nothing).

A formula part that is `+safe-fol-fol` is not walked by `+run-shape`; the reference runs it.  It returns on both
subjects at the same fuel: it returns on each (`FolAt`, in `Fits`), and the fuel a nomm of constants, axes, conses
and safe hints needs for a product is that of its depth (`sff_fuel`, `sff_some`).

No premise here beside `CodeOK`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

variable {S : Type} [HoonSet S]

/-! ## 1. The relation of two outcomes at a goal -/

/-- Two products, as the goal reads its product. -/
def RelV : GoalS S → Noun → Noun → Prop
  | GoalS.pick, v, v' => (v = A 0 ↔ v' = A 0) ∧ (v = A 1 ↔ v' = A 1)
  | GoalS.done, v, v' => v = v'
  | GoalS.next l, v, v' => AgrL l v v'

/-- Two outcomes of the reference. -/
def RelO (g : GoalS S) : Tone → Tone → Prop
  | Tone.zero v, Tone.zero v' => RelV g v v'
  | Tone.one p, Tone.one p' => p = p'
  | Tone.two t, Tone.two t' => t.map blurFrame = t'.map blurFrame
  | _, _ => False

theorem relV_refl : ∀ (g : GoalS S) (v : Noun), RelV g v v
  | GoalS.pick, _ => ⟨Iff.rfl, Iff.rfl⟩
  | GoalS.done, _ => rfl
  | GoalS.next l, v => agrL_refl l v

theorem relV_eq {g : GoalS S} {v v' : Noun} (h : v = v') : RelV g v v' := h ▸ relV_refl g v

/-- Outcomes that are the same up to the content of mean frames are related at every goal. -/
theorem relO_of_blur {g : GoalS S} {r r' : Tone} (h : RunSpec.blur (some r) = RunSpec.blur (some r')) :
    RelO g r r' := by
  cases r <;> cases r' <;> simp [RunSpec.blur] at h
  · exact relV_eq h
  · exact h
  · exact h

/-- Outcomes related at `%done` are the same up to the content of mean frames. -/
theorem blur_of_relO {r r' : Tone} (h : RelO (GoalS.done : GoalS S) r r') :
    RunSpec.blur (some r') = RunSpec.blur (some r) := by
  cases r <;> cases r' <;> simp only [RelO] at h
  · have e : _ = _ := h
    rw [e]
  · rw [h]
  · simp only [RunSpec.blur, h]

theorem RelO.goal {g g' : GoalS S} {r r' : Tone} (hg : ∀ v v', RelV g' v v' → RelV g v v') (h : RelO g' r r') :
    RelO g r r' := by
  cases r <;> cases r' <;> first | exact hg _ _ h | exact h

/-- The step of the simulation through `tbind`. -/
theorem sim_bind {g gp : GoalS S} {o o' : Option Tone} {k k' : Noun → Option Tone} {r : Tone}
    (h : tbind o k = some r) (hp : ∀ rp, o = some rp → ∃ rp', o' = some rp' ∧ RelO gp rp rp')
    (hk : ∀ a a', o = some (Tone.zero a) → o' = some (Tone.zero a') → RelV gp a a' → k a = some r →
      ∃ r', k' a' = some r' ∧ RelO g r r') :
    ∃ r', tbind o' k' = some r' ∧ RelO g r r' := by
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

/-! ## 2. The law of one nomm at one fuel -/

/-- **The law**: the reference with the fuel `n` on two subjects that fit the nomm and agree at the `laze`. -/
def DetAt (code : Bell → Option Nomm) (n : Nat) (nm : Nomm) (g : GoalS S) (l : Laze S) (gul : Noun := A 0) : Prop :=
  ∀ (x y : Noun) (t t' : Trace) (r : Tone), Fits (gul := gul) code nm x → Fits (gul := gul) code nm y → AgrL l x y →
    t.map blurFrame = t'.map blurFrame → nommF libT gul code n t x nm = some r →
    ∃ r', nommF libT gul code n t' y nm = some r' ∧ RelO g r r'

variable {code : Bell → Option Nomm}

theorem detAt_zero (nm : Nomm) (g : GoalS S) (l : Laze S) : DetAt (gul := gul) code 0 nm g l := by
  intro x y t t' r _ _ _ _ hr
  cases hr

theorem DetAt.mono {n : Nat} {nm : Nomm} {g : GoalS S} {l l' : Laze S} (h : ∀ x y, AgrL l x y → AgrL l' x y)
    (hd : DetAt (gul := gul) code n nm g l') : DetAt (gul := gul) code n nm g l :=
  fun x y t t' r fx fy hl ht hr => hd x y t t' r fx fy (h x y hl) ht hr

theorem DetAt.goal {n : Nat} {nm : Nomm} {g g' : GoalS S} {l : Laze S} (hg : ∀ v v', RelV g' v v' → RelV g v v')
    (hd : DetAt (gul := gul) code n nm g' l) : DetAt (gul := gul) code n nm g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨r', e, hr'⟩ := hd x y t t' r fx fy hl ht hr
  exact ⟨r', e, hr'.goal hg⟩

/-! ## 3. The nodes without a call -/

/-- `[p q]`. -/
theorem det_cons {n : Nat} {p q : Nomm} {g : GoalS S} {hed tel l : Laze S}
    (hs : ∀ a a' b b', AgrL hed a a' → AgrL tel b b' → RelV g (Noun.cell a b) (Noun.cell a' b'))
    (hp : DetAt (gul := gul) code n p (GoalS.next hed) l) (hq : DetAt (gul := gul) code n q (GoalS.next tel) l) :
    DetAt (gul := gul) code (n + 1) (Nomm.cons p q) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.cons
  obtain ⟨fyp, fyq⟩ := fy.cons
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun a a' _ _ ha hk => ?_)
  refine sim_bind hk (fun rq e => hq x y t t' rq fxq fyq hl ht e) (fun b b' _ _ hb hk2 => ?_)
  cases hk2
  exact ⟨_, rfl, hs a a' b b' ha hb⟩

/-- `[%0 ax]`. -/
theorem det_n0 {n : Nat} {ax : Nat} {g : GoalS S} {l : Laze S}
    (hf : ∀ x y, AgrL l x y → (slot? ax x = Option.none ∧ slot? ax y = Option.none) ∨
      ∃ v v', slot? ax x = some v ∧ slot? ax y = some v' ∧ RelV g v v') :
    DetAt (gul := gul) code (n + 1) (Nomm.n0 ax) g l := by
  intro x y t t' r fx fy hl ht hr
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  rcases hf x y hl with ⟨e1, e2⟩ | ⟨v, v', e1, e2, hv⟩
  · simp only [e1] at hr
    simp only [e2]
    cases hr
    exact ⟨_, rfl, ht⟩
  · simp only [e1] at hr
    simp only [e2]
    cases hr
    exact ⟨_, rfl, hv⟩

/-- `[%1 k]`. -/
theorem det_n1 {n : Nat} {k : Noun} {g : GoalS S} {l : Laze S} : DetAt (gul := gul) code (n + 1) (Nomm.n1 k) g l := by
  intro x y t t' r fx fy hl ht hr
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  cases hr
  exact ⟨_, rfl, relV_refl g k⟩

/-- `[%2 p q ~]`, the indirect call: both parts are needed whole. -/
theorem det_two {n : Nat} {p q : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetAt (gul := gul) code n p (GoalS.next thisL) l) (hq : DetAt (gul := gul) code n q (GoalS.next thisL) l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n2 p q Option.none) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.two
  obtain ⟨fyp, fyq⟩ := fy.two
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun s s' _ _ hs hk => ?_)
  refine sim_bind hk (fun rq e => hq x y t t' rq fxq fyq hl ht e) (fun f f' _ _ hf hk2 => ?_)
  have es : s = s' := agrL_this.1 hs
  have ef : f = f' := agrL_this.1 hf
  subst es; subst ef
  rw [minkF_trace libT gul n t] at hk2
  rw [minkF_trace libT gul n t']
  obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.1 hk2
  rw [h0]
  refine ⟨_, rfl, relO_of_blur ?_⟩
  exact blur_app ht (some r0)

/-- `[%3 p]`. -/
theorem det_three {n : Nat} {p : Nomm} {g gp : GoalS S} {l : Laze S}
    (hrel : ∀ v v', RelV gp v v' → RelV g (wut v) (wut v')) (hp : DetAt (gul := gul) code n p gp l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n3 p) g l := by
  intro x y t t' r fx fy hl ht hr
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fx.three fy.three hl ht e) (fun v v' _ _ hv hk => ?_)
  cases hk
  exact ⟨_, rfl, hrel v v' hv⟩

/-- `[%4 p]`. -/
theorem det_four {n : Nat} {p : Nomm} {g : GoalS S} {l : Laze S} (hp : DetAt (gul := gul) code n p (GoalS.next thisL) l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n4 p) g l := by
  intro x y t t' r fx fy hl ht hr
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fx.four fy.four hl ht e) (fun v v' _ _ hv hk => ?_)
  have ev : v = v' := agrL_this.1 hv
  subst ev
  cases v with
  | atom a => cases hk; exact ⟨_, rfl, relV_refl g _⟩
  | cell a b => cases hk; exact ⟨_, rfl, ht⟩

/-- `[%5 p q]`. -/
theorem det_five {n : Nat} {p q : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetAt (gul := gul) code n p (GoalS.next thisL) l) (hq : DetAt (gul := gul) code n q (GoalS.next thisL) l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n5 p q) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.five
  obtain ⟨fyp, fyq⟩ := fy.five
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun a a' _ _ ha hk => ?_)
  refine sim_bind hk (fun rq e => hq x y t t' rq fxq fyq hl ht e) (fun b b' _ _ hb hk2 => ?_)
  have ea : a = a' := agrL_this.1 ha
  have eb : b = b' := agrL_this.1 hb
  subst ea; subst eb
  cases hk2
  exact ⟨_, rfl, relV_refl g _⟩

/-- `[%12 p q]`, at every scry gate: both operands are needed whole, so the scry call is the same call on the two
subjects; with no gate (`A 0`) it is a crash with the trace, a `%hunk` is a crash with the same frame put on the
two traces, a block is the same path. -/
theorem det_twelve {n : Nat} {p q : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetAt (gul := gul) code n p (GoalS.next thisL) l) (hq : DetAt (gul := gul) code n q (GoalS.next thisL) l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n12 p q) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.twelve
  obtain ⟨fyp, fyq⟩ := fy.twelve
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun a a' _ _ ha hk => ?_)
  refine sim_bind hk (fun rq e => hq x y t t' rq fxq fyq hl ht e) (fun b b' _ _ hb hk2 => ?_)
  have ea : a = a' := agrL_this.1 ha
  have eb : b = b' := agrL_this.1 hb
  subst ea; subst eb
  by_cases hg : gul = A 0
  · simp only [if_pos hg] at hk2 ⊢
    cases hk2
    exact ⟨_, rfl, ht⟩
  · simp only [if_neg hg] at hk2 ⊢
    cases hs : libT.slam gul (C a b) with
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
        | hunk =>
          cases hk2
          refine ⟨_, rfl, ?_⟩
          show ((Tag.hunk, C a b) :: t).map blurFrame = ((Tag.hunk, C a b) :: t').map blurFrame
          rw [List.map_cons, List.map_cons, ht]
        | val v => cases hk2; exact ⟨_, rfl, relV_refl g v⟩

/-- The step of the reference at `[%6 p q r]`, its `?+` written with two tests. -/
theorem nommStep_six (go : Trace → Noun → Nomm → Option Tone) (mk : Trace → Noun → Noun → Option Tone)
    (t : Trace) (s : Noun) (p q r : Nomm) :
    nommStep libT gul code go mk t s (Nomm.n6 p q r) =
      tbind (go t s p) fun c => if c = A 0 then go t s q else if c = A 1 then go t s r else some (Tone.two t) := by
  simp only [nommStep]
  congr 1
  funext c
  rcases c with (_ | _ | a) | ⟨a, b⟩ <;> simp [A]

/-- `[%6 p q r]`: the test under `%pick`, both branches under one goal. -/
theorem det_six {n : Nat} {p q r : Nomm} {g : GoalS S} {l : Laze S}
    (hp : DetAt (gul := gul) code n p GoalS.pick l) (hq : DetAt (gul := gul) code n q g l) (hr' : DetAt (gul := gul) code n r g l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n6 p q r) g l := by
  intro x y t t' res fx fy hl ht hr
  obtain ⟨fxp, fxq, fxr⟩ := fx.six
  obtain ⟨fyp, fyq, fyr⟩ := fy.six
  rw [nommF_succ, nommStep_six] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun c c' _ _ hc hk => ?_)
  obtain ⟨h0, h1⟩ := hc
  by_cases c0 : c = A 0
  · rw [if_pos c0] at hk
    rw [if_pos (h0.1 c0)]
    exact hq x y t t' res fxq fyq hl ht hk
  · rw [if_neg c0] at hk
    rw [if_neg (fun e => c0 (h0.2 e))]
    by_cases c1 : c = A 1
    · rw [if_pos c1] at hk
      rw [if_pos (h1.1 c1)]
      exact hr' x y t t' res fxr fyr hl ht hk
    · rw [if_neg c1] at hk
      rw [if_neg (fun e => c1 (h1.2 e))]
      cases hk
      exact ⟨_, rfl, ht⟩

/-- `[%7 p q]`: the tail on the products of the head, which agree at the `laze` of the tail. -/
theorem det_seven (hc : CodeOK libT code) {n : Nat} {p q : Nomm} {g : GoalS S} {lq l : Laze S}
    (hp : DetAt (gul := gul) code n p (GoalS.next lq) l) (hq : DetAt (gul := gul) code n q g lq) :
    DetAt (gul := gul) code (n + 1) (Nomm.n7 p q) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.seven hc
  obtain ⟨fyp, fyq⟩ := fy.seven hc
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun s s' es es' hs hk => ?_)
  exact hq s s' t t' r (fxq n t s es) (fyq n t' s' es') hs ht hk

/-- `[%10 [a v] q]`. -/
theorem det_ten {n : Nat} {a : Nat} {v q : Nomm} {g : GoalS S} {don rec l : Laze S}
    (hinto : ∀ xv xv' tt tt' e e', edit? a xv tt = some e → edit? a xv' tt' = some e' → AgrL don xv xv' →
      AgrL rec tt tt' → RelV g e e')
    (hslot : ∀ tt tt', AgrL rec tt tt' → (slot? a tt = Option.none ∧ slot? a tt' = Option.none) ∨
      ∃ w w', slot? a tt = some w ∧ slot? a tt' = some w')
    (hv : DetAt (gul := gul) code n v (GoalS.next don) l) (hq : DetAt (gul := gul) code n q (GoalS.next rec) l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n10 a v q) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxv, fxq⟩ := fx.ten
  obtain ⟨fyv, fyq⟩ := fy.ten
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  by_cases ha : a = 0
  · rw [if_pos ha] at hr ⊢
    cases hr
    exact ⟨_, rfl, ht⟩
  rw [if_neg ha] at hr ⊢
  refine sim_bind hr (fun rp e => hq x y t t' rp fxq fyq hl ht e) (fun tt tt' _ _ htt hk => ?_)
  refine sim_bind hk (fun rp e => hv x y t t' rp fxv fyv hl ht e) (fun xv xv' _ _ hxv hk2 => ?_)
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

/-- `[%11 tag q]`, a static hint. -/
theorem det_hintS {n : Nat} {tag : Nat} {q : Nomm} {body : Noun} {g : GoalS S} {l : Laze S}
    (hq : DetAt (gul := gul) code n q g l) : DetAt (gul := gul) code (n + 1) (Nomm.n11s tag q body) g l := by
  intro x y t t' r fx fy hl ht hr
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hq x y t t' rp fx.hintS fy.hintS hl ht e) (fun v v' _ _ hv hk => ?_)
  cases hk
  exact ⟨_, rfl, hv⟩

/-- `[%11 [tag h] q]`, a dynamic hint: where the tag puts the clue on the trace, the clues are the same. -/
theorem det_hintD {n : Nat} {tag : Nat} {h q : Nomm} {body : Noun} {g gh : GoalS S} {l : Laze S}
    (htr : ∀ c c', RelV gh c c' → stopTag tag = true → c = c')
    (hh : DetAt (gul := gul) code n h gh l) (hq : DetAt (gul := gul) code n q g l) :
    DetAt (gul := gul) code (n + 1) (Nomm.n11d tag h q body) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxh, fxq⟩ := fx.hintD
  obtain ⟨fyh, fyq⟩ := fy.hintD
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hh x y t t' rp fxh fyh hl ht e) (fun c c' _ _ hc hk => ?_)
  refine sim_bind hk (fun rp e => hq x y _ _ rp fxq fyq hl ?_ e) (fun v v' _ _ hv hk2 => ?_)
  · by_cases hs : stopTag tag = true
    · rw [if_pos hs, if_pos hs, htr c c' hc hs, List.map_cons, List.map_cons, ht]
    · rw [if_neg hs, if_neg hs]; exact ht
  · cases hk2
    exact ⟨_, rfl, hv⟩

/-- `[%mean p b q body k]`: the trap goes into a mean frame, whose content the relation does not read. -/
theorem det_mean {n : Nat} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} {g gp : GoalS S} {l : Laze S}
    (hp : DetAt (gul := gul) code n p gp l) (hq : DetAt (gul := gul) code n q g l) :
    DetAt (gul := gul) code (n + 1) (Nomm.mean p b q body k) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq⟩ := fx.meanDyn.hintD
  obtain ⟨fyp, fyq⟩ := fy.meanDyn.hintD
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun c c' _ _ hc hk => ?_)
  refine sim_bind hk (fun rp e => hq x y _ _ rp fxq fyq hl ?_ e) (fun v v' _ _ hv hk2 => ?_)
  · rw [List.map_cons, List.map_cons, ht, blurFrame_mean, blurFrame_mean]
  · cases hk2
    exact ⟨_, rfl, hv⟩

/-! ## 4. A formula part that is not walked -/

/-- The depth of a nomm of constants, axes, conses and hints. -/
def sdep : Nomm → Nat
  | Nomm.cons p q => max (sdep p) (sdep q) + 1
  | Nomm.n11s _ q _ => sdep q + 1
  | Nomm.n11d _ h q _ => max (sdep h) (sdep q) + 1
  | Nomm.mean p _ q _ _ => max (sdep p) (sdep q) + 1
  | _ => 1

/-- A `+safe-fol-fol` nomm that gives a product had fuel for its depth. -/
theorem sff_fuel : ∀ (q : Nomm), safeFolFol q = true → ∀ (n : Nat) (t : Trace) (x v : Noun),
    nommF libT gul code n t x q = some (Tone.zero v) → sdep q ≤ n := by
  intro q
  induction q with
  | cons p q ihp ihq =>
    intro hs n t x v hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨a, ha, hr⟩ := tbind_zero hr
      obtain ⟨b, hb, -⟩ := tbind_zero hr
      have := ihp hs.1 n t x a ha
      have := ihq hs.2 n t x b hb
      simp only [sdep]; omega
  | n0 a => intro _ n t x v hr; cases n with
    | zero => cases hr
    | succ n => simp only [sdep]; omega
  | n1 k => intro _ n t x v hr; cases n with
    | zero => cases hr
    | succ n => simp only [sdep]; omega
  | n11s tag q body ih =>
    intro hs n t x v hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨a, ha, -⟩ := tbind_zero hr
      have := ih hs.2 n t x a ha
      simp only [sdep]; omega
  | n11d tag h q body ihh ihq =>
    intro hs n t x v hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨c, hc', hr⟩ := tbind_zero hr
      obtain ⟨a, ha, -⟩ := tbind_zero hr
      have := ihh (QRet.safeFolFol_of_safeNomm hs.1.2) n t x c hc'
      have := ihq hs.2 n _ x a ha
      simp only [sdep]; omega
  | mean p b q body k ihp ihq =>
    intro hs n t x v hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    cases n with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨c, hc', hr⟩ := tbind_zero hr
      obtain ⟨a, ha, -⟩ := tbind_zero hr
      have := ihp (QRet.safeFolFol_of_safeNomm hs.1) n t x c hc'
      have := ihq hs.2 n _ x a ha
      simp only [sdep]; omega
  | n2 _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n3 _ _ => intro hs; simp [safeFolFol] at hs
  | n4 _ _ => intro hs; simp [safeFolFol] at hs
  | n5 _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n6 _ _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n7 _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n10 _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n12 _ _ _ _ => intro hs; simp [safeFolFol] at hs

theorem tbind_some {o : Option Tone} {k : Noun → Option Tone} {rp : Tone} (ho : o = some rp)
    (hk : ∀ a, ∃ r, k a = some r) : ∃ r, tbind o k = some r := by
  subst ho
  cases rp with
  | zero a => exact hk a
  | one v => exact ⟨_, rfl⟩
  | two tr => exact ⟨_, rfl⟩

/-- A `+safe-fol-fol` nomm with fuel for its depth ends: with a product, or with the crash of an axis. -/
theorem sff_some : ∀ (q : Nomm), safeFolFol q = true → ∀ (n : Nat) (t : Trace) (y : Noun), sdep q ≤ n →
    ∃ r, nommF libT gul code n t y q = some r := by
  intro q
  induction q with
  | cons p q ihp ihq =>
    intro hs n t y hn
    simp only [safeFolFol, Bool.and_eq_true] at hs
    simp only [sdep] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [nommF_succ]
      simp only [nommStep]
      obtain ⟨rp, hp⟩ := ihp hs.1 n t y (by omega)
      obtain ⟨rq, hq⟩ := ihq hs.2 n t y (by omega)
      exact tbind_some hp fun a => tbind_some hq fun b => ⟨_, rfl⟩
  | n0 a =>
    intro _ n t y hn
    simp only [sdep] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [nommF_succ]
      simp only [nommStep]
      cases slot? a y <;> exact ⟨_, rfl⟩
  | n1 k =>
    intro _ n t y hn
    simp only [sdep] at hn
    cases n with
    | zero => omega
    | succ n => exact ⟨_, rfl⟩
  | n11s tag q body ih =>
    intro hs n t y hn
    simp only [safeFolFol, Bool.and_eq_true] at hs
    simp only [sdep] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [nommF_succ]
      simp only [nommStep]
      obtain ⟨rq, hq⟩ := ih hs.2 n t y (by omega)
      exact tbind_some hq fun b => ⟨_, rfl⟩
  | n11d tag h q body ihh ihq =>
    intro hs n t y hn
    simp only [safeFolFol, Bool.and_eq_true] at hs
    simp only [sdep] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [nommF_succ]
      simp only [nommStep]
      obtain ⟨rh, hh⟩ := ihh (QRet.safeFolFol_of_safeNomm hs.1.2) n t y (by omega)
      refine tbind_some hh fun c => ?_
      obtain ⟨rq, hq⟩ := ihq hs.2 n (if stopTag tag then (tag, c) :: t else t) y (by omega)
      exact tbind_some hq fun b => ⟨_, rfl⟩
  | mean p b q body k ihp ihq =>
    intro hs n t y hn
    simp only [safeFolFol, Bool.and_eq_true] at hs
    simp only [sdep] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [nommF_succ]
      simp only [nommStep]
      obtain ⟨rp, hp⟩ := ihp (QRet.safeFolFol_of_safeNomm hs.1) n t y (by omega)
      refine tbind_some hp fun c => ?_
      obtain ⟨rq, hq⟩ := ihq hs.2 n ((Tag.mean, c) :: t) y (by omega)
      exact tbind_some hq fun b => ⟨_, rfl⟩
  | n2 _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n3 _ _ => intro hs; simp [safeFolFol] at hs
  | n4 _ _ => intro hs; simp [safeFolFol] at hs
  | n5 _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n6 _ _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n7 _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n10 _ _ _ _ _ => intro hs; simp [safeFolFol] at hs
  | n12 _ _ _ _ => intro hs; simp [safeFolFol] at hs

/-- **The fuel of a `+safe-fol-fol` part is static**: where it gives a product on one subject and cannot but
give a product on another, it gives one there at the same fuel, in any trace. -/
theorem sff_same {q : Nomm} (hs : safeFolFol q = true) {n : Nat} {t t' : Trace} {x y v : Noun}
    (hx : nommF libT gul code n t x q = some (Tone.zero v))
    (hy : ∀ m t r, nommF libT gul code m t y q = some r → ∃ g, r = Tone.zero g) :
    ∃ v', nommF libT gul code n t' y q = some (Tone.zero v') := by
  obtain ⟨r, hr⟩ := sff_some (gul := gul) (code := code) q hs n t' y (sff_fuel q hs n t x v hx)
  obtain ⟨g, rfl⟩ := hy n t' r hr
  exact ⟨g, hr⟩

/-- A `+safe-nomm` clue obeys the law at every `laze`: it reads no subject and does not crash. -/
theorem det_safe {n : Nat} {h : Nomm} (hs : safeNomm h = true) (l : Laze S) :
    DetAt (gul := gul) code n h (GoalS.next noneL) l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨v, rfl⟩ := safeNomm_zero h hs n t x r hr
  obtain ⟨v', hv'⟩ := sff_same (gul := gul) (code := code) (QRet.safeFolFol_of_safeNomm hs) (t' := t') (y := y) hr
    (fun m t r hr => safeNomm_zero h hs m t y r hr)
  exact ⟨_, hv', agrL_none v v'⟩

/-! ## 5. The direct call, kept or inlined -/

/-- **`[%2 p q [b k]]`.**  `hcal`: the nomm of the callee, at the fuel of the parts, on two subjects that fit
the bell and are related as the goal of `p` relates them. -/
theorem det_call (hc : CodeOK libT code) {n : Nat} {p q : Nomm} {b : Bell} {k : Option Noun}
    {g gp : GoalS S} {l : Laze S} (hp : DetAt (gul := gul) code n p gp l)
    (hq : safeFolFol q = true ∨ DetAt (gul := gul) code n q (GoalS.next noneL) l)
    (hcal : ∀ nb, code b = some nb → ∀ (s s' : Noun) (t t' : Trace) (r : Tone), SkaModel.Fits b.less s →
      SkaModel.Fits b.less s' → RelV gp s s' → t.map blurFrame = t'.map blurFrame →
      nommF libT gul code n t s nb = some r → ∃ r', nommF libT gul code n t' s' nb = some r' ∧ RelO g r r') :
    DetAt (gul := gul) code (n + 1) (Nomm.n2 p q (some (b, k))) g l := by
  intro x y t t' r fx fy hl ht hr
  obtain ⟨fxp, fxq, sx, nbx, hnbx, fitx⟩ := fx.direct hc
  obtain ⟨fyp, fyq, sy, nby, hnby, fity⟩ := fy.direct hc
  rw [nommF_succ] at hr ⊢
  simp only [nommStep] at hr ⊢
  refine sim_bind hr (fun rp e => hp x y t t' rp fxp fyp hl ht e) (fun s s' es es' hs hk => ?_)
  have fin : (code b).bind (fun nb => nommF libT gul code n t s nb) = some r →
      ∃ r', (code b).bind (fun nb => nommF libT gul code n t' s' nb) = some r' ∧ RelO g r r' := by
    intro hk2
    rw [hnbx] at hk2 ⊢
    exact hcal nbx hnbx s s' t t' r (fitx n t s es) (fity n t' s' es') hs ht hk2
  rcases hq with hq | hq
  · cases hqx : nommF libT gul code n t x q with
    | none => rw [hqx] at hk; cases hk
    | some rq =>
      obtain ⟨gq, rfl⟩ := sx hq n t rq hqx
      obtain ⟨gq', hqy⟩ := sff_same (gul := gul) (code := code) hq (t' := t') (y := y) hqx (sy hq)
      rw [hqx] at hk
      rw [hqy]
      exact fin hk
  · exact sim_bind hk (fun rq e => hq x y t t' rq fxq fyq hl ht e) (fun _ _ _ _ _ hk2 => fin hk2)

#print axioms det_cons
#print axioms det_n0
#print axioms det_two
#print axioms det_six
#print axioms det_seven
#print axioms det_ten
#print axioms det_hintD
#print axioms det_mean
#print axioms det_twelve
#print axioms det_safe
#print axioms det_call

end Drv
end Formalization.SkaModel.RunSpec
