import lemmas.Bwd.BwdPure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part seven: (HINT-T), a nomm that `+hinted` answers `|` RETURNS (track BWD, run one, 2026-12-22)

`+hinted` (Hoon 8205 to 8233; the model `hinted`, `Run/Model/Ska/CompModel.lean`) is the compiler's word for "this
formula may hold something that must stay where it is": a hint that keeps a frame or has an effect, `%12`, an
indirect call, a direct call of a callee that is NOT pure.  Where it answers `|`, the compiler moves work across
the formula (`+past`, `+past-if`, the riders of (RUN), `ridesOn`).  For the converse (BWD) such a formula must
RETURN: a part of it that the code has not run yet, or runs after something else, may not hide a run that does
not end.

* `hinted_term`: where `hinted cod nm` is `|`, the reference of `nm` returns (a product or a crash) on every
  subject that the annotation fits, from every trace, when every bell whose flag `cod` is `&` returns a product
  ((PURE-T), `PureOKT`, proved of the flag model in `BwdPure.lean`).  Why: such a nomm has no indirect call, no
  `%12`, no `%mean`, and its direct calls go to pure bells; `%4`, `%6` and a fetch may crash, which is a return.
* `hinted_term_env`: the same from `PureOKT env code` at `env.cod`. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.PokeF

theorem Ann.four {code : Bell → Option Nomm} {p : Nomm} {x : Noun} (h : Ann code (Nomm.n4 p) x) :
    Ann code p x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨b, hb⟩ := annot_four (p := p) hA rfl
  exact ⟨P, b, hb, hx⟩

theorem Ann.six {code : Bell → Option Nomm} {p q r : Nomm} {x : Noun} (h : Ann code (Nomm.n6 p q r) x) :
    Ann code p x ∧ Ann code q x ∧ Ann code r x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := annot_six (p := p) (q := q) (r := r) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩, ⟨P, d, hd, hx⟩⟩

theorem Ann.hintS {code : Bell → Option Nomm} {tag : Nat} {q : Nomm} {body x : Noun}
    (h : Ann code (Nomm.n11s tag q body) x) : Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨c, hc⟩ := annot_hintS (tag := tag) (q := q) (body := body) hA rfl
  exact ⟨P, c, hc, hx⟩

/-- A `tbind` returns eventually when its head does and, on a product of the head, its tail does. -/
theorem ev_tbind_ret {F : Nat → Option Tone} {K : Noun → Nat → Option Tone} (hF : ∃ r, SkaModel.Ev F r)
    (hK : ∀ a, SkaModel.Ev F (Tone.zero a) → ∃ r, SkaModel.Ev (K a) r) :
    ∃ r, SkaModel.Ev (fun m => tbind (F m) (fun p => K p m)) r := by
  obtain ⟨w, hw⟩ := hF
  cases w with
  | zero a =>
    obtain ⟨r, hr⟩ := hK a hw
    exact ⟨r, ev_tbind_z hw hr⟩
  | one b =>
    obtain ⟨m0, h0⟩ := hw
    exact ⟨Tone.one b, m0, fun m hm => by show tbind (F m) _ = _; rw [h0 m hm]; rfl⟩
  | two tr =>
    obtain ⟨m0, h0⟩ := hw
    exact ⟨Tone.two tr, m0, fun m hm => by show tbind (F m) _ = _; rw [h0 m hm]; rfl⟩

/-- **(HINT-T)**: a nomm that `+hinted` answers `|` returns in the reference, where the bells whose flag is `&`
return a product. -/
theorem hinted_term {code : Bell → Option Nomm} (hc : CodeOK libT code) {cod : Bell → Option Bool}
    (hcod : ∀ b nb, cod b = some true → code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ t,
      ∃ m v, nommF libT (A 0) code m t x nb = some (Tone.zero v)) :
    ∀ (nm : Nomm), hinted cod nm = some false → ∀ x, Ann code nm x → ∀ t,
      ∃ r, SkaModel.Ev (fun m => nommF libT (A 0) code m t x nm) r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h x ha t
    obtain ⟨h1, h2⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hap, haq⟩ := ha.cons
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun a =>
        tbind (nommF libT (A 0) code m t x q) fun b => some (Tone.zero (C a b))) r :=
      ev_tbind_ret (ihp h1 x hap t) fun a _ => ev_tbind_ret (ihq h2 x haq t) fun b _ => ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n0 ax =>
    intro _ x _ t
    cases hs : slot? ax x with
    | none => exact ⟨Tone.two t, Ev.succ ⟨0, fun m _ => by show nommStep _ _ _ _ _ _ _ _ = _; simp only [nommStep, hs]⟩⟩
    | some v => exact ⟨Tone.zero v, Ev.succ ⟨0, fun m _ => by show nommStep _ _ _ _ _ _ _ _ = _; simp only [nommStep, hs]⟩⟩
  | n1 k =>
    intro _ x _ t
    exact ⟨Tone.zero k, Ev.succ ⟨0, fun m _ => rfl⟩⟩
  | n2 p q info ihp ihq =>
    intro h x ha t
    cases info with
    | none => simp [hinted] at h
    | some i =>
      obtain ⟨bl, key⟩ := i
      obtain ⟨h0, h12⟩ := orB_false (by simpa only [hinted] using h)
      obtain ⟨h1, h2⟩ := orB_false h12
      have hcb : cod bl = some true := by
        cases hcd : cod bl with
        | none => rw [hcd] at h0; cases h0
        | some v => rw [hcd] at h0; cases v <;> simp at h0 ⊢
      obtain ⟨hap, haq, nb, hnb, hfit⟩ := ha.direct hc
      obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun s' =>
          tbind (nommF libT (A 0) code m t x q) fun _ => nommF libT (A 0) code m t s' nb) r := by
        refine ev_tbind_ret (ihp h1 x hap t) fun a ea => ev_tbind_ret (ihq h2 x haq t) fun g _ => ?_
        obtain ⟨ma, hma⟩ := ea.exists
        obtain ⟨mv, v, hv⟩ := hcod bl nb hcb hnb a (hfit ma t a hma) t
        exact ⟨Tone.zero v, Ev.nommF hv⟩
      refine ⟨r, Ev.succ ?_⟩
      obtain ⟨m0, h0'⟩ := hr
      refine ⟨m0, fun m hm => ?_⟩
      show nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _ = _
      simp only [nommStep, hnb, Option.bind_some]
      exact h0' m hm
  | n3 p ih =>
    intro h x ha t
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun a =>
        some (Tone.zero (wut a))) r :=
      ev_tbind_ret (ih (by simpa only [hinted] using h) x ha.three t) fun a _ => ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n4 p ih =>
    intro h x ha t
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun a =>
        match a with
        | Noun.cell _ _ => some (Tone.two t)
        | Noun.atom n => some (Tone.zero (A (n + 1)))) r :=
      ev_tbind_ret (ih (by simpa only [hinted] using h) x ha.four t) fun a _ => by
        cases a with
        | atom n => exact ⟨_, Ev.const _⟩
        | cell u v => exact ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n5 p q ihp ihq =>
    intro h x ha t
    obtain ⟨h1, h2⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hap, haq⟩ := ha.five
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun a =>
        tbind (nommF libT (A 0) code m t x q) fun b => some (Tone.zero (eqCode a b))) r :=
      ev_tbind_ret (ihp h1 x hap t) fun a _ => ev_tbind_ret (ihq h2 x haq t) fun b _ => ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n6 p q r0 ihp ihq ihr =>
    intro h x ha t
    obtain ⟨h1, h23⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨h2, h3⟩ := orB_false h23
    obtain ⟨hap, haq, har⟩ := ha.six
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun v =>
        match v with
        | Noun.atom 0 => nommF libT (A 0) code m t x q
        | Noun.atom 1 => nommF libT (A 0) code m t x r0
        | _ => some (Tone.two t)) r :=
      ev_tbind_ret (ihp h1 x hap t) fun v _ => by
        cases v with
        | cell a b => exact ⟨_, Ev.const _⟩
        | atom n =>
          cases n with
          | zero => exact ihq h2 x haq t
          | succ n =>
            cases n with
            | zero => exact ihr h3 x har t
            | succ n => exact ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n7 p q ihp ihq =>
    intro h x ha t
    obtain ⟨h1, h2⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hap, haq⟩ := ha.seven hc
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x p) fun s' =>
        nommF libT (A 0) code m t s' q) r :=
      ev_tbind_ret (ihp h1 x hap t) fun a ea => by
        obtain ⟨ma, hma⟩ := ea.exists
        exact ihq h2 a (haq ma t a hma) t
    exact ⟨r, Ev.succ hr⟩
  | n10 ax v q ihv ihq =>
    intro h x ha t
    obtain ⟨h1, h2⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hav, haq⟩ := ha.ten
    by_cases h0 : ax = 0
    · refine ⟨Tone.two t, Ev.succ ⟨0, fun m _ => ?_⟩⟩
      show nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _ = _
      simp only [nommStep, if_pos h0]
    · obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x q) fun tt =>
          tbind (nommF libT (A 0) code m t x v) fun xx =>
            match edit? ax xx tt with
            | none => some (Tone.two t)
            | some e => some (Tone.zero e)) r :=
        ev_tbind_ret (ihq h2 x haq t) fun tt _ => ev_tbind_ret (ihv h1 x hav t) fun xx _ => by
          cases edit? ax xx tt <;> exact ⟨_, Ev.const _⟩
      refine ⟨r, Ev.succ ?_⟩
      obtain ⟨m0, h0'⟩ := hr
      refine ⟨m0, fun m hm => ?_⟩
      show nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _ = _
      simp only [nommStep, if_neg h0]
      exact h0' m hm
  | n11s tag q body ih =>
    intro h x ha t
    obtain ⟨_, h2⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x q) fun a =>
        some (Tone.zero a)) r :=
      ev_tbind_ret (ih h2 x ha.hintS t) fun a _ => ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n11d tag hh q body ihh ihq =>
    intro h x ha t
    obtain ⟨_, h12⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨h1, h2⟩ := orB_false h12
    obtain ⟨hah, haq⟩ := ha.hintD
    obtain ⟨r, hr⟩ : ∃ r, SkaModel.Ev (fun m => tbind (nommF libT (A 0) code m t x hh) fun c =>
        tbind (nommF libT (A 0) code m (if stopTag tag then (tag, c) :: t else t) x q) fun a =>
          some (Tone.zero a)) r :=
      ev_tbind_ret (ihh h1 x hah t) fun c _ => ev_tbind_ret (ihq h2 x haq _) fun a _ => ⟨_, Ev.const _⟩
    exact ⟨r, Ev.succ hr⟩
  | n12 p q _ _ =>
    intro h
    simp [hinted] at h
  | mean p b q body k _ _ =>
    intro h
    simp [hinted] at h

/-- **(HINT-T) at the environment of a compile**, from (PURE-T). -/
theorem hinted_term_env {code : Bell → Option Nomm} (hc : CodeOK libT code) {env : CallEnv}
    (hp : PureOKT env code) {nm : Nomm} (h : hinted env.cod nm = some false) {x : Noun} (ha : Ann code nm x)
    (t : Trace) : ∃ m r, nommF libT (A 0) code m t x nm = some r := by
  obtain ⟨r, hr⟩ := hinted_term hc (fun b nb hb hnb x hx t => hp b nb (Or.inr hb) hnb x hx t) nm h x ha t
  obtain ⟨m, hm⟩ := hr.exists
  exact ⟨m, r, hm⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms hinted_term
open Formalization.SkaModel.RunSpec.Drv in
#print axioms hinted_term_env
