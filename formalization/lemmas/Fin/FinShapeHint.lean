import lemmas.Fin.FinShapeSem

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (HINTED-LAW): a nomm that `+hinted` answers `|` ends in a product or in a crash with the trace it was
entered with (track FIN, run ten, 2026-12-21)

`+hinted` (Hoon line 8054, model `hinted` of `Run/Model/Ska/CompModel.lean`) is what `+laze-past` asks before it
lets a sure need ride over a nomm (`lazePast` of `RunShape.lean`): `|` only when the nomm holds no `%12`, no
indirect call, no `%mean`, no static hint `%bout`/`%xray`, no dynamic hint of `$hint-dynamic`, and every direct
callee has its flag `pure` at `&`.  The law here is what the sure law (L1, `FinShapeLaw.lean`) needs of such a
nomm: whenever its run ends, it ends in a product or in `[%2 trace]` with the ENTRY trace, never with a longer
trace and never blocked.

The flags are an input: `hfl` says that a flag `&` is right (`PureBell`, which is `FlagSound` of the SCC loop,
`pureTab_of_flags` of `FinEnvPure.lean`).  The subjects of the parts come from the annotation, as in
`efGo_pure`. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-! ## 1. The annotation of the other parts -/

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

theorem Ann.two {code : Bell → Option Nomm} {p q : Nomm} {x : Noun} (h : Ann code (Nomm.n2 p q none) x) :
    Ann code p x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := annot_two (p := p) (q := q) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩⟩

theorem Ann.twelve {code : Bell → Option Nomm} {p q : Nomm} {x : Noun} (h : Ann code (Nomm.n12 p q) x) :
    Ann code p x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := annot_twelve (p := p) (q := q) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩⟩

/-! ## 2. The law -/

/-- A run that ended, ended in a crash with the trace `t` or in a product. -/
def Clean (t : Trace) (r : Tone) : Prop := r = Tone.two t ∨ ∃ v, r = Tone.zero v

/-- A `tbind` over a clean part: the whole is the crash of the part, or the part gave a product. -/
theorem tbind_clean {o : Option Tone} {k : Noun → Option Tone} {r : Tone} {t : Trace}
    (h : tbind o k = some r) (ho : ∀ w, o = some w → Clean t w) :
    r = Tone.two t ∨ ∃ a, o = some (Tone.zero a) ∧ k a = some r := by
  cases o with
  | none => simp [tbind] at h
  | some w =>
    rcases ho w rfl with rfl | ⟨v, rfl⟩
    · have h' : some (Tone.two t) = some r := h
      cases h'
      exact Or.inl rfl
    · exact Or.inr ⟨v, rfl, h⟩

/-- **(HINTED-LAW)**: a nomm that `+hinted` answers `|`, on a subject of its annotation, ends in a product or in
a crash with the entry trace. -/
theorem hinted_law {code : Bell → Option Nomm} (hc : CodeOK libT code) {fl : Bell → Option Bool}
    (hfl : ∀ b, fl b = some true → PureBell (gul := gul) code b) :
    ∀ (nm : Nomm), hinted fl nm = some false → ∀ x, Ann code nm x → ∀ m t r,
      nommF libT gul code m t x nm = some r → Clean t r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h x ha m t r hr
    obtain ⟨hp, hq⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hap, haq⟩ := ha.cons
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ihp hp x hap n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      rcases tbind_clean hr (fun w hw => ihq hq x haq n t w hw) with rfl | ⟨b, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl⟩
  | n0 ax =>
    intro _ x _ m t r hr
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      split at hr
      · cases hr; exact Or.inl rfl
      · cases hr; exact Or.inr ⟨_, rfl⟩
  | n1 k =>
    intro _ x _ m t r hr
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      cases hr
      exact Or.inr ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro h x ha m t r hr
    cases info with
    | none => simp [hinted] at h
    | some i =>
      obtain ⟨bl, key⟩ := i
      obtain ⟨hb, hpq⟩ := orB_false (by simpa only [hinted] using h)
      obtain ⟨hp, hq⟩ := orB_false hpq
      have hbl : fl bl = some true := by
        cases hf : fl bl with
        | none => rw [hf] at hb; cases hb
        | some v => rw [hf] at hb; cases v <;> simp_all
      obtain ⟨hap, haq, nb, hnb, hfit⟩ := ha.direct hc
      cases m with
      | zero => cases hr
      | succ n =>
        rw [nommF_succ] at hr
        simp only [nommStep] at hr
        rcases tbind_clean hr (fun w hw => ihp hp x hap n t w hw) with rfl | ⟨a, hpa, hr⟩
        · exact Or.inl rfl
        rcases tbind_clean hr (fun w hw => ihq hq x haq n t w hw) with rfl | ⟨g, -, hr⟩
        · exact Or.inl rfl
        rw [hnb] at hr
        have hr' : nommF libT gul code n t a nb = some r := hr
        exact Or.inr (hfl bl hbl nb hnb a (hfit n t a hpa) n t r hr')
  | n3 p ih =>
    intro h x ha m t r hr
    have hp : hinted fl p = some false := by simpa only [hinted] using h
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ih hp x ha.three n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl⟩
  | n4 p ih =>
    intro h x ha m t r hr
    have hp : hinted fl p = some false := by simpa only [hinted] using h
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ih hp x ha.four n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      split at hr
      · cases hr; exact Or.inl rfl
      · cases hr; exact Or.inr ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro h x ha m t r hr
    obtain ⟨hp, hq⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hap, haq⟩ := ha.five
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ihp hp x hap n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      rcases tbind_clean hr (fun w hw => ihq hq x haq n t w hw) with rfl | ⟨b, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl⟩
  | n6 p q r' ihp ihq ihr =>
    intro h x ha m t r hr
    obtain ⟨hp, hqr⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hq, hr'⟩ := orB_false hqr
    obtain ⟨hap, haq, har⟩ := ha.six
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ihp hp x hap n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      split at hr
      · exact ihq hq x haq n t r hr
      · exact ihr hr' x har n t r hr
      · cases hr; exact Or.inl rfl
  | n7 p q ihp ihq =>
    intro h x ha m t r hr
    obtain ⟨hp, hq⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hap, haq⟩ := ha.seven hc
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ihp hp x hap n t w hw) with rfl | ⟨a, hpa, hr⟩
      · exact Or.inl rfl
      exact ihq hq a (haq n t a hpa) n t r hr
  | n10 ax v q ihv ihq =>
    intro h x ha m t r hr
    obtain ⟨hv, hq⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hav, haq⟩ := ha.ten
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      split at hr
      · cases hr; exact Or.inl rfl
      rcases tbind_clean hr (fun w hw => ihq hq x haq n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      rcases tbind_clean hr (fun w hw => ihv hv x hav n t w hw) with rfl | ⟨b, -, hr⟩
      · exact Or.inl rfl
      split at hr
      · cases hr; exact Or.inl rfl
      · cases hr; exact Or.inr ⟨_, rfl⟩
  | n11s tag q body ih =>
    intro h x ha m t r hr
    obtain ⟨-, hq⟩ := orB_false (by simpa only [hinted] using h)
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rcases tbind_clean hr (fun w hw => ih hq x ha.hintS n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl⟩
  | n11d tag hh q body ihh ihq =>
    intro h x ha m t r hr
    obtain ⟨hd, hhq⟩ := orB_false (by simpa only [hinted] using h)
    obtain ⟨hh', hq⟩ := orB_false hhq
    have hd' : hintDynamic tag = false := by simpa using hd
    obtain ⟨hah, haq⟩ := ha.hintD
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep, stopTag_dynamic hd', Bool.false_eq_true, if_false] at hr
      rcases tbind_clean hr (fun w hw => ihh hh' x hah n t w hw) with rfl | ⟨c, -, hr⟩
      · exact Or.inl rfl
      rcases tbind_clean hr (fun w hw => ihq hq x haq n t w hw) with rfl | ⟨a, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl⟩
  | n12 p q _ _ =>
    intro h
    simp [hinted] at h
  | mean p b q body k _ _ =>
    intro h
    simp [hinted] at h

end Drv
end Formalization.SkaModel.RunSpec
