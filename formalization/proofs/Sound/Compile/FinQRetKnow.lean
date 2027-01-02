import proofs.Sound.Compile.FinQRetBase

/-! `AnnotS` and `CodeOKS` are those of `proofs/Sound/Compile/FinAnnotS.lean`.  The return of the formula part at a
direct call is stated for EVERY memo key. -/

/-!
# `+know` keeps `KC` and `DetK`, and gives `AnnotS`

`knowGo_kc`: a nomm that keeps a call keeps it under `+know` (every fold
needs a literal or a `+safe-nomm` part, which `KC` fails: `KC.not_safe`).
`knowGo_detK`: `DetK ∨ KC` is kept (`DetK` alone is NOT: a `%6` whose test
folds takes its branch, and a branch may be `KC` without `DetK`, e.g.
`[[2 ..] [0 5]]` with an axis `5` that is missing).

FINDING: so `+know` cannot give `AnnotK` of its output (the extra premise of
`AnnotK.direct` is `DetK` of the folded formula part, which may be `KC`
instead), and `know_annotK` gives `AnnotS`: at a
direct call with no memo key whose folded formula part passes
`+safe-fol-fol`, that part is `DetK` (it is not `KC`, by `KC.not_safe`), and
`ret_of_detK` gives its return.  The input is `AnnotK`.
-/

namespace Formalization
namespace SkaModel

open Nock QRet

namespace Bake

theorem kc_lit {n : Nomm} (h : KC n) : lit n = none := by
  cases n <;> first | rfl | exact (h : False).elim

theorem kc_safe {n : Nomm} (h : KC n) : safeNomm n = false := (KC.not_safe h).1

section Pure

variable {fold : Bool} {dat : Bell → Option Datum} {res : Bell → Sock → Option Bell}

theorem kc_go {fold : Bool} {dat : Bell → Option Datum} {res : Bell → Sock → Option Bell} :
    ∀ {nm : Nomm} {sub : Anno} {st : List Site} {r : (Nomm × Anno) × List Site},
    knowGo fold dat res nm sub st = some r → KC nm → KC r.1.1
  | Nomm.n0 a, _, _, _, h, hk => by
    have h0 : a = 0 := hk
    subst h0
    simp only [knowGo, ite_true, Option.some.injEq] at h
    subst h
    exact (rfl : (0 : Nat) = 0)
  | Nomm.n1 _, _, _, _, _, hk => hk.elim
  | Nomm.cons p q, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r', hr, h⟩ := h
    split at h
    · rename_i x y hx hy
      rcases hk with hk | hk
      · rw [kc_lit (kc_go hl hk)] at hx; cases hx
      · rw [kc_lit (kc_go hr hk)] at hy; cases hy
    · cases h
      rcases hk with hk | hk
      · exact Or.inl (kc_go hl hk)
      · exact Or.inr (kc_go hr hk)
  | Nomm.n2 p q info, sub, st, r, h, _ => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, f, hf, h⟩ := h
    split at h
    · cases h; trivial
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, v, _, rfl⟩ := h
      trivial
  | Nomm.n3 p, sub, st, r, h, hk => by
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    have k1 := kc_go hp hk
    split at h
    · rename_i hs; rw [kc_safe k1] at hs; cases hs
    · subst h; exact k1
  | Nomm.n4 p, sub, st, r, h, hk => by
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    have k1 := kc_go hp hk
    split at h
    · rename_i hs; rw [kc_safe k1] at hs; cases hs
    · subst h; exact k1
  | Nomm.n5 p q, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, h⟩ := h
    split at h
    · rename_i hs1 _ hs2
      rcases hk with hk | hk
      · rw [kc_safe (kc_go hp hk)] at hs1; cases hs1
      · rw [kc_safe (kc_go hq hk)] at hs2; cases hs2
    · subst h
      rcases hk with hk | hk
      · exact Or.inl (kc_go hp hk)
      · exact Or.inr (kc_go hq hk)
  | Nomm.n6 p q r0, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    split at h
    · rename_i hs
      rcases hk with hk | hk
      · rw [kc_safe (kc_go hp hk)] at hs; cases hs
      · exact kc_go h hk.1
    · rename_i hs
      rcases hk with hk | hk
      · rw [kc_safe (kc_go hp hk)] at hs; cases hs
      · exact kc_go h hk.2
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨qq, hq, rr, hr, rfl⟩ := h
      rcases hk with hk | hk
      · exact Or.inl (kc_go hp hk)
      · exact Or.inr ⟨kc_go hq hk.1, kc_go hr hk.2⟩
  | Nomm.n7 p q, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, h⟩ := h
    split at h
    · rename_i hl hs
      rcases hk with hk | hk
      · rw [kc_safe (kc_go hp hk)] at hs; cases hs
      · rw [kc_lit (kc_go hq hk)] at hl; cases hl
    · subst h
      rcases hk with hk | hk
      · exact Or.inl (kc_go hp hk)
      · exact Or.inr (kc_go hq hk)
  | Nomm.n10 ax don rec, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨dn, hdn, rc, hrc, h⟩ := h
    have hn : ∀ x y, lit dn.1.1 = some x → lit rc.1.1 = some y → False := by
      intro x y h1 h2
      rcases hk with hk | hk
      · rw [kc_lit (kc_go hdn hk)] at h1; cases h1
      · rw [kc_lit (kc_go hrc hk)] at h2; cases h2
    split at h
    · rename_i u hu
      split at hu
      · rename_i x y h1 h2; exact (hn x y h1 h2).elim
      · cases hu
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, _, rfl⟩ := h
      rcases hk with hk | hk
      · exact Or.inl (kc_go hdn hk)
      · exact Or.inr (kc_go hrc hk)
  | Nomm.n11s tag q body, sub, st, r, h, hk => by
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨qq, hq, h⟩ := h
    have k1 := kc_go hq hk
    split at h
    · rename_i hl; rw [kc_lit k1] at hl; cases hl
    · subst h; exact k1
  | Nomm.n11d tag hn q body, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hh, hhh, qq, hq, h⟩ := h
    split at h
    · rename_i hs hl
      rcases hk with hk | hk
      · rw [kc_safe (kc_go hhh hk)] at hs; cases hs
      · rw [kc_lit (kc_go hq hk)] at hl; cases hl
    · subst h
      rcases hk with hk | hk
      · exact Or.inl (kc_go hhh hk)
      · exact Or.inr (kc_go hq hk)
  | Nomm.n12 p q, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, rfl⟩ := h
    rcases hk with hk | hk
    · exact Or.inl (kc_go hp hk)
    · exact Or.inr (kc_go hq hk)
  | Nomm.mean p b q body k, sub, st, r, h, hk => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, v, _, qq, hq, rfl⟩ := h
    rcases hk with hk | hk
    · exact Or.inl (kc_go hp hk)
    · exact Or.inr (kc_go hq hk)

/-- **`+know` keeps a call.** -/
theorem knowGo_kc {fold : Bool} {dat : Bell → Option Datum} {res : Bell → Sock → Option Bell}
    {nm : Nomm} {sub : Anno} {st : List Site} {r : (Nomm × Anno) × List Site}
    (hk : KC nm) (h : knowGo fold dat res nm sub st = some r) : KC r.1.1 := kc_go h hk

/-- `DetK` of a literal. -/
theorem detK_lit {P : Noun → Prop} {n : Nomm} {v : Noun} (h : lit n = some v) : DetK P n := by
  cases n <;> simp [lit] at h
  trivial

/-- **`+know` keeps `DetK` or a call** (`DetK` alone is not kept: a folded
`%6` takes a branch, which may keep a call instead). -/
theorem detK_go {fold : Bool} {dat : Bell → Option Datum} {res : Bell → Sock → Option Bell}
    {P : Noun → Prop} : ∀ {nm : Nomm} {sub : Anno} {st : List Site}
    {r : (Nomm × Anno) × List Site},
    knowGo fold dat res nm sub st = some r → DetK P nm → DetK P r.1.1 ∨ KC r.1.1
  | Nomm.n0 a, sub, st, r, h, hd => by
    simp only [knowGo] at h
    split at h
    · cases h; exact Or.inl hd
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨prod, _, h⟩ := h
      split at h
      · cases h; exact Or.inl trivial
      · cases h; exact Or.inl hd
  | Nomm.n1 _, sub, st, r, h, _ => by
    simp only [knowGo, Option.some.injEq] at h
    subst h; exact Or.inl trivial
  | Nomm.cons p q, sub, st, r, h, hd => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r', hr, h⟩ := h
    split at h
    · cases h; exact Or.inl trivial
    · cases h
      rcases detK_go hl hd.1 with d1 | k1
      · rcases detK_go hr hd.2 with d2 | k2
        · exact Or.inl ⟨d1, d2⟩
        · exact Or.inr (Or.inr k2)
      · exact Or.inr (Or.inl k1)
  | Nomm.n2 p q info, sub, st, r, h, _ => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, f, hf, h⟩ := h
    split at h
    · cases h; exact Or.inl trivial
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, v, _, rfl⟩ := h
      exact Or.inl trivial
  | Nomm.n3 p, sub, st, r, h, _ => by
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    split at h <;> (subst h; exact Or.inl trivial)
  | Nomm.n4 p, sub, st, r, h, _ => by
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    split at h <;> (subst h; exact Or.inl trivial)
  | Nomm.n5 p q, sub, st, r, h, _ => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, h⟩ := h
    split at h <;> (subst h; exact Or.inl trivial)
  | Nomm.n6 p q r0, sub, st, r, h, hd => by
    have comb : ∀ {n : Nomm} {sub : Anno} {st : List Site} {r : (Nomm × Anno) × List Site},
        (∀ {sub st r}, DetK P n → knowGo fold dat res n sub st = some r → DetK P r.1.1 ∨ KC r.1.1) →
        (DetK P n ∨ KC n) → knowGo fold dat res n sub st = some r → DetK P r.1.1 ∨ KC r.1.1 :=
      fun ih hdk h => hdk.elim (fun d => ih d h) (fun k => Or.inr (knowGo_kc k h))
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    split at h
    · exact comb (fun d h => detK_go h d) hd.1 h
    · exact comb (fun d h => detK_go h d) hd.2 h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨qq, hq, rr, hr, rfl⟩ := h
      exact Or.inl ⟨comb (fun d h => detK_go h d) hd.1 hq, comb (fun d h => detK_go h d) hd.2 hr⟩
  | Nomm.n7 p q, sub, st, r, h, _ => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, h⟩ := h
    split at h
    · rename_i hl _; subst h; exact Or.inl (detK_lit hl)
    · subst h; exact Or.inl trivial
  | Nomm.n10 ax don rec, sub, st, r, h, _ => by
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨dn, hdn, rc, hrc, h⟩ := h
    split at h
    · cases h; exact Or.inl trivial
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, _, rfl⟩ := h
      exact Or.inl trivial
  | Nomm.n11s tag q body, sub, st, r, h, hd => by
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨qq, hq, h⟩ := h
    split at h
    · rename_i hl; subst h; exact Or.inl (detK_lit hl)
    · subst h; have := detK_go hq hd; exact this
  | Nomm.n11d tag hn q body, sub, st, r, h, hd => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hh, hhh, qq, hq, h⟩ := h
    split at h
    · rename_i hl; subst h; exact Or.inl (detK_lit hl)
    · subst h
      rcases detK_go hq hd with d | k
      · exact Or.inl d
      · exact Or.inr (Or.inr k)
  | Nomm.n12 p q, sub, st, r, h, _ => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, rfl⟩ := h
    exact Or.inl trivial
  | Nomm.mean p b q body k, sub, st, r, h, hd => by
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, v, _, qq, hq, rfl⟩ := h
    rcases detK_go hq hd with d | k
    · exact Or.inl d
    · exact Or.inr (Or.inr k)

theorem knowGo_detK {fold : Bool} {dat : Bell → Option Datum} {res : Bell → Sock → Option Bell}
    {P : Noun → Prop} {nm : Nomm} {sub : Anno} {st : List Site} {r : (Nomm × Anno) × List Site}
    (hd : DetK P nm) (h : knowGo fold dat res nm sub st = some r) : DetK P r.1.1 ∨ KC r.1.1 :=
  detK_go h hd

/-- At a folded formula part that passes `+safe-fol-fol`: `DetK`. -/
theorem knowGo_detK_safe {P : Noun → Prop} {nm : Nomm} {sub : Anno} {st : List Site}
    {r : (Nomm × Anno) × List Site} (hd : DetK P nm)
    (h : knowGo fold dat res nm sub st = some r) (hs : safeFolFol r.1.1 = true) : DetK P r.1.1 := by
  rcases knowGo_detK hd h with d | k
  · exact d
  · rw [(KC.not_safe k).2] at hs; cases hs

end Pure

/-! ## `know_annotWith` with `AnnotK` in and `AnnotS` out -/

/-- **A variant's nomm**: `+know` of a code bell's nomm under a bake stands for the code bell's formula on the subjects
that fit both the code requirement and the bake, and a formula part that `+inlined` may drop returns.  The bake has
no `[| |]` in its cape (`hs`): `+know` starts from it, and the socks it writes are read in the strict way. -/
theorem know_annotK {lib : Lib} {code code' : Bell → Option Nomm} {fold : Bool} {dat : Bell → Option Datum}
    {res : Bell → Sock → Option Bell} (hc : CodeOK lib code) (hdat : DatOK lib dat) {c : Bell} {nm : Nomm}
    (hA : AnnotK lib code (Fits c.less) c.fol nm) {s : Sock} {n' : Nomm} {sites : List Site}
    (hs : s.capeD.noDark = true)
    (h : know fold nm s dat res = some (n', sites)) (hres : ResOK code' res sites) :
    RunSpec.Drv.AnnotS lib code' (fun x => Fits c.less x ∧ Fits s x) c.fol n' :=
  know_annotWith (fun hQP hd hf hA hs => ret_of_detK hA hs (DetK.mono hQP _ (knowGo_detK_safe hd hf hs))) hc hdat hA hs h hres

end Bake

end SkaModel
end Formalization
