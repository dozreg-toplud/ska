import lemmas.Ska.OptRingBranch
import lemmas.Ska.OptRingAlias

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` and the rings: the driver, and statement (M) (track O1)

`optimizeF_re`: **`optimizeF` commutes with re-ringing on a straight with uniform rings**, for
any passes `P` whose three parameter passes do (`PassesRe`): if `s'` is `s` re-ringed by `rg`
(`SR rg s s'`), `s` is uniform with the rings `rg0`, and `optimizeF fuel P s = some t`, then
`optimizeF fuel P s' = some t'` with `t'` the re-ringed `t`, and `t` is uniform with `rg0`.

Uniformity is carried as an invariant with NO lemma of its own: "the output of a pass is
uniform" is the commutation of that pass at `rg := rg0`, `bl' := bl` (`uni_flag`, `uni_plain`).
It is READ once per structural round, by `+remove-useless-branching`.

`optimizeF_ringSame`: statement (M) in the words of `Glue.OptRing`: two straights that are
uniform (`mr_self_iff`) and equal after erasure (`Comp.RingSame`, same need and argument count).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Comp

variable {rg rg0 : Bell → Option Ring} {Map : Type → Type} [HoonMap Map]

/-- **The three parameter passes commute with re-ringing by `rg`.** -/
structure PassesRe (rg : Bell → Option Ring) (P : Passes Map) : Prop where
  alias : ∀ (nargs : Nat) (bl bl' : Map Blob) (rev : Map (List Nat)) (topo : List Nat) (r : Bool × Map Blob),
    MR rg bl bl' → P.alias nargs bl rev topo = some r →
    ∃ bl2, P.alias nargs bl' rev topo = some (r.1, bl2) ∧ MR rg r.2 bl2
  trim : ∀ (bl bl' : Map Blob) (topo : List Nat) (rev : Map (List Nat)) (r : Map Blob),
    MR rg bl bl' → P.trim bl topo rev = some r → ∃ r', P.trim bl' topo rev = some r' ∧ MR rg r r'
  switch : ∀ (bl bl' r : Map Blob), MR rg bl bl' → P.switch bl = some r →
    ∃ r', P.switch bl' = some r' ∧ MR rg r r'

/-- **`s'` is `s` re-ringed by `rg`**: the blocks, with the same need and argument count. -/
def SR (rg : Bell → Option Ring) (s s' : Straight Map) : Prop :=
  s'.need = s.need ∧ s'.nargs = s.nargs ∧ MR rg s.blocks s'.blocks

/-- The output of a pass that commutes with re-ringing by `rg0` is uniform with `rg0` when the
input is (the commutation at `bl' := bl`). -/
theorem uni_flag {X : Option (Bool × Map Blob)} {r : Bool × Map Blob} (hX : X = some r)
    (h : ∃ bl2, X = some (r.1, bl2) ∧ MR rg0 r.2 bl2) : MR rg0 r.2 r.2 := by
  obtain ⟨bl2, e, hm⟩ := h
  rw [hX] at e
  have e' : bl2 = r.2 := (congrArg Prod.snd (Option.some.inj e)).symm
  rw [e'] at hm
  exact hm

theorem uni_plain {X : Option (Map Blob)} {r : Map Blob} (hX : X = some r)
    (h : ∃ r', X = some r' ∧ MR rg0 r r') : MR rg0 r r := by
  obtain ⟨r', e, hm⟩ := h
  rw [hX] at e
  rw [← Option.some.inj e] at hm
  exact hm

section
variable [MapKeys Map]

/-- **The structural loop.** -/
theorem structLoop_re (KC : KeysCongr Map) (fuel : Nat) :
    ∀ (n : Nat) (bl bl' : Map Blob) (topo : List Nat) (rev : Map (List Nat))
      (r : List Nat × Map (List Nat) × Map Blob),
      MR rg bl bl' → MR rg0 bl bl → structLoop fuel n bl topo rev = some r →
      ∃ bl2, structLoop fuel n bl' topo rev = some (r.1, r.2.1, bl2) ∧ MR rg r.2.2 bl2 ∧ MR rg0 r.2.2 r.2.2
  | 0, _, _, _, _, _, _, _, hr => by cases hr
  | n + 1, bl, bl', topo, rev, r, h, hu, hr => by
    simp only [structLoop] at hr ⊢
    obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨r2, h2, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨r3, h3, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨b1, e1, m1⟩ := removeHops_re h rev fuel topo h1
    have u1 := uni_flag h1 (removeHops_re hu rev fuel topo h1)
    obtain ⟨b2, e2, m2⟩ := removeUselessBranching_re KC m1 u1 h2
    have u2 := uni_flag h2 (removeUselessBranching_re KC u1 u1 h2)
    obtain ⟨b3, e3, m3⟩ := removeEmptyMiddle_re KC m2 fuel h3
    have u3 := uni_flag h3 (removeEmptyMiddle_re KC u2 fuel h3)
    simp only [e1, e2, e3, Option.bind_some]
    by_cases hc : (!(r1.1 || r2.1 || r3.1)) = true
    · rw [if_pos hc] at hr ⊢
      cases hr
      exact ⟨b3, rfl, m3, u3⟩
    · rw [if_neg hc] at hr ⊢
      obtain ⟨topo', ht, hr⟩ := Option.bind_eq_some_iff.1 hr
      rw [bbTopo_re m3, ht, Option.bind_some, revCfg_re KC m3]
      exact structLoop_re KC fuel n r3.2 b3 topo' _ r m3 u3 hr

/-- **`+optimize-once`.** -/
theorem optimizeOnce_re (KC : KeysCongr Map) {P : Passes Map} (hP : ∀ rg, PassesRe rg P) (fuel : Nat)
    {s s' : Straight Map} {r : Bool × Straight Map} (hs : SR rg s s') (hu : MR rg0 s.blocks s.blocks)
    (hr : optimizeOnce fuel P s = some r) :
    ∃ t', optimizeOnce fuel P s' = some (r.1, t') ∧ SR rg r.2 t' ∧ MR rg0 r.2.blocks r.2.blocks := by
  obtain ⟨hn, ha, h⟩ := hs
  unfold optimizeOnce at hr ⊢
  obtain ⟨topo0, h0, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨rs, hsl, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨ra, hal, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨bt, htr, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨bd, hde, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨r2, h2, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨r3, h3, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨bs, es, ms, us⟩ := structLoop_re KC fuel fuel _ _ topo0 _ rs h hu hsl
  obtain ⟨ba, ea, ma⟩ := (hP rg).alias _ _ _ _ _ _ ms hal
  have ua := uni_flag hal ((hP rg0).alias _ _ _ _ _ _ us hal)
  have ef : (rs.1.filter fun o => (HoonMap.get ba o).isSome) = rs.1.filter fun o => (HoonMap.get ra.2 o).isSome :=
    List.filter_congr fun o _ => by rw [ma o, Option.isSome_map]
  obtain ⟨bt', et, mt⟩ := (hP rg).trim _ _ _ _ _ ma htr
  have ut := uni_plain htr ((hP rg0).trim _ _ _ _ _ ua htr)
  obtain ⟨bd', ed, md⟩ := removeDeadCode_re mt _ hde
  have ud := uni_plain hde (removeDeadCode_re ut _ hde)
  obtain ⟨b1, e1, m1⟩ := removeHops_re md _ fuel _ h1
  have u1 := uni_flag h1 (removeHops_re ud _ fuel _ h1)
  obtain ⟨b2, e2, m2⟩ := removeUselessBranching_re KC m1 u1 h2
  have u2 := uni_flag h2 (removeUselessBranching_re KC u1 u1 h2)
  obtain ⟨b3, e3, m3⟩ := removeEmptyMiddle_re KC m2 fuel h3
  have u3 := uni_flag h3 (removeEmptyMiddle_re KC u2 fuel h3)
  refine ⟨withBlocks s' b3, ?_, ⟨hn, ha, m3⟩, u3⟩
  simp only [bbTopo_re h, h0, Option.bind_some, revCfg_re KC h, es, ha, ea, ef, revCfg_re KC ma, et, ed, e1, e2,
    e3, Option.map_some]

/-- **The loop of `+optimize`.** -/
theorem optLoop_re (KC : KeysCongr Map) {P : Passes Map} (hP : ∀ rg, PassesRe rg P) (fuel : Nat) :
    ∀ (n : Nat) (s s' t : Straight Map), SR rg s s' → MR rg0 s.blocks s.blocks → optLoop fuel P n s = some t →
      ∃ t', optLoop fuel P n s' = some t' ∧ SR rg t t' ∧ MR rg0 t.blocks t.blocks
  | 0, _, _, _, _, _, hr => by cases hr
  | n + 1, s, s', t, hs, hu, hr => by
    simp only [optLoop] at hr ⊢
    obtain ⟨r, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t1, e1, hs1, hu1⟩ := optimizeOnce_re KC hP fuel hs hu h1
    simp only [e1, Option.bind_some]
    by_cases hc : r.1 = true
    · rw [if_pos hc] at hr ⊢
      exact optLoop_re KC hP fuel n r.2 t1 t hs1 hu1 hr
    · rw [if_neg hc] at hr ⊢
      cases hr
      exact ⟨t1, rfl, hs1, hu1⟩

/-- **`+optimize` commutes with re-ringing on a straight with uniform rings.** -/
theorem optimizeF_re (KC : KeysCongr Map) {P : Passes Map} (hP : ∀ rg, PassesRe rg P) (fuel : Nat)
    {s s' t : Straight Map} (hs : SR rg s s') (hu : MR rg0 s.blocks s.blocks) (ht : optimizeF fuel P s = some t) :
    ∃ t', optimizeF fuel P s' = some t' ∧ SR rg t t' ∧ MR rg0 t.blocks t.blocks := by
  unfold optimizeF at ht ⊢
  obtain ⟨t1, h1, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨bl2, h2, rfl⟩ := Option.map_eq_some_iff.1 ht
  obtain ⟨t1', e1, hs1, hu1⟩ := optLoop_re KC hP fuel fuel s s' t1 hs hu h1
  obtain ⟨bl2', e2, m2⟩ := (hP rg).switch _ _ _ hs1.2.2 h2
  have u2 := uni_plain h2 ((hP rg0).switch _ _ _ hu1 h2)
  exact ⟨withBlocks t1' bl2', by rw [e1, Option.bind_some, e2]; rfl, ⟨hs1.1, hs1.2.1, m2⟩, u2⟩

/-- A straight uniform with `rg` is the re-ringing by `rg` of any straight equal to it after
erasure. -/
theorem sr_of_ringSame {s s' : Straight Map} (hu : MR rg s.blocks s.blocks) (hs : RingSame s s')
    (hn : s.need = s'.need) (ha : s.nargs = s'.nargs) : SR rg s' s := by
  refine ⟨hn, ha, fun k => ?_⟩
  have e := hs k
  have u := hu k
  cases h1 : HoonMap.get s.blocks k with
  | none =>
    rw [h1] at e
    cases h2 : HoonMap.get s'.blocks k with
    | none => rfl
    | some b' => rw [h2] at e; cases e
  | some b =>
    rw [h1] at e u
    cases h2 : HoonMap.get s'.blocks k with
    | none => rw [h2] at e; cases e
    | some b' =>
      rw [h2] at e
      simp only [Option.map_some, Option.some.injEq] at e u ⊢
      rw [← reB_erase b', ← e, reB_erase, ← u]

/-- **Statement (M)**: for passes that commute with re-ringing, on two straights with uniform
rings (`rg` for `s`, `rg'` for `s'`) that are equal after erasure with the same need and
argument count, where `optimizeF` answers on `s'` it answers on `s`, the two outputs are equal
after erasure with the same need and argument count, and both are uniform with the same
rings. -/
theorem optimizeF_ringSame (KC : KeysCongr Map) {P : Passes Map} (hP : ∀ rg, PassesRe rg P) (fuel : Nat)
    {rg' : Bell → Option Ring} {s s' t' : Straight Map} (hu : MR rg s.blocks s.blocks)
    (hu' : MR rg' s'.blocks s'.blocks) (hs : RingSame s s') (hn : s.need = s'.need) (ha : s.nargs = s'.nargs)
    (ht : optimizeF fuel P s' = some t') :
    ∃ t, optimizeF fuel P s = some t ∧ RingSame t t' ∧ t.need = t'.need ∧ t.nargs = t'.nargs ∧
      MR rg t.blocks t.blocks ∧ MR rg' t'.blocks t'.blocks := by
  obtain ⟨t, e, ⟨h1, h2, h3⟩, u'⟩ := optimizeF_re KC hP fuel (sr_of_ringSame hu hs hn ha) hu' ht
  refine ⟨t, e, fun k => ?_, h1, h2, fun k => ?_, u'⟩
  · rw [h3 k, Option.map_map]
    exact congrArg (fun f => Option.map f (HoonMap.get t'.blocks k)) (funext eraseB_re)
  · rw [h3 k, Option.map_map]
    refine congrArg (fun f => Option.map f (HoonMap.get t'.blocks k)) (funext fun b => ?_)
    show reB rg b = reB rg (reB rg b)
    rw [← reB_erase (reB rg b), eraseB_re, reB_erase]

end

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.PassesRe
#check @Formalization.SkaModel.Opt.structLoop_re
#check @Formalization.SkaModel.Opt.optimizeOnce_re
#check @Formalization.SkaModel.Opt.optimizeF_re
#check @Formalization.SkaModel.Opt.optimizeF_ringSame
