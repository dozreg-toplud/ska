import lemmas.Run.RunBranch

/-! # The path of `+fork` in `%6`: what the case reads off its steps (track RN1, 2026-12-11)

1. `ForkedL`: where the entries and the registers of the two copies are.
2. `SectOut` at the level of the state: the state after the threading is well formed, and it has the proxies
   (as keys) of the state before.
3. `sect` step by step when it threads.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The two copies after `+fork` -/

section forked

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

/-- The entries of the yes copy are at the yes kids of the links. -/
theorem ForkedL.ent0 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (x : Nat) :
    EntOf [l0] x ↔ ∃ d ∈ L, x = d.k0 := by
  constructor
  · rintro ⟨l, hl, q, hq, rfl⟩
    rw [List.mem_singleton] at hl; subst hl
    obtain ⟨d, hd, e⟩ := List.mem_map.1 ((F.ents (A 0)).new0.mem_iff.1 hq)
    exact ⟨d, hd, by rw [← e]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨l0, List.mem_singleton.2 rfl, _, (F.ents (A 0)).new0.mem_iff.2 (List.mem_map.2 ⟨d, hd, rfl⟩), rfl⟩

/-- The entries of the no copy are at the no kids of the links. -/
theorem ForkedL.ent1 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (x : Nat) :
    EntOf [l1] x ↔ ∃ d ∈ L, x = d.k1 := by
  constructor
  · rintro ⟨l, hl, q, hq, rfl⟩
    rw [List.mem_singleton] at hl; subst hl
    obtain ⟨d, hd, e⟩ := List.mem_map.1 ((F.ents (A 0)).new1.mem_iff.1 hq)
    exact ⟨d, hd, by rw [← e]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨l1, List.mem_singleton.2 rfl, _, (F.ents (A 0)).new1.mem_iff.2 (List.mem_map.2 ⟨d, hd, rfl⟩), rfl⟩

/-- A register of the yes copy: of the copy of the sure part, or of the yes copy of a link. -/
theorem ForkedL.regs0 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {r : Nat} (h : r ∈ lazyRegs l0) :
    r ∈ flattenNeed n0 ∨ ∃ d ∈ L, r ∈ flattenNeed d.n0 := by
  rcases mem_lazyRegs.1 h with h | ⟨q, hq, h⟩
  · rw [F.sure0] at h; exact Or.inl h
  · obtain ⟨d, hd, e⟩ := List.mem_map.1 ((F.ents (A 0)).new0.mem_iff.1 hq)
    exact Or.inr ⟨d, hd, by rw [← e] at h; exact h⟩

/-- A register of the no copy: of the copy of the sure part, or of the no copy of a link. -/
theorem ForkedL.regs1 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {r : Nat} (h : r ∈ lazyRegs l1) :
    r ∈ flattenNeed n1 ∨ ∃ d ∈ L, r ∈ flattenNeed d.n1 := by
  rcases mem_lazyRegs.1 h with h | ⟨q, hq, h⟩
  · rw [F.sure1] at h; exact Or.inl h
  · obtain ⟨d, hd, e⟩ := List.mem_map.1 ((F.ents (A 0)).new1.mem_iff.1 hq)
    exact Or.inr ⟨d, hd, by rw [← e] at h; exact h⟩

/-- The registers of a link's copies are registers of the copies of the need. -/
theorem ForkedL.link_regs (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) {r : Nat} :
    (r ∈ flattenNeed d.n0 → r ∈ lazyRegs l0) ∧ (r ∈ flattenNeed d.n1 → r ∈ lazyRegs l1) :=
  ⟨fun h => mem_lazyRegs.2 (Or.inr ⟨_, (F.ents (A 0)).new0.mem_iff.2 (List.mem_map.2 ⟨d, hd, rfl⟩), h⟩),
   fun h => mem_lazyRegs.2 (Or.inr ⟨_, (F.ents (A 0)).new1.mem_iff.2 (List.mem_map.2 ⟨d, hd, rfl⟩), h⟩)⟩

/-- The copies of the sure part are below the registers of the links. -/
theorem ForkedL.sure_lt (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {r : Nat}
    (h : r ∈ flattenNeed n0 ∨ r ∈ flattenNeed n1) : s.g.re < r ∧ r < gm.re :=
  ⟨by have := F.above r h; omega, (F.forked.fresh r h).2⟩

/-- **The registers of the two copies are made by `+fork`**: after the register forked on, below `re-gen` of the
state after. -/
theorem ForkedL.regs_range (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {r : Nat}
    (h : r ∈ lazyRegs l0 ∨ r ∈ lazyRegs l1) : s.g.re < r ∧ r < gF.re := by
  have hre := F.spun.re_le
  have hrl := F.re_lt
  have a : ∀ r, r ∈ flattenNeed n0 ∨ r ∈ flattenNeed n1 → s.g.re < r ∧ r < gF.re := fun r hr => by
    have := F.sure_lt hr; omega
  have b : ∀ d ∈ L, ∀ r, r ∈ flattenNeed d.n0 ∨ r ∈ flattenNeed d.n1 → s.g.re < r ∧ r < gF.re :=
    fun d hd r hr => by
      have := F.spun.regs d hd r (List.mem_cons_of_mem _ (List.mem_append.2 hr))
      omega
  rcases h with h | h
  · rcases F.regs0 h with h | ⟨d, hd, h⟩
    · exact a r (Or.inl h)
    · exact b d hd r (Or.inl h)
  · rcases F.regs1 h with h | ⟨d, hd, h⟩
    · exact a r (Or.inr h)
    · exact b d hd r (Or.inr h)

/-- **No register is in both copies.** -/
theorem ForkedL.apart01 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {r : Nat} (h0 : r ∈ lazyRegs l0)
    (h1 : r ∈ lazyRegs l1) : False := by
  have lk : ∀ d ∈ L, r ∈ flattenNeed d.n0 ∨ r ∈ flattenNeed d.n1 → gm.re ≤ r := fun d hd hr =>
    (F.spun.regs d hd r (List.mem_cons_of_mem _ (List.mem_append.2 hr))).1
  rcases F.regs0 h0 with a | ⟨d, hd, a⟩ <;> rcases F.regs1 h1 with b | ⟨d', hd', b⟩
  · exact F.forked.apart r a b
  · have := (F.sure_lt (Or.inl a)).2; have := lk d' hd' (Or.inr b); omega
  · have := (F.sure_lt (Or.inr b)).2; have := lk d hd (Or.inl a); omega
  · have ha : r ∈ d.fresh := List.mem_cons_of_mem _ (List.mem_append_left _ a)
    have hb : r ∈ d'.fresh := List.mem_cons_of_mem _ (List.mem_append_right _ b)
    have e := fresh_inj F.spun.nodup hd hd' ha hb
    subst e
    have nd := fresh_nodup F.spun.nodup hd
    rw [show d.fresh = d.p :: (flattenNeed d.n0 ++ flattenNeed d.n1) from rfl] at nd
    exact (List.nodup_append.1 (List.nodup_cons.1 nd).2).2.2 r a r b rfl

/-- A yes kid is no no kid. -/
theorem ForkedL.k01 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d d' : LinkD} (hd : d ∈ L) (hd' : d' ∈ L) :
    d.k0 ≠ d'.k1 := fun e => by
  have e' := news_inj L _ F.spun.valid hd hd' d.k0 (by simp [LinkD.news]) (by rw [e]; simp [LinkD.news])
  subst e'
  exact (F.lab hd).1.ne.2.2.2.2.1 e

/-- The kids, and the joins of the links, are blocks that `+fork` made after its three blocks. -/
theorem ForkedL.kid_range (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) :
    (s.g.bo + 3 ≤ d.k0 ∧ d.k0 < gF.bo) ∧ (s.g.bo + 3 ≤ d.k1 ∧ d.k1 < gF.bo) ∧
      (s.g.bo + 3 ≤ d.barg ∧ d.barg < gF.bo) :=
  ⟨(F.lab hd).2 _ (by simp [LinkD.news]), (F.lab hd).2 _ (by simp [LinkD.news]),
    (F.lab hd).2 _ (by simp [LinkD.news])⟩

/-- The join of a link is no kid. -/
theorem ForkedL.barg_ne (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d d' : LinkD} (hd : d ∈ L) (hd' : d' ∈ L) :
    d.barg ≠ d'.k0 ∧ d.barg ≠ d'.k1 := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e' := news_inj L _ F.spun.valid hd hd' d.barg (by simp [LinkD.news]) (by rw [e]; simp [LinkD.news])
    subst e'
    exact (F.lab hd).1.ne.1 e
  · have e' := news_inj L _ F.spun.valid hd hd' d.barg (by simp [LinkD.news]) (by rw [e]; simp [LinkD.news])
    subst e'
    exact (F.lab hd).1.ne.2.1 e

/-- What a yes kid names and where it hops, in a state that has the yes kids as `+fork` left them: registers of
the yes copy, and the join of its link. -/
theorem ForkedL.old0 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {g : Gen TM}
    (hg : ∀ d ∈ L, HoonMap.get g.blocks d.k0 = HoonMap.get gF.blocks d.k0) :
    (∀ r, OldG g (EntOf [l0]) r → r ∈ lazyRegs l0) ∧ (∀ t, OldT g (EntOf [l0]) t → ∃ d ∈ L, t = d.barg) := by
  refine ⟨fun r ⟨e, b, he, hb, hr⟩ => ?_, fun t ⟨e, b, he, hb, ht⟩ => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := (F.ent0 e).1 he
    rw [hg d hd, (F.raw_kids hd).1] at hb
    cases hb
    have hr' : r ∈ flattenNeed d.n0 := by
      simpa [blobRegs, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] using hr
    exact (F.link_regs hd).1 hr'
  · obtain ⟨d, hd, rfl⟩ := (F.ent0 e).1 he
    rw [hg d hd, (F.raw_kids hd).1] at hb
    cases hb
    exact ⟨d, hd, by simpa [finTargets] using ht⟩

/-- The same for the no kids. -/
theorem ForkedL.old1 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {g : Gen TM}
    (hg : ∀ d ∈ L, HoonMap.get g.blocks d.k1 = HoonMap.get gF.blocks d.k1) :
    (∀ r, OldG g (EntOf [l1]) r → r ∈ lazyRegs l1) ∧ (∀ t, OldT g (EntOf [l1]) t → ∃ d ∈ L, t = d.barg) := by
  refine ⟨fun r ⟨e, b, he, hb, hr⟩ => ?_, fun t ⟨e, b, he, hb, ht⟩ => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := (F.ent1 e).1 he
    rw [hg d hd, (F.raw_kids hd).2] at hb
    cases hb
    have hr' : r ∈ flattenNeed d.n1 := by
      simpa [blobRegs, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] using hr
    exact (F.link_regs hd).2 hr'
  · obtain ⟨d, hd, rfl⟩ := (F.ent1 e).1 he
    rw [hg d hd, (F.raw_kids hd).2] at hb
    cases hb
    exact ⟨d, hd, by simpa [finTargets] using ht⟩

/-- The bounds of the state after `+fork`. -/
theorem ForkedL.bounds (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) : s.g.bo + 3 ≤ gF.bo ∧ s.g.re + 1 ≤ gF.re := by
  have h1 : gm.bo = s.g.bo + 3 := F.forked.bo
  have h2 := F.spun.bo_le
  have h3 := F.spun.re_le
  have h4 := F.re_lt
  exact ⟨by omega, by omega⟩

/-- The proxies after `+fork`: those before, and the proxies of the links, which read the register forked on. -/
theorem ForkedL.cond (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (k : Nat) (e : Nat × List Nat)
    (h : HoonMap.get gF.cond k = some e) : HoonMap.get s.g.cond k = some e ∨ (gm.re ≤ k ∧ e.1 = s.g.re) := by
  rcases F.spun.cond_new k e h with h | ⟨d, hd, hp, he, _⟩
  · rw [show gm.cond = s.g.cond from F.forked.cond] at h; exact Or.inl h
  · exact Or.inr ⟨by rw [← hp]; exact (F.spun.regs d hd d.p (List.mem_cons_self ..)).1, he⟩

/-- The register forked on is no proxy after `+fork`. -/
theorem ForkedL.rc_none (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) :
    HoonMap.get gF.cond s.g.re = none := by
  cases e : HoonMap.get gF.cond s.g.re with
  | none => rfl
  | some v =>
    rcases F.cond _ _ e with h | h
    · have := (hok.cond _ _ h).1; omega
    · have := F.re_lt; omega

end forked

/-! ## 2. The state after the threading -/

section sectout

variable {rid : Nat} {Made : Bool → TM (Nat × List Nat)} {g g' : Gen TM} {E0 E1 J : Nat} {b0 b1 bt : Blob}
  {t0 t1 : Jmp} {W : List (Nat × Bool × Nat)}

/-- The proxies after the threading are, as keys, those before. -/
theorem SectOut.cond_key (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hM : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e) (k : Nat) :
    (∃ e, HoonMap.get g'.cond k = some e ∧ ∃ e0, HoonMap.get g.cond k = some e0 ∧ e.2 = e0.2 ∧
        (e = e0 ∨ (g.re ≤ e.1 ∧ e.1 < g'.re))) ∨
      (HoonMap.get g'.cond k = none ∧ HoonMap.get g.cond k = none) := by
  by_cases hk : ∀ y d tag, HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = true
  · rw [SO.cond_out k hk]
    cases e : HoonMap.get g.cond k with
    | none => exact Or.inr ⟨rfl, rfl⟩
    | some v => exact Or.inl ⟨v, rfl, v, rfl, rfl, Or.inl rfl⟩
  · have hk' : ∃ y d tag, HoonMap.get (Made y) k = some (d, tag) ∧ tag.any (· == rid) = false := by
      apply Classical.byContradiction
      intro hn
      apply hk
      intro y d tag h
      cases ha : tag.any (· == rid) with
      | true => rfl
      | false => exact absurd ⟨y, d, tag, h, ha⟩ hn
    obtain ⟨y, d, tag, hm, ht⟩ := hk'
    obtain ⟨t, y', hW, hc⟩ := SO.cond_in y k d tag hm ht
    obtain ⟨h1, h2, _⟩ := SO.w _ hW
    exact Or.inl ⟨(t, tag), hc, (d, tag), hM y k _ hm, rfl, Or.inr ⟨h1, h2⟩⟩

/-- A register that is no proxy before the threading is none after. -/
theorem SectOut.cond_none (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hM : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e) {k : Nat}
    (h : HoonMap.get g.cond k = none) : HoonMap.get g'.cond k = none := by
  rcases SO.cond_key hM k with ⟨e, _, e0, h0, _⟩ | ⟨h', _⟩
  · rw [h] at h0; cases h0
  · exact h'

/-- A block other than the three is as before. -/
theorem SectOut.raw_other (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W) {x : Nat} (h0 : x ≠ E0)
    (h1 : x ≠ E1) (hJ : x ≠ J) : HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  rw [SO.blocks, HoonMap.get_put, if_neg h1, HoonMap.get_put, if_neg h0, HoonMap.get_put, if_neg hJ]

/-- **The state after the threading is well formed**: the two ends hop to the join in the state before, the join
is another block than the ends, and the proxies that the branches made are proxies of the state before. -/
theorem SectOut.ok {sf : TM SoftCall} (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hok : StOK (⟨g, sf⟩ : GenSf TM)) (hb0 : HoonMap.get g.blocks E0 = some b0) (hf0 : b0.fin = Termin.hop t0)
    (hb1 : HoonMap.get g.blocks E1 = some b1) (hf1 : b1.fin = Termin.hop t1)
    (hbt : HoonMap.get g.blocks J = some bt) (ht0 : t0.there = J) (ht1 : t1.there = J)
    (h01 : E1 ≠ E0) (hJ0 : E0 ≠ J) (hJ1 : E1 ≠ J)
    (hM : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e) :
    StOK (⟨g', sf⟩ : GenSf TM) := by
  have hre : g.re ≤ g'.re := by rw [SO.re]; omega
  have hWd : ∀ e ∈ W, e.1 < g.re := fun e he => by
    obtain ⟨_, _, k, tag, hm, _⟩ := SO.w e he
    exact (hok.cond k _ (hM _ k _ hm)).2
  have hargs : ∀ (y : Bool) (r : Nat), r ∈ (W.map (wArg y)).filterMap id → r < g.re := by
    intro y r hr
    obtain ⟨a, ha, har⟩ := List.mem_filterMap.1 hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    unfold wArg at har
    split at har
    · cases har; exact hWd e he
    · cases har
  have get' : ∀ x b, HoonMap.get g'.blocks x = some b →
      (x = E1 ∧ b = { b1 with fin := Termin.hop ⟨W.map (wArg false) ++ t1.args, J⟩ }) ∨
      (x = E0 ∧ b = { b0 with fin := Termin.hop ⟨W.map (wArg true) ++ t0.args, J⟩ }) ∨
      (x = J ∧ b = { bt with par := W.map (·.2.2) ++ bt.par }) ∨ HoonMap.get g.blocks x = some b := by
    intro x b hb
    rw [SO.blocks, HoonMap.get_put] at hb
    split at hb
    · exact Or.inl ⟨by assumption, (Option.some.inj hb).symm⟩
    · rw [HoonMap.get_put] at hb
      split at hb
      · exact Or.inr (Or.inl ⟨by assumption, (Option.some.inj hb).symm⟩)
      · rw [HoonMap.get_put] at hb
        split at hb
        · exact Or.inr (Or.inr (Or.inl ⟨by assumption, (Option.some.inj hb).symm⟩))
        · exact Or.inr (Or.inr (Or.inr hb))
  obtain ⟨rank, hrank⟩ := hok.acyc
  have hrank : ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o := hrank
  have hlab : ∀ o b, HoonMap.get g.blocks o = some b → o < g.bo ∧ ∀ t ∈ finTargets b.fin, t < g.bo := hok.lab
  have hdefs : ∀ o b, HoonMap.get g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < g.re := hok.defs
  have hcond : ∀ k e, HoonMap.get g.cond k = some e → k < g.re ∧ e.1 < g.re := hok.cond
  have huses : ∀ o b, HoonMap.get g.blocks o = some b →
      ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < g.re := hok.uses
  have hWlt : ∀ r ∈ W.map (·.2.2), r < g'.re := fun r hr => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    exact (SO.w e he).2.1
  have hJlt : J < g.bo := (hlab J bt hbt).1
  refine ⟨by show g'.drop = false; rw [SO.drop]; exact hok.nodrop, ?_, ⟨rank, ?_⟩, ?_, ?_, ?_⟩
  · -- labels
    intro x b hb
    show x < g'.bo ∧ ∀ t ∈ finTargets b.fin, t < g'.bo
    rw [SO.bo]
    rcases get' x b hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · exact ⟨(hlab _ _ hb1).1, fun t ht => by simp [finTargets] at ht; omega⟩
    · exact ⟨(hlab _ _ hb0).1, fun t ht => by simp [finTargets] at ht; omega⟩
    · exact ⟨hJlt, (hlab _ _ hbt).2⟩
    · exact hlab x b h
  · -- no cycle
    intro x b hb t ht
    rcases get' x b hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · simp [finTargets] at ht
      rw [ht, ← ht1]
      exact hrank _ _ hb1 _ (by rw [hf1]; simp [finTargets])
    · simp [finTargets] at ht
      rw [ht, ← ht0]
      exact hrank _ _ hb0 _ (by rw [hf0]; simp [finTargets])
    · exact hrank _ _ hbt t ht
    · exact hrank x b h t ht
  · -- definitions
    intro x b hb r hr
    show r < g'.re
    rcases get' x b hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · have := hdefs _ _ hb1 r hr; omega
    · have := hdefs _ _ hb0 r hr; omega
    · rcases List.mem_append.1 hr with hr | hr
      · rcases List.mem_append.1 hr with hr | hr
        · exact hWlt r hr
        · have := hdefs _ _ hbt r (List.mem_append_left _ hr); omega
      · have hr' : r ∈ (W.map (·.2.2) ++ bt.par) ++ bt.body.filterMap Opt.aliasDst := hr
        rcases List.mem_append.1 hr' with hr' | hr'
        · rcases List.mem_append.1 hr' with hr' | hr'
          · exact hWlt r hr'
          · have := hdefs _ _ hbt r (List.mem_append_left _ hr'); omega
        · have := hdefs _ _ hbt r (List.mem_append_right _ (List.mem_append_right _ hr')); omega
    · have := hdefs x b h r hr; omega
  · -- proxies
    intro k e hk
    show k < g'.re ∧ e.1 < g'.re
    rcases SO.cond_key hM k with ⟨e', he', e0, h0, _, h | h⟩ | ⟨h', _⟩
    · rw [hk] at he'; cases he'
      have := hcond k e0 h0
      rw [h]; omega
    · rw [hk] at he'; cases he'
      have := hcond k e0 h0
      omega
    · rw [hk] at h'; cases h'
  · -- uses
    intro x b hb r hr
    show r < g'.re
    rcases get' x b hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · rcases List.mem_append.1 hr with hr | hr
      · have := huses _ _ hb1 r (List.mem_append_left _ hr); omega
      · simp only [Opt.finRegs, Opt.jmpRegs, List.filterMap_append, List.mem_append] at hr
        rcases hr with hr | hr
        · have := hargs false r hr; omega
        · have := huses _ _ hb1 r (List.mem_append_right _ (by
            rw [hf1]; simpa [Opt.finRegs, Opt.jmpRegs] using hr))
          omega
    · rcases List.mem_append.1 hr with hr | hr
      · have := huses _ _ hb0 r (List.mem_append_left _ hr); omega
      · simp only [Opt.finRegs, Opt.jmpRegs, List.filterMap_append, List.mem_append] at hr
        rcases hr with hr | hr
        · have := hargs true r hr; omega
        · have := huses _ _ hb0 r (List.mem_append_right _ (by
            rw [hf0]; simpa [Opt.finRegs, Opt.jmpRegs] using hr))
          omega
    · have := huses _ _ hbt r hr; omega
    · have := huses x b h r hr; omega

/-- **A block that names no proxy of the branches has its open code after the threading**, when it is none of the
three blocks. -/
theorem SectOut.unp_other (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W) {x : Nat} (h0 : x ≠ E0)
    (h1 : x ≠ E1) (hJ : x ≠ J)
    (hx : ∀ b, HoonMap.get g.blocks x = some b → ∀ r ∈ blobRegs b, ∀ y e, HoonMap.get (Made y) r ≠ some e) :
    HoonMap.get (unpM g') x = HoonMap.get (unpM g) x := by
  rw [get_unpM, get_unpM, SO.raw_other h0 h1 hJ]
  cases hb : HoonMap.get g.blocks x with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.some.injEq]
    have hu : ∀ r ∈ blobRegs b, unproxy g'.cond r = unproxy g.cond r := fun r hr =>
      unproxy_congr (SO.cond_out r (fun y d tag hm => absurd hm (hx b hb r hr y _)))
    exact renBlob_congr _ _ b (fun r hr => hu r (List.mem_append_left _ hr))
      (fun p hp r hr => hu r (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hr⟩))))
      (fun r hr => hu r (List.mem_append_right _ (List.mem_append_right _ hr)))

end sectout

/-! ## 3. `+sect` step by step -/

/-- **`+sect` in a state that emits code**: the blocks `yes` and `nuh` with their tags (`sixMid`), then the
threading, and the need of the two branches. -/
theorem sect_steps (nex0 nex1 : NextL LS) (o0e o1e rid : Nat) (region : List Nat) (cB cW : TM (Nat × List Nat))
    (s s' : GenSf TM) (res : Lazy LS × Nat × Nat)
    (h : liftS (sect nex0 nex1 o0e o1e (rid :: region) cB cW) s = some (res, s')) (hd : s.g.drop = false) :
    nex0.th.args = [] ∧ nex1.th.args = [] ∧
    res = (mk Sure.bunt [((s.g.bo, nex0.laz), (s.g.bo + 1, nex1.laz))] [], s.g.bo, s.g.bo + 1) ∧
    s'.soft = s.soft ∧
    sectThread rid o0e o1e cB cW (sixMid s nex0.th nex1.th (rid :: region)).g = some ((), s'.g) := by
  simp only [sect] at h
  rw [liftS_bind] at h
  obtain ⟨o0b, sa, e1, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨o1b, sb, e2, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨u3, sc, e3, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨u4, sd, e4, h⟩ := bind_some h
  obtain ⟨rfl, rfl, rfl⟩ := MidSteps.eval ⟨sa, sb, sc, e1, e2, e3, e4⟩ hd
  rw [liftS_bind] at h
  obtain ⟨gg, se, e5, h⟩ := bind_some h
  have e5' : some ((sixMid s nex0.th nex1.th (rid :: region)).g, sixMid s nex0.th nex1.th (rid :: region)) =
      some (gg, se) := e5
  cases e5'
  rw [if_neg (by rw [show (sixMid s nex0.th nex1.th (rid :: region)).g.drop = s.g.drop from rfl, hd]; simp)] at h
  rw [liftS_bind] at h
  obtain ⟨u6, sf, e6, h⟩ := bind_some h
  obtain ⟨gf, e6', rfl⟩ := liftS_some e6
  by_cases ha0 : nex0.th.args ≠ []
  · rw [if_pos ha0] at h; simp [liftS] at h
  rw [if_neg ha0] at h
  by_cases ha1 : nex1.th.args ≠ []
  · rw [if_pos ha1] at h; simp [liftS] at h
  rw [if_neg ha1] at h
  have h' : some ((mk Sure.bunt [((s.g.bo, nex0.laz), (s.g.bo + 1, nex1.laz))] [], s.g.bo, s.g.bo + 1),
      (⟨gf, (sixMid s nex0.th nex1.th (rid :: region)).soft⟩ : GenSf TM)) = some (res, s') := h
  cases h'
  exact ⟨Classical.not_not.1 ha0, Classical.not_not.1 ha1, rfl, rfl, e6'⟩

/-! ## 4. Runs: the store above `re-gen`, and the block that branches on the test -/

/-- **A run does not read the store from `re-gen` on**: in two worlds whose stores agree below it, the run from a
block of the state is the same. -/
theorem Run_agree {s : GenSf TM} (hsf : softFree s = true) (hok : StOK s) (w w' : World σ) (hO : w'.O = w.O)
    (hst : w'.st = w.st) (htr : w'.trace = w.trace) (hfr : w'.frames = w.frames)
    (hA : Agree s.g.re w.store w'.store) (t : Jmp) (ht : t.there < s.g.bo)
    (ha : ∀ r ∈ t.args.filterMap id, r < s.g.re) (rq : List Req) : Run w' s t rq = Run w s t rq := by
  rw [Run_softFree _ _ _ _ hsf, Run_softFree _ _ _ _ hsf, hO, hst, htr, hfr]
  congr 1
  symm
  exact runFrom_prep (Stable.true s.g.re) (fun x => x < s.g.bo) (fun _ => [])
    (fun o _ => by cases HoonMap.get (unpM s.g) o <;> rfl)
    (fun o b ho hb => ⟨unpM_regs hok hb, fun j hj => unpM_closed hok o b ho hb j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)⟩)
    (fun o _ st tr a a' hA' _ => entryRel_same w.O (A 0) st tr rfl hA')
    w.st w.store w'.store w.trace t ht ha hA trivial

/-- The requests at an emitted block that the request of `rc` and the requests `S` are at, the others `E` and
those of the other frames at old blocks. -/
theorem filter_brn_self {s : GenSf TM} (rc : Nat) (c : Noun) (w : World σ) (S E : List Req)
    (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    ((⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: (S.map (atO s.g.bo) ++ E)) ++ w.frames).filter
        (·.o == s.g.bo) = ⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: S.map (atO s.g.bo) := by
  have zE : E.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hE q hq))
  have zF : w.frames.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hF q hq))
  rw [List.cons_append, filter_at_cons]
  simp only [List.filter_append, filter_atO_self, zE, zF, List.append_nil]

/-- After the requests at the block of the branch, `rc` holds what its request gave. -/
theorem fills_brn_read {m m2 : Regs} {o rc : Nat} {c : Noun} {S : List Req}
    (hS : ∀ q ∈ S, rc ∉ flattenNeed q.sur.ned)
    (h : fills m (⟨o, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: S.map (atO o)) = some m2) : read rc m2 = some c := by
  rw [fills_cons, fillReq_this] at h
  simp only [Option.bind_some] at h
  have hg : HoonMap.get m2 rc = some (some c) := by
    rw [fills_get _ _ _ h rc (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq; exact hS q' hq'), HoonMap.get_put, if_pos rfl]
  unfold read; rw [hg]

/-- **The block that branches on the test** (`[~ ~ %brn rc yes nuh]`, Hoon line 4275), emitted in the state `s`,
`rc` no proxy.  Its requests are that `rc` holds `c`, and `S`.  When `c` is `0` or `1`, the run from it is the run
of `s` from the block `t` of that side (a block without parameters), `rc` holding `c`, the requests `S` honoured
at `t`. -/
theorem Run_brn_at {s : GenSf TM} (hsf : softFree s = true) (hok : StOK s) (rc y n : Nat)
    (hrc : HoonMap.get s.g.cond rc = none) (c : Noun) (t : Nat) (hc : (c = A 0 ∧ t = y) ∨ (c = A 1 ∧ t = n))
    (b : Blob) (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (S E : List Req) (hS : ∀ q ∈ S, rc ∉ flattenNeed q.sur.ned)
    (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    Run w (emitS s ⟨[], [], Termin.brn rc (jmp0 y) (jmp0 n)⟩) (jmp0 s.g.bo)
        (⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: (S.map (atO s.g.bo) ++ E)) =
      Run (w.holding rc c) s (jmp0 t) (S.map (atO t) ++ E) := by
  have ht : t < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have atSelf := filter_brn_self rc c w S E hE hF
  have hblk : HoonMap.get (unpM (emitS s ⟨[], [], Termin.brn rc (jmp0 y) (jmp0 n)⟩).g) s.g.bo =
      some ⟨[], [], Termin.brn rc ⟨[], y⟩ ⟨[], n⟩⟩ := by
    rw [get_unpM_emitS, if_pos rfl]
    simp [renBlob, renFin, renJmp, jmp0, unproxy_fix hrc]
  refine Run_via hsf (by rw [softFree_emitS]; exact hsf) hok
    (fun o ho => by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt ho)]) s.g.bo t
    (Termin.brn rc ⟨[], y⟩ ⟨[], n⟩) b hblk hb hpar (w.holding rc c) w rfl rfl rfl _ _ ?_ ?_ ?_
  · -- the branch reads `c`
    intro m2 hm2
    rw [atSelf] at hm2
    have hr := fills_brn_read hS hm2
    show finStep w.O (A 0) (Termin.brn rc ⟨[], y⟩ ⟨[], n⟩) w.st m2 w.trace = _
    simp only [finStep, hr, Option.bind_some]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl]; rfl
    · rw [if_neg (by decide), if_pos rfl]; rfl
  · -- the requests at the block, then at the target
    rw [atSelf]
    have e1 : ((⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: (S.map (atO s.g.bo) ++ E)) ++ w.frames).filter
        (·.o == t) = E.filter (·.o == t) ++ w.frames.filter (·.o == t) := by
      rw [List.cons_append, filter_cons_ne (by show s.g.bo ≠ t; omega)]
      simp only [List.filter_append, filter_atO_ne (Nat.ne_of_gt ht), List.nil_append]
    have e2 : ((S.map (atO t) ++ E) ++ (w.holding rc c).frames).filter (·.o == t) =
        S.map (atO t) ++ (E.filter (·.o == t) ++ w.frames.filter (·.o == t)) := by
      simp only [List.filter_append, filter_atO_self, List.append_assoc]
      rfl
    rw [e1, e2, List.cons_append, fills_cons, fillReq_this]
    simp only [Option.bind_some, fills_append, fills_atO]
    rfl
  · intro x hx hxt m
    rw [List.cons_append, filter_cons_ne (by show s.g.bo ≠ x; omega)]
    simp only [List.filter_append, filter_atO_ne (Nat.ne_of_gt hx), filter_atO_ne (Ne.symm hxt)]
    rfl

/-- **The block that branches on the test, the test neither `0` nor `1`**: the run crashes with the trace it
started with. -/
theorem Run_brn_crash {s : GenSf TM} (hsf : softFree s = true) (rc y n : Nat)
    (hrc : HoonMap.get s.g.cond rc = none) (c : Noun) (h0 : c ≠ A 0) (h1 : c ≠ A 1)
    (w : World σ) (S E : List Req) (hS : ∀ q ∈ S, rc ∉ flattenNeed q.sur.ned)
    (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    Run w (emitS s ⟨[], [], Termin.brn rc (jmp0 y) (jmp0 n)⟩) (jmp0 s.g.bo)
        (⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: (S.map (atO s.g.bo) ++ E)) = some (Tone.two w.trace) := by
  have atSelf := filter_brn_self rc c w S E hE hF
  have hblk : HoonMap.get (unpM (emitS s ⟨[], [], Termin.brn rc (jmp0 y) (jmp0 n)⟩).g) s.g.bo =
      some ⟨[], [], Termin.brn rc ⟨[], y⟩ ⟨[], n⟩⟩ := by
    rw [get_unpM_emitS, if_pos rfl]
    simp [renBlob, renFin, renJmp, jmp0, unproxy_fix hrc]
  rw [show jmp0 s.g.bo = (⟨[], s.g.bo⟩ : Jmp) from rfl,
    Run_block (by rw [softFree_emitS]; exact hsf) w s.g.bo _ _ hblk, atSelf, blockStep_nopar _ _ _ rfl]
  unfold blockRest
  cases hf : fills w.store (⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ :: S.map (atO s.g.bo)) with
  | none =>
    unfold fills at hf
    rw [hf]; rfl
  | some m2 =>
    have hr := fills_brn_read hS hf
    unfold fills at hf
    rw [hf]
    simp [runOps, finStep, hr, h0, h1, runCont]

end Formalization.SkaModel.RunSpec
