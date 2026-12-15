import lemmas.Run.RunForkLaw

/-! # The open code after `+fork` (track RN1, 2026-12-11)

`lemmas/Run/RunForkLaw.lean` gives what `+fork` leaves on the raw state: the blocks are the links applied to the
blocks after `+fork-sure` (`Spun`).  This file reads that in the open code (`unpM`: every proxy read as its
definition) from a well-formed state and goal.

1. Links under a renaming: `mapVals_applyLinks`.
2. `unpM_spun`: the open code after the spin is the links, each branching on `rc`, applied to the open code after
   `+fork-sure`.
3. `ForkedL`, `forkL_forked`: `+fork` (the model's `forkL`) from a well-formed state and goal.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Links under a renaming -/

theorem applyLink_none {bl : TM Blob} {d : LinkD} (h : HoonMap.get bl d.ob = none) : applyLink bl d = bl := by
  unfold applyLink; rw [h]

/-- A renaming that fixes the registers of the needs of a link goes through the link; the register branched on is
renamed. -/
theorem mapVals_applyLink (u : Nat → Nat) (bl : TM Blob) (d : LinkD)
    (h : ∀ x, x ∈ flattenNeed d.ned ∨ x ∈ flattenNeed d.n0 ∨ x ∈ flattenNeed d.n1 → u x = x) :
    mapVals (renBlob u) (applyLink bl d) = applyLink (mapVals (renBlob u) bl) { d with p := u d.p } := by
  have eG : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  cases hb : HoonMap.get bl d.ob with
  | none =>
    rw [applyLink_none hb, applyLink_none (by rw [get_mapVals, hb]; rfl)]
  | some b =>
    have hb' : HoonMap.get (mapVals (renBlob u) bl) ({ d with p := u d.p } : LinkD).ob = some (renBlob u b) := by
      show HoonMap.get (mapVals (renBlob u) bl) d.ob = _
      rw [get_mapVals, hb]; rfl
    apply TreapMap.ext
    intro x
    rw [eG, eG]
    rw [get_mapVals, get_applyLink hb, get_applyLink hb']
    dsimp only
    by_cases h1 : x = d.ob
    · subst h1; simp [renBlob, renFin, renJmp]
    by_cases h2 : x = d.oi2
    · subst h2; simp [h1, renBlob]
    by_cases h3 : x = d.oi1
    · subst h3; simp [h1, h2, renBlob, renFin, renJmp]
    by_cases h4 : x = d.k1
    · subst h4
      simp only [h1, h2, h3, if_false, if_true, Option.map_some]
      rw [renBlob_copy u _ _ (fun y hy => h y (Or.inr (Or.inr hy)))]
    by_cases h5 : x = d.k0
    · subst h5
      simp only [h1, h2, h3, h4, if_false, if_true, Option.map_some]
      rw [renBlob_copy u _ _ (fun y hy => h y (Or.inr (Or.inl hy)))]
    by_cases h6 : x = d.barg
    · subst h6
      simp only [h1, h2, h3, h4, h5, if_false, if_true, Option.map_some]
      rw [renBlob_joinB u _ _ (fun y hy => h y (Or.inl hy))]
    simp only [h1, h2, h3, h4, h5, h6, if_false]
    rw [get_mapVals]

theorem mapVals_applyLinks (u : Nat → Nat) : ∀ (L : List LinkD) (bl : TM Blob),
    (∀ d ∈ L, ∀ x, x ∈ flattenNeed d.ned ∨ x ∈ flattenNeed d.n0 ∨ x ∈ flattenNeed d.n1 → u x = x) →
    mapVals (renBlob u) (applyLinks bl L) =
      applyLinks (mapVals (renBlob u) bl) (L.map fun d => { d with p := u d.p })
  | [], _, _ => rfl
  | d :: L, bl, h => by
    rw [applyLinks_cons, List.map_cons, applyLinks_cons, ← mapVals_applyLink u bl d (h d (by simp))]
    exact mapVals_applyLinks u L _ (fun d' hd' => h d' (by simp [hd']))

theorem fresh_mapVals (u : Nat → Nat) {bl : TM Blob} {x : Nat} (h : Fresh bl x) :
    Fresh (mapVals (renBlob u) bl) x := by
  refine ⟨by rw [get_mapVals, h.1]; rfl, fun o b hb => ?_⟩
  rw [get_mapVals] at hb
  cases e : HoonMap.get bl o with
  | none => rw [e] at hb; cases hb
  | some b0 =>
    rw [e] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    simp only [renBlob, finTargets_renFin]
    exact h.2 o b0 e

/-- Valid links are valid under a renaming that fixes the registers of their needs. -/
theorem valid_mapVals (u : Nat → Nat) : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L →
    (∀ d ∈ L, ∀ x, x ∈ flattenNeed d.ned ∨ x ∈ flattenNeed d.n0 ∨ x ∈ flattenNeed d.n1 → u x = x) →
    Valid (mapVals (renBlob u) bl) (L.map fun d => { d with p := u d.p })
  | [], _, _, _ => trivial
  | d :: L, bl, hV, h => by
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    refine ⟨⟨body.map (renPole u), renFin u fin, ?_⟩, fun x hx => fresh_mapVals u (hF x hx), ?_⟩
    · show HoonMap.get (mapVals (renBlob u) bl) d.ob = _
      rw [get_mapVals, hob]; rfl
    · rw [← mapVals_applyLink u bl d (h d (by simp))]
      exact valid_mapVals u L _ hV' (fun d' hd' => h d' (by simp [hd']))

/-! ## 2. The open code after the spin -/

/-- The new registers of the links of a list in which none is named twice: a register is of one link. -/
theorem fresh_inj : ∀ {L : List LinkD}, (L.flatMap LinkD.fresh).Nodup → ∀ {d d' : LinkD}, d ∈ L → d' ∈ L →
    ∀ {x : Nat}, x ∈ d.fresh → x ∈ d'.fresh → d = d'
  | [], _, _, _, hd, _, _, _, _ => by cases hd
  | e :: L, h, d, d', hd, hd', x, hx, hx' => by
    rw [List.flatMap_cons] at h
    obtain ⟨_, h2, h3⟩ := List.nodup_append.1 h
    rcases List.mem_cons.1 hd with e1 | hdL
    · rcases List.mem_cons.1 hd' with e2 | hdL'
      · rw [e1, e2]
      · subst e1; exact absurd rfl (h3 x hx x (List.mem_flatMap.2 ⟨d', hdL', hx'⟩))
    · rcases List.mem_cons.1 hd' with e2 | hdL'
      · subst e2; exact absurd rfl (h3 x hx' x (List.mem_flatMap.2 ⟨d, hdL, hx⟩))
      · exact fresh_inj h2 hdL hdL' hx hx'

theorem fresh_nodup : ∀ {L : List LinkD}, (L.flatMap LinkD.fresh).Nodup → ∀ {d : LinkD}, d ∈ L → d.fresh.Nodup
  | [], _, _, hd => by cases hd
  | e :: L, h, d, hd => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2, _⟩ := List.nodup_append.1 h
    rcases List.mem_cons.1 hd with e1 | hdL
    · rw [e1]; exact h1
    · exact fresh_nodup h2 hdL

/-- A register of a kid's need is no proxy after the spin. -/
theorem Spun.cond_none {rc B : Nat} {gm gF : Gen TM} {L : List LinkD} (hS : Spun rc B gm gF L)
    (hcond : ∀ k e, HoonMap.get gm.cond k = some e → k < gm.re) {d : LinkD} (hd : d ∈ L) {x : Nat}
    (hx : x ∈ flattenNeed d.n0 ++ flattenNeed d.n1) : HoonMap.get gF.cond x = none := by
  have hxf : x ∈ d.fresh := List.mem_cons_of_mem _ hx
  cases e : HoonMap.get gF.cond x with
  | none => rfl
  | some v =>
    exfalso
    rcases hS.cond_new x v e with h | ⟨d', hd', hp, _⟩
    · have := hcond x v h; have := (hS.regs d hd x hxf).1; omega
    · have e' := fresh_inj hS.nodup hd hd' hxf (by rw [← hp]; exact List.mem_cons_self ..)
      subst e'
      have nd := fresh_nodup hS.nodup hd
      rw [show d.fresh = d.p :: (flattenNeed d.n0 ++ flattenNeed d.n1) from rfl, hp] at nd
      exact (List.nodup_cons.1 nd).1 hx

/-- **The open code after the spin of `+fork`** is the links, each branching on `rc`, applied to the open code
before it, on which they are valid: a new proxy is read as `rc`; the blocks before name registers below `re-gen`
of the state before, no proxy is at or above it, and the registers of the needs of the entries are below it and no
proxies. -/
theorem unpM_spun {rc B : Nat} {gm gF : Gen TM} {L : List LinkD} (hS : Spun rc B gm gF L)
    (hreg : ∀ o b, HoonMap.get gm.blocks o = some b → RegsBelow gm.re b)
    (hcond : ∀ k e, HoonMap.get gm.cond k = some e → k < gm.re)
    (hned : ∀ d ∈ L, ∀ x ∈ flattenNeed d.ned, x < gm.re ∧ HoonMap.get gm.cond x = none) :
    unpM gF = applyLinks (unpM gm) (L.map fun d => { d with p := rc }) ∧
      Valid (unpM gm) (L.map fun d => { d with p := rc }) := by
  have hfixF : ∀ d ∈ L, ∀ x, x ∈ flattenNeed d.ned ∨ x ∈ flattenNeed d.n0 ∨ x ∈ flattenNeed d.n1 →
      unproxy gF.cond x = x := by
    intro d hd x hx
    apply unproxy_fix
    rcases hx with hx | hx
    · rw [hS.cond_old x (hned d hd x hx).1]; exact (hned d hd x hx).2
    · exact hS.cond_none hcond hd (List.mem_append.2 hx)
  have eG : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  have hbl : mapVals (renBlob (unproxy gF.cond)) gm.blocks = unpM gm := by
    unfold unpM
    apply TreapMap.ext
    intro x
    rw [eG, eG]
    rw [get_mapVals, get_mapVals]
    cases e : HoonMap.get gm.blocks x with
    | none => rfl
    | some b =>
      have R := hreg x b e
      show some _ = some _
      rw [renBlob_congr _ _ b (fun y hy => unproxy_congr (hS.cond_old y (R.par y hy)))
        (fun p hp y hy => unproxy_congr (hS.cond_old y (R.body p hp y hy)))
        (fun y hy => unproxy_congr (hS.cond_old y (R.fin y hy)))]
  have hL : (L.map fun d => ({ d with p := unproxy gF.cond d.p } : LinkD)) = L.map fun d => { d with p := rc } := by
    apply List.map_congr_left
    intro d hd
    obtain ⟨t, ht⟩ := hS.cond_p d hd
    have e : unproxy gF.cond d.p = rc := by unfold unproxy; rw [ht]
    show ({ d with p := unproxy gF.cond d.p } : LinkD) = { d with p := rc }
    rw [e]
  have hV := valid_mapVals _ L gm.blocks hS.valid hfixF
  rw [hbl, hL] at hV
  refine ⟨?_, hV⟩
  rw [← hbl, ← hL, ← mapVals_applyLinks _ L _ hfixF, ← hS.blocks]
  rfl

/-! ## 3. `+fork` from a well-formed state and goal -/

/-- What `+fork` on the register `re-gen` of `s` leaves, for the goal `[%next laz th]`: `gF` is the state after,
`l0` and `l1` the two needs.  `gm` is the state after `+fork-sure` (the two copies `n0` at `bo-gen` and `n1` at
`bo-gen + 1`, the join at `bo-gen + 2`), and from it the spin leaves the links `L`.  `id-gen` stays. -/
structure ForkedL (s : GenSf TM) (gF : Gen TM) (laz : Lazy LS) (th : Jmp) (l0 l1 : Lazy LS) (n0 n1 : Need)
    (gm : Gen TM) (L : List LinkD) : Prop where
  sure0 : l0.sure = ⟨n0, laz.sure.lok⟩
  sure1 : l1.sure = ⟨n1, laz.sure.lok⟩
  forked : Forked s ⟨gm, s.soft, s.sofp⟩ laz th s.g.bo (s.g.bo + 1) ⟨n0, laz.sure.lok⟩ ⟨n1, laz.sure.lok⟩
  re_lt : s.g.re + 1 ≤ gm.re
  above : ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → s.g.re + 1 ≤ x
  spun : Spun s.g.re s.g.bo gm gF L
  ents : ∀ v, Ents v (entries v laz) (entries v l0) (entries v l1) L
  id_eq : gF.id = s.g.id
  /-- each copy holds a block once in every list of forks and of bonds (`forkLoop_tidy`) -/
  keys : KeysOK l0 ∧ KeysOK l1

/-- **`+fork` from a well-formed state and goal**, on the register `re-gen` (the model takes it by `+re` just
before). -/
theorem forkL_forked {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {g0 g1 : NextL LS} {gF : Gen TM} (hok : StOK s)
    (hG : GoalN s laz th)
    (h : forkL ⟨laz, th⟩ s.g.re { s.g with re := s.g.re + 1 } = some ((g0, g1), gF)) :
    ∃ l0 l1 n0 n1 gm L, g0 = ⟨l0, jmp0 s.g.bo⟩ ∧ g1 = ⟨l1, jmp0 (s.g.bo + 1)⟩ ∧
      ForkedL s gF laz th l0 l1 n0 n1 gm L := by
  unfold forkL at h
  obtain ⟨o0, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
  obtain ⟨o1, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
  rw [if_neg (by simp [hG.th_args])] at h
  obtain ⟨⟨l0, l1⟩, g', e, h⟩ := bindC_some h
  have h' : some (((⟨l0, jmp0 s.g.bo⟩ : NextL LS), (⟨l1, jmp0 (s.g.bo + 1)⟩ : NextL LS)), g') =
      some ((g0, g1), gF) := h
  cases h'
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨n0, n1, gm, L, hs0, hs1, hF, hS, hE⟩ := forkLoop_spun s.g.re s.g.bo laz th.there s.g.bo (s.g.bo + 1) _ _
    l0 l1 e hok.nodrop (by show s.g.bo ≤ s.g.bo + 1 + 1; omega)
    (fun o b hb => ⟨by have := (hok.lab o b hb).1; show o < s.g.bo + 1 + 1; omega,
      fun t ht => by have := (hok.lab o b hb).2 t ht; show t < s.g.bo + 1 + 1; omega⟩)
    (by show th.there < s.g.bo + 1 + 1; omega) (by show s.g.bo < s.g.bo + 1 + 1; omega)
    (by show s.g.bo + 1 < s.g.bo + 1 + 1; omega) (fun q hq => unpM_lt hok (hG.ent q hq))
  have hfr : ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → s.g.re + 1 ≤ x ∧ x < gm.re := hF.fresh
  have hre : s.g.re + 1 ≤ gm.re := hF.re_le
  have hT := forkLoop_tidy _ _ _ _ _ _ _ _ _ e
  refine ⟨l0, l1, n0, n1, gm, L, rfl, rfl, hs0, hs1, ?_, hre, fun x hx => (hfr x hx).1, hS, hE,
    by rw [hS.id_eq, hF.eq], hT.2.1, hT.2.2.1⟩
  refine forked_of (sF := ⟨gm, s.soft, s.sofp⟩) hok hG (by show gm.drop = false; rw [hF.eq]; exact hok.nodrop)
    (by show gm.bo = s.g.bo + 3; rw [hF.eq]) (by show gm.cond = s.g.cond; rw [hF.eq])
    (by show gm.tags = s.g.tags; rw [hF.eq]) (by show gm.blocks = _; rw [hF.eq]; rfl)
    (by show s.g.re ≤ gm.re; omega) hF.sh0 hF.sh1 hF.nd0 hF.nd1 hF.apart
    (fun x hx => ⟨by have := (hfr x hx).1; omega, (hfr x hx).2⟩)

/-- The registers of the need of a link are registers of the goal's need. -/
theorem ForkedL.ned_regs {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need}
    {gm : Gen TM} {L : List LinkD} (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) :
    ∀ x ∈ flattenNeed d.ned, x ∈ lazyRegs laz := by
  intro x hx
  have hm : (⟨d.ob, ⟨d.ned, d.lok⟩, A 0⟩ : Req) ∈ entries (A 0) laz :=
    ((F.ents (A 0)).old.mem_iff).2 (List.mem_map.2 ⟨d, hd, rfl⟩)
  exact mem_lazyRegs.2 (Or.inr ⟨_, hm, hx⟩)

/-- **The open code after `+fork`**: the links, each branching on the register forked on, applied to the open code
after `+fork-sure`, on which they are valid. -/
theorem ForkedL.code {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need}
    {gm : Gen TM} {L : List LinkD} (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hG : GoalN s laz th) :
    unpM gF = applyLinks (unpM gm) (L.map fun d => { d with p := s.g.re }) ∧
      Valid (unpM gm) (L.map fun d => { d with p := s.g.re }) := by
  have hokm : StOK (⟨gm, s.soft, s.sofp⟩ : GenSf TM) := F.forked.ok
  have hre : s.g.re ≤ gm.re := F.forked.re_le
  have hco : gm.cond = s.g.cond := F.forked.cond
  refine unpM_spun F.spun (fun o b hb => ⟨fun p hp => hokm.defs o b hb p (List.mem_append_left _ hp),
    fun p hp x hx => hokm.uses o b hb x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hx⟩)),
    fun x hx => hokm.uses o b hb x (List.mem_append_right _ hx)⟩) (fun k e hk => (hokm.cond k e hk).1)
    (fun d hd x hx => ?_)
  have hx' := F.ned_regs hd x hx
  exact ⟨by have := hG.regs x hx'; omega, by rw [hco]; exact hG.ncond x hx'⟩

/-! ## 4. What the links keep of the code -/

/-- A label that is of no link has its block. -/
theorem get_applyLinks_other {x : Nat} : ∀ (L : List LinkD) (bl : TM Blob), (∀ d ∈ L, x ≠ d.ob ∧ x ∉ d.news) →
    HoonMap.get (applyLinks bl L) x = HoonMap.get bl x
  | [], _, _ => rfl
  | d :: L, bl, h => by
    rw [applyLinks_cons, get_applyLinks_other L _ (fun d' hd' => h d' (by simp [hd']))]
    obtain ⟨ho, hn⟩ := h d (by simp)
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n1, n2, n3, n4, n5⟩ := hn
    cases hb : HoonMap.get bl d.ob with
    | none => rw [applyLink_none hb]
    | some b => rw [get_applyLink hb, if_neg ho, if_neg n5, if_neg n4, if_neg n3, if_neg n2, if_neg n1]

theorem isSome_applyLinks {x : Nat} : ∀ (L : List LinkD) (bl : TM Blob), (HoonMap.get bl x).isSome = true →
    (HoonMap.get (applyLinks bl L) x).isSome = true
  | [], _, h => h
  | _ :: L, _, h => isSome_applyLinks L _ (isSome_applyLink h)

/-- The new blocks of every link are there after the links. -/
theorem isSome_news : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L → ∀ d ∈ L, ∀ x ∈ d.news,
    (HoonMap.get (applyLinks bl L) x).isSome = true
  | [], _, _, _, hd, _, _ => by cases hd
  | e :: L, bl, hV, d, hd, x, hx => by
    obtain ⟨⟨body, fin, hob⟩, _, hV'⟩ := hV
    rw [applyLinks_cons]
    rcases List.mem_cons.1 hd with e1 | hdL
    · subst e1
      apply isSome_applyLinks
      rw [get_applyLink hob]
      simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
      repeat' split
      all_goals first | rfl | omega
    · exact isSome_news L _ hV' d hdL x hx

/-- A property of blocks at their labels that the code before and the five new blocks of every link have, and
that goes from a block at `ob` to its body and end at `oi2`, holds of every block after the links. -/
theorem all_applyLinksX {B : Nat} (P : Nat → Blob → Prop) : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L →
    (∀ d ∈ L, d.Lab B ∧ P d.ob ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩ ∧
      P d.oi1 ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩ ∧
      P d.k1 ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩ ∧
      P d.k0 ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩ ∧
      P d.barg ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩ ∧
      ∀ body fin, P d.ob ⟨[], body, fin⟩ → P d.oi2 ⟨[], body, fin⟩) →
    (∀ o b, HoonMap.get bl o = some b → P o b) → ∀ o b, HoonMap.get (applyLinks bl L) o = some b → P o b
  | [], _, _, _, h => h
  | d :: L, bl, hV, hL, h => by
    obtain ⟨⟨body, fin, hob⟩, _, hV'⟩ := hV
    obtain ⟨hl, p1, p2, p3, p4, p5, p6⟩ := hL d (by simp)
    refine all_applyLinksX P L _ hV' (fun d' hd' => hL d' (by simp [hd'])) ?_
    intro o bo hbo
    rcases applyLink_cases hob hl hbo with ⟨_, _, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h o bo h3
    · exact p1
    · exact p6 body fin (h _ _ hob)
    · exact p2
    · exact p3
    · exact p4
    · exact p5

/-- A property of blocks that the code before and the five new blocks of every link have holds of every block
after the links (the block at `oi2` is the old block of `ob`). -/
theorem all_applyLinks {B : Nat} (P : Blob → Prop) (L : List LinkD) (bl : TM Blob) (hV : Valid bl L)
    (hL : ∀ d ∈ L, d.Lab B ∧ P ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩ ∧
      P ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩ ∧
      P ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩ ∧
      P ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩ ∧
      P ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩)
    (h : ∀ o b, HoonMap.get bl o = some b → P b) : ∀ o b, HoonMap.get (applyLinks bl L) o = some b → P b :=
  all_applyLinksX (B := B) (fun _ b => P b) L bl hV
    (fun d hd => ⟨(hL d hd).1, (hL d hd).2.1, (hL d hd).2.2.1, (hL d hd).2.2.2.1, (hL d hd).2.2.2.2.1,
      (hL d hd).2.2.2.2.2, fun _ _ h => h⟩) h

theorem ranked_applyLinks {B : Nat} : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L → (∀ d ∈ L, d.Lab B) →
    (∃ rank, Ranked bl rank) → ∃ rank, Ranked (applyLinks bl L) rank
  | [], _, _, _, h => h
  | d :: L, _, hV, hL, ⟨_, hr⟩ => by
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    exact ranked_applyLinks L _ hV' (fun d' hd' => hL d' (by simp [hd']))
      (ranked_applyLink hr hob (hL d (by simp)) hF)

/-- Every block before the links is there after them, with its parameters. -/
theorem par_applyLinks : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L → ∀ o b, HoonMap.get bl o = some b →
    ∃ b', HoonMap.get (applyLinks bl L) o = some b' ∧ b'.par = b.par
  | [], _, _, _, b, h => ⟨b, h, rfl⟩
  | d :: L, bl, hV, o, b, h => by
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    rw [applyLinks_cons]
    have step : ∃ b1, HoonMap.get (applyLink bl d) o = some b1 ∧ b1.par = b.par := by
      rw [get_applyLink hob]
      by_cases h1 : o = d.ob
      · rw [if_pos h1]
        rw [h1, hob] at h
        cases h
        exact ⟨_, rfl, rfl⟩
      have hn : o ∉ d.news := fun hx => by
        have := (hF o hx).1; rw [h] at this; cases this
      simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      obtain ⟨n1, n2, n3, n4, n5⟩ := hn
      rw [if_neg h1, if_neg n5, if_neg n4, if_neg n3, if_neg n2, if_neg n1]
      exact ⟨b, h, rfl⟩
    obtain ⟨b1, hb1, hp1⟩ := step
    obtain ⟨b', hb', hp'⟩ := par_applyLinks L _ hV' o b1 hb1
    exact ⟨b', hb', hp'.trans hp1⟩

theorem sublist_flatMap {α β : Type} {f g : α → List β} : ∀ (L : List α), (∀ a ∈ L, (f a).Sublist (g a)) →
    (L.flatMap f).Sublist (L.flatMap g)
  | [], _ => List.Sublist.refl _
  | a :: L, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Sublist.append (h a (by simp)) (sublist_flatMap L (fun b hb => h b (by simp [hb])))

/-! ## 5. The state after `+fork` -/

section forked

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

theorem ForkedL.lab (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) :
    d.Lab s.g.bo ∧ ∀ x ∈ d.news, s.g.bo + 3 ≤ x ∧ x < gF.bo := by
  have hb : gm.bo = s.g.bo + 3 := F.forked.bo
  obtain ⟨a, b⟩ := F.spun.lab d hd
  exact ⟨a, fun x hx => by have := b x hx; omega⟩

/-- The block of a link is the block of an entry of the goal's need. -/
theorem ForkedL.ob_ent (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) :
    ∃ q ∈ entries (A 0) laz, q.o = d.ob :=
  ⟨_, ((F.ents (A 0)).old.mem_iff).2 (List.mem_map.2 ⟨d, hd, rfl⟩), rfl⟩

/-- **The state after `+fork` is well formed.** -/
theorem ForkedL.ok (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hG : GoalN s laz th) :
    StOK (⟨gF, s.soft, s.sofp⟩ : GenSf TM) := by
  have hokm : StOK (⟨gm, s.soft, s.sofp⟩ : GenSf TM) := F.forked.ok
  have hS := F.spun
  have hre := hS.re_le
  have hrl := F.re_lt
  have hall : ∀ o b, HoonMap.get gF.blocks o = some b →
      (∀ x ∈ b.par ++ Opt.blockDefs b, x < gF.re) ∧
        ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < gF.re := by
    intro o b hb
    rw [hS.blocks] at hb
    refine all_applyLinks (B := s.g.bo) (fun b => (∀ x ∈ b.par ++ Opt.blockDefs b, x < gF.re) ∧
      ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < gF.re) L gm.blocks hS.valid ?_ ?_ o b hb
    · intro d hd
      have hf : ∀ x ∈ d.fresh, x < gF.re := fun x hx => (hS.regs d hd x hx).2
      refine ⟨(hS.lab d hd).1, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun x hx => by simp [Opt.blockDefs] at hx, fun x hx => by simp [Opt.finRegs, Opt.jmpRegs] at hx⟩
      · refine ⟨fun x hx => by simp [Opt.blockDefs] at hx, fun x hx => ?_⟩
        simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, List.filterMap_nil,
          List.append_nil, List.mem_singleton] at hx
        rw [hx]; exact hf d.p (List.mem_cons_self ..)
      · refine ⟨fun x hx => by simp [Opt.blockDefs] at hx, fun x hx => ?_⟩
        simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hx
        exact hf x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      · refine ⟨fun x hx => by simp [Opt.blockDefs] at hx, fun x hx => ?_⟩
        simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hx
        exact hf x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      · refine ⟨fun x hx => ?_, fun x hx => by simp [Opt.finRegs, Opt.jmpRegs] at hx⟩
        simp only [Opt.blockDefs, List.filterMap_nil, List.append_nil, List.mem_append, or_self] at hx
        have := hG.regs x (F.ned_regs hd x hx); omega
    · intro o b hb
      exact ⟨fun x hx => by have h1 : x < gm.re := hokm.defs o b hb x hx; show x < gF.re; omega,
        fun x hx => by have h1 : x < gm.re := hokm.uses o b hb x hx; show x < gF.re; omega⟩
  refine ⟨hS.drop, fun o b hb => hS.below (fun o b hb => hokm.lab o b hb) o b hb, ?_,
    fun o b hb => (hall o b hb).1, ?_, fun o b hb => (hall o b hb).2⟩
  · obtain ⟨rank, hr⟩ := hokm.acyc
    have := ranked_applyLinks L gm.blocks hS.valid (fun d hd => (hS.lab d hd).1) ⟨rank, hr⟩
    rw [← hS.blocks] at this
    exact this
  · intro k e hk
    rcases hS.cond_new k e hk with h | ⟨d, hd, hp, he, _⟩
    · have h1 : k < gm.re ∧ e.1 < gm.re := hokm.cond k e h
      exact ⟨by show k < gF.re; omega, by show e.1 < gF.re; omega⟩
    · have := (hS.regs d hd d.p (List.mem_cons_self ..)).2
      exact ⟨by show k < gF.re; omega, by show e.1 < gF.re; omega⟩

/-- **The frame of `+fork`**: a block of `s` that holds no entry of the goal's need has its open code. -/
theorem ForkedL.frame (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hG : GoalN s laz th) (o : Nat)
    (ho : o < s.g.bo) (hne : ∀ q ∈ entries (A 0) laz, q.o ≠ o) :
    HoonMap.get (unpM gF) o = HoonMap.get (unpM s.g) o := by
  rw [(F.code hG).1, get_applyLinks_other, F.forked.frame o ho]
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  obtain ⟨q, hq, hqo⟩ := F.ob_ent hd
  refine ⟨fun e => hne q hq (hqo.trans e.symm), fun hx => ?_⟩
  have := ((F.lab hd).2 o hx).1
  omega

/-- Every block of `s` is there after `+fork`, with its parameters. -/
theorem ForkedL.keep (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th) (o : Nat)
    (b : Blob) (hb : HoonMap.get (unpM s.g) o = some b) :
    ∃ b', HoonMap.get (unpM gF) o = some b' ∧ b'.par = b.par := by
  obtain ⟨hcode, hV⟩ := F.code hG
  rw [hcode]
  exact par_applyLinks _ _ hV o b (by rw [F.forked.frame o (unpM_lt hok (by rw [hb]; rfl))]; exact hb)

/-- The goal toward a copy of the need is well formed after `+fork`: the copy `nc` of the sure part at the block
`oc`, the entries at the kids `kid d` with the copies `cop d`. -/
theorem ForkedL.goal (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th)
    (lc : Lazy LS) (nc : Need) (oc : Nat) (kid : LinkD → Nat) (cop : LinkD → Need)
    (hsure : lc.sure = ⟨nc, laz.sure.lok⟩)
    (hents : (entries (A 0) lc).Perm (L.map fun d => ⟨kid d, ⟨cop d, d.lok⟩, A 0⟩))
    (hkid : ∀ d, kid d ∈ d.news)
    (hcop : ∀ d, (flattenNeed (cop d)).Sublist (flattenNeed d.n0 ++ flattenNeed d.n1))
    (hnc : (flattenNeed nc).Nodup) (hncr : ∀ x ∈ flattenNeed nc, s.g.re + 1 ≤ x ∧ x < gm.re)
    (hoc : oc = s.g.bo ∨ oc = s.g.bo + 1)
    (hb : HoonMap.get (unpM gm) oc = some ⟨[], [], Termin.hop ⟨(flattenNeed nc).map some, s.g.bo + 2⟩⟩) :
    GoalN (⟨gF, s.soft, s.sofp⟩ : GenSf TM) lc (jmp0 oc) := by
  have hS := F.spun
  have hokm : StOK (⟨gm, s.soft, s.sofp⟩ : GenSf TM) := F.forked.ok
  have hcondm : ∀ k e, HoonMap.get gm.cond k = some e → k < gm.re := fun k e hk => (hokm.cond k e hk).1
  obtain ⟨hcode, hV⟩ := F.code hG
  have hmemE : ∀ q, q ∈ entries (A 0) lc → ∃ d ∈ L, q = ⟨kid d, ⟨cop d, d.lok⟩, A 0⟩ := fun q hq => by
    obtain ⟨d, hd, e⟩ := List.mem_map.1 (hents.mem_iff.1 hq); exact ⟨d, hd, e.symm⟩
  have hcopm : ∀ d x, x ∈ flattenNeed (cop d) → x ∈ flattenNeed d.n0 ++ flattenNeed d.n1 :=
    fun d x hx => (hcop d).subset hx
  refine ⟨rfl, ⟨⟨[], [], Termin.hop ⟨(flattenNeed nc).map some, s.g.bo + 2⟩⟩, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · show HoonMap.get (unpM gF) oc = _
    rw [hcode, get_applyLinks_other, hb]
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    have hl := F.lab hd
    refine ⟨fun e => ?_, fun hx => ?_⟩
    · have e' : oc = d.ob := e
      have := hl.1.ob
      omega
    · have := (hl.2 oc hx).1; omega
  · intro q hq
    obtain ⟨d, hd, rfl⟩ := hmemE q hq
    show (HoonMap.get (unpM gF) (kid d)).isSome = true
    rw [hcode]
    exact isSome_news _ _ hV _ (List.mem_map.2 ⟨d, hd, rfl⟩) (kid d) (hkid d)
  · intro r hr
    rcases mem_lazyRegs.1 hr with h | ⟨q, hq, h⟩
    · rw [hsure] at h
      have := (hncr r h).2
      have := hS.re_le
      show r < gF.re
      omega
    · obtain ⟨d, hd, rfl⟩ := hmemE q hq
      exact (hS.regs d hd r (List.mem_cons_of_mem _ (hcopm d r h))).2
  · rw [lazyRegs_eq, ← regsOf_append]
    show (flattenNeed lc.sure.ned ++ regsOf (entries (A 0) lc)).Nodup
    rw [hsure]
    refine List.nodup_append.2 ⟨hnc, ?_, ?_⟩
    · have hp : (regsOf (entries (A 0) lc)).Perm (L.flatMap fun d => flattenNeed (cop d)) := by
        have := hents.flatMap_right (fun q : Req => flattenNeed q.sur.ned)
        rw [List.flatMap_map] at this
        exact this
      rw [hp.nodup_iff]
      exact List.Nodup.sublist (sublist_flatMap L (fun d _ => (hcop d).trans (List.sublist_cons_self _ _)))
        hS.nodup
    · intro a ha b hb e
      subst e
      obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 hb
      obtain ⟨d, hd, rfl⟩ := hmemE q hq
      have := (hncr a ha).2
      have := (hS.regs d hd a (List.mem_cons_of_mem _ (hcopm d a h))).1
      omega
  · intro r hr
    rcases mem_lazyRegs.1 hr with h | ⟨q, hq, h⟩
    · rw [hsure] at h
      show HoonMap.get gF.cond r = none
      rw [hS.cond_old r (hncr r h).2, F.forked.cond]
      exact cond_none_of_ge hok (by have := (hncr r h).1; omega)
    · obtain ⟨d, hd, rfl⟩ := hmemE q hq
      exact hS.cond_none hcondm hd (hcopm d r h)

/-- The goal toward the yes copy. -/
theorem ForkedL.goal0 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th) :
    GoalN (⟨gF, s.soft, s.sofp⟩ : GenSf TM) l0 (jmp0 s.g.bo) :=
  F.goal hok hG l0 n0 s.g.bo (·.k0) (·.n0) F.sure0 (F.ents (A 0)).new0 (fun d => by simp [LinkD.news])
    (fun d => List.sublist_append_left _ _) F.forked.nd0
    (fun x hx => ⟨F.above x (Or.inl hx), (F.forked.fresh x (Or.inl hx)).2⟩) (Or.inl rfl) F.forked.b0

/-- The goal toward the no copy. -/
theorem ForkedL.goal1 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th) :
    GoalN (⟨gF, s.soft, s.sofp⟩ : GenSf TM) l1 (jmp0 (s.g.bo + 1)) :=
  F.goal hok hG l1 n1 (s.g.bo + 1) (·.k1) (·.n1) F.sure1 (F.ents (A 0)).new1 (fun d => by simp [LinkD.news])
    (fun d => List.sublist_append_right _ _) F.forked.nd1
    (fun x hx => ⟨F.above x (Or.inr hx), (F.forked.fresh x (Or.inr hx)).2⟩) (Or.inr rfl) F.forked.b1

end forked

end Formalization.SkaModel.RunSpec
