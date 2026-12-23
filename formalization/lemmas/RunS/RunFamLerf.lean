import lemmas.RunS.RunLerfGate
import lemmas.RunS.RunFamUse
import lemmas.RunS.RunFamNames

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The pass of (HOME): the gate and the walk of `+lerf` at blocks that are no soft labels (track RN1, Fable 5.2, run 36)

The first laws below the posts that carry (FAM-HOME): `lerfGate_law` hands back (USES) of the gate since this
run (`UseG`, from the law of `+meet`), and here it is read at the state level.

* `FamHome.atLerfGate`: (FAM-HOME), the frame of the families and (FAM-KEEP) across the gate at a block that is a
  home block of no open call, when the registers of `l` and of the entry's need are in no family.
* `FamHome.atLerfWalk`: the same across the walk over the entries (several OLD blocks, so no single `UseG`): by
  induction, the registers of `l` and of the later entries stay in no family by (FAM-KEEP).

* `lerf_famP` (thirty-eighth run): **the rest of `+lerf` around the walk**: the one need in new registers, the
  hop block, the walk (taken as a hypothesis: `FamHome.atLerfWalk` here, `FamHome.atLerfWalkS` of
  `RunLerfSoft.lean`), the merge with the sure need and its moves in the hop block, as a step `FamP`.  It is the
  field `fam` of `LerfPost` (`RunLerf.lean`), proved inside `lerf_law` and `lerf_lawS`.

The gate and the walk at soft labels (`FamHome.atLerfGateS`, `FamHome.atLerfWalkS`) are in `RunLerfSoft.lean`
since the thirty-eighth run, in front of `lerf_lawS`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A block that is a home block of no open call is bare. -/
theorem bare_of_noHome {s : GenSf TM} {x : Nat}
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c x) : Bare s x := by
  refine ⟨?_, fun o c hc => ⟨fun e => ho o c hc (Or.inr (Or.inl e.symm)),
    fun e => ho o c hc (Or.inr (Or.inr (Or.inr e.symm)))⟩⟩
  cases hc : HoonMap.get s.soft x with
  | none => rfl
  | some c => exact absurd (Or.inl rfl) (ho x c hc)

/-- **(FAM-HOME) across the gate of `+lerf`** at a block that is a home block of no open call. -/
theorem FamHome.atLerfGate {N : Nat} {l : Need} {s : GenSf TM} {g' : Gen TM} {x : Nat} {sur : Sure LS}
    (h : FamHome s) (hok : StOK s) (hg : lerfGate l x sur s.g = some ((), g')) (pre : GPre N l s.g x sur)
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c x)
    (hl : ∀ y ∈ flattenNeed l, NoFam s y) (hs : ∀ y ∈ flattenNeed sur.ned, NoFam s y) :
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ ∧ FamKeep s ⟨g', s.soft, s.sofp⟩ := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨st, _, _, U⟩ := lerfGate_law hg pre
  obtain ⟨a, b⟩ := h.use hok st U ho (fun y hy => hy.elim (hl y) (hs y))
  exact ⟨a, b, FamKeep.use hok st ho⟩

/-- **(FAM-HOME) across the walk of `+lerf`** over entries at blocks that are home blocks of no open call. -/
theorem FamHome.atLerfWalk {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (s : GenSf TM) (g' : Gen TM),
    FamHome s → StOK s → walkEnts (lerfGate l) ents s.g = some ((), g') → WPre N l s.g ents →
    (∀ e ∈ ents, ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) →
    (∀ y ∈ flattenNeed l, NoFam s y) → (∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, NoFam s y) →
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ ∧ FamKeep s ⟨g', s.soft, s.sofp⟩
  | [], s, g', h, _, hw, _, _, _, _ => by
    obtain ⟨_, hgg⟩ := pureC_some hw
    subst hgg
    exact ⟨h, FamFr.refl s, FamKeep.refl s⟩
  | e :: rest, s, g', h, hok, hw, pre, ho, hl, hs => by
    obtain ⟨u, g1, hg, hw'⟩ := bindC_some hw
    obtain ⟨_, hkr⟩ := List.nodup_cons.1 pre.keys
    have gpre : GPre N l s.g e.o e.sure :=
      ⟨pre.ok, pre.ho e (by simp), pre.hN, pre.lreg, pre.sreg e (by simp), pre.nodup e (by simp),
        pre.lax e (by simp), pre.lnc⟩
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨s1, _, _, _⟩ := lerfGate_law hg gpre
    obtain ⟨h1, f1, k1⟩ := h.atLerfGate hok hg gpre (ho e (by simp)) hl (hs e (by simp))
    have hok1 : StOK ⟨g1, s.soft, s.sofp⟩ :=
      s1.okS s rfl hok (fun y _ (hy : y = e.o) => by rw [hy]; exact bare_of_noHome (ho e (by simp)))
    have wpre : WPre N l g1 rest :=
      ⟨s1.ok pre.ok, Nat.le_trans pre.hN s1.re_le,
        fun y hy => ⟨(pre.lreg y hy).1, Nat.lt_of_lt_of_le (pre.lreg y hy).2 s1.re_le⟩, hkr,
        fun e' he' => Nat.lt_of_lt_of_le (pre.ho e' (by simp [he'])) s1.bo_le,
        fun e' he' y hy => by
          have := pre.sreg e' (by simp [he']) y hy
          refine ⟨this.1, ?_⟩
          rw [s1.cond_old y (Nat.lt_of_lt_of_le this.1 pre.hN)]; exact this.2,
        fun e' he' => pre.nodup e' (by simp [he']), fun e' he' => pre.lax e' (by simp [he']),
        fun y hy => by rw [s1.cond_old y (pre.lreg y hy).2]; exact pre.lnc y hy⟩
    obtain ⟨h2, f2, k2⟩ := FamHome.atLerfWalk rest ⟨g1, s.soft, s.sofp⟩ g' h1 hok1 hw' wpre
      (fun e' he' => ho e' (by simp [he'])) (fun y hy => k1.noFam (hl y hy))
      (fun e' he' y hy => k1.noFam (hs e' (by simp [he']) y hy))
    exact ⟨h2, f1.trans f2 s1.re_le, k1.trans k2⟩

/-- **The rest of `+lerf` around the walk, as a step of the families** (thirty-eighth run).  From `s` (the goal's
need `laz`) through `s2` (the one need `l` in new registers, the hop block `bt0` at `bo-gen`, which names no
register), the walk to `s3` (hypothesis `hW`: what the walk keeps, from (FAM-HOME), the registers of `l` in no
family, (GOAL-FREE) and (PEND-FAM) of `laz` in `s2`), and the moves `K` of the merge in front of the hop block,
to `s'`: the registers of `K` and of the need `ned` handed back are those of the goal's sure need, those of `l`
or new.  The need handed back has no entry. -/
theorem lerf_famP {s s2 s3 s' : GenSf TM} {laz : Lazy LS} {l ned : Need} {lok : LS} {K : List Pole} {bt0 : Blob}
    (hok : StOK s) (hso2 : s2.soft = s.soft) (hsp2 : s2.sofp = s.sofp) (hc2 : s2.g.cond = s.g.cond)
    (hre2 : s.g.re ≤ s2.g.re)
    (U2 : ∀ x, HoonMap.get (unpM s2.g) x = if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x)
    (hbt0 : ∀ x, x ∉ bt0.body.flatMap Opt.poleRegs ++ Opt.finRegs bt0.fin) (hbp0 : bt0.par = [])
    (hlreg : ∀ y ∈ flattenNeed l, s.g.re ≤ y ∧ y < s2.g.re)
    (hsreg : ∀ y ∈ flattenNeed laz.sure.ned, y < s.g.re)
    (hW : FamHome s2 → (∀ y ∈ flattenNeed l, NoFam s2 y) → GFree s2 laz → PendFam s2 laz →
      FamHome s3 ∧ FamFr s2 s3)
    (ok3 : StOK s3) (hre3 : s2.g.re ≤ s3.g.re) (hso3 : s3.soft = s.soft) (ok' : StOK s')
    (hso' : s'.soft = s3.soft) (hc' : s'.g.cond = s3.g.cond) (hbo' : s'.g.bo = s3.g.bo)
    (hb3 : HoonMap.get (unpM s3.g) s.g.bo = some bt0)
    (hbN : HoonMap.get (unpM s'.g) s.g.bo = some ⟨bt0.par, K ++ bt0.body, bt0.fin⟩)
    (hfr : ∀ x, x ≠ s.g.bo → x < s3.g.bo → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s3.g) x)
    (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed l ∨ s3.g.re ≤ x)
    (hned : ∀ x ∈ flattenNeed ned, x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed l ∨ s3.g.re ≤ x) :
    FamP s s' laz ⟨⟨ned, lok⟩, []⟩ := by
  intro ⟨hH, hGF, hPF⟩
  -- the hop block
  obtain ⟨h2, f2, k2⟩ := hH.hop hok hso2 hc2 U2 hbt0 hbp0
  have hl2 : ∀ y ∈ flattenNeed l, NoFam s2 y := fun y hy => k2.noFam (NoFam.of_ge hok (hlreg y hy).1)
  have hGF2 : GFree s2 laz := fun x hx => k2.noFam (hGF x (by
    rcases hx with hx | ⟨e, he, hp, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨e, he, by rw [← hsp2]; exact hp, hx⟩))
  have hPF2 : PendFam s2 laz := fun e he p hp r hr => by
    obtain ⟨c, hc, hf⟩ := hPF e he p (by rw [← hsp2]; exact hp) r hr
    exact f2.grow p.o c r hc hf
  -- the walk
  obtain ⟨h3, f3⟩ := hW h2 hl2 hGF2 hPF2
  -- the registers of the moves and of the need handed back are in no family
  have hno3 : ∀ x, (x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed l ∨ s3.g.re ≤ x) → NoFam s3 x := by
    intro x hx
    rcases hx with h1 | h1 | h1
    · exact f3.noFam (hGF2 x (Or.inl h1)) (Nat.lt_of_lt_of_le (hsreg x h1) hre2)
    · exact f3.noFam (hl2 x h1) (hlreg x h1).2
    · exact NoFam.of_ge ok3 h1
  -- the moves in the hop block
  obtain ⟨h5, f5, k5⟩ := h3.prep1 ok3 ok' hso' hc' hbo' (o := s.g.bo) (K := K)
    (by rw [hso3]; exact hok.soft_none (Nat.le_refl _)) hb3 hbN hfr (fun p hp x hx => hno3 x (hK p hp x hx))
  refine ⟨⟨h5, fun x hx => ?_, fun e he => by cases he⟩, (f2.trans f3 hre2).trans f5 (Nat.le_trans hre2 hre3)⟩
  rcases hx with hx | ⟨e, he, _⟩
  · exact k5.noFam (hno3 x (hned x hx))
  · cases he

/-! ## (QUIET) across the gate and the walk of `+lerf` at blocks, and the rest of `+lerf` for (NAMES) -/

/-- **(QUIET) across the gate of `+lerf`** at a block other than `ep` (the gate may cut the block: `+meet-lax`). -/
theorem Quiet.atLerfGate {N : Nat} {l : Need} {s : GenSf TM} {g' : Gen TM} {o : Nat} {sur : Sure LS}
    (hok : StOK s) (hg : lerfGate l o sur s.g = some ((), g')) (pre : GPre N l s.g o sur) {ep x : Nat}
    (hx : x < s.g.re) (hxl : x ∉ flattenNeed l) (hxs : x ∉ flattenNeed sur.ned) (hne : o ≠ ep)
    (hep : ep < s.g.bo) (h : Quiet s ep x) : Quiet ⟨g', s.soft, s.sofp⟩ ep x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨st, _, _, U⟩ := lerfGate_law hg pre
  exact Quiet.use hok st U hx (fun hP => hP.elim hxl hxs) hne hep h

/-- **(QUIET) across the walk of `+lerf`** over entries at blocks that are home blocks of no open call, none at
`ep`. -/
theorem Quiet.atLerfWalk {N : Nat} {l : Need} {ep x : Nat} (hxl : x ∉ flattenNeed l) :
    ∀ (ents : List (LazyEnt LS)) (s : GenSf TM) (g' : Gen TM),
    StOK s → walkEnts (lerfGate l) ents s.g = some ((), g') → WPre N l s.g ents →
    (∀ e ∈ ents, ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) →
    x < s.g.re → (∀ e ∈ ents, x ∉ flattenNeed e.sure.ned) → ep < s.g.bo → (∀ e ∈ ents, e.o ≠ ep) →
    Quiet s ep x → Quiet ⟨g', s.soft, s.sofp⟩ ep x
  | [], s, g', _, hw, _, _, _, _, _, _, h => by
    obtain ⟨_, hgg⟩ := pureC_some hw
    subst hgg
    exact h
  | e :: rest, s, g', hok, hw, pre, ho, hx, hxe, hep, hne, h => by
    obtain ⟨u, g1, hg, hw'⟩ := bindC_some hw
    obtain ⟨_, hkr⟩ := List.nodup_cons.1 pre.keys
    have gpre : GPre N l s.g e.o e.sure :=
      ⟨pre.ok, pre.ho e (by simp), pre.hN, pre.lreg, pre.sreg e (by simp), pre.nodup e (by simp),
        pre.lax e (by simp), pre.lnc⟩
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨s1, _, _, _⟩ := lerfGate_law hg gpre
    have h1 := Quiet.atLerfGate hok hg gpre hx hxl (hxe e (by simp)) (hne e (by simp)) hep h
    have hok1 : StOK ⟨g1, s.soft, s.sofp⟩ :=
      s1.okS s rfl hok (fun y _ (hy : y = e.o) => by rw [hy]; exact bare_of_noHome (ho e (by simp)))
    have wpre : WPre N l g1 rest :=
      ⟨s1.ok pre.ok, Nat.le_trans pre.hN s1.re_le,
        fun y hy => ⟨(pre.lreg y hy).1, Nat.lt_of_lt_of_le (pre.lreg y hy).2 s1.re_le⟩, hkr,
        fun e' he' => Nat.lt_of_lt_of_le (pre.ho e' (by simp [he'])) s1.bo_le,
        fun e' he' y hy => by
          have := pre.sreg e' (by simp [he']) y hy
          refine ⟨this.1, ?_⟩
          rw [s1.cond_old y (Nat.lt_of_lt_of_le this.1 pre.hN)]; exact this.2,
        fun e' he' => pre.nodup e' (by simp [he']), fun e' he' => pre.lax e' (by simp [he']),
        fun y hy => by rw [s1.cond_old y (pre.lreg y hy).2]; exact pre.lnc y hy⟩
    exact Quiet.atLerfWalk hxl rest ⟨g1, s.soft, s.sofp⟩ g' hok1 hw' wpre
      (fun e' he' => ho e' (by simp [he'])) (Nat.lt_of_lt_of_le hx s1.re_le)
      (fun e' he' => hxe e' (by simp [he'])) (Nat.lt_of_lt_of_le hep s1.bo_le)
      (fun e' he' => hne e' (by simp [he'])) h1

/-- **The rest of `+lerf` around the walk, for (NAMES)** (the analogue of `lerf_famP`): the hop block `bt0` at
`bo-gen` names no register; the walk (hypothesis `hW`) keeps a register that is quiet at a block, when the
register is none of `l` and of the goal's need and the block holds no entry; the moves `K` of the merge go in
front of the hop block and name registers of the goal's sure need, of `l`, and new registers. -/
theorem lerf_names {s s2 s3 s' : GenSf TM} {laz : Lazy LS} {l : Need} {K : List Pole} {bt0 : Blob}
    (hok : StOK s) (hso2 : s2.soft = s.soft) (hc2 : s2.g.cond = s.g.cond) (hre2 : s.g.re ≤ s2.g.re)
    (hbo2 : s.g.bo ≤ s2.g.bo)
    (U2 : ∀ x, HoonMap.get (unpM s2.g) x = if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x)
    (hbt0 : ∀ x, x ∉ bt0.body.flatMap Opt.poleRegs ++ Opt.finRegs bt0.fin)
    (hlreg : ∀ y ∈ flattenNeed l, s.g.re ≤ y ∧ y < s2.g.re)
    (hW : ∀ ep x, x < s2.g.re → x ∉ flattenNeed l → x ∉ lazyRegs laz → ep < s2.g.bo →
      (∀ e ∈ laz.ents, e.o ≠ ep) → Quiet s2 ep x → Quiet s3 ep x)
    (ok3 : StOK s3) (hre3 : s2.g.re ≤ s3.g.re) (ok' : StOK s')
    (hso' : s'.soft = s3.soft) (hc' : s'.g.cond = s3.g.cond) (hbo' : s'.g.bo = s3.g.bo)
    (hb3 : HoonMap.get (unpM s3.g) s.g.bo = some bt0)
    (hbN : HoonMap.get (unpM s'.g) s.g.bo = some ⟨bt0.par, K ++ bt0.body, bt0.fin⟩)
    (hfr : ∀ x, x ≠ s.g.bo → x < s3.g.bo → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s3.g) x)
    (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed l ∨ s3.g.re ≤ x) :
    Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) := by
  intro x ep hx hr hep he hq
  have q2 : Quiet s2 ep x := hq.hop hok hso2 hc2 U2 hbt0 hep
  have q3 := hW ep x (Nat.lt_of_lt_of_le hx hre2) (fun h => by have := (hlreg x h).1; omega) hr
    (Nat.lt_of_lt_of_le hep hbo2)
    (fun e he' e2 => he ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he', rfl⟩, e2⟩) q2
  exact q3.prep1 ok3 ok' hso' hc' hbo' hb3 hbN hfr (fun p hp hm => by
    rcases hK p hp x hm with h1 | h1 | h1
    · exact hr (mem_lazyRegs.2 (Or.inl h1))
    · have := (hlreg x h1).1; omega
    · omega)

end Formalization.SkaModel.RunSpec
