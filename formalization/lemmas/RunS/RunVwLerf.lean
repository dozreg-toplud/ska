import lemmas.RunS.RunVwLerfGate
import lemmas.RunS.RunLerf
import lemmas.RunS.RunVwCopyNeed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The view law of `+lerf` toward a need with no entry at a soft label (track VL, run two, 2026-12-24)

`+lerf` (Hoon line 4896; the model `lerf`, opened by `lerf_open` of `RunLerf.lean`): the one need `l` in new
registers, the hop block, the walk over the entries (the gate `lerfGate`), the merge with the sure need
(`+copy-need`) and its moves in the hop block.

* `lerf_walk_vw`: the view from the goal's side (the entries, the target, the registers of the sure need) to the
  side behind the walk: no entry, the hop block, the registers of the sure need and of `l`.  It is the row
  (`VwG.then`) of: the registers of `l` join the side (`VwG.fresh`: new registers, no jump of the view passes
  them); the hop block (`VwG.emitHop`); the fold of the steps of the entries (`EntSteps.vw` over
  `lerfWalk_ents`), the registers of the sure need riding.  It hands back what the step of `+copy-need` asks of
  the state behind the walk.
* `lerf_vw`: the view law of `+lerf`: `lerf_walk_vw`, then the moves of `+copy-need` in front of the hop block
  (`VwG.copyNeedFront` of track W, `RunVwCopyNeed.lean`).

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

theorem pwAndL {α : Type} {R S : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → l.Pairwise S →
    l.Pairwise (fun a b => R a b ∧ S a b)
  | [], _, _ => List.Pairwise.nil
  | a :: l, h1, h2 => by
    obtain ⟨a1, b1⟩ := List.pairwise_cons.1 h1
    obtain ⟨a2, b2⟩ := List.pairwise_cons.1 h2
    exact List.pairwise_cons.2 ⟨fun b hb => ⟨a1 b hb, a2 b hb⟩, pwAndL b1 b2⟩

theorem pwMapNeL {α : Type} (f : α → Nat) : ∀ (l : List α), (l.map f).Nodup →
    l.Pairwise (fun a b => f a ≠ f b)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    exact List.pairwise_cons.2 ⟨fun b hb e => h1 (by rw [e]; exact List.mem_map.2 ⟨b, hb, rfl⟩),
      pwMapNeL f l h2⟩

/-- **The view of `+lerf` up to the walk**: from the side of the goal to the hop block with the registers of the
sure need and of the one need `l`, no entry left.  Behind the walk the state is well formed and no block jumps
to the hop block; the counters grew and the registers of before the walk kept their proxies. -/
theorem lerf_walk_vw {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {lo : NeedOrd} {l : Need}
    {g1 g3 : Gen TM} (hok : StOK s) (hG : GoalN s laz th) (hns : NoSoftEnt s laz) (hkeys : KeysOK laz)
    (hlax : laxOK laz = true) (hal : needOrdAllocRegs lo s.g = some (l, g1))
    (hw : walkEnts (lerfGate l) laz.ents (hopS ⟨g1, s.soft, s.sofp⟩ th).g = some ((), g3)) :
    VwG s ⟨g3, s.soft, s.sofp⟩ laz.ents th.there (flattenNeed laz.sure.ned) [] s.g.bo
        (flattenNeed laz.sure.ned ++ flattenNeed l) ∧
      StOK ⟨g3, s.soft, s.sofp⟩ ∧ NoJB g3.blocks s.g.bo ∧ s.g.bo + 1 ≤ g3.bo ∧ g1.re ≤ g3.re ∧
      (∀ x, x < g1.re → HoonMap.get g3.cond x = HoonMap.get s.g.cond x) := by
  obtain ⟨hg1, hre1, hlnd, hlreg, hlord, hlnorm⟩ := alloc_sem lo s.g g1 l hal
  have hbo1 : g1.bo = s.g.bo := by rw [hg1]
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have eb1 : g1.blocks = s.g.blocks := by rw [hg1]
  have hok1 : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := by
    rw [hg1]; exact StOK_prep hok (Prep.re s.g _ hre1) (fun _ p hp => by cases hp) (NoPl.nil _)
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok2 : StOK (hopS ⟨g1, s.soft, s.sofp⟩ th) :=
    StOK_emit hok1 _ (by simp [finTargets]; omega) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  obtain ⟨g2, hg2⟩ : ∃ g2 : Gen TM, g2 = (hopS ⟨g1, s.soft, s.sofp⟩ th).g := ⟨_, rfl⟩
  have hs2 : hopS ⟨g1, s.soft, s.sofp⟩ th = ⟨g2, s.soft, s.sofp⟩ := by rw [hg2]; rfl
  rw [← hg2] at hw
  rw [hs2] at hok2
  have hre2 : g2.re = g1.re := by rw [hg2]; rfl
  have hbo2 : g2.bo = s.g.bo + 1 := by rw [hg2]; show g1.bo + 1 = _; rw [hbo1]
  have hc2 : g2.cond = s.g.cond := by rw [hg2]; exact hc1
  have hb2 : g2.blocks = HoonMap.put g1.blocks g1.bo ⟨[], [], Termin.hop th⟩ := by rw [hg2]; rfl
  -- the entries
  obtain ⟨hsnd, hend, hepw, hesn⟩ := lazyRegs_parts laz hG.nodup
  have hk : (laz.ents.map (fun e => e.o)).Nodup := by
    have := hkeys
    unfold KeysOK entries at this
    rw [List.map_map] at this
    exact this
  have hq : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  have hentlt : ∀ e ∈ laz.ents, e.o < s.g.bo := fun e he => (hG.ent _ (hq e he)).lt hok
  have hentso : ∀ e ∈ laz.ents, HoonMap.get s.soft e.o = none := fun e he => by
    rcases hG.ent _ (hq e he) with ⟨_, h⟩ | h
    · exact h
    · rw [hns e he] at h; cases h
  have hentreg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y ∈ lazyRegs laz := fun e he y hy =>
    mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, hq e he, hy⟩)
  have hsnreg : ∀ y ∈ flattenNeed laz.sure.ned, y ∈ lazyRegs laz := fun y hy => mem_lazyRegs.2 (Or.inl hy)
  have hlaxe : ∀ e ∈ laz.ents, laxIn false e.sure.ned = true := (laxOK_iff.1 hlax).2
  have wpre : WPre s.g.re l g2 laz.ents :=
    ⟨hok2.gok, by rw [hre2]; exact hre1, fun y hy => by rw [hre2]; exact hlreg y hy, hk,
      fun e he => by rw [hbo2]; exact Nat.lt_succ_of_lt (hentlt e he),
      fun e he y hy => ⟨hG.regs y (hentreg e he y hy), by rw [hc2]; exact hG.ncond y (hentreg e he y hy)⟩,
      hend, hlaxe, fun y hy => by rw [hc2]; exact cond_none_of_ge hok (hlreg y hy).1,
      fun e he y hy => by
        rw [hg2]
        exact NoDB.emitS (s := ⟨g1, s.soft, s.sofp⟩)
          (by rw [hg1]; exact fun o b hb => (hG.once y (hentreg e he y hy)).blk_raw hb) _
          (by simp [Opt.blockDefs]),
      hepw⟩
  -- the side facts of the walk
  have hE2 : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none ∧ Bare ⟨g2, s.soft, s.sofp⟩ e.o := fun e he =>
    ⟨hns e he, (show Bare s e.o from (hG.own.ent _ (hq e he)).bare (hentso e he))⟩
  have htl2 : s.g.bo < g2.bo := by rw [hbo2]; exact Nat.lt_succ_self _
  have hgd2 : ∀ r ∈ flattenNeed l, NoDB g2 r := fun r hr => by
    rw [hg2]
    exact NoDB.emitS (s := ⟨g1, s.soft, s.sofp⟩)
      (by rw [hg1]; exact hok.gok.noDB_ge (hlreg r hr).1) _ (by simp [Opt.blockDefs])
  have hgr2 : ∀ r ∈ flattenNeed l, ∀ c e0, HoonMap.get s.soft c = some e0 → ∀ q ∈ e0.req,
      ∀ z ∈ flattenNeed q.2.1, unproxy g2.cond z ≠ r := fun r hr c e0 hc q hq z hz => by
    rw [hc2]
    have h1 := unproxy_lt hok ((hok.soft.req c e0 hc q hq).2 z hz)
    have h2 := (hlreg r hr).1
    omega
  have hnj2 : ∀ y b0, HoonMap.get g2.blocks y = some b0 → s.g.bo ∉ finTargets b0.fin := by
    intro y b0 hb hm
    rw [hb2, HoonMap.get_put] at hb
    split at hb
    · cases hb
      simp [finTargets] at hm
      omega
    · rw [eb1] at hb
      have := (hok.lab y b0 hb).2 _ hm
      omega
  have hst2 : HoonMap.get s.soft s.g.bo = none := hok.soft_none (Nat.le_refl _)
  have ES := lerfWalk_ents (N := s.g.re) (l := l) (t := s.g.bo) (so := s.soft) (sp := s.sofp) laz.ents g2 g3
    hw wpre hok2 hE2 htl2 hgd2 hgr2
  -- behind the walk
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨sw, _, _⟩ := lerfWalk_law (N := s.g.re) laz.ents g2 g3 hw wpre
  have hok3 : StOK ⟨g3, s.soft, s.sofp⟩ := sw.okS ⟨g2, s.soft, s.sofp⟩ rfl hok2 (fun x _ hx => by
    obtain ⟨e, he, rfl⟩ := hx
    exact (hE2 e he).2)
  refine ⟨?_, hok3, sw.jmp s.g.bo htl2 hnj2, by have := sw.bo_le; rw [hbo2] at this; exact this,
    by have := sw.re_le; rw [hre2] at this; exact this,
    fun x hx => by rw [sw.cond_old x (by rw [hre2]; exact hx), hc2]⟩
  -- the fold
  have F3 := ES.vw [] (flattenNeed laz.sure.ned)
    (fun e he => by
      rw [List.append_nil] at he
      show e.o < g2.bo
      rw [hbo2]; exact Nat.lt_succ_of_lt (hentlt e he))
    (fun e he r hr => by
      rw [List.append_nil] at he
      have h1 := hG.regs r (hentreg e he r hr)
      refine ⟨?_, fun hm => ?_⟩
      · show r < g2.re
        rw [hre2]; omega
      · have := (hlreg r hm).1; omega)
    (fun r hr => by
      have h1 := hG.regs r (hsnreg r hr)
      refine ⟨?_, fun hm => ?_⟩
      · show r < g2.re
        rw [hre2]; omega
      · have := (hlreg r hm).1; omega)
    (pwAndL (pwMapNeL (fun e : LazyEnt LS => e.o) laz.ents hk) hepw)
    (fun e he q hq' => by cases hq')
    hesn hnj2 hst2
  rw [List.append_nil] at F3
  -- the registers of `l` join the side; the hop block
  have F1 : VwG s ⟨g1, s.soft, s.sofp⟩ laz.ents th.there (flattenNeed laz.sure.ned) laz.ents th.there
      (flattenNeed laz.sure.ned ++ flattenNeed l) :=
    VwG.fresh (s := s) (s' := ⟨g1, s.soft, s.sofp⟩) eb1 hc1 rfl rfl
      (fun ents y b j hb hj r hr hm => by
        have h1 := viewE_args_lt hok hb hj hr
        have h2 := (hlreg r hm).1
        omega)
      (fun F o c hc q hq' _ hm => by
        have h1 := unproxy_lt hok (hok.soft.req o c hc q hq').1
        have h2 := (hlreg _ hm).1
        omega)
  have H2 := (VwG.emitHop (s := ⟨g1, s.soft, s.sofp⟩) (E := laz.ents) (th := th)
      (g := flattenNeed laz.sure.ned ++ flattenNeed l) hok1 hG.th_args
      (by show th.there < g1.bo; rw [hbo1]; exact ht)
      (fun e he => by show e.o < g1.bo; rw [hbo1]; exact hentlt e he)).congrB
    (Eb' := laz.ents) (gb' := flattenNeed l ++ flattenNeed laz.sure.ned) (fun e => Iff.rfl)
    (fun r => by rw [List.mem_append, List.mem_append]; exact Or.comm)
  rw [hs2] at H2
  have hbo1' : (⟨g1, s.soft, s.sofp⟩ : GenSf TM).g.bo = s.g.bo := hbo1
  rw [hbo1'] at H2
  have H23 := H2.then F3 (by show g1.bo ≤ g2.bo; rw [hbo1, hbo2]; exact Nat.le_succ _)
    (by show g1.re ≤ g2.re; rw [hre2]; exact Nat.le_refl _)
    (fun q hq' => Or.inr ⟨q, hq', rfl⟩) (fun _ _ h => h)
    (fun r hr => Or.inr (by
      rcases mem_sideRegs.1 hr with h | h
      · exact mem_sideRegs.2 (Or.inl (List.mem_append.2 (List.mem_append.1 h).symm))
      · exact mem_sideRegs.2 (Or.inr h)))
  have H13 := F1.then H23 (by show s.g.bo ≤ g1.bo; rw [hbo1]; exact Nat.le_refl _) hre1
    (fun q hq' => Or.inr ⟨q, hq', rfl⟩) (fun _ _ h => h)
    (fun r hr => by
      rcases mem_sideRegs.1 hr with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inr (mem_sideRegs.2 (Or.inl h))
        · exact Or.inl (hlreg r h).1
      · exact Or.inr (mem_sideRegs.2 (Or.inr h)))
  exact H13.congrB (fun e => Iff.rfl) (fun r => by rw [List.mem_append, List.mem_append]; exact Or.comm)

/-- **The view law of `+lerf`** (Hoon line 4896) toward a need with no entry at a soft label: from the side of
the goal (its entries, its target, the registers of its sure need) to no entry, the hop block and the
registers of the need handed back.  The row of `lerf_walk_vw` and the moves of `+copy-need` in front of the hop
block (`VwG.copyNeedFront` of track W). -/
theorem lerf_vw {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {res : Option (NextL LS)}
    {g' : Gen TM} (h : lerf ⟨laz, th⟩ q r s.g = some (res, g')) (hns : NoSoftEnt s laz) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) (hlax : laxOK laz = true) :
    ∃ ned, res = some ⟨⟨⟨ned, laz.sure.lok⟩, []⟩, jmp0 s.g.bo⟩ ∧
      VwG s ⟨g', s.soft, s.sofp⟩ laz.ents th.there (flattenNeed laz.sure.ned) [] s.g.bo (flattenNeed ned) := by
  obtain ⟨lo, l, g1, g3, ned, K, g4, hlo, hal, hw, hc, ha, rfl⟩ := lerf_open h hok.nodrop
  obtain ⟨hg1, hre1, hlnd, hlreg, hlord, hlnorm⟩ := alloc_sem lo s.g g1 l hal
  have hbo1 : g1.bo = s.g.bo := by rw [hg1]
  rw [hbo1] at ha
  refine ⟨ned, by rw [hbo1], ?_⟩
  obtain ⟨V13, hok3, hnj3, hbo3, hre3, hco3⟩ := lerf_walk_vw hok hG hns hkeys hlax hal hw
  obtain ⟨hsnd, _, _, _⟩ := lazyRegs_parts laz hG.nodup
  have hsnreg : ∀ y ∈ flattenNeed laz.sure.ned, y ∈ lazyRegs laz := fun y hy => mem_lazyRegs.2 (Or.inl hy)
  have hlaxs : laxIn false laz.sure.ned = true := (laxOK_iff.1 hlax).1
  obtain ⟨wn, la, lb, hla, hlb, hlo3⟩ := loOf_parts hlo
  have hlx : laxIn false l = true := by rw [laxIn_ord, hlord, hlo3]; exact laxOrd_laxIn wn la lb
  have hndsl : (flattenNeed laz.sure.ned ++ flattenNeed l).Nodup :=
    List.nodup_append.2 ⟨hsnd, hlnd, fun a ha b hb hab => by
      have h1 := hG.regs a (hsnreg a ha)
      have h2 := (hlreg b hb).1
      omega⟩
  have hltsl : ∀ x ∈ flattenNeed laz.sure.ned ++ flattenNeed l, x < g3.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hG.regs x (hsnreg x hx); omega
    · have := (hlreg x hx).2; omega
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨K', hK', C⟩ := copyNeed_sem laz.sure.ned l [] g3 g4 ned K hc (pairOK_of_noPNN _ _ hlnorm) hlaxs hlx
    hndsl hltsl
  rw [List.append_nil] at hK'
  subst hK'
  have C3 := VwG.copyNeedFront (s := ⟨g3, s.soft, s.sofp⟩) (s' := ⟨g', s.soft, s.sofp⟩) (o := s.g.bo) hok3 C ha
    rfl rfl
    (fun x hx => by
      show HoonMap.get g3.cond x = none
      rcases hx with hx | hx
      · have h1 := hG.regs x (hsnreg x hx)
        rw [hco3 x (by omega)]; exact hG.ncond x (hsnreg x hx)
      · have h1 := hlreg x hx
        rw [hco3 x h1.2]; exact cond_none_of_ge hok h1.1)
    hnj3 (hok.soft_none (Nat.le_refl _))
  exact V13.then C3 (by show s.g.bo ≤ g3.bo; omega) (by show s.g.re ≤ g3.re; omega)
    (fun q hq' => by cases hq') (fun _ _ h => h)
    (fun r hr => by
      rcases mem_sideRegs.1 hr with h | ⟨q', hq', _⟩
      · rcases List.mem_append.1 h with h | h
        · exact Or.inr (mem_sideRegs.2 (Or.inl h))
        · exact Or.inl (hlreg r h).1
      · cases hq')

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.lerf_walk_vw
#print axioms Formalization.SkaModel.Total.lerf_vw
