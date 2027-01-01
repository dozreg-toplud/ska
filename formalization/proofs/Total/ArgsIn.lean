import proofs.Total.StraightMap
import proofs.Total.KerfProof
import proofs.Sound.Optimizer.FlatFinish
import proofs.Sound.Optimizer.MonoQ
import proofs.Sound.Optimizer.ArgsFree
import proofs.Sound.Optimizer.SaneInv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The straight that a compile hands to `+optimize` defines no argument register

`+to-straight` renames the registers of the entry need to `0 .. n-args - 1` and every other register above
them (`toStraightF_specN`: an injective renaming behind `unproxy` that takes the need below `n-args`).  So a block
of the straight defines an argument register only if a block before `+to-straight` defines a register of the
entry need.

* `rinj_onto`: an injective renaming that takes `n` distinct registers below `n` takes no other register there.
* **`toStraight_argsFree`**: `Opt.ArgsFree` of the straight, where no block defines a register of the need, and
  neither a register of the need nor a destination is a proxy.
* by arguments, **`memberQ_args`**: the state behind the steps of the finish has `MidN`, whose clause `given`
  says that no block defines a given register (the text of `memberQ_pois`, `FlatFinish.lean`, to the last step).
* by subject, **`unaryP_args`**: the entry need is the one register that `+kerf` returns, the old `re-gen`; the
  blocks of the walk have registers below it, and `+kerf` puts in front of them ops whose destinations are
  registers of the walk's need or new ones above it (`kerf_sh`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Lazy

theorem nodup_map_rinj {ρ : Nat → Nat} (hinj : RInj ρ) : ∀ (l : List Nat), l.Nodup → (l.map ρ).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_rinj hinj t h2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h1 (hinj b a e ▸ hb)

/-- **An injective renaming that takes `n` distinct registers below `n` takes no other register there.** -/
theorem rinj_onto {ρ : Nat → Nat} (hinj : RInj ρ) {l : List Nat} (nd : l.Nodup) (hlt : ∀ r ∈ l, ρ r < l.length)
    {x : Nat} (hx : ρ x < l.length) : x ∈ l := by
  apply Classical.byContradiction
  intro hn
  have h1 : ((x :: l).map ρ).Nodup := nodup_map_rinj hinj _ (List.nodup_cons.mpr ⟨hn, nd⟩)
  have h2 := Opt.length_le_of_nodup_subset ((x :: l).map ρ) (List.range l.length) h1 (fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_range.mpr hx
    · exact List.mem_range.mpr (hlt r hr))
  simp only [List.length_map, List.length_cons, List.length_range] at h2
  omega

/-- `n-args` of the straight of `+to-straight` is the count of the registers of the need. -/
theorem toStraightF_nargs {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks ned o = some str) : str.nargs = (flattenNeed ned).length := by
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    simp only [hs, Option.bind_some] at h
    obtain ⟨⟨input, st1⟩, hin, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨nargs, hcnt, h⟩ := Option.bind_eq_some_iff.mp h
    unfold rewriteInput at hin
    rw [ite_eq_left rfl] at hin
    obtain ⟨c1, -⟩ := rewriteInputGo_spec cond (hasProxies cond) _ _ ned _ input st1 hin
    rw [c1] at hcnt
    cases hcnt
    split at h
    · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

/-- **The straight of `+to-straight` defines no argument register**, where no block defines a register of the
need, and neither a register of the need nor a destination is a proxy. -/
theorem toStraight_argsFree {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat}
    {str : Straight TM} (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = none) (nd : (flattenNeed ned).Nodup)
    (hdef : ∀ k b, HoonMap.get blocks k = some b → ∀ r ∈ blockDefs b,
      HoonMap.get cond r = none ∧ r ∉ flattenNeed ned)
    (h : toStraightF cond blocks ned o = some str) : Opt.ArgsFree str.nargs str.blocks := by
  obtain ⟨start, ρ, hs, hinj, hlt, hren⟩ := toStraightF_specN hc h
  have en := toStraightF_nargs h
  have key : ∀ k b', HoonMap.get str.blocks k = some b' → ∀ r' ∈ blockDefs b', str.nargs ≤ r' := by
    intro k b' hb' r' hr'
    obtain ⟨g1, g2⟩ := renameBlocks_get hren k
    cases hbk : HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k with
    | none => rw [g1 hbk] at hb'; cases hb'
    | some b =>
      obtain ⟨kb, hkb, hnew⟩ := g2 b hbk
      rw [hb'] at hnew
      subst hnew
      have hblk : ∃ k0, HoonMap.get blocks k0 = some b := by
        rw [HoonMap.get_put] at hbk
        by_cases e0 : k = 0
        · rw [if_pos e0] at hbk; cases hbk; exact ⟨o, hs⟩
        · rw [if_neg e0, HoonMap.get_del] at hbk
          by_cases eo : k = o
          · rw [if_pos eo] at hbk; cases hbk
          · rw [if_neg eo] at hbk; exact ⟨k, hbk⟩
      obtain ⟨k0, hb0⟩ := hblk
      unfold keepBlock at hkb
      split at hkb
      · cases hkb
      · obtain ⟨fin, -, e⟩ := Option.map_eq_some_iff.mp hkb
        cases e
        have hr2 : r' ∈ blockDefs (renBlob (fun r => ρ (unproxy cond r)) b) := hr'
        rw [blockDefs_ren] at hr2
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr2
        obtain ⟨hcr, hnr⟩ := hdef k0 b hb0 r hr
        show str.nargs ≤ ρ (unproxy cond r)
        rw [unproxy_none hcr, en]
        apply Classical.byContradiction
        intro hlt2
        exact hnr (rinj_onto hinj nd (fun x hx => en ▸ hlt x hx) (Nat.lt_of_not_le hlt2))
  intro r s _ hsite
  obtain ⟨k, s2⟩ := s
  cases s2 with
  | none =>
    obtain ⟨b, hb, hp⟩ := hsite
    exact key k b hb r (List.mem_append_left _ hp)
  | some i =>
    obtain ⟨b, op, hb, hi, hd⟩ := hsite
    exact key k b hb r (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hi, hd⟩))

/-- `Opt.ArgsFree` of the straight of `+to-straight` from `MidN` of the state. -/
theorem midN_argsFree {g : Comp.Gen TM} {o : Nat} {ned : Need} {str : Straight TM}
    (hM : MidN g o (flattenNeed ned) (fun _ => [])) (h : toStraightF g.cond g.blocks ned o = some str) :
    Opt.ArgsFree str.nargs str.blocks :=
  toStraight_argsFree (fun r hr => (hM.given.2.1 r hr).1) hM.given.1
    (fun k b hb r hr => ⟨hM.proxy.1 k b hb r hr, fun hn => hM.given.2.2 r hn k b hb hr⟩) h

/-- **Behind `+kerf` no block defines the register that `+kerf` returns**, and neither it nor a destination is a
proxy. -/
theorem kerf_defs {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL LS} {s1 s2 : GenSf TM}
    {o sub : Nat} (hsnd : SndOK snd) (hh : Hinted env.cod nm) (hc : CalledM env nm) (hx : Axis10 nm)
    (e1 : runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hP : PreOpt nex s1) (e2 : kerfS nex s1 = some ((o, sub), s2)) :
    HoonMap.get s2.g.cond sub = none ∧ ∀ k b, HoonMap.get s2.g.blocks k = some b → ∀ r ∈ blockDefs b,
      HoonMap.get s2.g.cond r = none ∧ r ≠ sub := by
  obtain ⟨nex', s1', e1', post⟩ := runBodyM_ret hsnd hh hc hx
  rw [e1] at e1'; cases e1'
  have hs1 : NoPart s1 := fun l => by rw [(unary_noSoft e1 e2).2.1]; exact HoonMap.get_empty l
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  obtain ⟨p, g2, eq, kR, hp, -, -, -⟩ := kerf_retF (nex := nex) post.need.look0L post.need.regsL
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).2.1.blk)
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).1) post.th.hop
  have e2' : kerfS nex s1 = some (p, ⟨g2, s1.soft, s1.sofp⟩) := by
    rw [kerfS_lift nex s1 hs1]; simp [Comp.liftS, eq]
  rw [e2] at e2'; cases e2'
  cases hp
  obtain ⟨-, P, FA, hW⟩ := kerf_sh eq hd1 (fun k e hk => (hP.regs.2.2 k e hk).1)
  show HoonMap.get g2.cond s1.g.re = none ∧ ∀ k b, HoonMap.get g2.blocks k = some b → ∀ r ∈ blockDefs b,
      HoonMap.get g2.cond r = none ∧ r ≠ s1.g.re
  have cond2 : ∀ x, x < s1.g.re → HoonMap.get s1.g.cond x = none → HoonMap.get g2.cond x = none := by
    intro x hx hc1
    cases hc2 : HoonMap.get g2.cond x with
    | none => rfl
    | some e =>
      rcases hW.condNew x e hc2 with h1 | ⟨h1, -⟩
      · have h1' : HoonMap.get s1.g.cond x = some e := h1
        rw [hc1] at h1'; cases h1'
      · have h1' : s1.g.re + 1 ≤ x := h1
        omega
  have needlt : ∀ x ∈ needRegs nex, x < s1.g.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact post.need.regs.2 x hx
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
      exact (post.need.ents.1 e he).regs.2 x hxe
  have RAsub : ∀ k x, x ∈ (if k = s1.g.bo then flattenNeed nex.laz.sure.ned else []) ++ entRegsL nex.laz.ents k →
      x ∈ needRegs nex := by
    intro k x hx
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hk : k = s1.g.bo
      · rw [ite_eq_left hk] at hx; exact List.mem_append_left _ hx
      · rw [ite_eq_right hk] at hx; cases hx
    · obtain ⟨e, he, -, hxe⟩ := mem_entRegsL.1 hx
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hxe⟩)
  refine ⟨?_, fun k b hb r hr => ?_⟩
  · cases hc2 : HoonMap.get g2.cond s1.g.re with
    | none => rfl
    | some e =>
      rcases hW.condNew _ e hc2 with h1 | ⟨h1, -⟩
      · have := (hP.regs.2.2 _ e h1).1; omega
      · have h1' : s1.g.re + 1 ≤ s1.g.re := h1
        omega
  · have hbk := hW.blocks k
    rw [hb] at hbk
    have hbk' : some b = (HoonMap.get (HoonMap.put s1.g.blocks s1.g.bo
        (⟨[], [], Termin.hop nex.th⟩ : Blob)) k).map (addB (P k)) := hbk
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hbk'.symm
    have hsplit : r ∈ blockDefs b0 ∨ r ∈ dsts (P k) := by
      have hr' : r ∈ b0.par ++ (P k ++ b0.body).filterMap aliasDst := hr
      rw [List.filterMap_append] at hr'
      rcases List.mem_append.mp hr' with h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inr h2
        · exact Or.inl (List.mem_append_right _ h2)
    rcases hsplit with h1 | h1
    · rw [HoonMap.get_put] at hb0
      by_cases hk : k = s1.g.bo
      · rw [if_pos hk] at hb0
        cases hb0
        cases h1
      · rw [if_neg hk] at hb0
        have hlt := hP.regs.1 k b0 hb0 r (List.mem_append_right _ h1)
        exact ⟨cond2 r hlt (hP.proxy.1 k b0 hb0 r h1), by omega⟩
    · rcases List.mem_append.1 ((hW.perm k).subset h1) with h2 | h2
      · have hn := RAsub k r h2
        have hlt := needlt r hn
        exact ⟨cond2 r hlt (hP.need.2 r hn), by omega⟩
      · obtain ⟨f1, -, f3⟩ := hW.fresh k r h2
        have f1' : s1.g.re + 1 ≤ r := f1
        exact ⟨f3, by omega⟩

open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM in
open Formalization.Tarjan Formalization.Hoon in
/-- **The straight of one run of `+compile-unary` defines no argument register.** -/
theorem unaryP_args (hW : WalkPre) : OptP.UnaryP (fun s => Opt.ArgsFree s.nargs s.blocks) := by
  intro env code nm str hst hno hh hc hx h
  have hsnd := sndOK_sndOf code
  unfold unaryText at h
  obtain ⟨⟨nex, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, e2, h⟩ := Option.bind_eq_some_iff.mp h
  have e3 : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := h
  have hP := hW env code nm nex s1 hst hno hh hc hx e1
  obtain ⟨k1, k2⟩ := kerf_defs hsnd hh hc hx e1 hP e2
  refine toStraight_argsFree (ned := Need.this sub) (fun r hr => ?_) (by simp [flattenNeed])
    (fun k b hb r hr => ⟨(k2 k b hb r hr).1, fun hn => ?_⟩) e3
  · simp only [flattenNeed, List.mem_singleton] at hr
    rw [hr]; exact k1
  · simp only [flattenNeed, List.mem_singleton] at hn
    exact (k2 k b hb r hr).2 hn

end Formalization.SkaModel.Total

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-- **Every compile by arguments gives a straight that defines no argument register**, from "the walk gives
`PreOptN`" and the three steps of the finish. -/
theorem memberQ_args (hW : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) :
    MemberQ (fun _ s => ArgsFree s.nargs s.blocks) := by
  intro hel fre env code b nm keep was prev out hes hno hso hh hc hx hprev hmem
  obtain ⟨nex0, s10, hw⟩ := memberDone_walk hmem
  have hpre := hW env code nm nex0 s10 hes hno hso hh hc hx hw
  cases hbl : b.less with
  | void =>
    unfold memberDone at hmem
    rw [hbl] at hmem
    cases hmem
  | mk cape dat =>
    obtain ⟨nex', s1', nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
      memberRes_ret hso hh hc hx cape dat hel fre
    rw [hw] at hrun
    cases hrun
    obtain ⟨pes, hfin, hpes⟩ := memberDone_str hbl hres hmem
    obtain ⟨s3, g3, g4, h3, hs, h4, h5⟩ := finishS_parts hfin
    have M3 := hC env code nm nex0 s10 cape nedF g2 s3 hes hno hso hh hc hx hw hpre hcol h3
    have M4 := hS env code nm nex0 s10 cape nedF g2 s3 g3 hes hno hso hh hc hx hw hpre hcol h3 M3 hs
    have M5 := bakeMid g3 g4 nex0.th.there nedF (Sock.mk cape dat) bak M4 hbak h4
    have sp3 : StraightPre g3 nex0.th.there := tailStraight_ofS hso hh hc hx hres h3 hs
    have sp4 : StraightPre g4 nex0.th.there := sp3.keep (addOps_gkeep h4)
    cases pes with
    | none => exact midN_argsFree M5 h5
    | some np =>
      obtain ⟨p, k, hpp, hk, hho⟩ := hpes np rfl
      have lab3 := pesLab_of hso hh hc hx hres h3 hs
      have lab4 : ∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo := by
        intro k bl hb4
        obtain ⟨b0, hb0, -⟩ := (addOps_gkeep h4).old k bl hb4
        rw [(addOps_bo_re h4).1]
        exact lab3 k b0 hb0
      have hWp : PesW np bak.1 := pesW_heldOut k fre np _ hho
        (msgOrdKept_pesW bak.1 p ⟨cape, hel⟩ k (bakeNeed_norm hbak) (hprev p hpp) hk)
      obtain ⟨o5, g5, e5, sp5, -⟩ := coerceSoftM_pes sp4 lab4 hWp nb (fun x hx => (M5.given.2.1 x hx).2) b
        (by rw [hbl]; intro e; cases e) (env.ring b)
      obtain ⟨nd5, first⟩ := o5
      have h5' : (coerceSoftM env.mine b (env.ring b) np bak.1 nex0.th.there g4).bind (fun (x : (Need × Nat) × Comp.Gen TM) =>
          toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some out.str := h5
      rw [e5] at h5'
      have M6 := hP g4 g5 nex0.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 e5
      exact midN_argsFree M6 h5'

end Opt
end SkaModel
end Formalization
