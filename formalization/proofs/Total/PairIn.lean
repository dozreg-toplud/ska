import proofs.Total.ArgsIn
import proofs.Total.SoftRetFold
import proofs.Total.UnaryRet
import proofs.Sound.Run.HinFinish

/-!
# The straight that a compile hands to `+optimize` has the bracket of the hints

The static bracket (`SkaModel.Safe`, `proofs/Sound/Interpreter/PairOf.lean`) of block `0` of the straight, at no
open hint, by arguments (`MemberQ`) and by subject (`UnaryP`).  It is the statement `SafeIn` of
`proofs/Link/State/PairCore.lean`, from which the part `pair` of the checks follows.

The proof of the bracket through the walk, the finish and `+to-straight` is in `proofs/Sound/Run/Hin*.lean`.  Here
it is put under the statics of a compile, with the text of `memberQ_args` and `unaryP_args`
(`proofs/Total/ArgsIn.lean`):

* by subject, **`unaryP_safe`**: the block of `+kerf` is safe with no hint open (`HK.unary_safe`), no block is at
  the label 0 (`StraightPre.zero`), and `+to-straight` keeps the bracket (`HK.toStraightF_safe`).
* by arguments, **`memberQ_safe`**: behind the load of the baked registers no hint is open at the block of the
  function (`HK.member_emb`; the fold of `+soft-done` runs from a state of the invariant of the open calls, which
  `SoftPre` gives), then `+to-straight`, behind `+coerce-soft` at a pessimized need (`HK.coerceSoftM_safe`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon
open Formalization.SkaModel.Glue Formalization.SkaModel.Path
open Lazy

/-- **The straight of one run of `+compile-unary` has the bracket.** -/
theorem unaryP_safe (hW : WalkPre) : OptP.UnaryP (fun s => SkaModel.Safe s.blocks 0 []) := by
  intro env code nm str hst hno hh hc hx h
  have hsnd := sndOK_sndOf code
  unfold unaryText at h
  obtain ⟨⟨nex, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, e2, h⟩ := Option.bind_eq_some_iff.mp h
  have e3 : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := h
  have hP := hW env code nm nex s1 hst hno hh hc hx e1
  obtain ⟨k1, k2⟩ := kerf_defs hsnd hh hc hx e1 hP e2
  have hs := HK.unary_safe e1 e2
  obtain ⟨b, hb, -⟩ := hs.mid
  have sp := unaryStraight hsnd hh hc hx nex s1 o sub s2 e1 e2 (by rw [hb]; rfl)
  refine HK.toStraightF_safe (ned := Need.this sub) (fun r hr => ?_) e3 sp.zero hs
  simp only [flattenNeed, List.mem_singleton] at hr
  rw [hr]; exact k1

/-- **Every compile by arguments gives a straight with the bracket**, from "the walk gives `PreOptN`", the three
steps of the finish and the invariant of the open calls behind `+coerce-lazy`. -/
theorem memberQ_safe (hW : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSP : SoftPre) :
    MemberQ (fun _ s => SkaModel.Safe s.blocks 0 []) := by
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
      memberRes_ret hso hh hc hx cape dat hel fre (doneFit_of_body hw)
    rw [hw] at hrun
    cases hrun
    obtain ⟨pes, hfin, hpes⟩ := memberDone_str hbl hres hmem
    obtain ⟨s3, g3, g4, h3, hs, h4, h5⟩ := finishS_parts hfin
    have M3 := hC env code nm nex0 s10 cape nedF g2 s3 hes hno hso hh hc hx hw hpre hcol h3
    have M4 := hS env code nm nex0 s10 cape nedF g2 s3 g3 hes hno hso hh hc hx hw hpre hcol h3 M3 hs
    have M5 := bakeMid g3 g4 nex0.th.there nedF (Sock.mk cape dat) bak M4 hbak h4
    have sp3 : StraightPre g3 nex0.th.there := tailStraight_ofS hso hh hc hx hres h3 hs
    have sp4 : StraightPre g4 nex0.th.there := sp3.keep (addOps_gkeep h4)
    obtain ⟨P', hR, hT, -⟩ := hSP env code nm nex0 s10 cape nedF g2 s3 hes hno hso hh hc hx hw hpre hcol h3
    have hA : AllOK env.mine env.need ⟨s3.g, s3.soft, HoonMap.empty⟩ :=
      (hR.allOK hT).noLab fun l => HoonMap.get_empty l
    obtain ⟨W4, V4⟩ := HK.member_emb hw hcol h3 hA hs h4
      (fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; rfl)
    cases pes with
    | none =>
      exact HK.toStraightF_safe (fun r hr => (M5.given.2.1 r hr).1) h5 sp4.zero (V4 _ (HK.emb_safe g4))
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
      have h5' : (coerceSoftM env.mine b (env.ring b) np bak.1 nex0.th.there g4).bind
          (fun (x : (Need × Nat) × Comp.Gen TM) => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some out.str := h5
      rw [e5] at h5'
      have M6 := hP g4 g5 nex0.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 e5
      exact HK.toStraightF_safe (fun r hr => (M6.given.2.1 r hr).1) h5' sp5.zero (HK.coerceSoftM_safe W4 e5 V4)

end Formalization.SkaModel.Total
