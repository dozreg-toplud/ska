import lemmas.Opt.GapStatic
import lemmas.Opt.CelFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CEL-N) from the walk side and the carry through `+coerce-soft` (track OPT, run two)

`CelMember` (`lemmas/Opt/GapStatic.lean`), the named premise (CEL-N) of the top, is a theorem from two named
statements, each about one piece of the compile by arguments:

* `CelLazy` (a theorem since run three: `celLazy`, `lemmas/Opt/CelLazy.lean`): behind `+coerce-lazy` of a member, the view through `unproxy` has the local form
  of the cell guard at the entry block.  It is the walk field `cel` of `PreOptN` (`CelBodyW`,
  `lemmas/Opt/CelWalk.lean`) carried through `+collapse-shape` and `+coerce-lazy`.
* `PesCel` (a theorem: `pesCel`, `lemmas/Opt/CelPes.lean`): `+coerce-soft` keeps the local form, from the entry block of the member to the
  entry block of the pessimized shape (the cell twin of `PesFlat`).

Between the two: `celDone_of_step` (`+soft-done`, a theorem with no named step since run two), `celLocal_addOps`
(the immediates of the bake) and the totality track's `MidN` for the clauses on proxies.

* `celLocal_addOps`: ops with no `%hed` / `%tal` put in front of the entry block keep `CelLocal`.
* **`celMember_of : WalkPreN → CoerceMid → SoftMid → PesMid → SoftPre → CelLazy → PesCel → CelMember`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace QRetO

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill
open Formalization.SkaModel.Glue Formalization.SkaModel.Path

/-- **(CEL) behind `+coerce-lazy`** (a theorem: `celLazy`, `lemmas/Opt/CelLazy.lean`): the local form of the cell guard at the entry block of a
member, on the view through `unproxy`.  From the walk field `cel` of `PreOptN` by the carries through
`+collapse-shape` and `+coerce-lazy`. -/
def CelLazy : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    CelLocal (renView s3.g.blocks (unproxy s3.g.cond)) nex.th.there

/-- **(CEL) through `+coerce-soft`** (a theorem: `pesCel`, `lemmas/Opt/CelPes.lean`): the local form of the cell guard goes from the entry
block of the member to the entry block of the pessimized shape (the hypotheses of `PesMid`). -/
def PesCel : Prop :=
  ∀ (g4 g5 : Comp.Gen TM) (o first : Nat) (ned nd : Need) (b : Bell) (rin : Option Noun) (np : NeedOrd),
    MidN g4 o (flattenNeed ned) (fun _ => []) → StraightPre g4 o →
    (∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo) →
    CelLocal (renView g4.blocks (unproxy g4.cond)) o →
    coerceSoftM b rin np ned o g4 = some ((nd, first), g5) →
    CelLocal (renView g5.blocks (unproxy g5.cond)) first

/-- **Ops with no `%hed` / `%tal` put in front of the entry block keep the local form** (the immediates of the
bake). -/
theorem celLocal_addOps {g g' : Comp.Gen TM} {o : Nat} {ops : List Pole}
    (hops : ∀ p ∈ ops, Glue.splitReg p = Option.none) (h : addOps o ops g = some ((), g'))
    (hL : CelLocal (renView g.blocks (unproxy g.cond)) o) :
    CelLocal (renView g'.blocks (unproxy g'.cond)) o := by
  unfold addOps at h
  split at h
  · cases h; exact hL
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      show CelLocal (renView (HoonMap.put g.blocks o { b with body := ops ++ b.body }) (unproxy g.cond)) o
      intro k c i p s hc hp hs
      rw [renView_put] at hc
      split at hc
      · rename_i ek
        subst ek
        cases hc
        have ebody : (renBlob (unproxy g.cond) { b with body := ops ++ b.body }).body =
            ops.map (renPole (unproxy g.cond)) ++ b.body.map (renPole (unproxy g.cond)) := List.map_append
        rw [ebody] at hp ⊢
        by_cases hi : i < (ops.map (renPole (unproxy g.cond))).length
        · rw [List.getElem?_append_left hi] at hp
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hp)
          rw [splitReg_ren, hops p0 hp0] at hs
          cases hs
        · have hi' := Nat.le_of_not_lt hi
          rw [List.getElem?_append_right hi'] at hp
          rcases hL k (renBlob (unproxy g.cond) b) _ p s (renView_get hb) hp hs with
            ⟨j, hj, hjc, hjw⟩ | ⟨_, he, _⟩
          · left
            refine ⟨j + (ops.map (renPole (unproxy g.cond))).length, by omega, ?_, ?_⟩
            · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hjc
            · intro l hl hli q hq
              rw [List.getElem?_append_right (by omega)] at hq
              exact hjw _ (by omega) (by omega) q hq
          · exact absurd rfl he
      · rcases hL k c i p s hc hp hs with h1 | ⟨h0, he, hpr, hw, hy⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h0, he, hpr, hw, fun o' c' j hc' hj hjk => ?_⟩
          rw [renView_put] at hc'
          split at hc'
          · rename_i eo
            cases hc'
            exact hy o' (renBlob (unproxy g.cond) b) j (by rw [eo]; exact renView_get hb) hj hjk
          · exact hy o' c' j hc' hj hjk

/-- **(CEL-N) from the walk side and the carry through `+coerce-soft`.** -/
theorem celMember_of (hW : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSP : SoftPre)
    (hCL : CelLazy) (hPC : PesCel) : CelMember := by
  intro env code b nm cape dat r st s3 g3 hes hno hso hh hc hx hbl hres h3 hs
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres'⟩ :=
    memberRes_ret hso hh hc hx cape dat
  have hres0 := hres
  rw [hres'] at hres
  cases hres
  have h3' : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) := h3
  have hpre := hW env code nm nex s1 hes hno hso hh hc hx hrun
  have M3 := hC env code nm nex s1 cape nedF g2 s3 hes hno hso hh hc hx hrun hpre hcol h3'
  have M4 := hS env code nm nex s1 cape nedF g2 s3 g3 hes hno hso hh hc hx hrun hpre hcol h3' M3 hs
  obtain ⟨-, T3, -, -⟩ := member_term hso hh hc hx hres0 h3
  have hent : nex.th.there < s3.g.bo := by
    obtain ⟨be, hbe, -⟩ := M3.ent
    exact (T3.loc.lab _ _ hbe).2
  have L3 := hCL env code nm nex s1 cape nedF g2 s3 hes hno hso hh hc hx hrun hpre hcol h3'
  have L4 := celDone_of_step hSP env code nm nex s1 cape nedF g2 s3 g3 hes hno hso hh hc hx hrun hpre hcol h3' M3 hs
    nex.th.there hent L3
  have hsub : ∀ x ∈ flattenNeed bak.1, x ∈ flattenNeed nedF := fun x hx' =>
    (bakeNeed_perm hbak).subset (List.mem_append_left _ hx')
  refine ⟨⟨fun x hx' => (M4.given.2.1 x (hsub x hx')).1, celFront_of_local L4⟩, ?_⟩
  intro g4 p np nd5 first g5 h4 hp hk e5
  have M5 := bakeMid g3 g4 nex.th.there nedF (Sock.mk cape dat) bak M4 hbak h4
  have sp3 : StraightPre g3 nex.th.there := tailStraight_ofS hso hh hc hx hres0 h3 hs
  have sp4 : StraightPre g4 nex.th.there := sp3.keep (addOps_gkeep h4)
  have lab3 := pesLab_of hso hh hc hx hres0 h3 hs
  have lab4 : ∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo := by
    intro k bl hb4
    obtain ⟨b0, hb0, -⟩ := (addOps_gkeep h4).old k bl hb4
    rw [(addOps_bo_re h4).1]
    exact lab3 k b0 hb0
  have M6 := hP g4 g5 nex.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 e5
  have L5 := celLocal_addOps (fun p hp => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp; rfl) h4 L4
  have L6 := hPC g4 g5 nex.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 L5 e5
  exact ⟨fun x hx' => (M6.given.2.1 x hx').1, celFront_of_local L6⟩

end QRetO
end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.QRetO.celMember_of
#print axioms Formalization.SkaModel.Opt.QRetO.celLocal_addOps
#print axioms Formalization.SkaModel.Opt.QRetO.celMember_of
