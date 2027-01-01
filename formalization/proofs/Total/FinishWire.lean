import proofs.Total.BakeMid
import proofs.Total.EntRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `FinishOpt` from the statements of the steps

`FinishOpt` (`PreOptN.lean`): the steps behind the walk of the compile by arguments take `PreOptN` to `OptPre` of
the straight of `member`.  `FinishMid.lean` cuts it into one statement per step.  Here they are put together:

* `BakeMid` (`bakeMid`, `BakeMid.lean`) and `StraightN` (`straightN`, `StraightMap.lean`) are theorems;
* `StraightPre` at each state is a theorem already: behind `+soft-done` (`tailStraight_ofS`), through the load
  (`StraightPre.keep`), behind `+coerce-soft` (`coerceSoftM_pes`, with (PES-W) from the strictly normal previous
  shape); the blocks are below `bo-gen` (`pesLab_of`);
* **left as premises**: `CoerceMid` (`+collapse-shape` and `+coerce-lazy`), `SoftMid` (`+soft-done`), `PesMid`
  (`+coerce-soft`).

`finishOpt_of_steps : CoerceMid → SoftMid → PesMid → FinishOpt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

/-- `member` at `%done` that returns has run `finish`, at `~` or at a shape that `+held-out` made of what
`+msg-need-ord-kept` gave. -/
theorem memberDone_str {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM} {cape : Cape} {dat : Noun}
    (hbl : b.less = Sock.mk cape dat) {r : MemRes LS} {st : GenSf TM}
    (hres : memberRes env snd nm (Sock.mk cape dat) hel fre = some (r, st))
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) :
    ∃ pes : Option NeedOrd, finishS env.ring env.mine TreapMap.tap b cape r pes st = some out.str ∧
      ∀ np, pes = some np →
        ∃ p k, prev = some p ∧ msgOrdKept r.needNew p ⟨cape, hel⟩ = some k ∧ heldOut k fre = some np := by
  unfold memberDone at h
  rw [hbl] at h
  simp only [hres, Option.bind_some] at h
  cases prev with
  | none =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact ⟨Option.none, hs, fun np e => by cases e⟩
  | some p =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨np, ⟨k, hk, hho⟩, s, hs, rfl⟩ := h
    refine ⟨_, hs, ?_⟩
    intro np' e
    by_cases c : np = r.needNew
    · rw [ite_eq_left c] at e; cases e
    · rw [ite_eq_right c] at e; cases e; exact ⟨p, k, rfl, hk, hho⟩

/-- `finish` that returns has run its four steps. -/
theorem finishS_parts {ring : Bell → Option Ring} {b : Bell} {cape : Cape} {r : MemRes LS} {pes : Option NeedOrd}
    {st : GenSf TM} {str : Straight TM} (h : finishS ring mine TreapMap.tap b cape r pes st = some str) :
    ∃ s3 g3 g4, coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) ∧
      softDone (softEmit mine) TreapMap.tap s3 = some g3 ∧
      addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4) ∧
      finPes ring mine (pes.map fun np => (b, np)) r.bak.1 r.o g4 = some str := by
  unfold finishS at h
  obtain ⟨⟨u, s3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  cases u
  obtain ⟨g3, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, g4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  cases u
  exact ⟨s3, g3, g4, h3, hs, h4, h⟩

/-- **`FinishOpt` from the three statements of its steps** (each is a theorem of another file). -/
theorem finishOpt_of_steps (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) : FinishOpt := by
  intro hel fre env code b nm keep was prev out nex s1 hes hno hso hh hc hx hprev hw hpre hmem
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
    have M3 := hC env code nm nex s1 cape nedF g2 s3 hes hno hso hh hc hx hw hpre hcol h3
    have M4 := hS env code nm nex s1 cape nedF g2 s3 g3 hes hno hso hh hc hx hw hpre hcol h3 M3 hs
    have M5 := bakeMid g3 g4 nex.th.there nedF (Sock.mk cape dat) bak M4 hbak h4
    have sp3 : StraightPre g3 nex.th.there := tailStraight_ofS hso hh hc hx hres h3 hs
    have sp4 : StraightPre g4 nex.th.there := sp3.keep (addOps_gkeep h4)
    cases pes with
    | none => exact straightN g4 nex.th.there bak.1 out.str sp4 M5 h5
    | some np =>
      obtain ⟨p, k, hpp, hk, hho⟩ := hpes np rfl
      have lab3 := pesLab_of hso hh hc hx hres h3 hs
      have lab4 : ∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo := by
        intro k bl hb4
        obtain ⟨b0, hb0, -⟩ := (addOps_gkeep h4).old k bl hb4
        rw [(addOps_bo_re h4).1]
        exact lab3 k b0 hb0
      have hW : PesW np bak.1 := pesW_heldOut k fre np _ hho
        (msgOrdKept_pesW bak.1 p ⟨cape, hel⟩ k (bakeNeed_norm hbak) (hprev p hpp) hk)
      obtain ⟨o5, g5, e5, sp5, -⟩ := coerceSoftM_pes sp4 lab4 hW nb (fun x hx => (M5.given.2.1 x hx).2) b
        (by rw [hbl]; intro e; cases e) (env.ring b)
      obtain ⟨nd5, first⟩ := o5
      have h5' : (coerceSoftM env.mine b (env.ring b) np bak.1 nex.th.there g4).bind (fun (x : (Need × Nat) × Comp.Gen TM) =>
          toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some out.str := h5
      rw [e5] at h5'
      have M6 := hP g4 g5 nex.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 e5
      exact straightN g5 first nd5 out.str sp5 M6 h5'

end Formalization.SkaModel.Total
