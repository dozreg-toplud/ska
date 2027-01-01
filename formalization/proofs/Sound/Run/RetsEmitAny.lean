import proofs.Sound.Run.RetsEmitFinish

/-!
# The clause of products in parts, at every table that has the entries the compile read

`memberDone_rets` and `unary_rets` (`RetsEmitFinish.lean`) give `RetsWf` at one table: the table of the
environment, with one noun where it has no entry.  Their proofs read the table only through `EnvR`, "an entry of
the environment is the entry of the table".  So the straight is well formed at EVERY table that has the entries
of the environment (`memberDone_retsP`, `unary_retsP`), whatever it holds at the other bells.

This is how the proof learns that the code names no bell without an entry where a shape matters: two tables that
differ at such a bell cannot both pass the comparison of a tail call.
-/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Opt (opCls)
open Formalization.Compiler (TreapMap)

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Par}

/-- The run of `member`, at a table with the entries of the environment. -/
theorem memberRes_retsP {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {hel fre : Cape}
    {r : MemRes LS} {st : GenSf TM} (he : EnvR P env) (hm : retsMine false env = P.s)
    (e : memberRes env snd nm less hel fre = some (r, st)) : InvS P st := by
  unfold memberRes at e
  split at e
  · cases e
  · obtain ⟨⟨nex, g1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨⟨nedF, laz, o⟩, g2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bak, h3, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨sur, h4, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have i1 := ((ok_runModel he hm nm CGoalL.done []).keep _ nex g1 h1
      ⟨BlocksOK.empty _, SoftsOK.empty _⟩).1
    exact ⟨((ok_collapseShapeS nex (OkTriv.triv _ _) _ trivial _ trivial).keep g1.g _ g2 h2 i1.1).1, i1.2⟩

/-- **`member` at `%done`**, at a table with the entries of the environment and at the shape `mine.gen`. -/
theorem memberDone_retsP {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {hel fre : Cape}
    {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM} (he : EnvR P env)
    (hm : retsMine false env = P.s)
    (e : memberDone env snd b nm hel fre keep was prev topB = some out) : RetsWf P.R P.s out.str.blocks := by
  refine BlocksOK.wf ?_
  have hm' : env.mine = P.s := hm
  unfold memberDone at e
  split at e
  · cases e
  · obtain ⟨⟨r, st⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    have hi := memberRes_retsP he hm h1
    dsimp only at e
    split at e
    · obtain ⟨s, h2, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact finishS_rets env.ring hm' (fun m o c h => (TreapMap.mem_tap m o c).1 h) _ r _ hi h2
    · obtain ⟨np, h2, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨s, h3, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact finishS_rets env.ring hm' (fun m o c h => (TreapMap.mem_tap m o c).1 h) _ r _ hi h3

/-- **`+compile-unary`**, at a table with the entries of the environment: the function returns one noun. -/
theorem unary_retsP {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {s : Straight TM} (he : EnvR P env)
    (hm : retsMine true env = P.s)
    (e : ((runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, s1) =>
      (kerfS nex s1).bind fun ((o, sub), s2) => toStraightF s2.g.cond s2.g.blocks (Need.this sub) o) = some s) :
    RetsWf P.R P.s s.blocks := by
  refine BlocksOK.wf ?_
  obtain ⟨⟨nex, s1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨⟨o, sub⟩, s2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
  have i1 := ((ok_runModel he hm nm CGoalL.done []).keep _ nex s1 h1
    ⟨BlocksOK.empty _, SoftsOK.empty _⟩).1
  exact toStraightF_rets ((ok_kerfS nex (OkTriv.triv _ _)).keep s1 _ s2 h2 i1).1.1 e

end Formalization.SkaModel.RW
