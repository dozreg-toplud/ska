import lemmas.Link.Drv.MemModel
import lemmas.Link.Drv.SoftRingRun
import lemmas.Fin.FinKeep
import lemmas.Fin.FinLeaves
import lemmas.Fin.FinShapeSum
import lemmas.RunS.SoftKeeps
import lemmas.RunS.RunKeepsDrop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `memberDone` at a bell with no entry, opened into the member step (track DRV, run six, 2026-12-24)

`memDone_steps` (`MemModel.lean`) takes the equations of the model's steps one by one.  Here they are read off ONE
equation, `memberDone env snd b nm keep was none NeedOrd.none = some o` (`lemmas/Run/Model/Ska/Member.lean`: the
compile of a member with no entry in `map-local`, `top` empty), and the walk's product `(nex, s1)`:

* by `memberRes_steps` (`lemmas/Fin/FinCompose.lean`), `RunSpec.Drv.memberRes_surEq` (`lemmas/Fin/FinShapeSum.lean`: the
  equation of `+sure-of`) and `finishS_steps`;
* `memDone_open`: the roll gate of `final` returns `[(put m b o.str) cache(sureSet c2 b o.sur)]`.

Of the Nock there is left, as hypotheses in the texts of `S/drv/r5/CALLEE-TEXTS.md` at the door that `member`
builds (`memDoorK .. scN lsN jhN (mapN mN) b.toNoun`), at the library `rpLib`, with the formulas of `MemLink.lean`:

* `hT3` (`+coerce-lazy`, owner k21), `hT4` (`+soft-done`; a theorem at the caller, `ht4_drv` of `MemT4.lean`), `hT5` (`+to-straight`,
  owner PS then PG);
* `hi`, `hr`: the PRODUCTS of `+inlined` (T1) and of the gate of `+run` (T2) on the sample of `member`, in plain
  `nock` (their links are composed in `MemRun.lean`).

`hT4` is asked at a gen with `SoftRing` only (run nine); `memDone_open` supplies it by `softRing_done` (the walk
`SR.runLCS2_softQ`, `lemmas/Run/SoftRingWalk.lean`) from `hrg`: the rings of the environment are nouns of rings
(at the poke: `ColeRing` of `call.cole.jets`, track RING).

Of the model nothing is left: `s1.g.drop = false` (the walk keeps the mode) is `runModel_drop_gen0`
(`lemmas/RunS/RunKeepsDrop.lean`, helper k24), and `g3.drop = false` follows by `MemberSteps.run_to_done` and
`softDone_keeps`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- The noun of a bell whose sock is known. -/
theorem bell_toNoun {b : Bell} {cape : Cape} {dat : Noun} (h : b.less = Sock.mk cape dat) :
    b.toNoun = C (C cape.toNoun dat) b.fol := by
  unfold Bell.toNoun
  rw [h]
  rfl

/-- **The member step from the model's `memberDone`**, at a bell with no entry in `map-local`. -/
theorem memDone_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (keep : Bool)
    (was : Option NeedOrd) (o : MemOut TM)
    (ho : memberDone env snd b nm keep was Option.none NeedOrd.none = some o)
    (hrg : ∀ (b : Bell) (u : Noun), env.ring b = some u → (ringOfNoun u).toNoun = u)
    (mN : FinMap Bell (Straight TM)) (hprev : Treap.get mN b = none) (cN : Noun) (c2 : CacheX)
    (hwas : Treap.get c2.rest.sure b = was)
    (dn kd F scN lsN jhN crest0 : Noun) {nmN c1N : Noun}
    (nex : NextL LS) (s1 : GenSf TM)
    (hrunM : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hi : nock (C inlFol (C (C b.toNoun (C lsN (C jhN cN))) drvK)) inlFol = some (C nmN c1N))
    (hr : nock (C runFol (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (C (A 0) (A 0)))))
        (memDoorK (memGen0 c1N) scN lsN jhN (mapN mN) b.toNoun))) runFol =
      some (C (nextNoun nex) (genSfNoun s1 (Frame.cacheNoun c2) (A 0))))
    (hT3 : ∀ (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) (g : GenSf TM) (cN : Noun), g.g.drop = false →
      ∀ r, coerceLazyLS ned less o laz g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C clFol (C (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
          (memDoorK (genSfNoun g cN (A 0)) scN lsN jhN (mapN mN) b.toNoun))) clFol =
          some (Tone.zero (genSfNoun r.2 cN (A 0))))
    (hT4 : ∀ (g : GenSf TM) (cN : Noun), g.g.drop = false → SoftRing g →
      ∀ g', softDone softEmit TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (memDoorK (genSfNoun g cN (A 0)) scN lsN jhN (mapN mN) b.toNoun) sdFol =
          some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (A 0)))))
    (hT5 : ∀ (g : Gen TM) (fr : Noun) (ned : Need) (o : Nat), g.drop = false →
      ∀ s, toStraightF g.cond g.blocks ned o = some s → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C tsFol (C (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0)) (C (A 0) (A o))))
          (memDoorK (genNoun g fr) scN lsN jhN (mapN mN) b.toNoun))) tsFol =
          some (Tone.zero (Straight.toNoun s))) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) drvK) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b o.str)) (Frame.cacheNoun (sureSet c2 b o.sur))) := by
  have hd1 : s1.g.drop = false := runModel_drop_gen0 env snd nm nex s1 hrunM
  unfold memberDone at ho
  cases hless : b.less with
  | void => rw [hless] at ho; cases ho
  | mk cape dat =>
    rw [hless] at ho
    simp only at ho
    obtain ⟨⟨r, st⟩, hres, hfin⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨str, hfs, rfl⟩ := Option.map_eq_some_iff.mp hfin
    have hsur := RunSpec.Drv.memberRes_surEq hres
    obtain ⟨nex', s1', g2, hrun', hcol, hbak, hlaz, hoo, rfl⟩ := memberRes_steps hres
    rw [hlaz] at hsur
    rw [hrunM] at hrun'
    cases hrun'
    obtain ⟨s3, g3, g4, hco, hdn, himm, hfp⟩ := finishS_steps hfs
    rw [hlaz, hoo] at hco
    rw [hoo] at himm hfp
    have hless' : b.less = Sock.mk cape dat := hless
    have hbak' : bakeNeed r.nedFinal b.less = some r.bak := by rw [hless']; exact hbak
    -- the states of the compile, as a record
    let St : MemberSteps env snd b nm Option.none str :=
      { cape := cape, dat := dat, nex := nex, s1 := s1, nedF := r.nedFinal, g2 := g2, bak := r.bak, s3 := s3,
        g3 := g3, g4 := g4, less := hless', run := hrunM, col := hcol, bake := hbak', coerce := hco, done := hdn,
        imm := himm, fin := hfp }
    have hg2 : g2.drop = false := by
      have e : g2 = { s1.g with re := g2.re } := St.alloc.1
      rw [e]
      exact hd1
    have hd3s : s3.g.drop = false := (St.run_to_done.2.1).trans hd1
    have hd3 : g3.drop = false := ((softDone_keeps TreapMap.tap hdn).2).trans hd3s
    have hd4 : g4.drop = false := (drop_of himm).trans hd3
    have hbN := bell_toNoun hless'
    rw [hbN] at hi hr hT3 hT4 hT5
    have hl := nock_of_minkR (hT3 r.nedFinal cape nex.th.there nex.laz ⟨g2, s1.soft, s1.sofp⟩ (Frame.cacheNoun c2)
      hg2 ((), s3) hco (A 0) [])
    have hd := nock_of_minkR (hT4 s3 (Frame.cacheNoun c2) hd3s (softRing_done hrg hrunM (st := ⟨g2, s1.soft, s1.sofp⟩) rfl hco) g3 hdn (A 0) [])
    have ht := nock_of_minkR (hT5 g4 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (A 0)) r.bak.1 nex.th.there
      hd4 str hfp (A 0) [])
    have key := memDone_steps b cape dat hless' keep mN hprev cN c2 dn kd F scN lsN jhN crest0 nex s1 r.nedFinal g2
      r.bak r.sur s3 g3 g4 str hd1 hd3 hcol hbak hsur himm hi hr hl hd ht
    rw [hwas] at key
    exact key

end Formalization.Link

#print axioms Formalization.Link.memDone_open
