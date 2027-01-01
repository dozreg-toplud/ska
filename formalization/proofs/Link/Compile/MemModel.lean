import proofs.Link.Compile.MemRows
import proofs.Link.Molds.Soft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The member step on the model's states

`memDone_compileSccContext` (`MemLink.lean`) speaks of nouns.  Here its nouns are the encoders of the states that the model of
`member` goes through (`memberRes`, `finishS` of `proofs/Model/Ska/Member.lean`): the `next` and the state `s1`
behind `+run`, the need `nedF` and the state `g2` of `+collapse-shape`, the baked need, `.sur`, the states `s3`,
`g3`, `g4` of `+coerce-lazy`, `+soft-done`, `+add-ops`.  The five callees with a row are proved (`MemRows.lean`), so
of the Nock there is left, each as ONE equation in plain `nock` at these states:

* `hi`: `+inlined` on the sample of `member` (T1);
* `hr`: the gate of `+run` on the bunt of `gen` with `cache.gen` set (T2);
* `hl`: `+coerce-lazy` (T3); `hd`: `+soft-done` (T4); `ht`: `+to-straight` (T5);

and of the model: the equations of the steps, and `drop = false` of `s1` and of `g3` (`hd1`, `hd3`: the walk of
`+run` and `+soft-done` keep the mode). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- The bunt of `gen` with `cache.gen` set is the noun of the model's first state. -/
theorem memGen0_eq (c1N mineN : Noun) :
    memGen0 c1N mineN = genSfNoun (GenSf.ofGen (gen0 : Gen (TreapMap mugF))) c1N (C (A 0) mineN) := rfl

/-! ## What `member` reads of the two tables of the member

Hoon 4142 to 4300: the entry of the member in `held.long-ska`, `(~(gut by held.long-ska) b [| |])`, and its entry in
`rets.cache` behind `+inlined`, `(~(got by rets.cache) b)`. -/

/-- The noun of `long-ska` gives the bell the pair `[hel fre]`. -/
def HeldRead (lsN bN : Noun) (p : Cape × Cape) : Prop :=
  ∃ heldN, slot? 15 lsN = some heldN ∧
    nock (C by.gut.battery (C (C bN (C (A 1) (A 1))) (C by.battery (C heldN layer2)))) by.gut.battery =
      some (C p.1.toNoun p.2.toNoun)

/-- The noun of a cache has the entry `mi` of the bell in `rets.cache`. -/
def RetsRead (cN bN : Noun) (mi : Rets) : Prop :=
  ∃ retsN, slot? 30 cN = some retsN ∧
    nock (C by.got.battery (C bN (C by.battery (C retsN layer2)))) by.got.battery = some mi.toNoun

theorem heldRead_long (codeN jetsN callsN : Noun) (held : FinMap Bell (Cape × Cape)) (b : Bell) :
    HeldRead (C codeN (C jetsN (C callsN (FinMap.toNoun Frame.heldNoun held)))) b.toNoun
      (Treap.gut held b (Cape.no, Cape.no)) := by
  refine ⟨FinMap.toNoun Frame.heldNoun held, by simp [slot?, axisPath, axisPathFuel, slotAtPath], ?_⟩
  refine (nock_of_minkR (gutByT_link rpLib Frame.heldNoun held b (C (A 1) (A 1)) (A 0) [])).trans ?_
  unfold Treap.gut
  cases Treap.get held b <;> rfl

theorem retsRead_cache {c : CacheX} {b : Bell} {mi : Rets} (h : Treap.get c.rest.rets b = some mi) :
    RetsRead (Frame.cacheNoun c) b.toNoun mi :=
  ⟨FinMap.toNoun Rets.toNoun c.rest.rets, by simp [Frame.cacheNoun, slot?, axisPath, axisPathFuel, slotAtPath],
    nock_of_minkR (gotByT_link rpLib Rets.toNoun c.rest.rets b mi (A 0) [] h)⟩

/-- The loads of the baked registers, as `member` writes them (`[%imm v reg]`). -/
theorem immList_eq (imm : List (Nat × Noun)) :
    listNoun Pole.toNoun (imm.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) =
      listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm := by
  induction imm with
  | nil => rfl
  | cons a t ih => simp only [List.map, listNoun, ih]; rfl

/-- **The member step on the model's states.** -/
theorem memDone_steps (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (hprev : Treap.get mN b = none) (cN : Noun) (c2 : CacheX)
    (dn kd F scN lsN jhN crest0 : Noun) {nmN c1N : Noun} {hel fre : Cape} {mi : Rets}
    (hheld : HeldRead lsN (C (C cape.toNoun dat) b.fol) (hel, fre))
    (hrets : RetsRead c1N (C (C cape.toNoun dat) b.fol) mi)
    (nex : NextL LS) (s1 : GenSf (TreapMap mugF)) (nedF : Need) (g2 : Gen (TreapMap mugF))
    (bak : Need × List (Nat × Noun)) (sur : NeedOrd) (s3 : GenSf (TreapMap mugF)) (g3 g4 : Gen (TreapMap mugF))
    (str : Straight TM)
    (hd1 : s1.g.drop = false) (hd3 : g3.drop = false)
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hbak : bakeGo nedF (Sock.mk cape dat) [] = some bak)
    (hsur : sureOfS (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (himm : addOps nex.th.there (bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4))
    (hi : nock (C inlFol (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) compileSccContext)) inlFol = some (C nmN c1N))
    (hr : nock (C runFol (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
        (memDoorK (memGen0 c1N mi.toNoun) scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) runFol =
      some (C (nextNoun nex) (genSfNoun s1 (Frame.cacheNoun c2) (C (A 0) mi.toNoun))))
    (hl : nock (C clFol (C (C (needNoun nedF) (C (A nex.th.there) (C (lazyNoun nex.laz) cape.toNoun)))
        (memDoorK (genSfNoun ⟨g2, s1.soft, s1.sofp⟩ (Frame.cacheNoun c2) (C (A 0) mi.toNoun)) scN lsN jhN (mapN mN)
          (C (C cape.toNoun dat) b.fol)))) clFol = some (genSfNoun s3 (Frame.cacheNoun c2) (C (A 0) mi.toNoun)))
    (hd : nock (memDoorK (genSfNoun s3 (Frame.cacheNoun c2) (C (A 0) mi.toNoun)) scN lsN jhN (mapN mN)
        (C (C cape.toNoun dat) b.fol)) sdFol =
      some (genNoun g3 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun))))
    (ht : nock (C tsFol (C (C (A 1954047342) (C (C (C (needNoun bak.1) (A 0)) (A 0)) (C (A 0) (A nex.th.there))))
        (memDoorK (genNoun g4 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun))) scN lsN jhN (mapN mN)
          (C (C cape.toNoun dat) b.fol)))) tsFol = some (Straight.toNoun str)) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) compileSccContext) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))) := by
  obtain ⟨heldN, hls, hhg⟩ := hheld
  obtain ⟨retsN, hrs, hmn⟩ := hrets
  have hk := col_run s1.g (Frame.cacheNoun c2) (HoonMap.toNoun softCallNoun s1.soft)
    (HoonMap.toNoun softPartNoun s1.sofp) mi.toNoun scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol) nex
    ⟨cape, hel⟩ fre hd1 _ hcol
  have hb := bak_run nedF (Sock.mk cape dat) bak hbak
  have hs := sur_run ⟨needToOrd nex.laz.sure.ned, nex.laz.sure.lok⟩ cape sur hsur
  have ha := ao_run g3 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun)) scN lsN jhN (mapN mN)
    (C (C cape.toNoun dat) b.fol) nex.th.there _ hd3 _ himm
  rw [immList_eq] at ha
  exact memDone_compileSccContext b cape dat hless keep mN hprev cN c2 sur str dn kd F scN lsN jhN crest0 bak.2
    hls hhg hrs hmn hi hr hk hb (nto_run nex.laz.sure.ned) (nto_run bak.1) hs hl hd ha ht

end Formalization.Link
