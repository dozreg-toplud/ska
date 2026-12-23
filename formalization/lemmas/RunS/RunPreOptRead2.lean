import lemmas.RunS.RunPreOptRead
import lemmas.Total.CoerceMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# More conjuncts of `PreOptN` read off the walk's invariant

Track RN1, run forty-one, 2026-12-23.  After `nodef`, `bond`, `qreg` (`lemmas/RunS/RunPreOptRead.lean`): four
more conjuncts of track TOT's `PreOptN nex s` are fields of the walk's `Post` as they stand, and the part of
`qsrc` that speaks of the entries at soft labels is (FAM-HOME).

* `need`: `Post.nodup`, `Post.ncond` (`needRegs nex` is `lazyRegs nex.laz`, `needRegs_eq`);
* `th`: `Post.th_args`, `Post.th_blk`;
* `regs`: `StOK.defs`, `StOK.uses`, `StOK.cond`, word for word;
* `nreq`: (ONCE) of the need handed back (`NoDef.req`), through TOT's `dsts_reqOps1`;
* `qsrc` AT THE REGISTERS OF AN ENTRY AT A SOFT LABEL: such a register is in the family of the call that the label
  names ((PEND-FAM)), and a register of a family is the source of no request (`Home.src` of (FAM-HOME)); through
  TOT's `reads_reqOps1`.  It takes (FAM-HOME) of the state before, which the first state of the walk has.
* `rsrc` (the source of a request is no register of the need of a request): (FAM-HOME) again, a register of the
  need of a request being in the family of its call.
  NOT covered: `qsrc` at a register of the sure part or of an entry at a block (no invariant of the walk says that
  the source of a request is no such register).

This leaf imports `lemmas/Total` and is NOT imported by `lemmas/RunS/All.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Total (needRegs reqOps)
open Lazy

set_option linter.unusedSectionVars false

theorem needRegs_eq (nex : NextL LS) : needRegs nex = lazyRegs nex.laz := by
  unfold needRegs lazyRegs about entries
  simp only [List.flatMap_cons, List.flatMap_map]

/-- **`need`, `th`, `regs`, `nreq` of `PreOptN` from the post of a call of `$`.** -/
theorem preOptRead2_post {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) :
    ((needRegs nex).Nodup ∧ ∀ r ∈ needRegs nex, HoonMap.get sb.g.cond r = none) ∧
    (∀ b, HoonMap.get sb.g.blocks nex.th.there = some b → nex.th.args.length = b.par.length) ∧
    ((∀ o b, HoonMap.get sb.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < sb.g.re) ∧
      (∀ o b, HoonMap.get sb.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < sb.g.re) ∧
      ∀ k e, HoonMap.get sb.g.cond k = some e → k < sb.g.re ∧ e.1 < sb.g.re) ∧
    (∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps sb.soft k).filterMap Opt.aliasDst) := by
  refine ⟨⟨by rw [needRegs_eq]; exact P.nodup, fun r hr => P.ncond r (needRegs_lazy nex hr)⟩, fun b hb => ?_,
    ⟨P.ok.defs, P.ok.uses, P.ok.cond⟩, fun r hr k hk => ?_⟩
  · obtain ⟨b', hb', hp⟩ := P.th_blk
    rw [get_unpM, hb] at hb'
    cases hb'
    have hp' : b.par = [] := List.map_eq_nil_iff.1 hp
    rw [P.th_args, hp']
    rfl
  · obtain ⟨x, e, q, hx, -, hq, hrq⟩ := Total.dsts_reqOps1 (show r ∈ Total.dsts (reqOps sb.soft k) from hk)
    exact (P.once r (needRegs_lazy nex hr)).req x e hx q hq hrq

/-- **`qsrc` of `PreOptN` at the registers of an entry at a soft label**, from (FAM-HOME) before the call. -/
theorem qsrcSoft_post {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hF : FamHome sa) :
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get sb.sofp e.o = some p → ∀ x ∈ flattenNeed e.sure.ned,
      ∀ k op r, op ∈ reqOps sb.soft k → r ∈ Opt.aliasReads op → unproxy sb.g.cond r ≠ x := by
  intro e he p hp x hx k op r hop hr
  obtain ⟨⟨hH, -, hPend⟩, -⟩ := P.fam hF
  obtain ⟨c, hc, hfam⟩ := hPend e he p hp x hx
  obtain ⟨y, e', q, hy, -, hq, rfl⟩ := Total.reads_reqOps1 hop hr
  exact (hH p.o c hc x hfam).src y e' hy q hq

/-- **`rsrc` of `PreOptN`** (the source of a request is no register of the need of a request, of any open call),
from (FAM-HOME) before the call: a register of the need of a request is in the family of its call, and a register
of a family is the source of no request (`Home.src`). -/
theorem rsrc_post {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hF : FamHome sa) :
    ∀ k k' op r, op ∈ reqOps sb.soft k → r ∈ Opt.aliasReads op →
      unproxy sb.g.cond r ∉ (reqOps sb.soft k').filterMap Opt.aliasDst := by
  intro k k' op r hop hr hm
  obtain ⟨⟨hH, -, -⟩, -⟩ := P.fam hF
  obtain ⟨y, e', q, hy, -, hq, rfl⟩ := Total.reads_reqOps1 hop hr
  obtain ⟨x, e, q', hx, -, hq', hrq⟩ := Total.dsts_reqOps1 (show _ ∈ Total.dsts (reqOps sb.soft k') from hm)
  exact (hH x e hx _ (Or.inr (Or.inl ⟨q', hq', hrq⟩))).src y e' hy q hq rfl

/-- `rsrc` at the state that `+run` toward `%done` hands back, under the statics. -/
theorem run_rsrc_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    ∀ k k' op r, op ∈ reqOps s1.soft k → r ∈ Opt.aliasReads op →
      unproxy s1.g.cond r ∉ (reqOps s1.soft k').filterMap Opt.aliasDst := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using hrun
  have H := (closesPA_empty (gul := gul) (ans := default) (Ev := False) hst hsound hcl).flat CGoalL.done []
    (GenSf.ofGen gen0) s1 nex h' trivial (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact rsrc_post H.2.1 (FamHome.ofNone fun x => HoonMap.get_empty x)

/-- **The same at the state that `+run` toward `%done` hands back, under the statics** (the closure at the empty
table), from the first state of the walk. -/
theorem run_preOptRead2_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (((needRegs nex).Nodup ∧ ∀ r ∈ needRegs nex, HoonMap.get s1.g.cond r = none) ∧
      (∀ b, HoonMap.get s1.g.blocks nex.th.there = some b → nex.th.args.length = b.par.length) ∧
      ((∀ o b, HoonMap.get s1.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s1.g.re) ∧
        (∀ o b, HoonMap.get s1.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s1.g.re) ∧
        ∀ k e, HoonMap.get s1.g.cond k = some e → k < s1.g.re ∧ e.1 < s1.g.re) ∧
      (∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps s1.soft k).filterMap Opt.aliasDst)) ∧
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → ∀ x ∈ flattenNeed e.sure.ned,
      ∀ k op r, op ∈ reqOps s1.soft k → r ∈ Opt.aliasReads op → unproxy s1.g.cond r ≠ x := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using hrun
  have H := (closesPA_empty (gul := gul) (ans := default) (Ev := False) hst hsound hcl).flat CGoalL.done []
    (GenSf.ofGen gen0) s1 nex h' trivial (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact ⟨preOptRead2_post H.2.1, qsrcSoft_post H.2.1 (FamHome.ofNone fun x => HoonMap.get_empty x)⟩

/-- **The twin of `run_rsrc_static` at `mono` `&`.**  No hypothesis of the class. -/
theorem run_rsrc_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    ∀ k k' op r, op ∈ reqOps s1.soft k → r ∈ Opt.aliasReads op →
      unproxy s1.g.cond r ∉ (reqOps s1.soft k').filterMap Opt.aliasDst :=
  rsrc_post (run_post_static_H (gul := gul) hst hsound hrun).2 (FamHome.ofNone fun x => HoonMap.get_empty x)

/-- **The twin of `run_preOptRead2_static` at `mono` `&`.**  No hypothesis of the class. -/
theorem run_preOptRead2_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (((needRegs nex).Nodup ∧ ∀ r ∈ needRegs nex, HoonMap.get s1.g.cond r = none) ∧
      (∀ b, HoonMap.get s1.g.blocks nex.th.there = some b → nex.th.args.length = b.par.length) ∧
      ((∀ o b, HoonMap.get s1.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s1.g.re) ∧
        (∀ o b, HoonMap.get s1.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s1.g.re) ∧
        ∀ k e, HoonMap.get s1.g.cond k = some e → k < s1.g.re ∧ e.1 < s1.g.re) ∧
      (∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps s1.soft k).filterMap Opt.aliasDst)) ∧
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → ∀ x ∈ flattenNeed e.sure.ned,
      ∀ k op r, op ∈ reqOps s1.soft k → r ∈ Opt.aliasReads op → unproxy s1.g.cond r ≠ x :=
  have P := (run_post_static_H (gul := gul) hst hsound hrun).2
  ⟨preOptRead2_post P, qsrcSoft_post P (FamHome.ofNone fun x => HoonMap.get_empty x)⟩

#print axioms Formalization.SkaModel.RunSpec.run_rsrc_static_H
#print axioms Formalization.SkaModel.RunSpec.run_preOptRead2_static_H
#print axioms Formalization.SkaModel.RunSpec.preOptRead2_post
#print axioms Formalization.SkaModel.RunSpec.qsrcSoft_post
#print axioms Formalization.SkaModel.RunSpec.run_preOptRead2_static
#print axioms Formalization.SkaModel.RunSpec.rsrc_post
#print axioms Formalization.SkaModel.RunSpec.run_rsrc_static

/-! ## `par`, `two`, `arity`, `some`: the pass (BLK-SHAPE) (run forty-three, 2026-12-23)

The field `shape` of `Post` (`BlkShape`, `RunBlkShape.lean`) carries the four clauses of `PreOptN` that speak of
the parameters of a block and of the arguments of its jumps, and (DANGL), across every step of the walk. -/

/-- The first state of the walk has no block. -/
theorem blkShape_gen0 : BlkShape (GenSf.ofGen gen0 : GenSf TM) :=
  ⟨fun o b hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
    fun o b j hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
    fun o b j b2 hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
    fun o b j hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
    fun o b j hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg⟩

/-- **`par`, `two`, `arity`, `some` of `PreOptN`, in track TOT's texts, from `BlkShape`.** -/
theorem blkShape_preOptN {s : GenSf TM} (h : BlkShape s) :
    (∀ o b, HoonMap.get s.g.blocks o = some b → b.par.Nodup) ∧
    (∀ o b j, HoonMap.get s.g.blocks o = some b → TotOpt.twoWay b.fin = true → j ∈ Opt.getJmps b.fin →
      j.args = []) ∧
    (∀ o b j b2, HoonMap.get s.g.blocks o = some b → j ∈ Opt.getJmps b.fin →
      HoonMap.get s.g.blocks j.there = some b2 → j.args.length = b2.par.length) ∧
    (∀ o b j, HoonMap.get s.g.blocks o = Option.some b → j ∈ Opt.getJmps b.fin → Option.none ∉ j.args) :=
  ⟨h.par, fun o b j hb ht hj => h.two o b j hb (fun t e => by rw [e] at ht; cases ht) hj, h.arity, h.nopoi⟩

/-- What a call hands back has the shape when the state before has it. -/
theorem blkShape_post {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (h : BlkShape sa) : BlkShape sb := P.shape h

/-- **(BLK-SHAPE) at the state that `+run` toward `%done` hands back, under the statics** (the closure at the
empty table), from the first state of the walk. -/
theorem run_blkShape_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    BlkShape s1 := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using hrun
  have H := (closesPA_empty (gul := gul) (ans := default) (Ev := False) hst hsound hcl).flat CGoalL.done []
    (GenSf.ofGen gen0) s1 nex h' trivial (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact H.2.1.shape blkShape_gen0

/-- **The fields `par`, `two`, `arity`, `some` of `PreOptN` at the state that `+run` toward `%done` hands back,
under the statics**, in track TOT's texts. -/
theorem run_shapePreOptN_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {nm : Nomm} (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (∀ o b, HoonMap.get s1.g.blocks o = some b → b.par.Nodup) ∧
    (∀ o b j, HoonMap.get s1.g.blocks o = some b → TotOpt.twoWay b.fin = true → j ∈ Opt.getJmps b.fin →
      j.args = []) ∧
    (∀ o b j b2, HoonMap.get s1.g.blocks o = some b → j ∈ Opt.getJmps b.fin →
      HoonMap.get s1.g.blocks j.there = some b2 → j.args.length = b2.par.length) ∧
    (∀ o b j, HoonMap.get s1.g.blocks o = Option.some b → j ∈ Opt.getJmps b.fin → Option.none ∉ j.args) :=
  blkShape_preOptN (run_blkShape_static (gul := gul) hst hsound hcl hrun)

/-- **The twin of `run_blkShape_static` at `mono` `&`.**  No hypothesis of the class. -/
theorem run_blkShape_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    BlkShape s1 :=
  (run_post_static_H (gul := gul) hst hsound hrun).2.shape blkShape_gen0

/-- **The twin of `run_shapePreOptN_static` at `mono` `&`**: the fields `par`, `two`, `arity`, `some`.  No
hypothesis of the class. -/
theorem run_shapePreOptN_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (∀ o b, HoonMap.get s1.g.blocks o = some b → b.par.Nodup) ∧
    (∀ o b j, HoonMap.get s1.g.blocks o = some b → TotOpt.twoWay b.fin = true → j ∈ Opt.getJmps b.fin →
      j.args = []) ∧
    (∀ o b j b2, HoonMap.get s1.g.blocks o = some b → j ∈ Opt.getJmps b.fin →
      HoonMap.get s1.g.blocks j.there = some b2 → j.args.length = b2.par.length) ∧
    (∀ o b j, HoonMap.get s1.g.blocks o = Option.some b → j ∈ Opt.getJmps b.fin → Option.none ∉ j.args) :=
  blkShape_preOptN (run_blkShape_static_H (gul := gul) hst hsound hrun)

end Formalization.SkaModel.RunSpec
#print axioms Formalization.SkaModel.RunSpec.run_blkShape_static_H
#print axioms Formalization.SkaModel.RunSpec.run_shapePreOptN_static_H
#print axioms Formalization.SkaModel.RunSpec.blkShape_gen0
#print axioms Formalization.SkaModel.RunSpec.blkShape_preOptN
#print axioms Formalization.SkaModel.RunSpec.run_blkShape_static
#print axioms Formalization.SkaModel.RunSpec.run_shapePreOptN_static
