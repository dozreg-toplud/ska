import lemmas.RunS.RunPreOptRead
import lemmas.Total.CoerceMid
import lemmas.Run.NoSubWalk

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

/-! ## `args` of `PreOptN` (run 45, 2026-12-23): no jump passes a register of a family

A register of the need of a recorded request is in the family of its call (`Fam`), and so is a register of an
entry at a soft label ((PEND-FAM)).  (FAM-HOME): a register of a family is named by no block that is no home block
of the call, terminators included (`Home.blk`), nor by the terminator of the epilogue (`Home.epi`); the other home
blocks (the bond, `plain`, `last`) pass no argument ((SHAPE)).  So no jump of a block passes such a register.
(Jumps with arguments do exist at `mono` `|`: the two hops into the join of a loobean, `CompModel.lean` 456 to
458; executed, harness H86, row `NoArg`: 434,469 of 1,478,768 blocks false.) -/

/-- A register that a jump of a terminator passes is, read through `u`, a register of the terminator read
through `u`. -/
theorem finRegs_arg (u : Nat → Nat) {f : Termin} {j : Jmp} {r : Nat} (hj : j ∈ Opt.getJmps f)
    (hr : some r ∈ j.args) : u r ∈ Opt.finRegs (renFin u f) := by
  have hm : ∀ t : Jmp, some r ∈ t.args → u r ∈ Opt.jmpRegs (renJmp u t) := fun t ht => by
    unfold Opt.jmpRegs renJmp
    exact List.mem_filterMap.2 ⟨some (u r), List.mem_map.2 ⟨some r, ht, rfl⟩, rfl⟩
  cases f <;> simp only [Opt.getJmps, List.mem_cons, List.mem_nil_iff, or_false, List.mem_singleton] at hj
  all_goals first
    | (subst hj; exact hm _ hr)
    | (rcases hj with rfl | rfl <;> simp only [renFin, Opt.finRegs, List.mem_cons, List.mem_append] <;>
        first
          | exact Or.inr (Or.inl (hm _ hr))
          | exact Or.inr (Or.inr (hm _ hr))
          | exact Or.inr (Or.inr (Or.inl (hm _ hr)))
          | exact Or.inr (Or.inr (Or.inr (hm _ hr))))

/-- **No jump of a block passes a register of the family of an open call**, read through the proxies. -/
theorem fam_noArg {s : GenSf TM} (hok : StOK s) (hH : FamHome s) {x : Nat} {c : SoftCall}
    (hc : HoonMap.get s.soft x = some c) {y : Nat} (hfam : Fam s x c y) :
    ∀ o b j r, HoonMap.get s.g.blocks o = some b → j ∈ Opt.getJmps b.fin → some r ∈ j.args →
      unproxy s.g.cond r ≠ y := by
  intro o b j r hb hj hr e
  have H := hH x c hc y hfam
  have S := hok.dom.shape x c hc
  have hm : y ∈ Opt.finRegs (renFin (unproxy s.g.cond) b.fin) := by
    rw [← e]; exact finRegs_arg _ hj hr
  have hu : HoonMap.get (unpM s.g) o = some (renBlob (unproxy s.g.cond) b) := by rw [get_unpM, hb]; rfl
  have hop : ∀ t, b.fin = Termin.hop (jmp0 t) → False := fun t hf => by
    rw [hf] at hj
    simp only [Opt.getJmps, List.mem_singleton] at hj
    subst hj
    simp [jmp0] at hr
  by_cases hh : HomeB x c o
  · rcases hh with h1 | h1 | ⟨hk, body, ha⟩ | h1
    · obtain ⟨b0, g0, _, f0⟩ := S.bond
      rw [h1, g0] at hb; cases hb
      exact hop _ f0
    · have hkin := S.kin
      rw [h1] at hb
      rcases (by omega : c.kin = 0 ∨ c.kin = 1 ∨ c.kin = 2) with hk | hk | hk
      · rw [S.plain0 hk] at hb; cases hb
        exact hop _ rfl
      · rw [S.plain1 hk] at hb; cases hb
        have hn : Opt.getJmps (jumpOpR c.b c.rin Option.none (flattenNeed c.ned)) = [] := by
          cases hrin : c.rin <;> rfl
        rw [hn] at hj; cases hj
      · obtain ⟨b0, g0, f0⟩ := S.plain2 hk
        rw [g0] at hb; cases hb
        exact hop _ f0
    · exact H.epi o body _ hk ha hu (List.mem_append_right _ hm)
    · rw [h1, S.lastE] at hb; cases hb
      exact hop _ rfl
  · exact H.blk o _ hu hh (List.mem_append_right _ hm)

/-- **`args` of `PreOptN`** (no jump passes a register that the end of a head block fills in the view: a register
of the need of a request, or of an entry at a soft label), from (FAM-HOME) before the call. -/
theorem args_post {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hF : FamHome sa) :
    ∀ o b j r, HoonMap.get sb.g.blocks o = some b → j ∈ Opt.getJmps b.fin → some r ∈ j.args →
      ∀ k, unproxy sb.g.cond r ∉ (reqOps sb.soft k).filterMap Opt.aliasDst ∧
        unproxy sb.g.cond r ∉ Total.entSoft nex sb k := by
  intro o b j r hb hj hr k
  obtain ⟨⟨hH, -, hPend⟩, -⟩ := P.fam hF
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨x, e, q', hx, -, hq', hrq⟩ := Total.dsts_reqOps1 (show _ ∈ Total.dsts (reqOps sb.soft k) from hm)
    exact fam_noArg P.ok hH hx (Or.inr (Or.inl ⟨q', hq', hrq⟩)) o b j r hb hj hr rfl
  · obtain ⟨e, he, p, hp, hx⟩ := Total.entSoft_mem hm
    obtain ⟨c, hc, hfam⟩ := hPend e he p hp _ hx
    exact fam_noArg P.ok hH hc hfam o b j r hb hj hr rfl

/-- **`args` at the state that `+run` toward `%done` hands back, under the statics**: the field `args` of track
TOT's `PreOptNRest` (`lemmas/Total/WalkPreNRest.lean`), word for word. -/
theorem run_args_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    ∀ o b j r, HoonMap.get s1.g.blocks o = some b → j ∈ Opt.getJmps b.fin → some r ∈ j.args →
      ∀ k, unproxy s1.g.cond r ∉ (reqOps s1.soft k).filterMap Opt.aliasDst ∧
        unproxy s1.g.cond r ∉ Total.entSoft nex s1 k := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using hrun
  have H := (closesPA_empty (gul := gul) (ans := default) (Ev := False) hst hsound hcl).flat CGoalL.done []
    (GenSf.ofGen gen0) s1 nex h' trivial (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact args_post H.2.1 (FamHome.ofNone fun x => HoonMap.get_empty x)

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
    fun o b j hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
    ⟨fun o b hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
      fun k e hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
      fun o b hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg⟩,
    fun _ => MonoC.empty fun o => HoonMap.get_empty o,
    ⟨fun o b hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg,
      fun r o o' b b' hg => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg⟩⟩

/-- The first state of the walk has no call by subject (it has no block). -/
theorem not_bySub_gen0 : ¬ BySub (GenSf.ofGen gen0 : GenSf TM) := by
  rintro ⟨o, b, hg, _⟩
  simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hg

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

/-! ## `proxy` (both modes) and `cel` (mono `|`): the field `cel : BlkCel s` of `BlkShape` (track W, 2026-12-23)

`BlkCel` (`RunBlkCel.lean`) is carried by every step of the walk as a field of `BlkShape`; its first two clauses are
the field `proxy` of `PreOpt` / `PreOptN` word for word, and its third gives the field `cel` of `PreOptN` in a state
with no call by subject, which the walk at mono `|` keeps (`walkNoSub`, track NS). -/

/-- **The field `proxy` of `PreOptN` at the state that `+run` toward `%done` hands back at mono `|`, under the
statics**, in track TOT's text. -/
theorem run_proxy_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (∀ o b, HoonMap.get s1.g.blocks o = some b → ∀ r ∈ Opt.blockDefs b, HoonMap.get s1.g.cond r = none) ∧
    ∀ k e, HoonMap.get s1.g.cond k = some e → HoonMap.get s1.g.cond e.1 = none :=
  (run_blkShape_static (gul := gul) hst hsound hcl hrun).cel.proxyText

/-- **The field `cel` of `PreOptN` at the state that `+run` toward `%done` hands back at mono `|`, under the
statics**, in track TOT's text: a `%hed` / `%tal` of a register is behind a `%cel` of it in its own body, with no
write of the register between. -/
theorem run_cel_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    ∀ o b i p r, HoonMap.get s1.g.blocks o = Option.some b →
      (b.body.map (renPole (unproxy s1.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
      ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s1.g.cond)))[j]? = Option.some (Pole.cel r) ∧
        ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s1.g.cond)))[l]? = Option.some q →
          Opt.aliasDst q ≠ Option.some r := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using hrun
  have hns : ¬ BySub s1 := walkNoSub env snd none nm CGoalL.done [] _ s1 nex h' not_bySub_gen0
  intro o b i p r hb hp hs
  have e : splitOf p = Glue.splitReg p := by cases p <;> rfl
  exact (run_blkShape_static (gul := gul) hst hsound hcl hrun).cel.celText hns o b i p r hb hp (by rw [e]; exact hs)

/-- **The field `proxy` of `PreOpt` at the state that `+run` toward `%done` hands back at mono `&`**, in track
TOT's text.  No hypothesis of the class. -/
theorem run_proxy_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (∀ o b, HoonMap.get s1.g.blocks o = some b → ∀ r ∈ Opt.blockDefs b, HoonMap.get s1.g.cond r = none) ∧
    ∀ k e, HoonMap.get s1.g.cond k = some e → HoonMap.get s1.g.cond e.1 = none :=
  (run_blkShape_static_H (gul := gul) hst hsound hrun).cel.proxyText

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
#print axioms Formalization.SkaModel.RunSpec.run_args_static
#print axioms Formalization.SkaModel.RunSpec.run_blkShape_static_H
#print axioms Formalization.SkaModel.RunSpec.run_shapePreOptN_static_H
#print axioms Formalization.SkaModel.RunSpec.blkShape_gen0
#print axioms Formalization.SkaModel.RunSpec.run_proxy_static
#print axioms Formalization.SkaModel.RunSpec.run_cel_static
#print axioms Formalization.SkaModel.RunSpec.run_proxy_static_H
#print axioms Formalization.SkaModel.RunSpec.blkShape_preOptN
#print axioms Formalization.SkaModel.RunSpec.run_blkShape_static
#print axioms Formalization.SkaModel.RunSpec.run_shapePreOptN_static
