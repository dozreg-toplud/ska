import proofs.Total.CoInst
import proofs.Total.SoftStepMean
import proofs.Total.ColMember
import proofs.Total.RetBody

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `CoerceMid` from `SoftPre`

`CoerceMid` (`FinishMid.lean`): `PreOptN` of what the walk hands back gives `MidN` behind `+collapse-shape` and
`+coerce-lazy`.  The three parts:

* (a) the path clauses on block graphs (`CoView.lean`, `CoDec.lean`);
* (b) what `+coerce-lazy` leaves (`CoEmit.lean`);
* (c) the instance (`CoCtx.lean`, `CoInst.lean`) and, here, the other clauses of `MidN` (**`CoCtx.mid`**) and the
  assembly **`coerceMid_of_softPre : SoftPre → CoerceMid`**.

`SoftPre` (the invariant of the open calls behind `+coerce-lazy`) is read for two facts that nothing of the walk's own
bundle has: two open calls share no head block (`headInj_of`), and a register of the need of a request is no proxy
(`ReqOK.nprox`).  Both are read at the state behind `+coerce-lazy` and carried back (`+coerce-lazy` changes neither
the heads nor `cond`, and only adds requests).  The rest comes from `runBody_ret_inst` (`RunPost`: the bounds of the
need, the block of `then.nex`, the gates of the entries), `collapseShapeS_ret` (the registers of `ned-final` are new
and distinct) and `coerceLazyLS_sh`.

**`finishOpt_of_softPre : SoftPre → FinishOpt`**: the finish of a function body under the one premise.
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

theorem poleRegs_split {op : Pole} {x : Nat} (h : x ∈ poleRegs op) : x ∈ aliasReads op ∨ aliasDst op = some x := by
  unfold aliasReads
  cases hd : aliasDst op with
  | none => exact Or.inl h
  | some d =>
    by_cases e : x = d
    · exact Or.inr (by rw [e])
    · exact Or.inl ((List.mem_erase_of_ne e).2 h)

/-- A destination of the request ops of a head block is a register of the need of a request of its call. -/
theorem dsts_reqOps1 {sf : TM SoftCall} {k r : Nat} (h : r ∈ dsts (reqOps sf k)) :
    ∃ x e q, HoonMap.get sf x = some e ∧ e.head = k ∧ q ∈ e.req ∧ r ∈ flattenNeed q.2.1 := by
  rw [reqOps_split, dsts_append] at h
  rcases List.mem_append.1 h with h | h
  · rw [dsts_none (fun op hop => by
      obtain ⟨x, e, q, -, -, -, rfl⟩ := mem_celsOf hop
      rfl)] at h
    cases h
  · exact mem_dsts_fillsOf h

/-- An op of the request ops of a head block that reads `r` is a cell test of the source `r` of a request. -/
theorem reads_reqOps1 {sf : TM SoftCall} {k r : Nat} {op : Pole} (hop : op ∈ reqOps sf k) (hr : r ∈ aliasReads op) :
    ∃ x e q, HoonMap.get sf x = some e ∧ e.head = k ∧ q ∈ e.req ∧ r = q.1 := by
  rw [reqOps_split] at hop
  rcases List.mem_append.1 hop with h | h
  · obtain ⟨x, e, q, hx, hk, hq, rfl⟩ := mem_celsOf h
    exact ⟨x, e, q, hx, hk, hq, reads_cel hr⟩
  · obtain ⟨y, rfl⟩ := fillsOf_imm h
    rw [reads_imm] at hr
    cases hr

variable {nex : NextL LS} {s1 s3 : GenSf TM} {nedF : Need} {g2 : Comp.Gen TM} {St : List CoStep}

theorem CoCtx.rhoLt (X : CoCtx nex s1 s3 nedF g2 St) {x : Nat} (hx : x < s1.g.re) :
    unproxy s1.g.cond x < s1.g.re := by
  unfold unproxy
  cases e : HoonMap.get s1.g.cond x with
  | none => exact hx
  | some p => exact (X.hP.regs.2.2 x p e).2

theorem CoCtx.newLt (X : CoCtx nex s1 s3 nedF g2 St) {a : Nat} (h : a ∈ coD St) : a < s3.g.re := by
  rcases X.dMem h with h | h
  · have := X.needLt a h
    have := X.re2
    have := X.re3
    omega
  · exact (X.freshGe a h).2

/-- A block behind `+coerce-lazy` is a block of the walk with a front. -/
theorem CoCtx.blk3 (X : CoCtx nex s1 s3 nedF g2 St) {k : Nat} {b : Blob} (h : HoonMap.get s3.g.blocks k = some b) :
    ∃ b1, HoonMap.get s1.g.blocks k = some b1 ∧ b = addB (coP St k) b1 := by
  rw [X.blocks3 k] at h
  obtain ⟨b1, h1, e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨b1, h1, e.symm⟩

/-- A definition of a block behind is one of the block of the walk or a destination of the front. -/
theorem CoCtx.defs3 (X : CoCtx nex s1 s3 nedF g2 St) {k : Nat} {b1 : Blob} {r : Nat}
    (hr : r ∈ blockDefs (addB (coP St k) b1)) : r ∈ blockDefs b1 ∨ r ∈ dsts (coP St k) := by
  have h' : r ∈ blockDefs ⟨b1.par, coP St k ++ b1.body, b1.fin⟩ := hr
  rcases mem_blockDefs.1 h' with c | c | c
  · exact Or.inl (List.mem_append_left _ c)
  · exact Or.inr c
  · exact Or.inl (List.mem_append_right _ c)

/-- The destinations of the request ops behind: of a new request, or of an old one. -/
theorem CoCtx.dstsReq3 (X : CoCtx nex s1 s3 nedF g2 St) {k r : Nat} :
    r ∈ dsts (reqOps s3.soft k) ↔ r ∈ reqRegs (newQ s1.soft (coQ St) k) ∨ r ∈ dsts (reqOps s1.soft k) := by
  have hA : dsts ((newQ s1.soft (coQ St) k).map fun q => Pole.cel q.1) = [] :=
    dsts_none fun op hop => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hop
      rfl
  rw [reqOps_split, cels_addQ X.soft3 X.hinj k, fills_addQ X.soft3 X.hinj k, reqOps_split]
  simp only [dsts_append, List.mem_append, dsts_fills]
  constructor
  · rintro ((h | h) | (h | h))
    · rw [hA] at h; cases h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | (h | h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- The source of a new request is a given register or a destination of a front: `+whole-pre` conses, in front
of the block of `then.nex` or of the head block of the call, the nouns that the target wants whole, and
`+soft-ask` asks with the consed register. -/
theorem CoCtx.srcFront (X : CoCtx nex s1 s3 nedF g2 St) {x : Nat} {q : Nat × Need × Nat × Nat}
    (h : q ∈ coQ St x) : q.1 ∈ flattenNeed nedF ∨ ∃ j, q.1 ∈ dsts (coP St j) := by
  rcases X.fold.srcQ x q h with c | c | ⟨_, _, _, _, _, _, _, c⟩
  · exact Or.inl c
  · exact Or.inr ⟨_, c⟩
  · exact Or.inr ⟨_, c⟩

/-- A destination of a front is no register of the need of a new request: each register that the steps define is
defined once (`CoCtx.dOne`). -/
theorem CoCtx.frontNotReq (X : CoCtx nex s1 s3 nedF g2 St) {j k r : Nat} (h : r ∈ dsts (coP St j)) :
    r ∉ reqRegs (newQ s1.soft (coQ St) k) := by
  intro hq
  rcases X.newQ_eq k with ⟨x, c, -, -, e⟩ | e
  · rw [e] at hq
    have h0 := coD_ops_req St j x r
    have h1 := List.count_pos_iff.2 h
    have h2 := List.count_pos_iff.2 hq
    have h3 := X.dOne r
    omega
  · rw [e] at hq
    cases hq

/-- An op of the request ops behind: a cell test of a new request (its source is a given register or a destination
of a front), an op of an old request, or a fill. -/
theorem CoCtx.opsReq3 (X : CoCtx nex s1 s3 nedF g2 St) {k : Nat} {op : Pole} (h : op ∈ reqOps s3.soft k) :
    (∃ q, op = Pole.cel q ∧ (q ∈ flattenNeed nedF ∨ ∃ j, q ∈ dsts (coP St j))) ∨ op ∈ reqOps s1.soft k ∨
      ∃ y, op = Pole.imm (A 0) y := by
  rw [reqOps_split, cels_addQ X.soft3 X.hinj k, fills_addQ X.soft3 X.hinj k] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      obtain ⟨x, e, -, -, hqx⟩ := mem_newQ hq
      exact Or.inl ⟨q.1, rfl, X.srcFront hqx⟩
    · exact Or.inr (Or.inl (by rw [reqOps_split]; exact List.mem_append_left _ h))
  · rcases List.mem_append.1 h with h | h
    · exact Or.inr (Or.inr (fills_imm h))
    · exact Or.inr (Or.inl (by rw [reqOps_split]; exact List.mem_append_right _ h))

/-- A register of the need of a new request: a new register, or a register of the need of an entry at a soft
label. -/
theorem CoCtx.reqOrigin (X : CoCtx nex s1 s3 nedF g2 St) {k r : Nat}
    (h : r ∈ reqRegs (newQ s1.soft (coQ St) k)) :
    g2.re ≤ r ∨ (r ∈ needRegs nex ∧ ∃ k', r ∈ entSoft nex s1 k') := by
  rcases X.newQ_eq k with ⟨x, c, -, -, e⟩ | e
  · rw [e] at h
    obtain ⟨st, hst, hsx, hrq⟩ := req_step h
    rcases X.stepFrom hst (Or.inr hrq) with hn | hf
    · refine Or.inr ?_
      obtain ⟨hs, hc⟩ := X.stepAll st hst (X.stepSoft hst hsx)
      rcases hc with ⟨ho, -⟩ | ⟨ent, hent, ho, hne⟩
      · rw [hs, ho, X.thplain] at hsx
        cases hsx
      · rw [hne] at hn
        refine ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨ent, hent, hn⟩), ?_⟩
        rw [hs, ho] at hsx
        cases hp : HoonMap.get s1.sofp ent.o with
        | none => rw [hp] at hsx; cases hsx
        | some p =>
          obtain ⟨⟨c', hc'⟩, -⟩ := X.entSoftL ent hent p hp
          refine ⟨c'.head, ?_⟩
          unfold entSoft
          refine List.mem_flatMap.2 ⟨ent, List.mem_filter.2 ⟨hent, ?_⟩, hn⟩
          simp [softHome, hp, hc']
    · exact Or.inl (X.freshGe r hf).1
  · rw [e] at h
    cases h

/-- **`MidN` behind `+coerce-lazy`.** -/
theorem CoCtx.mid (X : CoCtx nex s1 s3 nedF g2 St) :
    MidN s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) := by
  have hre : s1.g.re ≤ s3.g.re := Nat.le_trans X.re2 X.re3
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨X.gnd, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, X.drop3, ?_, ?_, X.view, ?_, ?_⟩
  · -- par
    intro k b hb
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    exact X.hP.par k b1 h1
  · -- two
    intro k b j hb htw hj
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    exact X.hP.two k b1 j h1 htw hj
  · -- arity
    intro k b j b2 hb hj hb2
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    obtain ⟨b3, h3, rfl⟩ := X.blk3 hb2
    exact X.hP.arity k b1 j b3 h1 hj h3
  · -- proxy, the definitions
    intro k b hb r hr
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    rw [X.cond3]
    rcases X.defs3 hr with c | c
    · exact X.hP.proxy.1 k b1 h1 r c
    · exact X.newFix ((X.dClass (mem_coD_ops c)).imp id fun h => Nat.le_trans X.re2 h)
  · -- proxy, the bases
    intro k e hk
    rw [X.cond3] at hk ⊢
    exact X.hP.proxy.2 k e hk
  · -- given, no proxies and bounds
    intro r hr
    have h1 := X.gfr r hr
    have := X.re3
    exact ⟨by rw [X.cond3]; exact X.newFix (Or.inr h1.1), by omega⟩
  · -- given, not defined
    intro r hr k b hb hd
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    have hg := X.gfr r hr
    rcases X.defs3 hd with c | c
    · have := X.hP.regs.1 k b1 h1 r (List.mem_append_right _ c)
      omega
    · rcases X.dClass (mem_coD_ops c) with c | c
      · have := X.needLt r c
        omega
      · omega
  · -- ent
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.mp X.thblk
    refine ⟨addB (coP St nex.th.there) b1, by rw [X.blocks3, h1]; rfl, ?_⟩
    have hl := X.hP.th b1 h1
    rw [X.thargs] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  · -- regs, parameters and definitions
    intro k b hb x hx
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    have hx' : x ∈ blockDefs (addB (coP St k) b1) := by
      rcases List.mem_append.1 hx with c | c
      · exact List.mem_append_left _ c
      · exact c
    rcases X.defs3 hx' with c | c
    · have := X.hP.regs.1 k b1 h1 x (List.mem_append_right _ c)
      omega
    · exact X.newLt (mem_coD_ops c)
  · -- regs, the registers of the ops and of the end
    intro k b hb x hx
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    have hx' : x ∈ (coP St k ++ b1.body).flatMap poleRegs ++ finRegs b1.fin := hx
    rw [List.flatMap_append, List.append_assoc] at hx'
    rcases List.mem_append.1 hx' with c | c
    · obtain ⟨op, hop, hxo⟩ := List.mem_flatMap.1 c
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hop
      have hget : (coP St k)[i]? = some op := by rw [List.getElem?_eq_getElem hi, e]
      rcases poleRegs_split hxo with hrd | hds
      · rcases X.rdClass hget hrd with g | d
        · have := (X.gfr x g).2
          have := X.re3
          omega
        · exact X.newLt d
      · exact X.newLt (mem_coD_ops (site_dsts hget hds))
    · have := X.hP.regs.2.1 k b1 h1 x c
      omega
  · -- regs, cond
    intro k e hk
    rw [X.cond3] at hk
    have := X.hP.regs.2.2 k e hk
    exact ⟨by omega, by omega⟩
  · -- args
    intro k b j r hb hj hr k' hin
    obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
    rw [X.cond3] at hin
    have hrl : unproxy s1.g.cond r < s1.g.re :=
      X.rhoLt (X.hP.regs.2.1 k b1 h1 r (List.mem_append_right _ (finRegs_of_arg hj hr)))
    rcases X.dstsReq3.1 hin with c | c
    · rcases X.reqOrigin c with c | ⟨-, k'', c⟩
      · have := X.re2
        omega
      · exact (X.hP.args k b1 j r h1 hj hr k'').2 c
    · exact (X.hP.args k b1 j r h1 hj hr k').1 c
  · -- gpre
    intro r hr k hin
    have hg := X.gfr r hr
    rcases X.dstsReq3.1 hin with c | c
    · rcases X.dClass (X.newQ_coD c) with c | c
      · have := X.needLt r c
        omega
      · omega
    · obtain ⟨x, e, q, hx, -, hq, hrq⟩ := dsts_reqOps1 c
      have := (X.hP.qreg x e hx q hq).2 r hrq
      omega
  · -- psrc
    intro k op r z bz hop hr hf hbz
    rw [X.cond3] at hr
    have E := X.dec.ext
    obtain ⟨b0, hb0, hpar, -⟩ := E.blk z bz hbz
    rcases X.opsReq3 hop with ⟨q, rfl, hq⟩ | c | ⟨y, rfl⟩
    · -- a new cell test: its source is a given register or a destination of a front
      have hfx : unproxy s1.g.cond q = q := by
        rcases hq with hq | ⟨j, hq⟩
        · exact X.fix (Or.inr (X.gfr q hq).1)
        · exact X.fixD (mem_coD_ops hq)
      rw [reads_ren_cel hr, hfx]
      intro hin
      by_cases hz : z = 0
      · subst hz
        rw [X.dec.g0'] at hbz
        cases hbz
        cases hin
      · obtain ⟨b1, h1, rfl⟩ := X.midBlk hz hbz
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hin
        have hy' : y ∈ blockDefs b1 := List.mem_append_left _ hy
        have hlt := X.rhoLt (X.hP.regs.1 z b1 h1 y (List.mem_append_left _ hy))
        rcases hq with hq | ⟨j, hq⟩
        · have := (X.gfr q hq).1
          omega
        · rcases X.dClass (mem_coD_ops hq) with hn | hge
          · -- a register of the need handed back is no parameter of a block (NEED-ONCE)
            rw [unproxy_none (X.hP.proxy.1 z b1 h1 y hy')] at e
            rw [e] at hy'
            exact X.hP.nodef q hn z b1 h1 hy'
          · have := X.re2
            omega
    · rw [← hpar]
      exact X.hP.psrc k op r z b0 c hr (E.reach hf) hb0
    · rw [reads_ren_imm] at hr
      cases hr
  · -- rsrc
    intro k k' op r hop hr hin
    rw [X.cond3] at hin
    rcases X.opsReq3 hop with ⟨q, rfl, hq⟩ | c | ⟨y, rfl⟩
    · -- a new cell test
      have e := reads_cel hr
      subst e
      rcases hq with hq | ⟨j, hq⟩
      · have hg := X.gfr r hq
        rw [X.fix (Or.inr hg.1)] at hin
        rcases X.dstsReq3.1 hin with d | d
        · rcases X.dClass (X.newQ_coD d) with d | d
          · have := X.needLt r d
            omega
          · omega
        · obtain ⟨x, e, q', hx, -, hq', hrq⟩ := dsts_reqOps1 d
          have := (X.hP.qreg x e hx q' hq').2 r hrq
          omega
      · -- the source is a destination of a front: defined once, so no register of a new request; a register of
        -- the need handed back is no register of an old request (`nreq`), a new one is above them (`qreg`)
        rw [X.fixD (mem_coD_ops hq)] at hin
        rcases X.dstsReq3.1 hin with d | d
        · exact X.frontNotReq hq d
        · rcases X.dClass (mem_coD_ops hq) with hn | hge
          · exact X.hP.nreq r hn k' d
          · obtain ⟨x, e, q', hx, -, hq', hrq⟩ := dsts_reqOps1 d
            have := (X.hP.qreg x e hx q' hq').2 r hrq
            have := X.re2
            omega
    · -- an old op
      rcases X.dstsReq3.1 hin with d | d
      · rcases X.reqOrigin d with d | ⟨-, k'', d⟩
        · obtain ⟨x, e, q', hx, -, hq', rfl⟩ := reads_reqOps1 c hr
          have := X.rhoLt (X.hP.qreg x e hx q' hq').1
          have := X.re2
          omega
        · obtain ⟨en, hen, pn, hpn, hxn⟩ := entSoft_mem d
          exact X.hP.qsrc en hen pn hpn _ hxn k op r c hr rfl
      · exact X.hP.rsrc k k' op r c hr d
    · rw [reads_imm] at hr
      cases hr

/-! ## The assembly -/

/-- **The context of `+coerce-lazy` behind the walk** (used for `CelLazy`): under the invariant of the open calls, the
hypotheses of `CoerceMid` give the list of steps `St` of `+coerce-lazy` and the context `CoCtx` of the instance, whose
consequences (`CoCtx.dOne`, `CoCtx.dMem`, `CoCtx.newFix`, `CoCtx.freshGe`, `CoCtx.dec`, `CoCtx.mid`, ..) can then be
cited. -/
theorem coCtx_of_softPre (hS : SoftPre) {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {nex : NextL LS}
    {s1 : GenSf TM} {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hes : EnvStat env (sndOf code)) (hno : ∀ b, b ∈ callB nm → Drv.sockNorm b.less = true)
    (hsof : SofOK env (sndOf code)) (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm)
    (e1 : runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hP : PreOptN nex s1)
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3)) :
    ∃ St : List CoStep, CoCtx nex s1 s3 nedF g2 St := by
  obtain ⟨nex', s1', e1', post⟩ := runBody_ret_inst hsof hh hc hx (doneFit_of_body e1)
  rw [e1] at e1'
  cases e1'
  -- `+collapse-shape`
  obtain ⟨hn, hl, hents⟩ := post.need.colPre
  obtain ⟨nedF', g2', hcol', ho, hnd, hfr, -, -⟩ := collapseShapeS_ret ⟨cape, hel⟩ fre s1.g post.th.args hn hl hents
  rw [hcol] at hcol'
  cases hcol'
  obtain ⟨n, hle, hg2⟩ := ho
  have g2e : g2 = { s1.g with re := g2.re } := by rw [hg2]
  have re2 : s1.g.re ≤ g2.re := by rw [hg2]; exact hle
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  -- `+coerce-lazy`
  have hd2 : ({ s1 with g := g2 } : GenSf TM).g.drop = false := by
    show g2.drop = false
    rw [hg2]
    exact hd1
  obtain ⟨St, hF, hm⟩ := coerceLazyLS_sh hco hd2
  -- the invariant of the open calls behind
  obtain ⟨P, hR, hT, hSt⟩ := hS env code nm nex s1 cape nedF g2 s3 hes hno hsof hh hc hx e1 hP hcol hco
  have hA : AllOK env.mine env.need ⟨s3.g, s3.soft, HoonMap.empty⟩ :=
    (hR.allOK hT).noLab fun l => HoonMap.get_empty l
  have hinj3 : HeadInj s3.soft := headInj_of (s := ⟨s3.g, s3.soft, HoonMap.empty⟩) hA
  have soft3 : ∀ k, HoonMap.get s3.soft k = (HoonMap.get s1.soft k).map (addQ (coQ St k)) := hF.soft
  have cond3 : s3.g.cond = s1.g.cond := by
    have h1 : s3.g.cond = g2.cond := hF.cond
    rw [h1, hg2]
  have blkOf : ∀ o, Blk s1.g o → (HoonMap.get s1.g.blocks o).isSome = true := fun o hb =>
    hb.resolve_left (by rw [hd1]; exact Bool.false_ne_true)
  have X : CoCtx nex s1 s3 nedF g2 St :=
    { hP := hP
      fold := hF
      steps := hm
      g2e := g2e
      re2 := re2
      gnd := hnd
      gfr := hfr
      live := hd1
      lab := fun k b h => (T1.loc.lab k b h).1
      thargs := post.th.args
      thblk := blkOf _ post.th.blk
      thplain := post.th.plain
      sureLt := post.need.regs.2
      entLt := fun e he => (post.need.ents.1 e he).regs.2
      entPlain := fun e he hp => blkOf _ ((post.need.ents.1 e he).loop.plain hp)
      entSoftL := fun e he p hp => by
        obtain ⟨c, hc', -, -⟩ := (post.need.ents.1 e he).loop.soft p hp
        exact ⟨⟨c, hc'⟩, blkOf _ ((post.need.ents.1 e he).soft p hp).2.2⟩
      hinj := fun x e x' e' h h' hh =>
        hinj3 x (addQ (coQ St x) e) x' (addQ (coQ St x') e') (by rw [soft3 x, h]; rfl) (by rw [soft3 x', h']; rfl) hh
      nprox := fun o c hc' q hq r hr => by
        have h3 : HoonMap.get s3.soft o = some (addQ (coQ St o) c) := by rw [soft3 o, hc']; rfl
        have hn := (hA.call o _ h3).req.nprox q (List.mem_append_right _ hq) r hr
        have hn' : HoonMap.get s3.g.cond r = none := hn
        rw [cond3] at hn'
        exact hn'
      bpred := fun x b hb t ht c hc => (hR.ok.dom.pred x b hb t ht c hc).1
      thnb := by
        cases h : HoonMap.get s3.soft nex.th.there with
        | none => rfl
        | some e => exact absurd rfl (hSt _ e h).bond }
  exact ⟨St, X⟩

/-- **`CoerceMid` from the invariant of the open calls behind `+coerce-lazy`.** -/
theorem coerceMid_of_softPre (hS : SoftPre) : CoerceMid := by
  intro hel fre env code nm nex s1 cape nedF g2 s3 hes hno hsof hh hc hx e1 hP hcol hco
  obtain ⟨St, X⟩ := coCtx_of_softPre hS hes hno hsof hh hc hx e1 hP hcol hco
  exact X.mid

/-- **The finish of a function body** (`FinishOpt`) under the one premise `SoftPre`. -/
theorem finishOpt_of_softPre (hS : SoftPre) : FinishOpt :=
  finishOpt_of_ned (coerceMid_of_softPre hS) hS

end Formalization.SkaModel.Total
