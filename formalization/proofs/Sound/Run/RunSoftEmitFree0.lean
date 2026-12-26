import proofs.Sound.Run.RunSoftEmitFree1
import proofs.Sound.Run.RunStepSet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a call that is no tail call, on the free path

A call of kind 0 (`%call`) that `+soft-emit` closes with tries on the free path
(`+soft-free` says yes).  The closed code has three new blocks and `plain` rewritten (the text is `softEmitRest`
at `kin = 0`): `merge` = `[[merged] [mov merged pro] %hop ~ out]`, `plain` = `[~ [call into proOpt] %hop [proOpt]
merge]`, `pes` = `[~ [call of the subject version on rub into proPes] %hop [proPes] merge]`, `fail` = `[~ kon
%hop ~ pes]`.  After a failed try the open code calls the subject version (`softJump`), writes the product into
`pro` and goes on from `out`; the two stores then agree only off the registers of the call (`FailD`): the run has
two phases.

1. `softCallP`, `softCallS`: the two call ops; what `execPole` does with them; `runSoft_merge`: the block
   `merge` as an equation of `runSoft`; `BRelP.mono`.
2. `free0_run`: the law, by `runSoft_sim_le` with the relation `PAgree s.g.re C1 ∨ PAgreeD (FailD ..) C2` on
   points.  Phase one: `head_step` with `free_bond` at the head, a step of its own at `plain`, `same_step`
   elsewhere.  Phase two (behind a failed try, from `out`): `same_stepD` at the blocks of a set `Aft` of labels
   that the caller supplies, closed under the jumps of the open code and the jumps of the hooks, with `out` in it
   and the head, `last` and `plain` not in it.
3. `kind0_static`: the text of `+soft-emit` at kind 0 up to `+soft-free` (the state `sP` behind `merge`, `plain`
   rewritten, `pes` and `fail`, well formed; the rank of its blocks is twice the old rank, the three new blocks
   between `out` and `plain`, which needs (PLAIN)); `soft_emit_free0`: the law from the text, under (FREE-YES).

Premises of `free0_run` that are not in the invariant: those of `free1_run` (`ReqOK`, `hsrc`, `hLP`, `hSB`, `hNP`,
`hSubj`), and
* (PLAIN) `hbP`: `plain` is `[~ [call into pro] %hop ~ out]`;
* (PRO-NOPROXY) `hPN`: `pro` is no key of `cond.gen`:
  `softJump` writes `pro` as written, the closed `mov merged pro` is read through `cond.gen`;
* (LIVE) `hLive`: a block of `Aft` names registers of `FailD` only;
* `hXD`: the hooks respect stores that agree on `FailD` at the blocks of `Aft` (for the hooks of the other open calls
  this is (SRC-LIVE)). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The call ops and the block `merge` -/

/-! `softCallP`, the call op of `plain` of a call (kind 0), is in `RunHop.lean`. -/

/-- The call op of `pes` of a call (kind 0), as `+soft-emit` writes it: the subject version of the callee on
the noun in `s`, the product into `d`. -/
def softCallS (c : SoftCall) (s d : Nat) : Pole :=
  match c.key with
  | some k => Pole.csm c.b s d k
  | Option.none => callOpR c.b c.rin Option.none (some s) [] d

theorem renPole_softCallP (u : Nat → Nat) (c : SoftCall) (v : List Nat) (d : Nat) :
    renPole u (softCallP c v d) = softCallP c (v.map u) (u d) := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem renPole_softCallS (u : Nat → Nat) (c : SoftCall) (s d : Nat) :
    renPole u (softCallS c s d) = softCallS c (u s) (u d) := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem execPole_softCallP (O : Oracle σ) (scry : Noun) (st : σ) (c : SoftCall) (v : List Nat) (d : Nat)
    (m : Regs) (tr : Trace) :
    execPole libT O scry st (softCallP c v d) m tr =
      (v.mapM (read · m)).bind fun vs =>
        (O.call st c.b false vs tr scry).bind fun (ton, st') => afterCall st' m tr d ton := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem execPole_softCallS (O : Oracle σ) (scry : Noun) (st : σ) (c : SoftCall) (s d : Nat)
    (m : Regs) (tr : Trace) :
    execPole libT O scry st (softCallS c s d) m tr =
      (read s m).bind fun vs =>
        (O.call st c.b true [vs] tr scry).bind fun (ton, st') => afterCall st' m tr d ton := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

/-- One op that runs through. -/
theorem runOps_one_zero {O : Oracle σ} {scry : Noun} {st st1 : σ} {m m1 : Regs} {tr tr1 : Trace} {op : Pole}
    {v : Noun} (h : execPole libT O scry st op m tr = some (Tone.zero v, m1, tr1, st1)) :
    runOps O scry st m tr [op] = some (Tone.zero (A 0), m1, tr1, st1) := by
  simp [runOps, h]

/-- One op that crashes or exits. -/
theorem runOps_one_stop {O : Oracle σ} {scry : Noun} {st st1 : σ} {m m1 : Regs} {tr tr1 : Trace} {op : Pole}
    {ton : Tone} (h : execPole libT O scry st op m tr = some (ton, m1, tr1, st1)) (hz : ∀ v, ton ≠ Tone.zero v) :
    runOps O scry st m tr [op] = some (ton, m1, tr1, st1) := by
  cases ton with
  | zero v => exact (hz v rfl).elim
  | one b => simp [runOps, h]
  | two b => simp [runOps, h]

/-- **The block `merge`**: `[[dm] [mov dm pro] %hop t]` entered with the register `d`, which holds `p`: both
`dm` and `pro` receive `p`. -/
theorem runSoft_merge {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x dm d pro : Nat}
    {t : Jmp} (hb : HoonMap.get bl x = some ⟨[dm], [Pole.mov dm pro], Termin.hop t⟩) (hX : X.Inert x)
    (hrq : rq.filter (·.o == x) = []) (hne : d ≠ dm)
    (st : σ) {m : Regs} (tr : Trace) {p : Noun} (hd : HoonMap.get m d = some (some p)) :
    runSoft O bl X rq scry st m tr ⟨[some d], x⟩ =
      runSoft O bl X rq scry st (HoonMap.put (HoonMap.put m dm (some p)) pro (some p)) tr t := by
  have e : stepX O scry X ⟨[dm], [Pole.mov dm pro], Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨[some d], x⟩ =
      some (.inr (st, HoonMap.put (HoonMap.put m dm (some p)) pro (some p), tr, t)) := by
    rw [stepX_inert hX]
    refine (congrArg (fun l => blockStep O scry ⟨[dm], [Pole.mov dm pro], Termin.hop t⟩ l st m tr ⟨[some d], x⟩)
      hrq).trans ?_
    rw [blockStep_rest]
    simp [evalPass, evalPassLoop, move, hd, hne, blockRest, runOps, execPole, localPole, finStep,
      HoonMap.get_put]
  rw [runSoft_eq]
  change (HoonMap.get bl x).bind _ = _
  rw [hb]
  simp only [Option.bind_some]
  show (stepX O scry X ⟨[dm], [Pole.mov dm pro], Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨[some d], x⟩).bind
    _ = _
  rw [e]
  rfl

/-- `BRelP` in a weaker relation on points. -/
theorem BRelP.mono {E : Tone × σ → Tone × σ → Prop} {P P' : Pt σ → Pt σ → Prop} (h : ∀ p q, P p q → P' p q)
    {x y : BOut σ} (hr : BRelP E P x y) : BRelP E P' x y := by
  cases x with
  | inl r =>
    cases y with
    | inl r' => exact hr
    | inr q => exact hr
  | inr p =>
    cases y with
    | inl r' => exact hr
    | inr q => exact h _ _ hr

/-! ## 2. The law for a call that is no tail call -/

set_option maxHeartbeats 12800000 in
/-- **`+soft-emit` for a call of kind 0 on the free path.**  `s` is a `StOK` state with the call `e` open at
the block `o`; `sP0` is the state after `+soft-cons`, three registers (`proOpt = g2.re`, `proPes`, `merged`) and
the blocks `merge` (at the old `bo-gen`), `plain` rewritten, `pes` and `fail0`, and `sP` the state after the
walks in front of `fail0`, which give the block `fail` (`kind0_static`); the fold of `+mono-try-call` over `sP`
gives `first` and `gL`, and `g'` is `gL` with the head and `last` rewritten.  The hooks
are those of `free1_run`, with `plain` inert on both sides.  `Aft` is a set of labels with `out` in it and the
head, `last` and `plain` not in it, closed under the jumps of the open code; at its blocks the code names
registers of `FailD` only (`hLive`) and the hooks respect stores that agree on `FailD` (`hXD`).  A result of the
open code from a jump not at the block of the bond or at `last` is a result of the closed code on stores that
agree below `re-gen`, with the same state and the same outcome up to the content of mean frames. -/
theorem free0_run {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bH bO : Blob} {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 gL g' : Gen TM} {first fail : Nat}
    {sP0 sP : GenSf TM}
    (hbH : HoonMap.get s.g.blocks e.head = some bH) (hpH : bH.par = []) (hfH : bH.fin = Termin.hop (jmp0 o))
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbL : HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩)
    (hbP : HoonMap.get s.g.blocks e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩)
    (hre2 : g1.re ≤ g2.re)
    (hwS : ∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2)
    (p0Re : sP0.g.re = g2.re + 3) (p0Bo : sP0.g.bo = s.g.bo + 3) (p0Cond : sP0.g.cond = s.g.cond)
    (p0Soft : ∀ x, HoonMap.get sP0.soft x = none)
    (p0Blk : ∀ x, HoonMap.get sP0.g.blocks x =
      if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
      else if x = s.g.bo + 1 then
        some ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩⟩
      else if x = e.plain then
        some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x)
    (hW : WalksConc wal (s.g.bo + 2) sP0 sP fail)
    (hfold : (softTriesP topsC).foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) e.plain sP.g =
      some (first, gL))
    (hg' : gL.drop = false → g' = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) e.last (Blob.mk [] [] (Termin.hop (jmp0 first))) })
    (hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
    (hkonD : ∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d)
    (hPN : HoonMap.get s.g.cond e.pro = none)
    (O : Oracle σ) (scry : Noun)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXp : X.Inert e.plain) (hXp' : X'.Inert e.plain) (hrqp : rq.filter (·.o == e.plain) = [])
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hSubj : SubjFreeOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub))
    (Aft : Nat → Prop) (hAo : Aft e.out)
    (hAn : ∀ x, Aft x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain)
    (hAj : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, Aft j.there)
    (hLive : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        ∀ r ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r)
    (hXD : ∀ x, Aft x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
      (fun j' => Aft j'.there ∧ j'.args = []) X X' x) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  have sh := hok.dom.shape o e he
  obtain ⟨bO', hbO', hpO, hfO⟩ := sh.bond
  rw [hbO] at hbO'
  cases hbO'
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have r1 : rank o < rank e.head := hrank e.head bH hbH o (by rw [hfH]; simp [finTargets, jmp0])
  have r2 : rank e.last < rank o := hrank o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0])
  have r3 : rank e.plain < rank e.last := hrank e.last _ hbL e.plain (by simp [finTargets, jmp0])
  have r4 : rank e.out < rank e.plain := hrank e.plain _ hbP e.out (by simp [finTargets, jmp0])
  have hho : e.head ≠ o := fun h => by rw [h] at r1; exact Nat.lt_irrefl _ r1
  have hlo : e.last ≠ o := fun h => by rw [h] at r2; exact Nat.lt_irrefl _ r2
  have hhl : e.head ≠ e.last := fun h => by rw [h] at r1; omega
  have hpo : e.plain ≠ o := fun h => by rw [h] at r3; omega
  have hpl : e.plain ≠ e.last := fun h => by rw [h] at r3; exact Nat.lt_irrefl _ r3
  have hph : e.plain ≠ e.head := fun h => by rw [h] at r3; omega
  have hoo : e.out ≠ o := fun h => by rw [h] at r4; omega
  have hol : e.out ≠ e.last := fun h => by rw [h] at r4; omega
  have lH : e.head < s.g.bo := (hok.lab _ _ hbH).1
  have lO : o < s.g.bo := (hok.lab _ _ hbO).1
  have lL : e.last < s.g.bo := (hok.lab _ _ hbL).1
  have lP : e.plain < s.g.bo := (hok.lab _ _ hbP).1
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have hre12 : s.g.re ≤ g2.re := Nat.le_trans hre1 hre2
  have hreq := hok.soft.req o e he
  -- the state behind the walks
  obtain ⟨XW, frW, DW, RW⟩ := hW
  have hokP : StOK sP := XW.ok
  have pRe : g2.re + 3 ≤ sP.g.re := by rw [← p0Re]; exact XW.re_le
  have pBo : s.g.bo + 3 ≤ sP.g.bo := by rw [← p0Bo]; exact XW.bo_le
  have pCond : sP.g.cond = s.g.cond := XW.cond.trans p0Cond
  have pSoft : ∀ x, HoonMap.get sP.soft x = none := by rw [XW.soft]; exact p0Soft
  have pBlk : ∀ x, x < s.g.bo + 3 → HoonMap.get sP.g.blocks x =
      if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
      else if x = s.g.bo + 1 then
        some ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩⟩
      else if x = e.plain then
        some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x := by
    intro x hx
    rw [frW x (by rw [p0Bo]; exact hx)]
    exact p0Blk x
  have hfb : fail < sP.g.bo := by rw [p0Bo] at DW; omega
  -- the registers
  have uPro : unproxy s.g.cond e.pro = e.pro := by unfold unproxy; rw [hPN]
  have u0 : unproxy s.g.cond g2.re = g2.re := unproxy_ge hok hre12
  have u1 : unproxy s.g.cond (g2.re + 1) = g2.re + 1 := unproxy_ge hok (by omega)
  have u2 : unproxy s.g.cond (g2.re + 2) = g2.re + 2 := unproxy_ge hok (by omega)
  have hmapN : (flattenNeed e.ned).map (unproxy s.g.cond) = flattenNeed e.ned := by
    have h0 : ∀ l : List Nat, (∀ r ∈ l, HoonMap.get s.g.cond r = none) → l.map (unproxy s.g.cond) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro h
        have ha : unproxy s.g.cond a = a := by unfold unproxy; rw [h a (by simp)]
        rw [List.map_cons, ha, ih (fun r hr => h r (by simp [hr]))]
    exact h0 _ sh.nprox
  have hnedR : ∀ r ∈ flattenNeed e.ned, r < s.g.re := (hok.soft.regs o e he).1
  -- the fold
  have hext : GExt sP.g gL := freeFold_ext _ _ _ _ _ _ hfold hokP.nodrop
  have eg' := hg' hext.drop
  -- the blocks of the closed code
  have gCond : g'.cond = s.g.cond := by rw [eg']; exact hext.cond.trans pCond
  have gBlk : ∀ x, HoonMap.get g'.blocks x =
      if x = e.last then some ⟨[], [], Termin.hop (jmp0 first)⟩
      else if x = e.head then some ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩
      else HoonMap.get gL.blocks x := by
    intro x
    rw [eg']
    simp only [HoonMap.get_put]
  have gU : ∀ x, HoonMap.get (unpM g') x = (HoonMap.get g'.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x; rw [get_unpM, gCond]
  have gLold : ∀ x, x < s.g.bo + 3 → HoonMap.get gL.blocks x = HoonMap.get sP.g.blocks x := by
    intro x hx
    exact hext.blocks x (by show x < sP.g.bo; omega)
  have uH : HoonMap.get (unpM s.g) e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 o)⟩ := by
    rw [get_unpM, hbH]
    show some (renBlob _ bH) = _
    unfold renBlob; rw [hpH, hfH]; rfl
  have uO : HoonMap.get (unpM s.g) o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [get_unpM, hbO]
    show some (renBlob _ bO) = _
    unfold renBlob; rw [hpO, hfO]; rfl
  have uL : HoonMap.get (unpM s.g) e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ := by
    rw [get_unpM, hbL]; rfl
  have uP : HoonMap.get (unpM s.g) e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩ := by
    rw [get_unpM, hbP]
    show some (renBlob _ _) = _
    simp only [renBlob, List.map_cons, List.map_nil, renPole_softCallP, hmapN, uPro]
    rfl
  have kSame : ∀ x, x ≠ e.head → x ≠ e.last → x ≠ e.plain → x < s.g.bo →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := by
    intro x h1 h2 h3 h4
    rw [gU, gBlk, ite_eq_right h2, ite_eq_right h1, gLold x (by omega), pBlk _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right h3, ite_eq_right (by omega), get_unpM]
  have kH : HoonMap.get (unpM g') e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++
        (opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 o)⟩ := by
    rw [gU, gBlk, ite_eq_right hhl, ite_eq_left rfl, hfH]
    simp only [Option.map_some, renBlob, List.map_append, List.map_nil]
    rfl
  have kO : HoonMap.get (unpM g') o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [kSame o (fun h => hho h.symm) (fun h => hlo h.symm) (fun h => hpo h.symm) lO]; exact uO
  have kL : HoonMap.get (unpM g') e.last = some ⟨[], [], Termin.hop (jmp0 first)⟩ := by
    rw [gU, gBlk, ite_eq_left rfl]; rfl
  have kF : HoonMap.get (unpM g') (s.g.bo + 2) =
      some ⟨[], kon.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 (s.g.bo + 1))⟩ := by
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), gLold _ (by omega), pBlk _ (by omega), ite_eq_left rfl]
    rfl
  have kPes : HoonMap.get (unpM g') (s.g.bo + 1) =
      some ⟨[], [softCallS e (unproxy s.g.cond rub) (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩⟩ := by
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), gLold _ (by omega), pBlk _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp only [Option.map_some, renBlob, List.map_cons, List.map_nil, renPole_softCallS, renFin, renJmp,
      Option.map_some, u1]
  have kPl : HoonMap.get (unpM g') e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], s.g.bo⟩⟩ := by
    rw [gU, gBlk, ite_eq_right hpl, ite_eq_right hph, gLold _ (by omega), pBlk _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
    simp only [Option.map_some, renBlob, List.map_cons, List.map_nil, renPole_softCallP, renFin, renJmp,
      Option.map_some, u0, hmapN]
  have kM : HoonMap.get (unpM g') s.g.bo =
      some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩ := by
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), gLold _ (by omega), pBlk _ (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp only [Option.map_some, renBlob, List.map_cons, List.map_nil, renPole, renFin, renJmp, u2, uPro]
    rfl
  have hbl : ∀ y, sP.g.bo ≤ y → y < gL.bo →
      HoonMap.get (unpM g') y = HoonMap.get (unpM (⟨gL, sP.soft, sP.sofp⟩ : GenSf TM).g) y ∧ X'.Inert y ∧
        rq.filter (·.o == y) = [] := by
    intro y hy _
    have hy' : s.g.bo + 3 ≤ y := by omega
    refine ⟨?_, hXn y (by omega)⟩
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), get_unpM]
    show _ = (HoonMap.get gL.blocks y).map (renBlob (unproxy gL.cond))
    rw [hext.cond.trans pCond]
  -- the walks in the closed code
  have hWR : WalksRun O scry (unpM g') X' rq (unproxy s.g.cond) (g2.re + 3) sP.g.re wal fail (s.g.bo + 2) := by
    rw [← p0Cond, ← p0Re]
    refine RW O scry (unpM g') X' rq (fun y hy hy2 => ⟨?_, hXn y (by omega)⟩)
    rw [p0Bo] at hy
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), get_unpM, pCond]
    exact congrArg _ (hext.blocks y hy2)
  -- the relation on points
  let D2 : Nat → Prop := FailD s e (bO.body.map (renPole (unproxy s.g.cond)))
  let C1 : Jmp → Prop := fun j => j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re
  let C2 : Jmp → Prop := fun j => Aft j.there ∧ ∀ r ∈ j.args.filterMap id, D2 r
  let E : Tone × σ → Tone × σ → Prop := fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2
  let P : Pt σ → Pt σ → Prop := fun p q => PAgree s.g.re C1 p q ∨ PAgreeD D2 C2 p q
  have hC1out : C1 (jmp0 e.out) := ⟨hoo, hol, fun r hr => by cases hr⟩
  -- the block of the bond
  have hSeg : ∀ (st1 : σ) (tr1 : Trace) (a3 a3' : Regs) (x : BOut σ), Agree s.g.re a3 a3' →
      restX O scry X o ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ st1 a3 tr1 =
        some x →
      ∃ x2 y, Flow O scry (unpM s.g) X rq x x2 ∧
        (tailK O scry ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)))
          (jmp0 o) (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O (unpM g') X' rq scry)) =
          runCont (runSoft O (unpM g') X' rq scry) y ∧
        BRelP E P x2 y := by
    intro st1 tr1 a3 a3' x hag hx
    rcases free_bond hok he hR hc hsrc hbO (B := g2.re + 3) (by omega) pRe hokP pCond pSoft
        (by omega) hfb hfold hFB O scry X X' rq hp hrqo hXo hXo' hXl' hrql
        (hXn (s.g.bo + 2) (by omega)).1 (hXn (s.g.bo + 2) (by omega)).2 kO kL kF hWR
        (fun j hj => ⟨by have := (hwS j hj).1; omega, (hwS j hj).2⟩) hre1 (by omega) hbl hSB hNP hSubj
        st1 tr1 a3 a3' x hag hx with
      ⟨r, ex, hK⟩ | ⟨st2, a, m', tr2, ex, hK, hA⟩ | ⟨st2, mo3, b2, tr2, S, hsub, ⟨w, hw, hF⟩, hK, hrb, hAD⟩
    · subst ex
      exact ⟨_, .inl r, Flow.done _, hK, ⟨rfl, rfl⟩⟩
    · subst ex
      exact ⟨.inr (st2, a, tr2, jmp0 e.plain), .inr (st2, m', tr2, jmp0 e.plain),
        flow_hop uL hXl hrql st2 a tr2, hK,
        Or.inl ⟨rfl, rfl, rfl, hA, hpo, hpl, fun r hr => by cases hr⟩⟩
    · have hAD' := hAD hkonD
      rw [softJump_subj, hsub] at hw
      simp only [Option.bind_some, ite_eq_right (show ¬ e.kin = 1 by rw [hk]; decide), ite_eq_left hk] at hw
      cases hcall : O.call st2 e.b true [S] tr2 scry with
      | none => rw [hcall] at hw; cases hw
      | some r0 =>
        rw [hcall] at hw
        simp only [Option.bind_some] at hw
        cases hcall' : O.call st2 e.b true [S] tr2 scry with
        | none => rw [hcall] at hcall'; cases hcall'
        | some r1 =>
          have er : r1 = r0 := by rw [hcall] at hcall'; exact (Option.some.inj hcall').symm
          have hb1 : blur (some r1.1) = blur (some r0.1) := by rw [er]
          have hb2' : some r1.2 = some r0.2 := by rw [er]
          clear er
          obtain ⟨t0, s0⟩ := r0
          obtain ⟨t1, s1⟩ := r1
          have es : s1 = s0 := Option.some.inj hb2'
          subst es
          have hb1' : blur (some t1) = blur (some t0) := hb1
          have hexec : execPole libT O scry st2 (softCallS e (unproxy s.g.cond rub) (g2.re + 1)) b2 tr2 =
              afterCall s1 b2 tr2 (g2.re + 1) t1 := by
            rw [execPole_softCallS, hrb]
            simp only [Option.bind_some]
            rw [hcall']
            rfl
          have hXpes := hXn (s.g.bo + 1) (by omega)
          have hXm := hXn s.g.bo (Nat.le_refl _)
          cases t0 with
          | zero p =>
            have et : t1 = Tone.zero p := by
              cases t1 with
              | zero q => simp [blur] at hb1'; rw [hb1']
              | one b => simp [blur] at hb1'
              | two b => simp [blur] at hb1'
            subst et
            have ew : w = some (Sum.inr (s1, store e.pro p mo3, tr2, jmp0 e.out)) := by
              have hw' : some (some (Sum.inr (s1, store e.pro p mo3, tr2, jmp0 e.out))) = some w := hw
              exact (Option.some.inj hw').symm
            subst ew
            have ex : x = .inr (s1, store e.pro p mo3, tr2, jmp0 e.out) := (Option.some.inj hF).symm
            subst ex
            have hexec' : execPole libT O scry st2 (softCallS e (unproxy s.g.cond rub) (g2.re + 1)) b2 tr2 =
                some (Tone.zero (A 0), store (g2.re + 1) p b2, tr2, s1) := hexec
            have hget : HoonMap.get (store (g2.re + 1) p b2) (g2.re + 1) = some (some p) := by
              show HoonMap.get (HoonMap.put b2 (g2.re + 1) (some p)) (g2.re + 1) = _
              rw [HoonMap.get_put, ite_eq_left rfl]
            refine ⟨_, .inr (s1, HoonMap.put (HoonMap.put (store (g2.re + 1) p b2) (g2.re + 2) (some p)) e.pro
              (some p), tr2, jmp0 e.out), Flow.done _, ?_, ?_⟩
            · rw [hK]
              show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo + 1⟩ = _
              rw [runSoft_hopB kPes hXpes.1 hXpes.2 (runOps_one_zero hexec'),
                runSoft_merge kM hXm.1 hXm.2 (by omega) s1 tr2 hget]
              rfl
            · refine Or.inr ⟨rfl, rfl, rfl, ?_, hAo, fun r hr => by cases hr⟩
              intro y hy
              have hy1 : y < s.g.re := hy.1
              show HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put b2 (g2.re + 1) (some p)) (g2.re + 2)
                (some p)) e.pro (some p)) y = HoonMap.get (HoonMap.put mo3 e.pro (some p)) y
              simp only [HoonMap.get_put]
              by_cases hyp : y = e.pro
              · rw [ite_eq_left hyp, ite_eq_left hyp]
              · rw [ite_eq_right hyp, ite_eq_right hyp, ite_eq_right (show ¬ y = g2.re + 2 by omega),
                  ite_eq_right (show ¬ y = g2.re + 1 by omega)]
                exact hAD' y hy
          | one b =>
            have et : t1 = Tone.one b := by
              cases t1 with
              | zero q => simp [blur] at hb1'
              | one b' => simp [blur] at hb1'; rw [hb1']
              | two b' => simp [blur] at hb1'
            subst et
            have ew : w = some (Sum.inl (Tone.one b, s1)) := by
              have hw' : some (some (Sum.inl (Tone.one b, s1))) = some w := hw
              exact (Option.some.inj hw').symm
            subst ew
            have ex : x = .inl (Tone.one b, s1) := (Option.some.inj hF).symm
            subst ex
            have hexec' : execPole libT O scry st2 (softCallS e (unproxy s.g.cond rub) (g2.re + 1)) b2 tr2 =
                some (Tone.one b, b2, tr2, s1) := hexec
            refine ⟨_, .inl (Tone.one b, s1), Flow.done _, ?_, ⟨rfl, rfl⟩⟩
            rw [hK]
            show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo + 1⟩ = _
            rw [runSoft_hop_stop kPes hXpes.1 hXpes.2 (runOps_one_stop hexec' (fun v h => by cases h))
              (fun v h => by cases h)]
            rfl
          | two b =>
            obtain ⟨b', et⟩ : ∃ b', t1 = Tone.two b' := by
              cases t1 with
              | zero q => simp [blur] at hb1'
              | one b' => simp [blur] at hb1'
              | two b' => exact ⟨b', rfl⟩
            subst et
            have ew : w = some (Sum.inl (Tone.two b, s1)) := by
              have hw' : some (some (Sum.inl (Tone.two b, s1))) = some w := hw
              exact (Option.some.inj hw').symm
            subst ew
            have ex : x = .inl (Tone.two b, s1) := (Option.some.inj hF).symm
            subst ex
            have hexec' : execPole libT O scry st2 (softCallS e (unproxy s.g.cond rub) (g2.re + 1)) b2 tr2 =
                some (Tone.two b', b2, tr2, s1) := hexec
            refine ⟨_, .inl (Tone.two b', s1), Flow.done _, ?_, ⟨hb1'.symm, rfl⟩⟩
            rw [hK]
            show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo + 1⟩ = _
            rw [runSoft_hop_stop kPes hXpes.1 hXpes.2 (runOps_one_stop hexec' (fun v h => by cases h))
              (fun v h => by cases h)]
            rfl
  -- `plain`, entered in phase one
  have hPlain : ∀ (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ), j.there = e.plain →
      Agree s.g.re m m' → runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∃ b0 x x2 y, HoonMap.get (unpM s.g) j.there = some b0 ∧
        stepX O scry X b0 (rq.filter (·.o == j.there)) st m tr j = some x ∧
        Flow O scry (unpM s.g) X rq x x2 ∧
        runSoft O (unpM g') X' rq scry st m' tr j = runCont (runSoft O (unpM g') X' rq scry) y ∧
        BRelP E P x2 y := by
    intro st m m' tr j r hjp hag hrun
    obtain ⟨args, there⟩ := j
    simp only at hjp
    subst hjp
    have hrun' : (stepX O scry X ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩
        (rq.filter (·.o == e.plain)) st m tr ⟨args, e.plain⟩).bind (runCont (runSoft O (unpM s.g) X rq scry)) =
        some r := by
      rw [runSoft_eq] at hrun
      change (HoonMap.get (unpM s.g) e.plain).bind _ = _ at hrun
      rw [uP] at hrun
      exact hrun
    have hst : stepX O scry X ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩
        (rq.filter (·.o == e.plain)) st m tr ⟨args, e.plain⟩ =
        (evalPass args [] m).bind (blockRest O scry
          ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩ [] st tr) := by
      rw [stepX_inert hXp]
      exact (congrArg (fun l => blockStep O scry
        ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩ l st m tr ⟨args, e.plain⟩)
        hrqp).trans (blockStep_rest O scry _ [] st m tr ⟨args, e.plain⟩)
    cases args with
    | cons a l =>
      rw [hst] at hrun'
      simp [evalPass, evalPassLoop] at hrun'
    | nil =>
      have hst0 : stepX O scry X ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩
          (rq.filter (·.o == e.plain)) st m tr ⟨[], e.plain⟩ =
          blockRest O scry ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩ [] st tr m := by
        rw [hst]
        simp [evalPass, evalPassLoop]
      rw [hst0] at hrun'
      have hexO := execPole_softCallP O scry st e (flattenNeed e.ned) e.pro m tr
      have hexC := execPole_softCallP O scry st e (flattenNeed e.ned) g2.re m' tr
      rw [mapM_read_agree hag _ hnedR] at hexC
      cases hv : (flattenNeed e.ned).mapM (read · m) with
      | none =>
        rw [hv] at hexO
        simp [blockRest, runOps, hexO] at hrun'
      | some vs =>
        rw [hv] at hexO hexC
        simp only [Option.bind_some] at hexO hexC
        cases hcall : O.call st e.b false vs tr scry with
        | none =>
          rw [hcall] at hexO
          simp [blockRest, runOps, hexO] at hrun'
        | some r0 =>
          obtain ⟨t0, s0⟩ := r0
          rw [hcall] at hexO hexC
          have hexO' : execPole libT O scry st (softCallP e (flattenNeed e.ned) e.pro) m tr =
              afterCall s0 m tr e.pro t0 := hexO
          have hexC' : execPole libT O scry st (softCallP e (flattenNeed e.ned) g2.re) m' tr =
              afterCall s0 m' tr g2.re t0 := hexC
          have hXm := hXn s.g.bo (Nat.le_refl _)
          cases t0 with
          | zero p =>
            have hO1 : execPole libT O scry st (softCallP e (flattenNeed e.ned) e.pro) m tr =
                some (Tone.zero (A 0), store e.pro p m, tr, s0) := hexO'
            have hC1 : execPole libT O scry st (softCallP e (flattenNeed e.ned) g2.re) m' tr =
                some (Tone.zero (A 0), store g2.re p m', tr, s0) := hexC'
            have hro := runOps_one_zero hO1
            have hget : HoonMap.get (store g2.re p m') g2.re = some (some p) := by
              show HoonMap.get (HoonMap.put m' g2.re (some p)) g2.re = _
              rw [HoonMap.get_put, ite_eq_left rfl]
            refine ⟨_, .inr (s0, store e.pro p m, tr, jmp0 e.out), .inr (s0, store e.pro p m, tr, jmp0 e.out),
              .inr (s0, HoonMap.put (HoonMap.put (store g2.re p m') (g2.re + 2) (some p)) e.pro (some p), tr,
                jmp0 e.out), uP, ?_, Flow.done _, ?_, ?_⟩
            · rw [hst0]
              simp [blockRest, hro, finStep]
            · rw [runSoft_hopB kPl hXp' hrqp (runOps_one_zero hC1),
                runSoft_merge kM hXm.1 hXm.2 (by omega) s0 tr hget]
              rfl
            · refine Or.inl ⟨rfl, rfl, rfl, ?_, hC1out⟩
              intro y hy
              show HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put m' g2.re (some p)) (g2.re + 2)
                (some p)) e.pro (some p)) y = HoonMap.get (HoonMap.put m e.pro (some p)) y
              simp only [HoonMap.get_put]
              by_cases hyp : y = e.pro
              · rw [ite_eq_left hyp, ite_eq_left hyp]
              · rw [ite_eq_right hyp, ite_eq_right hyp, ite_eq_right (show ¬ y = g2.re + 2 by omega),
                  ite_eq_right (show ¬ y = g2.re by omega)]
                exact hag y hy
          | one b =>
            have hO1 : execPole libT O scry st (softCallP e (flattenNeed e.ned) e.pro) m tr =
                some (Tone.one b, m, tr, s0) := hexO'
            have hC1 : execPole libT O scry st (softCallP e (flattenNeed e.ned) g2.re) m' tr =
                some (Tone.one b, m', tr, s0) := hexC'
            have hro := runOps_one_stop hO1 (fun v h => by cases h)
            refine ⟨_, .inl (Tone.one b, s0), .inl (Tone.one b, s0), .inl (Tone.one b, s0), uP, ?_, Flow.done _,
              ?_, ⟨rfl, rfl⟩⟩
            · rw [hst0]
              simp [blockRest, hro]
            · rw [runSoft_hop_stop kPl hXp' hrqp (runOps_one_stop hC1 (fun v h => by cases h))
                (fun v h => by cases h)]
              rfl
          | two b =>
            have hO1 : execPole libT O scry st (softCallP e (flattenNeed e.ned) e.pro) m tr =
                some (Tone.two b, m, tr, s0) := hexO'
            have hC1 : execPole libT O scry st (softCallP e (flattenNeed e.ned) g2.re) m' tr =
                some (Tone.two b, m', tr, s0) := hexC'
            have hro := runOps_one_stop hO1 (fun v h => by cases h)
            refine ⟨_, .inl (Tone.two b, s0), .inl (Tone.two b, s0), .inl (Tone.two b, s0), uP, ?_, Flow.done _,
              ?_, ⟨rfl, rfl⟩⟩
            · rw [hst0]
              simp [blockRest, hro]
            · rw [runSoft_hop_stop kPl hXp' hrqp (runOps_one_stop hC1 (fun v h => by cases h))
                (fun v h => by cases h)]
              rfl
  -- the simulation
  intro st m tr j r hrun m' hC hag
  exact runSoft_sim_le (bl := unpM s.g) (bl' := unpM g') (X := X) (X' := X') (rq := rq) (rq' := rq) (O := O)
    (scry := scry) E P
    (fun st m tr j q r hP hrun => by
      obtain ⟨st', m', tr', j'⟩ := q
      rcases hP with hP | hP
      · obtain ⟨e1, e2, e3, hag, hC⟩ := hP
        simp only at e1 e2 e3 hag hC
        subst e1; subst e2; subst e3
        by_cases hjh : j.there = e.head
        · exact head_step E (fun r => ⟨rfl, rfl⟩) P e.head o e.last o _ _ _ uH kH uO (unpM_regs hok uH) hXh
            hXh' hrqo hSeg hjh hC.2.2 st m m' tr hag r hrun
        · by_cases hjp : j.there = e.plain
          · exact hPlain st m m' tr j r hjp hag hrun
          · have hex : ∃ b, HoonMap.get (unpM s.g) j.there = some b := by
              cases hb : HoonMap.get (unpM s.g) j.there with
              | none => rw [runSoft_eq, hb] at hrun; cases hrun
              | some b => exact ⟨b, rfl⟩
            obtain ⟨b, hb⟩ := hex
            have hlt : j.there < s.g.bo := by
              have hb' := hb
              rw [get_unpM] at hb'
              cases hg : HoonMap.get s.g.blocks j.there with
              | none => rw [hg] at hb'; cases hb'
              | some b0 => exact (hok.lab _ _ hg).1
            obtain ⟨b0, x, x2, y, h1, h2, h3, h4, h5⟩ :=
              same_step E (fun r => ⟨rfl, rfl⟩) C1 (fun y => y ≠ o ∧ y ≠ e.last) hb
                ((kSame j.there hjh hC.2.1 hjp hlt).trans hb) (unpM_regs hok hb) (hX j.there hC.1) hC.2.2
                (fun j' hj' => by
                  rcases hj' with hj' | ⟨⟨h1, h2⟩, h3⟩
                  · refine ⟨fun eq => hjh ((hok.dom.predU j.there b hb j' hj' e (by rw [eq]; exact he)).1).symm,
                      fun eq => hC.1 (hLP j.there b hb j' hj' eq),
                      fun r hr => (unpM_regs hok hb).fin r (jmpRegs_finRegs hj' r hr)⟩
                  · exact ⟨h1, h2, by rw [h3]; intro r hr; cases hr⟩)
                st m m' tr hag r hrun
            exact ⟨b0, x, x2, y, h1, h2, h3, h4, BRelP.mono (fun p q h => Or.inl h) h5⟩
      · obtain ⟨e1, e2, e3, hag, hC⟩ := hP
        simp only at e1 e2 e3 hag hC
        subst e1; subst e2; subst e3
        have hex : ∃ b, HoonMap.get (unpM s.g) j.there = some b := by
          cases hb : HoonMap.get (unpM s.g) j.there with
          | none => rw [runSoft_eq, hb] at hrun; cases hrun
          | some b => exact ⟨b, rfl⟩
        obtain ⟨b, hb⟩ := hex
        have hlt : j.there < s.g.bo := by
          have hb' := hb
          rw [get_unpM] at hb'
          cases hg : HoonMap.get s.g.blocks j.there with
          | none => rw [hg] at hb'; cases hb'
          | some b0 => exact (hok.lab _ _ hg).1
        obtain ⟨n1, n2, n3⟩ := hAn j.there hC.1
        obtain ⟨l1, l2⟩ := hLive j.there b hC.1 hb
        exact same_stepD E (fun r => ⟨rfl, rfl⟩) P C2 (fun j' => Aft j'.there ∧ j'.args = []) hb
          ((kSame j.there n1 n2 n3 hlt).trans hb) l1 l2 (hXD j.there hC.1) hC.2
          (fun j' hj' => by
            rcases hj' with hj' | ⟨h1, h2⟩
            · exact ⟨hAj j.there b hC.1 hb j' hj', fun r hr => l2 r (jmpRegs_finRegs hj' r hr)⟩
            · exact ⟨h1, by rw [h2]; intro r hr; cases hr⟩)
          (fun p q h => Or.inr h) st m m' tr hag r hrun)
    st m tr j r hrun (st, m', tr, j) (Or.inl ⟨rfl, rfl, rfl, hag, hC⟩)

/-! ## 3. The text of `+soft-emit` for a call of kind 0 -/

theorem poleRegs_softCallP (c : SoftCall) (v : List Nat) (d : Nat) :
    Opt.poleRegs (softCallP c v d) = d :: v := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem poleRegs_softCallS (c : SoftCall) (s d : Nat) : Opt.poleRegs (softCallS c s d) = [s, d] := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

/-- `+re` in `CM`. -/
theorem reC_at {g g' : Gen TM} {r : Nat} (h : (re : CM TM Nat) g = some (r, g')) :
    r = g.re ∧ g' = { g with re := g.re + 1 } := by
  have e : some (g.re, { g with re := g.re + 1 }) = some (r, g') := h
  cases e
  exact ⟨rfl, rfl⟩

/-- `+emir` in `CM`, in a state that emits code. -/
theorem emirC_at {g g' : Gen TM} {b : Blob} {o : Nat} {u : Unit} (hd : g.drop = false)
    (h : (emir o b : CM TM Unit) g = some (u, g')) : g' = { g with blocks := HoonMap.put g.blocks o b } := by
  have e : some ((), if g.drop then g else { g with blocks := HoonMap.put g.blocks o b }) = some (u, g') := h
  have e2 := (Prod.mk.inj (Option.some.inj e)).2
  rw [← e2]
  simp [hd]

set_option maxHeartbeats 6400000 in
/-- **A call of kind 0 that `+soft-emit` closes with tries, up to `+soft-free`**: `+soft-cons` moves `re-gen`
only; three registers are taken (`proOpt = g2.re`, `proPes`, `merged`); the blocks `merge` (at the old
`bo-gen`), `pes` and `fail0` are emitted and `plain` is rewritten, on a well formed state `sP0` without the open
calls; the walks of `+soft-cons` are emitted in front of `fail0` (`WalksConc`: they give the block `fail` and
the state `sP`); the rest goes by `+soft-free` on `sP`.  (PLAIN) `hbP` is needed for the order of the blocks of `sP`:
`plain`, which now jumps to `merge`, jumped to `out` before. -/
theorem kind0_static {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    (hbP : HoonMap.get s.g.blocks e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩) :
    ∃ bH wal kon rub g2 sP0 fail sP,
      HoonMap.get s.g.blocks e.head = some bH ∧ bH.par = [] ∧ bH.fin = Termin.hop (jmp0 o) ∧
      HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ ∧
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
        some ((wal, kon, rub), g2) ∧
      g1.re ≤ g2.re ∧ rub < g2.re ∧
      sP0.g.re = g2.re + 3 ∧ sP0.g.bo = s.g.bo + 3 ∧ sP0.g.cond = s.g.cond ∧
      (∀ x, HoonMap.get sP0.soft x = none) ∧ StOK sP0 ∧
      (∀ x, HoonMap.get sP0.g.blocks x =
        if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
        else if x = s.g.bo + 1 then
          some ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩⟩
        else if x = e.plain then
          some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], s.g.bo⟩⟩
        else if x = s.g.bo then some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩
        else HoonMap.get s.g.blocks x) ∧
      (∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d) ∧
      WalksConc wal (s.g.bo + 2) sP0 sP fail ∧
      match softFreeF sP.g.blocks e.last ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
          (softFuel sP.g.blocks) [o] [] with
      | none => False
      | some false => ∃ f, softFlag e (bH.body ++ (opsC ++ softMoves topsC)) (softTriesP topsC) (jmp0 o)
          (jmp0 e.plain) fail sP.g = some (f, g')
      | some true => (do
          let first ← (softTriesP topsC).foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) e.plain
          emir e.head ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩
          emir e.last ⟨[], [], Termin.hop (jmp0 first)⟩ : CM TM Unit) sP.g = some ((), g') := by
  obtain ⟨bH, wal, kon, rub, g2, hbH, hpH, hfH, hbL, hcons, hrest⟩ := softEmit_tries hok he hR hE hax hc hnt
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have CC := soft_cons (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy) _ _ _ _ _ _ _ _ _ hcons
  obtain ⟨hg2a, hre2, hwS, hwN, _⟩ := CC
  have hg2 : g2 = { s.g with re := g2.re } := by rw [hg2a, hg1]
  obtain ⟨_, hrub, hkon⟩ := softConsM_static _ _ _ _ _ _ _ _ _ hcons
    (fun r hr => Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hre1)
    (fun p hp => by
      obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      rw [← e1]
      exact hsrc t ht)
  obtain ⟨_, hkd⟩ := softConsM_dst _ _ _ _ _ _ _ _ _ hcons
  have hre12 : s.g.re ≤ g2.re := Nat.le_trans hre1 hre2
  have hd2 : g2.drop = false := by rw [hg2]; exact hok.nodrop
  have ebo : g2.bo = s.g.bo := by rw [hg2]
  -- the text
  unfold softEmitRest at hrest
  rw [ite_eq_right (by rw [hk]; decide), ite_eq_right (by rw [hk]; decide), ite_eq_left hk] at hrest
  obtain ⟨pes, gp, hp1, hrest⟩ := bindC_some hrest
  obtain ⟨proOpt, ga, ha, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at ha
  subst e1; subst e2
  obtain ⟨proPes, gb, hb, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at hb
  subst e1; subst e2
  obtain ⟨merged, gc, hcm, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at hcm
  subst e1; subst e2
  obtain ⟨merge, gd, hm, hp1⟩ := bindC_some hp1
  obtain ⟨em, egd⟩ := emitC_at (g := { { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 } with re := g2.re + 1 + 1 + 1 }) hd2 hm
  subst em
  obtain ⟨uu, ge, hem, hp1⟩ := bindC_some hp1
  have hdd : gd.drop = false := by rw [egd]; exact hd2
  have ege := emirC_at hdd hem
  have hde : ge.drop = false := by rw [ege]; exact hdd
  obtain ⟨ep, egp⟩ := emitC_at hde hp1
  subst ep
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  have hdp : gp.drop = false := by rw [egp]; exact hde
  obtain ⟨ef, egf⟩ := emitC_at hdp hf1
  subst ef
  have egF : gf = { s.g with re := g2.re + 3, bo := s.g.bo + 3, blocks := HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put s.g.blocks s.g.bo (Blob.mk [g2.re + 2] [Pole.mov (g2.re + 2) e.pro] (Termin.hop (jmp0 e.out)))) e.plain (Blob.mk [] [softCallP e (flattenNeed e.ned) g2.re] (Termin.hop ⟨[some g2.re], s.g.bo⟩))) (s.g.bo + 1) (Blob.mk [] [softCallS e rub (g2.re + 1)] (Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩))) (s.g.bo + 2) (Blob.mk [] kon (Termin.hop (jmp0 (s.g.bo + 1)))) } := by
    rw [egf, egp, ege, egd]
    rw [hg2]
    rfl
  have ebe : ge.bo = s.g.bo + 1 := by rw [ege, egd]; show g2.bo + 1 = _; rw [ebo]
  have ebp : gp.bo = s.g.bo + 2 := by rw [egp, ebe]
  rw [ebp] at hrest
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  dsimp only at hrest
  obtain ⟨gg, gg', hget, hrest⟩ := bindC_some hrest
  have eget : some (gW, gW) = some (gg, gg') := hget
  cases eget
  -- the state
  have pBlk : ∀ x, HoonMap.get gf.blocks x =
      if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
      else if x = s.g.bo + 1 then
        some ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩⟩
      else if x = e.plain then
        some ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x := by
    intro x
    rw [egF]
    simp only [HoonMap.get_put]
  have pRe : gf.re = g2.re + 3 := by rw [egF]
  have pBo : gf.bo = s.g.bo + 3 := by rw [egF]
  have pCond : gf.cond = s.g.cond := by rw [egF]
  have pDrop : gf.drop = false := by rw [egF]; exact hok.nodrop
  have pTags : gf.tags = s.g.tags := by rw [egF]
  have hs0 : ∀ x, HoonMap.get (HoonMap.empty : TM SoftCall) x = none := fun x => HoonMap.get_empty x
  have hp0 : ∀ l, HoonMap.get (HoonMap.empty : TM SoftPart) l = none := fun l => HoonMap.get_empty l
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have r4 : rank e.out < rank e.plain := hrank e.plain _ hbP e.out (by simp [finTargets, jmp0])
  have lP : e.plain < s.g.bo := (hok.lab _ _ hbP).1
  have lOut : e.out < s.g.bo := hok.soft.out o e he (by rw [hk]; decide)
  have hproR : e.pro < s.g.re := (hok.soft.regs o e he).2 hk
  have hnedR : ∀ r ∈ flattenNeed e.ned, r < s.g.re := (hok.soft.regs o e he).1
  -- the blocks of the state, one by one
  have hcase : ∀ x b, HoonMap.get gf.blocks x = some b →
      (x = s.g.bo + 2 ∧ b = ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩) ∨
      (x = s.g.bo + 1 ∧ b = ⟨[], [softCallS e rub (g2.re + 1)], Termin.hop ⟨[some (g2.re + 1)], s.g.bo⟩⟩) ∨
      (x = e.plain ∧ b = ⟨[], [softCallP e (flattenNeed e.ned) g2.re], Termin.hop ⟨[some g2.re], s.g.bo⟩⟩) ∨
      (x = s.g.bo ∧ b = ⟨[g2.re + 2], [Pole.mov (g2.re + 2) e.pro], Termin.hop (jmp0 e.out)⟩) ∨
      (x ≠ e.plain ∧ HoonMap.get s.g.blocks x = some b) := by
    intro x b hb
    rw [pBlk] at hb
    by_cases h1 : x = s.g.bo + 2
    · rw [ite_eq_left h1] at hb; exact Or.inl ⟨h1, (Option.some.inj hb).symm⟩
    · rw [ite_eq_right h1] at hb
      by_cases h2 : x = s.g.bo + 1
      · rw [ite_eq_left h2] at hb; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hb).symm⟩)
      · rw [ite_eq_right h2] at hb
        by_cases h3 : x = e.plain
        · rw [ite_eq_left h3] at hb; exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj hb).symm⟩))
        · rw [ite_eq_right h3] at hb
          by_cases h4 : x = s.g.bo
          · rw [ite_eq_left h4] at hb; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, (Option.some.inj hb).symm⟩)))
          · rw [ite_eq_right h4] at hb; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, hb⟩)))
  have hokP : StOK (⟨gf, HoonMap.empty, HoonMap.empty⟩ : GenSf TM) := by
    refine ⟨pDrop, ?_, ⟨fun x => if x = s.g.bo + 2 then 2 * rank e.out + 3 else if x = s.g.bo + 1 then
        2 * rank e.out + 2 else if x = s.g.bo then 2 * rank e.out + 1 else 2 * rank x, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      SoftDom.ofNone hs0 hp0, ⟨?_, ?_, ?_, ?_, ?_, fun o e he => (by rw [hs0 o] at he; cases he)⟩,
      zero_keep (bo' := gf.bo) (bl' := gf.blocks) hok.zero (by rw [pBo]; omega) (fun x b hb => by
        rcases hcase x b hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hb0⟩
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl (by rw [h, hbP]; rfl)
        · exact Or.inr (by omega)
        · exact Or.inl (by rw [hb0]; rfl))⟩
    · intro x b hb
      show x < gf.bo ∧ ∀ t ∈ finTargets b.fin, t < gf.bo
      rw [pBo]
      rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨_, hb0⟩
      · subst eb; refine ⟨by omega, fun t ht => ?_⟩
        simp only [finTargets, jmp0, List.mem_singleton] at ht; omega
      · subst eb; refine ⟨by omega, fun t ht => ?_⟩
        simp only [finTargets, List.mem_singleton] at ht; omega
      · subst eb; refine ⟨by omega, fun t ht => ?_⟩
        simp only [finTargets, List.mem_singleton] at ht; omega
      · subst eb; refine ⟨by omega, fun t ht => ?_⟩
        simp only [finTargets, jmp0, List.mem_singleton] at ht; omega
      · have := hok.lab x b hb0
        exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
    · intro x b hb t ht
      rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨hxp, hb0⟩
      · subst eb
        simp only [finTargets, jmp0, List.mem_singleton] at ht
        subst ht; subst h
        simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo + 1 = s.g.bo + 2 by omega)]
        omega
      · subst eb
        simp only [finTargets, List.mem_singleton] at ht
        subst ht; subst h
        simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo + 1 = s.g.bo + 2 by omega),
          ite_eq_right (show ¬ s.g.bo = s.g.bo + 2 by omega), ite_eq_right (show ¬ s.g.bo = s.g.bo + 1 by omega)]
        omega
      · subst eb
        simp only [finTargets, List.mem_singleton] at ht
        subst ht; subst h
        simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo = s.g.bo + 2 by omega),
          ite_eq_right (show ¬ s.g.bo = s.g.bo + 1 by omega), ite_eq_right (show ¬ e.plain = s.g.bo + 2 by omega),
          ite_eq_right (show ¬ e.plain = s.g.bo + 1 by omega), ite_eq_right (show ¬ e.plain = s.g.bo by omega)]
        omega
      · subst eb
        simp only [finTargets, jmp0, List.mem_singleton] at ht
        subst ht; subst h
        simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo = s.g.bo + 2 by omega),
          ite_eq_right (show ¬ s.g.bo = s.g.bo + 1 by omega), ite_eq_right (show ¬ e.out = s.g.bo + 2 by omega),
          ite_eq_right (show ¬ e.out = s.g.bo + 1 by omega), ite_eq_right (show ¬ e.out = s.g.bo by omega)]
        omega
      · have hl := hok.lab x b hb0
        have ht' := hl.2 t ht
        have hr := hrank x b hb0 t ht
        simp only [ite_eq_right (show ¬ x = s.g.bo + 2 by omega), ite_eq_right (show ¬ x = s.g.bo + 1 by omega),
          ite_eq_right (show ¬ x = s.g.bo by omega), ite_eq_right (show ¬ t = s.g.bo + 2 by omega),
          ite_eq_right (show ¬ t = s.g.bo + 1 by omega), ite_eq_right (show ¬ t = s.g.bo by omega)]
        omega
    · intro x c hc
      rw [hs0 x] at hc; cases hc
    · intro x b hb y hy
      show y < gf.re
      rw [pRe]
      rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨_, hb0⟩
      · subst eb
        simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap] at hy
        obtain ⟨p, hp, hd⟩ := hy
        have := hkon p hp y (aliasDst_regs hd)
        omega
      · subst eb
        simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap, List.mem_singleton] at hy
        obtain ⟨p, hp, hd⟩ := hy
        subst hp
        have := aliasDst_regs hd
        rw [poleRegs_softCallS] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h <;> omega
      · subst eb
        simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap, List.mem_singleton] at hy
        obtain ⟨p, hp, hd⟩ := hy
        subst hp
        have := aliasDst_regs hd
        rw [poleRegs_softCallP] at this
        simp only [List.mem_cons] at this
        rcases this with h | h
        · omega
        · have := hnedR y h; omega
      · subst eb
        simp only [Opt.blockDefs, List.mem_append, List.mem_singleton, List.filterMap_cons, Opt.aliasDst,
          List.filterMap_nil] at hy
        rcases hy with h | h <;> omega
      · have := hok.defs x b hb0 y hy
        omega
    · intro k c hc
      have hc' : HoonMap.get s.g.cond k = some c := by rw [← pCond]; exact hc
      have := hok.cond k c hc'
      show k < gf.re ∧ c.1 < gf.re
      rw [pRe]; omega
    · intro x b hb y hy
      show y < gf.re
      rw [pRe]
      rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨_, hb0⟩
      · subst eb
        simp only [List.mem_append, List.mem_flatMap] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · have := hkon p hp y hy; omega
        · simp [Opt.finRegs, jmp0, Opt.jmpRegs] at hy
      · subst eb
        simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · subst hp
          rw [poleRegs_softCallS] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h <;> omega
        · simp [Opt.finRegs, Opt.jmpRegs] at hy
          omega
      · subst eb
        simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · subst hp
          rw [poleRegs_softCallP] at hy
          simp only [List.mem_cons] at hy
          rcases hy with h | h
          · omega
          · have := hnedR y h; omega
        · simp [Opt.finRegs, Opt.jmpRegs] at hy
          omega
      · subst eb
        simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · subst hp
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h <;> omega
        · simp [Opt.finRegs, jmp0, Opt.jmpRegs] at hy
      · have := hok.uses x b hb0 y hy
        omega
    · intro l p hl
      rw [hp0 l] at hl; cases hl
    · intro x t ht
      have ht' : HoonMap.get s.g.tags x = some t := by rw [← pTags]; exact ht
      have := hok.tagl x t ht'
      show x < gf.bo
      rw [pBo]; omega
    · intro x c hc; rw [hs0 x] at hc; cases hc
    · intro x c hc; rw [hs0 x] at hc; cases hc
    · intro x c hc; rw [hs0 x] at hc; cases hc
    · intro x c hc; rw [hs0 x] at hc; cases hc
    · intro l p hl; rw [hp0 l] at hl; cases hl
  have hkonD : ∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d := by
    intro d hd
    obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
    obtain ⟨p0, hp0', e0⟩ := List.mem_map.1 hp
    subst e0
    rw [aliasDst_renPole] at hpd
    cases hd0 : Opt.aliasDst p0 with
    | none => rw [hd0] at hpd; cases hpd
    | some d0 =>
      rw [hd0] at hpd
      have ed : unproxy s.g.cond d0 = d := Option.some.inj hpd
      have hge := (hkd d0 (List.mem_filterMap.2 ⟨p0, hp0', hd0⟩)).1
      rw [← ed, unproxy_ge hok (by omega)]
      omega
  have hW := walks_of_cons hok hwS hwN
    (fun a r hl => by
      obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem_pair hl))
      have := hsrc t ht
      have e2 : t.2.1 = r := congrArg Prod.snd e1
      omega)
    hre1 hokP pCond (show g2.re ≤ gf.re by rw [pRe]; omega) hs0
    (show s.g.bo + 2 < gf.bo by rw [pBo]; omega) hw1
  refine ⟨bH, wal, kon, rub, g2, ⟨gf, HoonMap.empty, HoonMap.empty⟩, fail, _, hbH, hpH, hfH, hbL, hcons, hre2,
    hrub, pRe, pBo, pCond, hs0, hokP, pBlk, hkonD, hW, ?_⟩
  dsimp only
  cases hF : softFreeF gW.blocks e.last ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
      (softFuel gW.blocks) [o] [] with
  | none => rw [hF] at hrest; cases hrest
  | some bb =>
    rw [hF] at hrest
    cases bb with
    | false =>
      obtain ⟨f, g3, h3, h4⟩ := bindC_some hrest
      have e4 : some ((), g3) = some ((), g') := h4
      cases e4
      exact ⟨f, h3⟩
    | true => exact hrest

set_option maxHeartbeats 3200000 in
/-- **`+soft-emit` for a call of kind 0 with tries**, from the text, on the free path.  `hFY` ((FREE-YES)) makes `+soft-free` say yes; the rest is `kind0_static` and `free0_run`, with (SUBJ) on
the free path for the ops that `+soft-cons` makes. -/
theorem soft_emit_free0 {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbP : HoonMap.get s.g.blocks e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩)
    (hFY : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
    (hPN : HoonMap.get s.g.cond e.pro = none)
    (O : Oracle σ) (scry : Noun)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXp : X.Inert e.plain) (hXp' : X'.Inert e.plain) (hrqp : rq.filter (·.o == e.plain) = [])
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hSubj : ∀ wal kon rub g2,
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
        some ((wal, kon, rub), g2) →
      SubjFreeOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
        (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub))
    (Aft : Nat → Prop) (hAo : Aft e.out)
    (hAn : ∀ x, Aft x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain)
    (hAj : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, Aft j.there)
    (hLive : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        ∀ r ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r)
    (hXD : ∀ x, Aft x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
      (fun j' => Aft j'.there ∧ j'.args = []) X X' x) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  obtain ⟨bH, wal, kon, rub, g2, sP0, fail, sP, hbH, hpH, hfH, hbL, hcons, hre2, hrub, pRe, pBo, pCond, pSoft,
    hokP, pBlk, hkonD, hW, hmatch⟩ := kind0_static hok he hR hE hk hax hc hnt hsrc hbP
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  obtain ⟨bO', hbO', hpO, hfO⟩ := (hok.dom.shape o e he).bond
  rw [hbO] at hbO'
  cases hbO'
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have r2 : rank e.last < rank o := hrank o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0])
  have r3 : rank e.plain < rank e.last := hrank e.last _ hbL e.plain (by simp [finTargets, jmp0])
  have hol : o ≠ e.last := fun h => by rw [← h] at r2; exact Nat.lt_irrefl _ r2
  have hop : o ≠ e.plain := fun h => by rw [← h] at r3; omega
  have lO : o < s.g.bo := (hok.lab _ _ hbO).1
  have ebO : bO = ⟨[], bO.body, Termin.hop (jmp0 e.last)⟩ := by
    cases bO with
    | mk p b f =>
      simp only at hpO hfO
      rw [hpO, hfO]
  have hbOP : HoonMap.get sP.g.blocks o = some ⟨[], bO.body, Termin.hop (jmp0 e.last)⟩ := by
    rw [hW.2.1 o (by rw [pBo]; omega), pBlk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hop,
      ite_eq_right (by omega), hbO]
    exact congrArg some ebO
  have hFY' : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten := by
    intro p hp' x hx hd
    obtain ⟨t, ht, hy⟩ := mem_dfn.1 hd
    exact hFY p hp' x hx t ht hy
  cases hfr : softFreeF sP.g.blocks e.last ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
      (softFuel sP.g.blocks) [o] [] with
  | none => rw [hfr] at hmatch; exact hmatch.elim
  | some b =>
    cases b with
    | false => exact (softFreeF_yes hbOP hol hFY' _ hfr).elim
    | true =>
      rw [hfr] at hmatch
      obtain ⟨first, gL, hfold, hg'⟩ := softFree_static hmatch
      exact free0_run hok he hR hk hc hsrc hbH hpH hfH hbO hbL hbP hre2 (cons_walks_regs hok hre1 hsrc hcons).2
        pRe pBo pCond pSoft pBlk hW hfold hg' hFY' hkonD hPN O scry X X' rq hp hrqo hXo hX hXh hXh' hXo' hXl
        hXl' hrql hXp hXp' hrqp hXn hLP hSB hNP (hSubj wal kon rub g2 hcons) Aft hAo hAn hAj hLive hXD

end Formalization.SkaModel.RunSpec
