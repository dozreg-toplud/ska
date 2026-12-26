import proofs.Sound.Run.RunSoftEmitMeanStep
import proofs.Sound.Run.RunSoftEmitFlag1

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a deferred `%mean`

A call of kind 2 (the deferred `%mean`) that `+soft-emit` closes with tries: the
closed code gives the result of the open code with the call open, up to the content of mean frames.

1. `fail_run2`: the closed code from `last`, a try having failed: `fail` makes the subject, pushes it as a
   mean frame and passes it to `join`.
2. `mean_run`: the law, by `runSoft_sim_le` over three kinds of points.  Before the bond the stores agree below
   `re-gen` (`head_step` at the head of the call, `same_step` elsewhere, on the blocks of `Bef`, which do not
   reach `plain` or the epilogue).  Behind the bond with every part fitting, the two codes are at `plain`
   (`PPl`), and one step takes them to `out`.  From `out` on (`PAft`) the stores agree on `FailD` only and the
   traces are the same up to the content of the mean frame that the call pushed (`aft_step`); the closed
   epilogue tests the flag and pops the frame in either branch (`epil_run`).

Hypotheses that are not in the invariant: `ReqOK`, (LAST-PRED), (SRC-BOND), (SUBJ), (PLAIN) `hbP hpP hfP`, (EPIL) `hbE hpE hEp hEn`,
(EPI-DOM) as the set `Bef`, (LIVE2) `hLive hLiveE` over the set `Aft`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The failed try of a deferred `%mean` -/

/-- **The closed code of a deferred `%mean` from `fail0`, a try having failed and the walks done**: `fail0`
makes the subject (`kon`, into `rub`), pushes it as a mean frame and goes to `join` with it; `join` takes it into
`rum` and goes on. -/
theorem fail_run2 {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req}
    {fail join rub rum : Nat} {t : Jmp} {kon : List Pole} {body : Noun}
    (hbF : HoonMap.get bl fail =
      some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩)
    (hbJ : HoonMap.get bl join = some ⟨[rum], [], Termin.hop t⟩)
    (hXF : X.Inert fail) (hXJ : X.Inert join)
    (hrF : rq.filter (·.o == fail) = [])
    (hrJ : rq.filter (·.o == join) = [])
    (st : σ) {m m2 : Regs} (tr : Trace) {S : Noun}
    (hk : runOps O scry st m tr kon = some (Tone.zero (A 0), m2, tr, st)) (hr : read rub m2 = some S)
    (hne : rub ≠ rum) :
    runSoft O bl X rq scry st m tr ⟨[], fail⟩ =
      runSoft O bl X rq scry st (HoonMap.put m2 rum (some S)) ((Tag.mean, S) :: tr) t := by
  have hko : runOps O scry st m tr (kon ++ [Pole.hdp Tag.mean rub body]) =
      some (Tone.zero (A 0), m2, (Tag.mean, S) :: tr, st) := by
    rw [runOps_append, hk]
    have h : stopTag Tag.mean = true := by decide
    simp [runOps, execPole, localPole, h, hr]
  refine (runSoft_hopB hbF hXF hrF hko).trans (runSoft_parHop hbJ hXJ hrJ st _ ?_)
  simp [evalPass, evalPassLoop, move, get_of_read hr, hne]

/-! ## 2. The law -/

/-- Two points of the two runs at `plain` behind the bond, every part having fitted: the same state and trace,
stores that agree below `N`, the closed store holding the flag `f`. -/
def PPl (N f plain : Nat) : Pt σ → Pt σ → Prop :=
  fun p q => p.1 = q.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = jmp0 plain ∧ q.2.2.2 = jmp0 plain ∧
    Agree N p.2.1 q.2.1 ∧ ∃ v, read f q.2.1 = some v

set_option maxHeartbeats 12800000 in
/-- **`+soft-emit` for a deferred `%mean`.**  `s` is a `StOK` state with the call `e` of kind 2 open at the
block `o`, its epilogue at `epil`; `sP0` is the state after `+soft-cons` with `join` and `fail0` emitted, `sW`
the state after the walks in front of `fail0` (`hW`), `sP` is `sW` with `plain` rewritten, `flag` on it gives `gF`, and `g'` is `gF` with the two copies of the epilogue emitted and the
epilogue rewritten to the test of the flag (`kind2_static`).  The hooks before the bond are stated
on the set `Bef`; behind it, on the set `Aft`, they respect `FailD`, and the closed one does not read the
content of mean frames and writes no register from `re-gen` up; at `plain`, at the epilogue and at the new
blocks they do nothing.  A result of the open code from a jump of `Bef` not at the block of the bond or at
`last` is a result of the closed code on stores that agree below `re-gen`, with the same state and the same
outcome up to the content of mean frames. -/
theorem mean_run {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) (hk : e.kin = 2)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bH bO pla epi : Blob} {kon : List Pole} {rub epil : Nat} {body : Noun} {g2 gF g' : Gen TM} {f : Nat}
    {wal : List SoftWalk} {fail : Nat} {sP0 sW sP : GenSf TM}
    (hbH : HoonMap.get s.g.blocks e.head = some bH) (hpH : bH.par = []) (hfH : bH.fin = Termin.hop (jmp0 o))
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbL : HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩)
    (hbP : HoonMap.get s.g.blocks e.plain = some pla) (hpP : pla.par = [])
    (hfP : pla.fin = Termin.hop (jmp0 e.out))
    (hbE : HoonMap.get s.g.blocks epil = some epi) (hpE : epi.par = [])
    (hEp : ∃ pre p, epi.body = pre ++ [p] ∧ ((∃ a v ff, p = Pole.hme a v ff) ∨ ∃ n ff, p = Pole.hce n ff))
    (hEn : epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o)
    (hre2 : g1.re ≤ g2.re) (hrub : rub < g2.re)
    (hwS : ∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2 ∧ j.2.2.2 < g2.re)
    (p0Re : sP0.g.re = g2.re + 1) (p0Bo : sP0.g.bo = s.g.bo + 2) (p0Cond : sP0.g.cond = s.g.cond)
    (hW : WalksConc wal (s.g.bo + 1) sP0 sW fail)
    (wRe : sP.g.re = sW.g.re) (wBo : sP.g.bo = sW.g.bo) (pCond : sP.g.cond = s.g.cond)
    (pSoft : ∀ x, HoonMap.get sP.soft x = none) (hokP : StOK sP)
    (pBlkW : ∀ x, s.g.bo + 2 ≤ x → HoonMap.get sP.g.blocks x = HoonMap.get sW.g.blocks x)
    (pBlk : ∀ x, x < s.g.bo + 2 → HoonMap.get sP.g.blocks x =
      if x = s.g.bo + 1 then
        some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩
      else if x = e.plain then some ⟨[], pla.body, Termin.hop ⟨[Option.none], s.g.bo⟩⟩
      else HoonMap.get s.g.blocks x)
    (hflag : softFlag e (bH.body ++ (opsC ++ softMoves topsC)) (softTriesP topsC) (jmp0 o) (jmp0 e.plain)
      fail sP.g = some (f, gF))
    (gCond : g'.cond = s.g.cond)
    (gBlk : ∀ x, HoonMap.get g'.blocks x =
      if x = epil then some ⟨[], epi.body.dropLast, Termin.brz f (jmp0 gF.bo) (jmp0 (gF.bo + 1))⟩
      else if x = gF.bo + 1 then some ⟨[], [Pole.hde Tag.mean g2.re body], epi.fin⟩
      else if x = gF.bo then some ⟨[], epi.body.getLast?.toList, epi.fin⟩ else HoonMap.get gF.blocks x)
    (hkonR : ∀ p ∈ kon.map (renPole (unproxy s.g.cond)), ∀ x ∈ Opt.poleRegs p, x < g2.re)
    (hkonD : ∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d)
    (O : Oracle σ) (scry : Noun) (hB : OracleTrace O)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (Bef Aft : Nat → Prop)
    (hBn : ∀ x, Bef x → x ≠ e.plain ∧ x ≠ epil)
    (hBj : ∀ x b, Bef x → x ≠ e.head → HoonMap.get (unpM s.g) x = some b →
      ∀ j' ∈ Opt.getJmps b.fin, Bef j'.there)
    (hX : ∀ x, Bef x → x ≠ o →
      HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last ∧ Bef y) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXp : X.Inert e.plain) (hXp' : X'.Inert e.plain) (hrqp : rq.filter (·.o == e.plain) = [])
    (hXe : X.Inert epil) (hXe' : X'.Inert epil)
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hSubj : SubjOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub))
    (hAo : Aft e.out)
    (hAn : ∀ x, Aft x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain)
    (hAj : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b → ∀ j' ∈ Opt.getJmps b.fin, Aft j'.there)
    (hLive : ∀ x b, Aft x → x ≠ epil → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ y ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y) ∧
      ∀ y ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hLiveE : ∀ y ∈ Opt.finRegs (renFin (unproxy s.g.cond) epi.fin),
      FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hLiveP : ∀ p ∈ epi.body.dropLast, ∀ y ∈ Opt.poleRegs (renPole (unproxy s.g.cond) p),
      FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hXD : ∀ x, Aft x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
      (fun j' => Aft j'.there ∧ j'.args = []) X X' x)
    (hXB : ∀ x, Aft x → X'.Blur x)
    (hXK : ∀ x, Aft x → ∀ y, s.g.re ≤ y → X'.Keep y x)
    (hrqN : ∀ q ∈ rq, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ Bef j.there ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) →
        Agree s.g.re m m' →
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
  have hho : e.head ≠ o := fun h => by rw [h] at r1; exact Nat.lt_irrefl _ r1
  have hlo : e.last ≠ o := fun h => by rw [h] at r2; exact Nat.lt_irrefl _ r2
  have hhl : e.head ≠ e.last := fun h => by rw [h] at r1; omega
  have hpo : e.plain ≠ o := fun h => by rw [h] at r3; omega
  have hpl : e.plain ≠ e.last := fun h => by rw [h] at r3; exact Nat.lt_irrefl _ r3
  have hph : e.plain ≠ e.head := fun h => by rw [h] at r3; omega
  have lH : e.head < s.g.bo := (hok.lab _ _ hbH).1
  have lO : o < s.g.bo := (hok.lab _ _ hbO).1
  have lL : e.last < s.g.bo := (hok.lab _ _ hbL).1
  have lP : e.plain < s.g.bo := (hok.lab _ _ hbP).1
  have lE : epil < s.g.bo := (hok.lab _ _ hbE).1
  obtain ⟨hEh, hEl, hEpl, hEo⟩ := hEn
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  obtain ⟨XW, frW, DW, RW⟩ := hW
  have pRe : g2.re + 1 ≤ sP.g.re := by rw [wRe, ← p0Re]; exact XW.re_le
  have pBo : s.g.bo + 2 ≤ sP.g.bo := by rw [wBo, ← p0Bo]; exact XW.bo_le
  -- `flag` unfolded
  obtain ⟨first, gL, hloopC, hgF⟩ := softFlag_static hflag
  have hsA : StOK (rew sP (sP.g.re + 1 + (softTriesP topsC).length)) := StOK_rew hokP (by omega)
  have hloopC' : softFlagLoop (sP.g.re) (softTriesP topsC).reverse
      (List.range' (sP.g.re + 1) (softTriesP topsC).length).reverse o
      (rew sP (sP.g.re + 1 + (softTriesP topsC).length)).g = some ((first, f), gL) := hloopC
  have hext : GExt (rew sP (sP.g.re + 1 + (softTriesP topsC).length)).g gL :=
    softFlagLoop_ext _ _ _ _ _ _ _ hloopC' hsA.nodrop
  have egF := hgF hext.drop
  have hloop : liftS (softFlagLoop (sP.g.re) (softTriesP topsC).reverse
      (List.range' (sP.g.re + 1) (softTriesP topsC).length).reverse o)
      (rew sP (sP.g.re + 1 + (softTriesP topsC).length)) = some ((first, f), ⟨gL, sP.soft, sP.sofp⟩) := by
    unfold liftS
    rw [hloopC']
    rfl
  have hfge : sP.g.re ≤ f := by
    rcases softFlagLoop_flag _ _ _ _ _ _ _ hloopC' with h | h
    · exact Nat.le_of_eq h.symm
    · have := (List.mem_range'_1.1 (List.mem_reverse.1 h)).1
      omega
  have huf : unproxy s.g.cond f = f := unproxy_ge hok (by omega)
  have hu2 : unproxy s.g.cond g2.re = g2.re := unproxy_ge hok (by omega)
  have hPL : sP.g.bo ≤ gL.bo := hext.bo
  have hboL : s.g.bo + 2 ≤ gL.bo := Nat.le_trans pBo hPL
  have eFbo : gF.bo = gL.bo := by rw [egF]
  -- the blocks of the closed code
  have gBlk' : ∀ x, HoonMap.get g'.blocks x =
      if x = epil then some ⟨[], epi.body.dropLast, Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))⟩
      else if x = gL.bo + 1 then some ⟨[], [Pole.hde Tag.mean g2.re body], epi.fin⟩
      else if x = gL.bo then some ⟨[], epi.body.getLast?.toList, epi.fin⟩ else HoonMap.get gF.blocks x := by
    intro x
    rw [gBlk, eFbo]
  have gFblk : ∀ x, HoonMap.get gF.blocks x =
      if x = e.last then some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩
      else if x = e.head then
        some ⟨[], bH.body ++ (opsC ++ softMoves topsC) ++ [Pole.imm (A 0) (sP.g.re)], Termin.hop (jmp0 first)⟩
      else HoonMap.get gL.blocks x := by
    intro x
    rw [egF]
    simp only [HoonMap.get_put]
  have gU : ∀ x, HoonMap.get (unpM g') x = (HoonMap.get g'.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x; rw [get_unpM, gCond]
  have gLold : ∀ x, x < s.g.bo + 2 → HoonMap.get gL.blocks x = HoonMap.get sP.g.blocks x := by
    intro x hx
    exact hext.blocks x (by show x < sP.g.bo; omega)
  have gOld : ∀ x, x < s.g.bo + 2 → x ≠ epil → x ≠ e.last → x ≠ e.head →
      HoonMap.get (unpM g') x = (HoonMap.get sP.g.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x hx h1 h2 h3
    rw [gU, gBlk', ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), gFblk, ite_eq_right h2, ite_eq_right h3, gLold x hx]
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
      some ⟨[], pla.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.out)⟩ := by
    rw [get_unpM, hbP]
    show some (renBlob _ pla) = _
    unfold renBlob; rw [hpP, hfP]; rfl
  obtain ⟨pre, pE, hpE1, hpE2⟩ := hEp
  have hdl : epi.body.dropLast = pre := by rw [hpE1]; simp
  have uE : HoonMap.get (unpM s.g) epil =
      some ⟨[], pre.map (renPole (unproxy s.g.cond)) ++ [renPole (unproxy s.g.cond) pE],
        renFin (unproxy s.g.cond) epi.fin⟩ := by
    rw [get_unpM, hbE]
    show some (renBlob _ epi) = _
    unfold renBlob; rw [hpE, hpE1, List.map_append]; rfl
  have hpop : ∀ (st : σ) (m : Regs) (tr : Trace),
      runOps O scry st m tr [renPole (unproxy s.g.cond) pE] = runOps O scry st m tr [popOp] := by
    intro st m tr
    rcases hpE2 with ⟨a, v, ff, h⟩ | ⟨n, ff, h⟩
    · rw [h]; exact runOps_hme O scry a _ ff st m tr
    · rw [h]; exact runOps_hce O scry n ff st m tr
  have hpopL : ∀ (st : σ) (m : Regs) (tr : Trace),
      runOps O scry st m tr (pre.map (renPole (unproxy s.g.cond)) ++ [renPole (unproxy s.g.cond) pE]) =
        runOps O scry st m tr (pre.map (renPole (unproxy s.g.cond)) ++ [popOp]) :=
    fun st m tr => runOps_last_congr O scry _ hpop st m tr
  have hfre : s.g.re ≤ f := by omega
  have kSame : ∀ x, x ≠ e.head → x ≠ e.last → x ≠ e.plain → x ≠ epil → x < s.g.bo →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := by
    intro x h1 h2 h3 h4 h5
    rw [gOld x (by omega) h4 h2 h1, pBlk _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3, get_unpM]
  have kH : HoonMap.get (unpM g') e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++
        ((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) (sP.g.re)]).map (renPole (unproxy s.g.cond)),
        Termin.hop (jmp0 first)⟩ := by
    rw [gU, gBlk', ite_eq_right (Ne.symm hEh), ite_eq_right (by omega), ite_eq_right (by omega), gFblk, ite_eq_right hhl, ite_eq_left rfl]
    simp only [Option.map_some, renBlob, List.map_append, List.map_nil, List.append_assoc]
    rfl
  have kO : HoonMap.get (unpM g') o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [kSame o (fun h => hho h.symm) (fun h => hlo h.symm) (fun h => hpo h.symm) (Ne.symm hEo) lO]; exact uO
  have kL : HoonMap.get (unpM g') e.last =
      some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩ := by
    rw [gU, gBlk', ite_eq_right (Ne.symm hEl), ite_eq_right (by omega), ite_eq_right (by omega), gFblk, ite_eq_left rfl]
    show some (⟨[], [], Termin.brz (unproxy s.g.cond f) (jmp0 e.plain) (jmp0 fail)⟩ : Blob) = _
    rw [huf]
  have kF : HoonMap.get (unpM g') (s.g.bo + 1) =
      some ⟨[], kon.map (renPole (unproxy s.g.cond)) ++ [Pole.hdp Tag.mean (unproxy s.g.cond rub) body],
        Termin.hop ⟨[some (unproxy s.g.cond rub)], s.g.bo⟩⟩ := by
    rw [gOld _ (by omega) (by omega) (by omega) (by omega), pBlk _ (by omega), ite_eq_left rfl]
    simp only [Option.map_some, renBlob, List.map_append, List.map_cons, List.map_nil]
    rfl
  have kJ : HoonMap.get (unpM g') s.g.bo = some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩ := by
    rw [gOld _ (by omega) (by omega) (by omega) (by omega), pBlk _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    show some (⟨[unproxy s.g.cond g2.re], [], Termin.hop (jmp0 e.out)⟩ : Blob) = _
    rw [hu2]
  have kPl : HoonMap.get (unpM g') e.plain =
      some ⟨[], pla.body.map (renPole (unproxy s.g.cond)), Termin.hop ⟨[Option.none], s.g.bo⟩⟩ := by
    rw [gOld _ (by omega) (Ne.symm hEpl) hpl hph, pBlk _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  have hgl : epi.body.getLast?.toList = [pE] := by rw [hpE1]; simp
  have kE : HoonMap.get (unpM g') epil =
      some ⟨[], pre.map (renPole (unproxy s.g.cond)), Termin.brz f (jmp0 gL.bo) (jmp0 (gL.bo + 1))⟩ := by
    rw [gU, gBlk', ite_eq_left rfl, hdl]
    show some (⟨[], pre.map (renPole (unproxy s.g.cond)),
      Termin.brz (unproxy s.g.cond f) (jmp0 gL.bo) (jmp0 (gL.bo + 1))⟩ : Blob) = _
    rw [huf]
  have kA : HoonMap.get (unpM g') gL.bo =
      some ⟨[], [renPole (unproxy s.g.cond) pE], renFin (unproxy s.g.cond) epi.fin⟩ := by
    rw [gU, gBlk', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hgl]
    rfl
  have kB : HoonMap.get (unpM g') (gL.bo + 1) =
      some ⟨[], [Pole.hde Tag.mean g2.re body], renFin (unproxy s.g.cond) epi.fin⟩ := by
    rw [gU, gBlk', ite_eq_right (by omega), ite_eq_left rfl]
    show some (⟨[], [Pole.hde Tag.mean (unproxy s.g.cond g2.re) body], renFin _ epi.fin⟩ : Blob) = _
    rw [hu2]
  have hbl : ∀ y, (rew sP (sP.g.re + 1 + (softTriesP topsC).length)).g.bo ≤ y → y < gL.bo →
      HoonMap.get (unpM g') y = HoonMap.get (unpM (⟨gL, sP.soft, sP.sofp⟩ : GenSf TM).g) y ∧ X'.Inert y ∧
        rq.filter (·.o == y) = [] := by
    intro y hy hy2
    have hy' : s.g.bo + 2 ≤ y := by
      have : sP.g.bo ≤ y := hy
      exact Nat.le_trans pBo this
    refine ⟨?_, hXn y (by omega)⟩
    rw [gU, gBlk', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), gFblk, ite_eq_right (by omega),
      ite_eq_right (by omega), get_unpM]
    show _ = (HoonMap.get gL.blocks y).map (renBlob (unproxy gL.cond))
    rw [hext.cond.trans pCond]
  -- the walks in the closed code
  have hWR : WalksRun O scry (unpM g') X' rq (unproxy s.g.cond) (g2.re + 1) sP.g.re wal fail (s.g.bo + 1) := by
    rw [← p0Cond, ← p0Re, wRe]
    refine RW O scry (unpM g') X' rq (fun y hy hy2 => ⟨?_, hXn y (by omega)⟩)
    rw [p0Bo] at hy
    have hy3 : y < sP.g.bo := by rw [wBo]; exact hy2
    rw [gU, gBlk', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), gFblk, ite_eq_right (by omega),
      ite_eq_right (by omega), get_unpM, XW.cond, p0Cond]
    exact congrArg _ ((hext.blocks y hy3).trans (pBlkW y hy))
  -- the closed segment
  have SEG := fun (st : σ) (tr : Trace) (a a' : Regs) (hag : Agree s.g.re a a') (V : Nat → Noun)
      (hr : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1))) =>
    flag_seg hok he hR hc hsrc (sA := rew sP (sP.g.re + 1 + (softTriesP topsC).length))
      (sL := ⟨gL, sP.soft, sP.sofp⟩) (f0 := sP.g.re)
      (F := (List.range' (sP.g.re + 1) (softTriesP topsC).length).reverse) hsA pSoft pCond
      ⟨by omega, by show sP.g.re < sP.g.re + 1 + _; omega⟩
      (fun fl hfl => by
        have := List.mem_range'_1.1 (List.mem_reverse.1 hfl)
        exact ⟨by omega, this.2⟩)
      (List.pairwise_reverse.2 ((List.nodup_range' (s := sP.g.re + 1)
        (n := (softTriesP topsC).length)).imp fun h => Ne.symm h))
      (fun h => by
        have := (List.mem_range'_1.1 (List.mem_reverse.1 h)).1
        omega)
      (by simp)
      (by show o < sP.g.bo; omega)
      hloop O scry (unpM g') X' rq hbl st tr a a' hag V hr
  have hRO := unpM_regs hok uO
  have hRP := unpM_regs hok uP
  have hfdst : f ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := by
    intro hmem
    obtain ⟨p, hp1, hd⟩ := List.mem_filterMap.1 hmem
    have := hRO.body p hp1 f (aliasDst_mem hd)
    omega
  have hfkon : f ∉ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := by
    intro hmem
    obtain ⟨p, hp1, hd⟩ := List.mem_filterMap.1 hmem
    have := hkonR p hp1 f (aliasDst_mem hd)
    omega
  have hrubU : unproxy s.g.cond rub ≠ g2.re := by
    by_cases hlt : rub < s.g.re
    · have := unproxy_lt hok hlt; omega
    · rw [unproxy_ge hok (by omega)]; omega
  have hrqf : ∀ q ∈ rq, f ∉ flattenNeed q.sur.ned := fun q hq hm => by
    have := hrqN q hq f hm
    omega
  -- the three kinds of points
  let E : Tone × σ → Tone × σ → Prop := fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2
  let D : Nat → Prop := FailD s e (bO.body.map (renPole (unproxy s.g.cond)))
  let C0 : Jmp → Prop := fun j => j.there ≠ o ∧ j.there ≠ e.last ∧ Bef j.there ∧
    ∀ r ∈ j.args.filterMap id, r < s.g.re
  let C2 : Jmp → Prop := fun j => Aft j.there ∧ ∀ r ∈ j.args.filterMap id, D r
  let P : Pt σ → Pt σ → Prop := fun p q =>
    PAgree s.g.re C0 p q ∨ PPl s.g.re f e.plain p q ∨ PAft D f C2 p q
  have hDlt : ∀ y, D y → y < s.g.re := fun y hy => hy.1
  have hSeg : ∀ (st1 : σ) (tr1 : Trace) (a3 a3' : Regs) (x : BOut σ), Agree s.g.re a3 a3' →
      restX O scry X o ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ st1 a3 tr1 =
        some x →
      ∃ x2 y, Flow O scry (unpM s.g) X rq x x2 ∧
        (tailK O scry (((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) (sP.g.re)]).map
          (renPole (unproxy s.g.cond))) (jmp0 first) (Sum.inr (st1, a3', tr1, jmp0 o))).bind
            (runCont (runSoft O (unpM g') X' rq scry)) =
          runCont (runSoft O (unpM g') X' rq scry) y ∧
        BRelP E P x2 y := by
    intro st1 tr1 a3 a3' x hag hx
    unfold restX at hx
    rw [hXo.1 a3] at hx
    simp only [softX, he] at hx
    cases hm : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a3) with
    | none =>
      have : softFill s rq o e a3 = none := by unfold softFill takenAt; rw [hm]; rfl
      rw [this] at hx; cases hx
    | some ts =>
      have hr := takeRec_reads hm
      generalize hV : (fun x => (read x a3).getD (A 0)) = V at hr
      have seg := SEG st1 tr1 a3 a3' hag V (fun q hq => (hr q hq).2)
      cases hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
      | none =>
        rw [hH] at seg
        rw [softFill_crashS hok he hp hr hH] at hx
        simp only [Option.bind_some] at hx
        have ex := (Option.some.inj hx).symm
        subst ex
        refine ⟨_, .inl (Tone.two tr1, st1), Flow.done _, ?_, ⟨rfl, rfl⟩⟩
        rw [seg]; rfl
      | some H =>
        rw [hH] at seg
        obtain ⟨mc, hrun, hlow, hfl, htops⟩ := seg
        obtain ⟨C, eC, tC, fC⟩ := softCuts_fitS hok he hH
        have esf : softFill s rq o e a3 = some (some (fillTries C.tries (fillOwn C.own a3))) := by
          rw [softFill_recs (condOrg s.g.cond) V hp hr, eC]; rfl
        rw [esf] at hx
        simp only [Option.bind_some] at hx
        have hT := hardCuts_tops _ _ _ _ _ H hH
        obtain ⟨ndC, ownC⟩ := softCuts_own_nodup _ _ _ _ _ C eC hR.nodup
        cases hall : (H.tops.all fun c => fits c.2.2 c.2.1) with
        | true =>
          have hall' : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true := fun t ht => (List.all_eq_true.1 hall) t ht
          have t0 : C.tries = [] := tC.2 hall'
          have hnl := hardCuts_tops_nolax _ _ _ _ _ H hH (fun q hq => (hr q hq).1)
          have emo : fillTries C.tries (fillOwn C.own a3) = topsFill H.tops (fillOwn H.own a3) := by
            rw [t0, ← fC (fun t ht => ⟨hall' t ht, hnl t ht⟩) ndC a3]; rfl
          have hmoc : Agree s.g.re (fillTries C.tries (fillOwn C.own a3)) mc := by
            intro y hy
            rw [hlow y hy, emo]
            exact closedFill_fit H.tops _ (fun t ht => ⟨hall' t ht, (hT t ht).2⟩)
              ((hardCuts_tops_nodup _ _ _ _ _ H hH).nodup hR.nodup) y
          rcases (runOps_agree (N := s.g.re) O scry _ hRO.body st1 _ mc tr1 hmoc).cases with
            ⟨e1, _⟩ | ⟨t, a, a', tr2, st2, e1, e2, hA2, hU, hU'⟩
          · rw [e1] at hx; cases hx
          · rw [e1] at hx
            simp only [Option.bind_some] at hx
            cases t with
            | zero v =>
              simp only at hx
              rw [hXo.2] at hx
              simp only [softX, he] at hx
              have hr3 : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
                  read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1)) := by
                intro q hq
                refine ⟨(hr q hq).1, ?_⟩
                have hq' := List.mem_reverse.1 hq
                have w := (runOps_wrote _ _ _ _ _ _ _ _ e1).1 _ (hSB q hq')
                rw [read_congr w, t0]
                show read _ (fillOwn C.own a3) = _
                rw [read_congr (fillOwn_get_notin C.own a3 _ (fun x hx' e2 => by
                  obtain ⟨q2, hq2, hm2⟩ := ownC x hx'
                  exact hR.src q hq' q2 (List.mem_reverse.1 hq2) (by rw [← e2]; exact hm2)))]
                exact (hr q hq).2
              rw [softJump_fitS O scry hok he st2 tr2 hp hr3 hH hall'] at hx
              simp only [Option.bind_some, finStep] at hx
              have ex := (Option.some.inj hx).symm
              subst ex
              have hfa : read f a' = some (A 0) := by
                rw [read_congr (hU' f (by omega)), hfl, hall] <;> rfl
              refine ⟨.inr (st2, a, tr2, jmp0 e.plain), .inr (st2, a', tr2, jmp0 e.plain),
                flow_hop uL hXl hrql st2 a tr2, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, hA2, A 0, hfa⟩)⟩
              rw [hrun]
              show runSoft O (unpM g') X' rq scry st1 mc tr1 ⟨[], o⟩ =
                runSoft O (unpM g') X' rq scry st2 a' tr2 (jmp0 e.plain)
              rw [runSoft_hopB kO hXo' hrqo e2]
              exact fit_run kL hXl' hrql st2 tr2 hfa
            | one v =>
              simp only at hx
              have ex := (Option.some.inj hx).symm
              subst ex
              refine ⟨_, .inl (Tone.one v, st2), Flow.done _, ?_, ⟨rfl, rfl⟩⟩
              rw [hrun]
              exact runSoft_hop_stop kO hXo' hrqo e2 (fun v h => by cases h)
            | two v =>
              simp only at hx
              have ex := (Option.some.inj hx).symm
              subst ex
              refine ⟨_, .inl (Tone.two v, st2), Flow.done _, ?_, ⟨rfl, rfl⟩⟩
              rw [hrun]
              exact runSoft_hop_stop kO hXo' hrqo e2 (fun v h => by cases h)
        | false =>
          have SJ := hSubj V H st1 tr1 a3 _ mc hr hH hall esf hlow htops
          cases hbo : runOps O scry st1 (fillTries C.tries (fillOwn C.own a3)) tr1
              (bO.body.map (renPole (unproxy s.g.cond))) with
          | none => rw [hbo] at hx; cases hx
          | some w =>
            obtain ⟨t, mo3, tr2, st2⟩ := w
            rw [hbo] at hx
            obtain ⟨p, ep, SJ2⟩ := SJ t mo3 tr2 st2 hbo
            subst ep
            simp only [Option.bind_some] at hx
            rw [hXo.2] at hx
            simp only [softX, he] at hx
            rw [softJump_subj] at hx
            cases hsub : softSubj s rq o e mo3 with
            | none => rw [hsub] at hx; cases hx
            | some w =>
              obtain ⟨S, eS, p', mc3, hb2, hK⟩ := SJ2 w hsub
              subst eS
              obtain ⟨mW, m2, rW, hWk, hk2, hrb⟩ := walks_kon hWR
                (fun j hj => Nat.lt_succ_of_lt (hwS j hj).1) (fun j hj => (hwS j hj).2.1)
                (Nat.le_succ_of_le hre2) hK mc3 (fun _ _ => rfl)
              rw [hsub] at hx
              simp only [Option.bind_some, ite_eq_right (show ¬ e.kin = 1 by omega),
                ite_eq_right (show ¬ e.kin = 0 by omega), ite_eq_left hk] at hx
              have ex := (Option.some.inj hx).symm
              subst ex
              have hf3 : read f mc3 = some (A 1) := by
                rw [read_congr ((runOps_wrote _ _ _ _ _ _ _ _ hb2).1 f hfdst), hfl, hall] <;> rfl
              have hf2 : read f (HoonMap.put m2 g2.re (some S)) = some (A 1) := by
                rw [read_congr (show HoonMap.get (HoonMap.put m2 g2.re (some S)) f = HoonMap.get m2 f by
                  rw [HoonMap.get_put, ite_eq_right (by omega)]),
                  read_congr ((runOps_wrote _ _ _ _ _ _ _ _ hk2).1 f hfkon),
                  read_congr (hWk f (Or.inr hfge) (fun j hj e => by have := (hwS j hj).2.2; omega))]
                exact hf3
              refine ⟨_, .inr (st2, HoonMap.put m2 g2.re (some S), (Tag.mean, S) :: tr2, jmp0 e.out),
                Flow.done _, ?_, Or.inr (Or.inr ⟨rfl, rfl, by simp [blurFrame], ?_, ⟨A 1, hf2⟩, hAo,
                  fun r hr => by cases hr⟩)⟩
              · rw [hrun]
                show runSoft O (unpM g') X' rq scry st1 mc tr1 ⟨[], o⟩ =
                  runSoft O (unpM g') X' rq scry st2 (HoonMap.put m2 g2.re (some S)) ((Tag.mean, S) :: tr2)
                    (jmp0 e.out)
                rw [runSoft_hopB kO hXo' hrqo hb2]
                show runSoft O (unpM g') X' rq scry st2 mc3 tr2 ⟨[], e.last⟩ = _
                rw [runSoft_brz kL hXl' hrql st2 tr2 hf3, ite_eq_right (by decide)]
                exact rW.trans (fail_run2 kF kJ (hXn _ (by omega)).1 (hXn _ (Nat.le_refl _)).1
                  (hXn _ (by omega)).2 (hXn _ (Nat.le_refl _)).2 st2 tr2 hk2 hrb hrubU)
              · intro y hy
                obtain ⟨hy1, hy2, hy3⟩ := hy
                have c1 : HoonMap.get (HoonMap.put m2 g2.re (some S)) y = HoonMap.get m2 y := by
                  rw [HoonMap.get_put, ite_eq_right (by omega)]
                have c2 : HoonMap.get m2 y = HoonMap.get mc3 y :=
                  ((runOps_wrote _ _ _ _ _ _ _ _ hk2).1 y (fun hd => by have := hkonD y hd; omega)).trans
                    (hWk y (Or.inl (by omega)) (fun j hj e => by have := (hwS j hj).2.1; omega))
                have c3 : HoonMap.get mc3 y = HoonMap.get mc y := (runOps_wrote _ _ _ _ _ _ _ _ hb2).1 y hy3
                have c5 : HoonMap.get (closedFill H.tops (fillOwn H.own a3)) y =
                    HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a3)) y :=
                  fillTries_get_out _ _ y (fun c hc' hm' => by
                    obtain ⟨t, ht, e1⟩ := List.mem_filterMap.1 hc'
                    obtain ⟨⟨q, hq, hsub'⟩, _⟩ := hT t ht
                    exact hy2 q (List.mem_reverse.1 hq) (hsub' y (topTry_sub e1 y hm')))
                have c6 : HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a3)) y =
                    HoonMap.get (fillOwn H.own a3) y :=
                  topMoves_get_out H.tops _ y (fun t ht hh => by
                    obtain ⟨⟨q, hq, hsub'⟩, _⟩ := hT t ht
                    exact hy2 q (List.mem_reverse.1 hq) (hsub' y (headReg_mem hh)))
                have c7 : HoonMap.get (fillOwn H.own a3) y = HoonMap.get a3 y :=
                  fillOwn_get_notin H.own a3 y (fun x hx' e2' => by
                    obtain ⟨q, hq, hm2⟩ := hardCuts_own_req hok he hR hc O scry st1 tr1 a3 V
                      (fun q hq => (hr q hq).2) hH x hx'
                    exact hy2 q hq (by rw [← e2']; exact hm2))
                have d1 : HoonMap.get mo3 y = HoonMap.get (fillTries C.tries (fillOwn C.own a3)) y :=
                  (runOps_wrote _ _ _ _ _ _ _ _ hbo).1 y hy3
                have d2 : HoonMap.get (fillTries C.tries (fillOwn C.own a3)) y =
                    HoonMap.get (fillOwn C.own a3) y :=
                  fillTries_get_out C.tries _ y (fun c hc' hm' => by
                    obtain ⟨q, hq, hm2⟩ := softCuts_tries_regs _ _ _ _ _ C eC c hc' y hm'
                    exact hy2 q (List.mem_reverse.1 hq) hm2)
                have d3 : HoonMap.get (fillOwn C.own a3) y = HoonMap.get a3 y :=
                  fillOwn_get_notin C.own a3 y (fun x hx' e2' => by
                    obtain ⟨q, hq, hm2⟩ := ownC x hx'
                    exact hy2 q (List.mem_reverse.1 hq) (by rw [← e2']; exact hm2))
                show HoonMap.get (HoonMap.put m2 g2.re (some S)) y = HoonMap.get mo3 y
                rw [c1, c2, c3, hlow y hy1, c5, c6, c7, d1, d2, d3]
  -- the simulation
  intro st m tr j r hrun m' hC hag
  exact runSoft_sim_le (bl := unpM s.g) (bl' := unpM g') (X := X) (X' := X') (rq := rq) (rq' := rq) (O := O)
    (scry := scry) E P
    (fun st m tr j q r hP hrun => by
      obtain ⟨st', m', tr', j'⟩ := q
      rcases hP with hP | hP | hP
      · -- before the bond
        obtain ⟨e1, e2, e3, hag, hC⟩ := hP
        simp only at e1 e2 e3 hag hC
        subst e1; subst e2; subst e3
        by_cases hjh : j.there = e.head
        · exact head_step E (fun r => ⟨rfl, rfl⟩) P e.head o e.last first _ _ _ uH kH uO (unpM_regs hok uH)
            hXh hXh' hrqo hSeg hjh hC.2.2.2 st m m' tr hag r hrun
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
          obtain ⟨n1, n2⟩ := hBn j.there hC.2.2.1
          obtain ⟨b0, x, x2, y, h1, h2, h3, h4, h5⟩ :=
            same_step E (fun r => ⟨rfl, rfl⟩) C0 (fun y => y ≠ o ∧ y ≠ e.last ∧ Bef y) hb
              ((kSame j.there hjh hC.2.1 n1 n2 hlt).trans hb) (unpM_regs hok hb)
              (hX j.there hC.2.2.1 hC.1) hC.2.2.2
              (fun j' hj' => by
                rcases hj' with hj' | ⟨⟨h1, h2, h3⟩, h4⟩
                · refine ⟨fun eq => hjh ((hok.dom.predU j.there b hb j' hj' e (by rw [eq]; exact he)).1).symm,
                    fun eq => hC.1 (hLP j.there b hb j' hj' eq), hBj j.there b hC.2.2.1 hjh hb j' hj',
                    fun r hr => (unpM_regs hok hb).fin r (jmpRegs_finRegs hj' r hr)⟩
                · exact ⟨h1, h2, h3, by rw [h4]; intro r hr; cases hr⟩)
              st m m' tr hag r hrun
          exact ⟨b0, x, x2, y, h1, h2, h3, h4, BRelP.mono (fun p q h => Or.inl h) h5⟩
      · -- at `plain`, every part having fitted
        obtain ⟨e1, e2, e3, e4, hag, hf⟩ := hP
        simp only at e1 e2 e3 e4 hag hf
        subst e1; subst e2; subst e3; subst e4
        have hst0 : stepX O scry X ⟨[], pla.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.out)⟩
            (rq.filter (·.o == e.plain)) st m tr ⟨[], e.plain⟩ =
            blockRest O scry ⟨[], pla.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.out)⟩ [] st tr
              m := by
          rw [stepX_inert hXp]
          exact (congrArg (fun l => blockStep O scry
            ⟨[], pla.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.out)⟩ l st m tr ⟨[], e.plain⟩)
            hrqp).trans (blockStep_nopar O scry _ rfl [] st m tr e.plain)
        have hrun' : (blockRest O scry
            ⟨[], pla.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.out)⟩ [] st tr m).bind
            (runCont (runSoft O (unpM s.g) X rq scry)) = some r := by
          have h := hrun
          rw [show (jmp0 e.plain : Jmp) = ⟨[], e.plain⟩ from rfl, runSoft_plain uP rfl hXp hrqp] at h
          exact h
        have hXm := hXn s.g.bo (Nat.le_refl _)
        rcases (runOps_agree (N := s.g.re) O scry _ hRP.body st m m' tr hag).cases with
          ⟨e1, _⟩ | ⟨t, a, a', tr2, st2, e1, e2, hA2, hU, hU'⟩
        · simp [blockRest, e1] at hrun'
        · cases t with
          | zero v =>
            refine ⟨_, .inr (st2, a, tr2, jmp0 e.out), .inr (st2, a, tr2, jmp0 e.out),
              .inr (st2, poison g2.re a', tr2, jmp0 e.out), uP, ?_, Flow.done _, ?_, ?_⟩
            · show stepX O scry X _ (rq.filter (·.o == e.plain)) st m tr ⟨[], e.plain⟩ = _
              rw [hst0]
              simp [blockRest, e1, finStep]
            · show runSoft O (unpM g') X' rq scry st m' tr ⟨[], e.plain⟩ =
                runSoft O (unpM g') X' rq scry st2 (poison g2.re a') tr2 (jmp0 e.out)
              rw [runSoft_hopB kPl hXp' hrqp e2]
              exact runSoft_parHop kJ hXm.1 hXm.2 st2 tr2 (by simp [evalPass, evalPassLoop])
            · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, ?_, ?_, hAo, fun r hr => by cases hr⟩)
              · intro y hy
                show HoonMap.get (HoonMap.put a' g2.re Option.none) y = HoonMap.get a y
                rw [HoonMap.get_put, ite_eq_right (by have := hDlt y hy; omega)]
                exact hA2 y (hDlt y hy)
              · obtain ⟨v0, hv0⟩ := hf
                refine ⟨v0, ?_⟩
                rw [read_congr (show HoonMap.get (poison g2.re a') f = HoonMap.get a' f by
                  show HoonMap.get (HoonMap.put a' g2.re Option.none) f = _
                  rw [HoonMap.get_put, ite_eq_right (by omega)]), read_congr (hU' f (by omega))]
                exact hv0
          | one v =>
            refine ⟨_, .inl (Tone.one v, st2), .inl (Tone.one v, st2), .inl (Tone.one v, st2), uP, ?_,
              Flow.done _, ?_, ⟨rfl, rfl⟩⟩
            · show stepX O scry X _ (rq.filter (·.o == e.plain)) st m tr ⟨[], e.plain⟩ = _
              rw [hst0]
              simp [blockRest, e1]
            · exact runSoft_hop_stop kPl hXp' hrqp e2 (fun v h => by cases h)
          | two v =>
            refine ⟨_, .inl (Tone.two v, st2), .inl (Tone.two v, st2), .inl (Tone.two v, st2), uP, ?_,
              Flow.done _, ?_, ⟨rfl, rfl⟩⟩
            · show stepX O scry X _ (rq.filter (·.o == e.plain)) st m tr ⟨[], e.plain⟩ = _
              rw [hst0]
              simp [blockRest, e1]
            · exact runSoft_hop_stop kPl hXp' hrqp e2 (fun v h => by cases h)
      · -- behind the bond
        obtain ⟨e1, e2, htr, hag, hf, hC⟩ := hP
        simp only at e1 e2 htr hag hf hC
        subst e1; subst e2
        by_cases hje : j.there = epil
        · obtain ⟨args, there⟩ := j
          simp only at hje
          subst hje
          cases args with
          | cons a l =>
            exfalso
            rw [runSoft_eq] at hrun
            change (HoonMap.get (unpM s.g) there).bind _ = _ at hrun
            rw [uE] at hrun
            simp [stepX, evalPass, evalPassLoop] at hrun
          | nil =>
            exact aft_step hB P C2 (fun _ => False) uE
              (fun st m tr => stepX_body hpopL _ st m tr _)
              (fun st m' tr' hf' => epil_run kE kA kB hpop hXe' (hXn _ (by omega)).1 (hXn _ (by omega)).1
                (hXn _ (by omega)).2 (hXn _ (by omega)).2 hrqf (fun hd => by
                  obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hd
                  obtain ⟨p0, hp0, e0⟩ := List.mem_map.1 hp
                  rw [← e0] at hd
                  have := (hLiveP p0 (by rw [hdl]; exact hp0) f (aliasDst_mem hd)).1
                  omega) st m' tr' hf')
              (fun p hp x hx => by
                rcases List.mem_append.1 hp with hp | hp
                · obtain ⟨p0, hp0, e0⟩ := List.mem_map.1 hp
                  rw [← e0] at hx
                  exact hLiveP p0 (by rw [hdl]; exact hp0) x hx
                · rw [List.mem_singleton.1 hp] at hx
                  simp [popOp, Opt.poleRegs] at hx)
              hLiveE (Hook.RespD.inert hXe hXe') (Hook.Blur.inert hXe') (Hook.Keep.inert hXe')
              ⟨by simp, fun hd => by
                obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hd
                rcases List.mem_append.1 hp with hp | hp
                · obtain ⟨p0, hp0, e0⟩ := List.mem_map.1 hp
                  rw [← e0] at hd
                  have := (hLiveP p0 (by rw [hdl]; exact hp0) f (aliasDst_mem hd)).1
                  omega
                · rw [List.mem_singleton.1 hp] at hd
                  simp [popOp, Opt.aliasDst] at hd⟩ hrqf (fun r hr => by cases hr)
              (fun j' hj' => by
                rcases hj' with hj' | hj'
                · exact ⟨hAj there _ hC.1 uE j' hj', fun r hr => hLiveE r (jmpRegs_finRegs hj' r hr)⟩
                · exact hj'.elim)
              (fun p q h => Or.inr (Or.inr h)) st m m' tr tr' hag htr hf r hrun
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
          obtain ⟨n1, n2, n3⟩ := hAn j.there hC.1
          obtain ⟨l1, l2⟩ := hLive j.there b hC.1 hje hb
          have hrb := unpM_regs hok hb
          exact aft_step hB P C2 (fun j' => Aft j'.there ∧ j'.args = []) hb (fun _ _ _ => rfl)
            (fun st m' tr' _ => by rw [runSoft_eq, (kSame j.there n1 n2 n3 hje hlt).trans hb]; rfl)
            l1 l2 (hXD j.there hC.1) (hXB j.there hC.1) (hXK j.there hC.1 f (by omega))
            (Keeps.of_lt (fun h => by have := hrb.par f h; omega)
              (fun p hp r hr => by have := hrb.body p hp r hr; omega))
            hrqf hC.2
            (fun j' hj' => by
              rcases hj' with hj' | ⟨h1, h2⟩
              · exact ⟨hAj j.there b hC.1 hb j' hj', fun r hr => l2 r (jmpRegs_finRegs hj' r hr)⟩
              · exact ⟨h1, by rw [h2]; intro r hr; cases hr⟩)
            (fun p q h => Or.inr (Or.inr h)) st m m' tr tr' hag htr hf r hrun)
    st m tr j r hrun (st, m', tr, j) (Or.inl ⟨rfl, rfl, rfl, hag, hC⟩)

/-! ## 3. The text of `+soft-emit` for a deferred `%mean` -/

set_option maxHeartbeats 6400000 in
/-- A block that passes the test `?>  ?=([%hme *] (rear body.epi))` of `+soft-emit` ends in an `%hme`. -/
theorem hme_of_last {l : List Pole} (h : ¬ (l.getLast?.map Pole.isHme ≠ some true)) :
    ∃ pre a v ff, l = pre ++ [Pole.hme a v ff] := by
  have h' : l.getLast?.map Pole.isHme = some true := Classical.not_not.1 h
  cases hl : l.getLast? with
  | none => rw [hl] at h'; cases h'
  | some p =>
    rw [hl] at h'
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.1 hl
    cases p with
    | hme a v ff => exact ⟨pre, a, v, ff, rfl⟩
    | _ => cases h'

/-- **A call of kind 2 that `+soft-emit` closes with tries**: `+soft-cons` moves `re-gen` only; the register
`rum = g2.re` is taken; the blocks `join` (at the old `bo-gen`) and `fail0` are emitted (`sP0`), the walks are
emitted in front of `fail0` (`sW`, `WalksConc`) and `plain` is rewritten, on a well formed state `sP` without the
open calls; `flag` on it gives `gF`; then the two copies of the
epilogue are emitted behind `gF` and the epilogue is rewritten to the test of the flag.  (PLAIN) `hfP` is needed
for the order of the blocks of `sP`: `plain`, which now jumps to `join`, jumped to `out` before.  The tests of
the text give that `plain` and the epilogue have no parameters. -/
theorem kind2_static {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 2)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {pla : Blob} {epil : Nat} {body : Noun}
    (hbP : HoonMap.get s.g.blocks e.plain = some pla) (hfP : pla.fin = Termin.hop (jmp0 e.out))
    (haux : e.aux = some (epil, body))
    (hEn : epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o) :
    ∃ epi bH wal kon rub g2 sP0 sW sP fail gF f,
      HoonMap.get s.g.blocks epil = some epi ∧ (∃ pre a v ff, epi.body = pre ++ [Pole.hme a v ff]) ∧
      HoonMap.get s.g.blocks e.head = some bH ∧ bH.par = [] ∧ bH.fin = Termin.hop (jmp0 o) ∧
      HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ ∧
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 = some ((wal, kon, rub), g2) ∧
      g1.re ≤ g2.re ∧ rub < g2.re ∧ pla.par = [] ∧ epi.par = [] ∧
      (∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2 ∧ j.2.2.2 < g2.re) ∧
      sP0.g.re = g2.re + 1 ∧ sP0.g.bo = s.g.bo + 2 ∧ sP0.g.cond = s.g.cond ∧
      WalksConc wal (s.g.bo + 1) sP0 sW fail ∧
      sP.g.re = sW.g.re ∧ sP.g.bo = sW.g.bo ∧ sP.g.cond = s.g.cond ∧
      (∀ x, HoonMap.get sP.soft x = none) ∧ StOK sP ∧
      (∀ x, s.g.bo + 2 ≤ x → HoonMap.get sP.g.blocks x = HoonMap.get sW.g.blocks x) ∧
      (∀ x, x < s.g.bo + 2 → HoonMap.get sP.g.blocks x =
        if x = s.g.bo + 1 then
          some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩
        else if x = s.g.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩
        else if x = e.plain then some ⟨[], pla.body, Termin.hop ⟨[Option.none], s.g.bo⟩⟩
        else HoonMap.get s.g.blocks x) ∧
      (∀ p ∈ kon.map (renPole (unproxy s.g.cond)), ∀ x ∈ Opt.poleRegs p, x < g2.re) ∧
      (∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d) ∧
      softFlag e (bH.body ++ (opsC ++ softMoves topsC)) (softTriesP topsC) (jmp0 o) (jmp0 e.plain)
        fail sP.g = some (f, gF) ∧
      g'.cond = s.g.cond ∧
      (∀ x, HoonMap.get g'.blocks x =
        if x = epil then some ⟨[], epi.body.dropLast, Termin.brz f (jmp0 gF.bo) (jmp0 (gF.bo + 1))⟩
        else if x = gF.bo + 1 then some ⟨[], [Pole.hde Tag.mean g2.re body], epi.fin⟩
        else if x = gF.bo then some ⟨[], epi.body.getLast?.toList, epi.fin⟩ else HoonMap.get gF.blocks x) := by
  obtain ⟨bH, wal, kon, rub, g2, hbH, hpH, hfH, hbL, hcons, hrest⟩ := softEmit_tries hok he hR hE hax hc hnt
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have CC := soft_cons (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy) _ _ _ _ _ _ _ _ _ hcons
  obtain ⟨hg2a, hre2, hwS0, hwN, _⟩ := CC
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
  obtain ⟨hEh, hEl, hEpl, hEo⟩ := hEn
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have r4 : rank e.out < rank e.plain := hrank e.plain _ hbP e.out (by rw [hfP]; simp [finTargets, jmp0])
  have lP : e.plain < s.g.bo := (hok.lab _ _ hbP).1
  have lE : epil < s.g.bo := hok.soft.epi o e he hk epil body haux
  have lH : e.head < s.g.bo := (hok.lab _ _ hbH).1
  have lL : e.last < s.g.bo := (hok.lab _ _ hbL).1
  have lOut : e.out < s.g.bo := hok.soft.out o e he (by rw [hk]; decide)
  -- the text, up to `flag`
  unfold softEmitRest at hrest
  rw [ite_eq_left hk] at hrest
  unfold softEmitMean at hrest
  rw [haux] at hrest
  dsimp only at hrest
  obtain ⟨rum, ga, ha, hrest⟩ := bindC_some hrest
  obtain ⟨e1, e2⟩ := reC_at ha
  subst e1; subst e2
  obtain ⟨join, gj, hj, hrest⟩ := bindC_some hrest
  obtain ⟨ej, egj⟩ := emitC_at (g := { g2 with re := g2.re + 1 }) hd2 hj
  subst ej
  obtain ⟨fail, gf, hf1, hrest⟩ := bindC_some hrest
  have hdj : gj.drop = false := by rw [egj]; exact hd2
  obtain ⟨ef, egf⟩ := emitC_at hdj hf1
  subst ef
  have egF' : gf = { s.g with re := g2.re + 1, bo := s.g.bo + 2, blocks := HoonMap.put (HoonMap.put s.g.blocks s.g.bo (Blob.mk [g2.re] [] (Termin.hop (jmp0 e.out)))) (s.g.bo + 1) (Blob.mk [] (kon ++ [Pole.hdp Tag.mean rub body]) (Termin.hop ⟨[some rub], s.g.bo⟩)) } := by
    rw [egf, egj]
    rw [hg2]
  have ebj : gj.bo = s.g.bo + 1 := by rw [egj]; rw [hg2]
  have ebq : ({ g2 with re := g2.re + 1 } : Gen TM).bo = s.g.bo := by rw [hg2]
  rw [ebj, ebq] at hrest
  -- the state with `join` and `fail0`, and the walks from it
  have gfBlk : ∀ x, HoonMap.get gf.blocks x =
      if x = s.g.bo + 1 then
        some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x := by
    intro x
    rw [egF']
    simp only [HoonMap.get_put]
  have ebF : gf.bo = s.g.bo + 2 := by rw [egF']
  have erF : gf.re = g2.re + 1 := by rw [egF']
  have ecF : gf.cond = s.g.cond := by rw [egF']
  have etF : gf.tags = s.g.tags := by rw [egF']
  have hok2 : StOK (rew (noSoft s) (g2.re + 1)) :=
    StOK_rew (StOK_noSoft hok) (by show s.g.re ≤ g2.re + 1; omega)
  have hokJ : StOK (emitS (rew (noSoft s) (g2.re + 1)) ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩) := by
    refine StOK_emit hok2 _ (fun t ht => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun t ht => ?_)
    · simp only [finTargets, jmp0, List.mem_singleton] at ht
      show t < s.g.bo
      omega
    · simp [Opt.blockDefs] at hx
      show x < g2.re + 1
      omega
    · simp [Opt.finRegs, jmp0, Opt.jmpRegs] at hx
    · exact HoonMap.get_empty t
  have hokF0 : StOK (emitS (emitS (rew (noSoft s) (g2.re + 1)) ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩)
      ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩) := by
    refine StOK_emit hokJ _ (fun t ht => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun t ht => ?_)
    · simp only [finTargets, List.mem_singleton] at ht
      show t < s.g.bo + 1
      omega
    · show x < g2.re + 1
      simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap, List.mem_append,
        List.mem_singleton] at hx
      obtain ⟨p, hp, hd⟩ := hx
      rcases hp with hp | hp
      · have := hkon p hp x (aliasDst_regs hd)
        omega
      · subst hp; simp [Opt.aliasDst] at hd
    · show x < g2.re + 1
      simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hx
      rcases hx with ⟨p, hp, hx⟩ | hx
      · rcases hp with hp | hp
        · have := hkon p hp x hx; omega
        · subst hp
          simp only [Opt.poleRegs, List.mem_singleton] at hx
          omega
      · simp [Opt.finRegs, Opt.jmpRegs] at hx
        omega
    · exact HoonMap.get_empty t
  have hokF : StOK (⟨gf, HoonMap.empty, HoonMap.empty⟩ : GenSf TM) := by
    rw [egF']; exact hokF0
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  have hW : WalksConc wal (s.g.bo + 1) (⟨gf, HoonMap.empty, HoonMap.empty⟩ : GenSf TM)
      ⟨gW, HoonMap.empty, HoonMap.empty⟩ fail :=
    walks_of_cons hok hwS0 hwN
      (fun a r hl => by
        obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem_pair hl))
        have := hsrc t ht
        have e2 : t.2.1 = r := congrArg Prod.snd e1
        omega)
      hre1 hokF ecF (by show g2.re ≤ gf.re; rw [erF]; exact Nat.le_succ _) (fun x => HoonMap.get_empty x)
      (by show s.g.bo + 1 < gf.bo; rw [ebF]; exact Nat.lt_succ_self _) hw1
  have hW' := hW
  obtain ⟨XW, frW, _, _⟩ := hW'
  have okW : StOK (⟨gW, HoonMap.empty, HoonMap.empty⟩ : GenSf TM) := XW.ok
  have hdW : gW.drop = false := okW.nodrop
  have frW' : ∀ y, y < s.g.bo + 2 → HoonMap.get gW.blocks y = HoonMap.get gf.blocks y :=
    fun y hy => frW y (by show y < gf.bo; rw [ebF]; exact hy)
  have hboW : s.g.bo + 2 ≤ gW.bo := by rw [← ebF]; exact XW.bo_le
  have hreW : g2.re + 1 ≤ gW.re := by rw [← erF]; exact XW.re_le
  have ecW : gW.cond = s.g.cond := XW.cond.trans ecF
  have etW : gW.tags = s.g.tags := XW.tags.trans etF
  obtain ⟨pla', gq, hq, hrest⟩ := bindC_some hrest
  have hq' : (HoonMap.get gW.blocks e.plain).map (fun b => (b, gW)) = some (pla', gq) := hq
  have hgp : HoonMap.get gW.blocks e.plain = some pla := by
    rw [frW' e.plain (by omega), gfBlk, ite_eq_right (show ¬ e.plain = s.g.bo + 1 by omega),
      ite_eq_right (show ¬ e.plain = s.g.bo by omega)]
    exact hbP
  rw [hgp] at hq'
  have eq1 := Option.some.inj hq'
  cases eq1
  split at hrest
  · cases hrest
  · rename_i hcP
    have hpP : pla.par = [] := Classical.not_not.1 (fun h => hcP (Or.inl h))
    obtain ⟨uu, gp, hem, hrest⟩ := bindC_some hrest
    have egp := emirC_at hdW hem
    obtain ⟨gpO, egPO⟩ : ∃ gpO : Gen TM, gpO = { s.g with re := g2.re + 1, bo := s.g.bo + 2, blocks := HoonMap.put (HoonMap.put (HoonMap.put s.g.blocks s.g.bo (Blob.mk [g2.re] [] (Termin.hop (jmp0 e.out)))) (s.g.bo + 1) (Blob.mk [] (kon ++ [Pole.hdp Tag.mean rub body]) (Termin.hop ⟨[some rub], s.g.bo⟩))) e.plain (Blob.mk [] pla.body (Termin.hop ⟨[Option.none], s.g.bo⟩)) } := ⟨_, rfl⟩
    obtain ⟨f, gF, hfl, hrest⟩ := bindC_some hrest
    -- the state without the walks: `join`, `fail0`, and `plain` rewritten
    have pBlkO : ∀ x, HoonMap.get gpO.blocks x =
        if x = s.g.bo + 1 then
          some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩
        else if x = s.g.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩
        else if x = e.plain then some ⟨[], pla.body, Termin.hop ⟨[Option.none], s.g.bo⟩⟩
        else HoonMap.get s.g.blocks x := by
      intro x
      rw [egPO]
      simp only [HoonMap.get_put]
      by_cases h1 : x = e.plain
      · rw [ite_eq_left h1, ite_eq_right (show ¬ x = s.g.bo + 1 by omega), ite_eq_right (show ¬ x = s.g.bo by omega), ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : x = s.g.bo + 1
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : x = s.g.bo
          · rw [ite_eq_left h3, ite_eq_left h3]
          · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h1]
    have pReO : gpO.re = g2.re + 1 := by rw [egPO]
    have pBoO : gpO.bo = s.g.bo + 2 := by rw [egPO]
    have pCondO : gpO.cond = s.g.cond := by rw [egPO]
    have pDropO : gpO.drop = false := by rw [egPO]; exact hok.nodrop
    have pTagsO : gpO.tags = s.g.tags := by rw [egPO]
    have hs0 : ∀ x, HoonMap.get (HoonMap.empty : TM SoftCall) x = none := fun x => HoonMap.get_empty x
    have hp0 : ∀ l, HoonMap.get (HoonMap.empty : TM SoftPart) l = none := fun l => HoonMap.get_empty l
    have hcase : ∀ x b, HoonMap.get gpO.blocks x = some b →
        (x = s.g.bo + 1 ∧
          b = ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩) ∨
        (x = s.g.bo ∧ b = ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩) ∨
        (x = e.plain ∧ b = ⟨[], pla.body, Termin.hop ⟨[Option.none], s.g.bo⟩⟩) ∨
        (x ≠ e.plain ∧ HoonMap.get s.g.blocks x = some b) := by
      intro x b hb
      rw [pBlkO] at hb
      by_cases h1 : x = s.g.bo + 1
      · rw [ite_eq_left h1] at hb; exact Or.inl ⟨h1, (Option.some.inj hb).symm⟩
      · rw [ite_eq_right h1] at hb
        by_cases h2 : x = s.g.bo
        · rw [ite_eq_left h2] at hb; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hb).symm⟩)
        · rw [ite_eq_right h2] at hb
          by_cases h3 : x = e.plain
          · rw [ite_eq_left h3] at hb; exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj hb).symm⟩))
          · rw [ite_eq_right h3] at hb; exact Or.inr (Or.inr (Or.inr ⟨h3, hb⟩))
    have hokPO : StOK (⟨gpO, HoonMap.empty, HoonMap.empty⟩ : GenSf TM) := by
      refine ⟨pDropO, ?_, ⟨fun x => if x = s.g.bo + 1 then 2 * rank e.out + 2 else if x = s.g.bo then
          2 * rank e.out + 1 else 2 * rank x, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
        SoftDom.ofNone hs0 hp0, ⟨?_, ?_, ?_, ?_, ?_, fun o e he => (by rw [hs0 o] at he; cases he)⟩,
        zero_keep (bo' := gpO.bo) (bl' := gpO.blocks) hok.zero (by rw [pBoO]; omega) (fun x b hb => by
          rcases hcase x b hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hb0⟩
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl (by rw [h, hbP]; rfl)
          · exact Or.inl (by rw [hb0]; rfl))⟩
      · intro x b hb
        show x < gpO.bo ∧ ∀ t ∈ finTargets b.fin, t < gpO.bo
        rw [pBoO]
        rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨_, hb0⟩
        · subst eb; refine ⟨by omega, fun t ht => ?_⟩
          simp only [finTargets, List.mem_singleton] at ht; omega
        · subst eb; refine ⟨by omega, fun t ht => ?_⟩
          simp only [finTargets, jmp0, List.mem_singleton] at ht; omega
        · subst eb; refine ⟨by omega, fun t ht => ?_⟩
          simp only [finTargets, List.mem_singleton] at ht; omega
        · have := hok.lab x b hb0
          exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
      · intro x b hb t ht
        rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨hxp, hb0⟩
        · subst eb
          simp only [finTargets, List.mem_singleton] at ht
          subst ht; subst h
          simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo = s.g.bo + 1 by omega)]
          omega
        · subst eb
          simp only [finTargets, jmp0, List.mem_singleton] at ht
          subst ht; subst h
          simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo = s.g.bo + 1 by omega),
            ite_eq_right (show ¬ e.out = s.g.bo + 1 by omega), ite_eq_right (show ¬ e.out = s.g.bo by omega)]
          omega
        · subst eb
          simp only [finTargets, List.mem_singleton] at ht
          subst ht; subst h
          simp only [ite_eq_left, ite_eq_right (show ¬ s.g.bo = s.g.bo + 1 by omega),
            ite_eq_right (show ¬ e.plain = s.g.bo + 1 by omega), ite_eq_right (show ¬ e.plain = s.g.bo by omega)]
          omega
        · have hl := hok.lab x b hb0
          have ht' := hl.2 t ht
          have hr := hrank x b hb0 t ht
          simp only [ite_eq_right (show ¬ x = s.g.bo + 1 by omega), ite_eq_right (show ¬ x = s.g.bo by omega),
            ite_eq_right (show ¬ t = s.g.bo + 1 by omega), ite_eq_right (show ¬ t = s.g.bo by omega)]
          omega
      · intro x c hc
        rw [hs0 x] at hc; cases hc
      · intro x b hb y hy
        show y < gpO.re
        rw [pReO]
        rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨_, hb0⟩
        · subst eb
          simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap, List.mem_append,
            List.mem_singleton] at hy
          obtain ⟨p, hp, hd⟩ := hy
          rcases hp with hp | hp
          · have := hkon p hp y (aliasDst_regs hd)
            omega
          · subst hp; simp [Opt.aliasDst] at hd
        · subst eb
          simp [Opt.blockDefs] at hy
          omega
        · subst eb
          simp only [Opt.blockDefs, List.nil_append] at hy
          have := hok.defs e.plain pla hbP y (List.mem_append_right _ (List.mem_append_right _ hy))
          omega
        · have := hok.defs x b hb0 y hy
          omega
      · intro k c hc
        have hc' : HoonMap.get s.g.cond k = some c := by rw [← pCondO]; exact hc
        have := hok.cond k c hc'
        show k < gpO.re ∧ c.1 < gpO.re
        rw [pReO]; omega
      · intro x b hb y hy
        show y < gpO.re
        rw [pReO]
        rcases hcase x b hb with ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨h, eb⟩ | ⟨_, hb0⟩
        · subst eb
          simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hy
          rcases hy with ⟨p, hp, hy⟩ | hy
          · rcases hp with hp | hp
            · have := hkon p hp y hy; omega
            · subst hp
              simp only [Opt.poleRegs, List.mem_singleton] at hy
              omega
          · simp [Opt.finRegs, Opt.jmpRegs] at hy
            omega
        · subst eb
          simp [Opt.finRegs, jmp0, Opt.jmpRegs] at hy
        · subst eb
          simp only [List.mem_append] at hy
          rcases hy with hy | hy
          · have := hok.uses e.plain pla hbP y (List.mem_append_left _ hy)
            omega
          · simp [Opt.finRegs, Opt.jmpRegs] at hy
        · have := hok.uses x b hb0 y hy
          omega
      · intro l p hl
        rw [hp0 l] at hl; cases hl
      · intro x t ht
        have ht' : HoonMap.get s.g.tags x = some t := by rw [← pTagsO]; exact ht
        have := hok.tagl x t ht'
        show x < gpO.bo
        rw [pBoO]; omega
      · intro x c hc; rw [hs0 x] at hc; cases hc
      · intro x c hc; rw [hs0 x] at hc; cases hc
      · intro x c hc; rw [hs0 x] at hc; cases hc
      · intro x c hc; rw [hs0 x] at hc; cases hc
      · intro l p hl; rw [hp0 l] at hl; cases hl
    have hkonR : ∀ p ∈ kon.map (renPole (unproxy s.g.cond)), ∀ x ∈ Opt.poleRegs p, x < g2.re := by
      intro p hp x hx
      obtain ⟨p0, hp0', e0⟩ := List.mem_map.1 hp
      subst e0
      rw [poleRegs_renPole] at hx
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 hx
      subst ey
      have hyl := hkon p0 hp0' y hy
      by_cases h : y < s.g.re
      · have := unproxy_lt hok h
        omega
      · rw [unproxy_ge hok (by omega)]; exact hyl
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
    -- the state of `flag`: the walks, then `plain` rewritten
    have ebP : gp.bo = gW.bo := by rw [egp]
    have erP : gp.re = gW.re := by rw [egp]
    have ecP : gp.cond = gW.cond := by rw [egp]
    have etP : gp.tags = gW.tags := by rw [egp]
    have pDrop : gp.drop = false := by rw [egp]; exact hdW
    have pBlkG : ∀ x, HoonMap.get gp.blocks x =
        if x = e.plain then some ⟨[], pla.body, Termin.hop ⟨[Option.none], s.g.bo⟩⟩
        else HoonMap.get gW.blocks x := by
      intro x
      rw [egp]
      simp only [HoonMap.get_put]
    have hlowB : ∀ x, x < s.g.bo + 2 → HoonMap.get gp.blocks x = HoonMap.get gpO.blocks x := by
      intro x hx
      rw [pBlkG, pBlkO]
      by_cases h3 : x = e.plain
      · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]
      · rw [ite_eq_right h3, frW' x hx, gfBlk]
        by_cases h1 : x = s.g.bo + 1
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : x = s.g.bo
          · rw [ite_eq_left h2, ite_eq_left h2]
          · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h3]
    have pBlkW : ∀ x, s.g.bo + 2 ≤ x → HoonMap.get gp.blocks x = HoonMap.get gW.blocks x := by
      intro x hx
      rw [pBlkG, ite_eq_right (by omega)]
    have pBlk : ∀ x, x < s.g.bo + 2 → HoonMap.get gp.blocks x =
        if x = s.g.bo + 1 then
          some ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], s.g.bo⟩⟩
        else if x = s.g.bo then some ⟨[g2.re], [], Termin.hop (jmp0 e.out)⟩
        else if x = e.plain then some ⟨[], pla.body, Termin.hop ⟨[Option.none], s.g.bo⟩⟩
        else HoonMap.get s.g.blocks x := by
      intro x hx
      rw [hlowB x hx]
      exact pBlkO x
    obtain ⟨rkW, hrkW, _⟩ := okW.acyc
    have hokP : StOK (⟨gp, HoonMap.empty, HoonMap.empty⟩ : GenSf TM) := by
      refine StOK_grow hokPO pDrop ?_ ?_ ?_ rfl rfl rkW ?_ ?_ ?_ ?_ ?_
      · show gpO.bo ≤ gp.bo
        rw [pBoO, ebP]; exact hboW
      · show gpO.re ≤ gp.re
        rw [pReO, erP]; exact hreW
      · show gp.cond = gpO.cond
        rw [ecP, ecW, pCondO]
      · intro x hx
        cases hb : HoonMap.get gpO.blocks x with
        | none =>
          have hx' : (HoonMap.get gpO.blocks x).isSome = true := hx
          rw [hb] at hx'; cases hx'
        | some b =>
          have hl : x < gpO.bo := (hokPO.lab x b hb).1
          rw [pBoO] at hl
          show (HoonMap.get gp.blocks x).isSome = true
          rw [hlowB x hl, hb]; rfl
      · intro x b hb
        have hb0 : HoonMap.get gp.blocks x = some b := hb
        by_cases hx : x < s.g.bo + 2
        · left
          show HoonMap.get gpO.blocks x = some b
          rw [← hlowB x hx]; exact hb0
        · right
          have hb' : HoonMap.get gW.blocks x = some b := by
            rw [← pBlkW x (by omega)]; exact hb0
          have hl : x < gW.bo ∧ ∀ t ∈ finTargets b.fin, t < gW.bo := okW.lab x b hb'
          have hdf : ∀ y ∈ b.par ++ Opt.blockDefs b, y < gW.re := okW.defs x b hb'
          have hus : ∀ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, y < gW.re := okW.uses x b hb'
          refine ⟨⟨by show gpO.bo ≤ x; rw [pBoO]; omega, by show x < gp.bo; rw [ebP]; exact hl.1⟩,
            fun t ht => Or.inr ⟨by show t < gp.bo; rw [ebP]; exact hl.2 t ht, hrkW x b hb' t ht⟩,
            fun y hy => by show y < gp.re; rw [erP]; exact hdf y hy,
            fun y hy => by show y < gp.re; rw [erP]; exact hus y hy⟩
      · intro x t ht
        have ht' : HoonMap.get gW.tags x = some t := by rw [← etP]; exact ht
        have hl : x < gW.bo := okW.tagl x t ht'
        show x < gp.bo
        rw [ebP]; exact hl
      · intro x b _ _ t _
        exact HoonMap.get_empty t
      · intro x _ h
        have h' : (HoonMap.get gp.tags x).isSome = true := h
        show (HoonMap.get gpO.tags x).isSome = true
        rw [pTagsO, ← etW, ← etP]; exact h'
    -- `flag`, then the epilogue
    obtain ⟨first, gL, hloopC, hgF⟩ := softFlag_static hfl
    have hext := softFlagLoop_ext _ _ _ _ _ _ _ hloopC pDrop
    have egFl := hgF hext.drop
    have hdF : gF.drop = false := by rw [egFl]; exact hext.drop
    obtain ⟨epi', gx, hbe, hrest⟩ := bindC_some hrest
    have hbe' : (HoonMap.get gF.blocks epil).map (fun b => (b, gF)) = some (epi', gx) := hbe
    have hgE : HoonMap.get gF.blocks epil = HoonMap.get s.g.blocks epil := by
      rw [egFl]
      show HoonMap.get (HoonMap.put (HoonMap.put gL.blocks e.head _) e.last _) epil = _
      rw [HoonMap.get_put, ite_eq_right hEl, HoonMap.get_put, ite_eq_right hEh,
        hext.blocks epil (by show epil < gp.bo; rw [ebP]; omega), pBlk epil (by omega),
        ite_eq_right (show ¬ epil = s.g.bo + 1 by omega), ite_eq_right (show ¬ epil = s.g.bo by omega), ite_eq_right hEpl]
    rw [hgE] at hbe'
    -- the block of the epilogue is there: `+soft-emit` has read it
    obtain ⟨epi, hbE⟩ : ∃ epi, HoonMap.get s.g.blocks epil = some epi := by
      cases h : HoonMap.get s.g.blocks epil with
      | none => rw [h] at hbe'; cases hbe'
      | some b => exact ⟨b, rfl⟩
    rw [hbE] at hbe'
    have eq2 := Option.some.inj hbe'
    have e1 : epi = epi' := congrArg Prod.fst eq2
    have e2 : gF = gx := congrArg Prod.snd eq2
    subst e1
    subst e2
    try dsimp only at hrest
    split at hrest
    · cases hrest
    · rename_i hcE
      have hpE : epi.par = [] := Classical.not_not.1 (fun h => hcE (Or.inl h))
      split at hrest
      · cases hrest
      rename_i hHme
      obtain ⟨epa, gA, hA, hrest⟩ := bindC_some hrest
      obtain ⟨eA, egA⟩ := emitC_at hdF hA
      subst eA
      obtain ⟨epb, gB, hBm, hrest⟩ := bindC_some hrest
      have hdA : gA.drop = false := by rw [egA]; exact hdF
      obtain ⟨eB, egB⟩ := emitC_at hdA hBm
      subst eB
      have hdB : gB.drop = false := by rw [egB]; exact hdA
      have eg' := emirC_at hdB hrest
      have egAll : g' = { gF with bo := gF.bo + 2, blocks := HoonMap.put (HoonMap.put (HoonMap.put gF.blocks gF.bo (Blob.mk [] epi.body.getLast?.toList epi.fin)) (gF.bo + 1) (Blob.mk [] [Pole.hde Tag.mean g2.re body] epi.fin)) epil (Blob.mk [] epi.body.dropLast (Termin.brz f (jmp0 gF.bo) (jmp0 (gF.bo + 1)))) } := by
        rw [eg', egB, egA]
      refine ⟨epi, bH, wal, kon, rub, g2, ⟨gf, HoonMap.empty, HoonMap.empty⟩, ⟨gW, HoonMap.empty, HoonMap.empty⟩,
        ⟨gp, HoonMap.empty, HoonMap.empty⟩, fail, gF, f, hbE, hme_of_last hHme, hbH, hpH, hfH, hbL, hcons, hre2,
        hrub, hpP, hpE,
        fun j hj => ⟨((cons_walks_regs hok hre1 hsrc hcons).2 j hj).1,
          ((cons_walks_regs hok hre1 hsrc hcons).2 j hj).2, (hwS0 j hj).2.1⟩,
        erF, ebF, ecF, hW, erP, ebP, ecP.trans ecW, hs0, hokP, pBlkW, pBlk, hkonR, hkonD, hfl, ?_, ?_⟩
      · rw [egAll]
        show gF.cond = _
        rw [egFl]
        exact hext.cond.trans (ecP.trans ecW)
      · intro x
        rw [egAll]
        simp only [HoonMap.get_put]

/-- **`+soft-emit` for a deferred `%mean`, from the text.**  Hypotheses: those of `mean_run` that are no facts
of the text; `hSubj` for whatever `+soft-cons` gives. -/
theorem soft_emit_mean {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 2)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO pla : Blob} {epil : Nat} {body : Noun}
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbP : HoonMap.get s.g.blocks e.plain = some pla) (hfP : pla.fin = Termin.hop (jmp0 e.out))
    (haux : e.aux = some (epil, body))
    (hEn : epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o)
    (O : Oracle σ) (scry : Noun) (hB : OracleTrace O)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (Bef Aft : Nat → Prop)
    (hBn : ∀ x, Bef x → x ≠ e.plain ∧ x ≠ epil)
    (hBj : ∀ x b, Bef x → x ≠ e.head → HoonMap.get (unpM s.g) x = some b →
      ∀ j' ∈ Opt.getJmps b.fin, Bef j'.there)
    (hX : ∀ x, Bef x → x ≠ o →
      HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last ∧ Bef y) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXp : X.Inert e.plain) (hXp' : X'.Inert e.plain) (hrqp : rq.filter (·.o == e.plain) = [])
    (hXe : X.Inert epil) (hXe' : X'.Inert epil)
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hSubj : ∀ wal kon rub g2,
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 = some ((wal, kon, rub), g2) →
      SubjOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
        (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub))
    (hAo : Aft e.out)
    (hAn : ∀ x, Aft x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain)
    (hAj : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b → ∀ j' ∈ Opt.getJmps b.fin, Aft j'.there)
    (hLive : ∀ x b, Aft x → x ≠ epil → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ y ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y) ∧
      ∀ y ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hLiveE : ∀ epi, HoonMap.get s.g.blocks epil = some epi →
      ∀ y ∈ Opt.finRegs (renFin (unproxy s.g.cond) epi.fin),
        FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hLiveP : ∀ epi, HoonMap.get s.g.blocks epil = some epi →
      ∀ p ∈ epi.body.dropLast, ∀ y ∈ Opt.poleRegs (renPole (unproxy s.g.cond) p),
        FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hXD : ∀ x, Aft x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
      (fun j' => Aft j'.there ∧ j'.args = []) X X' x)
    (hXB : ∀ x, Aft x → X'.Blur x)
    (hXK : ∀ x, Aft x → ∀ y, s.g.re ≤ y → X'.Keep y x)
    (hrqN : ∀ q ∈ rq, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ Bef j.there ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) →
        Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  obtain ⟨epi, bH, wal, kon, rub, g2, sP0, sW, sP, fail, gF, f, hbE, ⟨pre0, a0, v0, ff0, hpre0⟩, hbH, hpH, hfH, hbL,
    hcons, hre2, hrub, hpP, hpE, hwS,
    p0Re, p0Bo, p0Cond, hW, wRe, wBo, pCond, pSoft, hokP, pBlkW, pBlk, hkonR, hkonD, hflag, gCond, gBlk⟩ :=
    kind2_static hok he hR hE hk hax hc hnt hsrc hbP hfP haux hEn
  have hEp : ∃ pre p, epi.body = pre ++ [p] ∧ ((∃ a v ff, p = Pole.hme a v ff) ∨ ∃ n ff, p = Pole.hce n ff) :=
    ⟨pre0, _, hpre0, Or.inl ⟨a0, v0, ff0, rfl⟩⟩
  exact mean_run hok he hR hk hc hsrc hbH hpH hfH hbO hbL hbP hpP hfP hbE hpE hEp hEn hre2 hrub hwS p0Re p0Bo
    p0Cond hW wRe wBo pCond pSoft hokP pBlkW pBlk hflag gCond gBlk hkonR hkonD O scry hB X X' rq hp hrqo hXo
    Bef Aft hBn hBj hX hXh hXh' hXo' hXl hXl' hrql hXp hXp' hrqp hXe hXe' hXn hLP hSB (hSubj wal kon rub g2 hcons)
    hAo hAn hAj hLive (hLiveE epi hbE) (hLiveP epi hbE) hXD hXB hXK hrqN

end Formalization.SkaModel.RunSpec
