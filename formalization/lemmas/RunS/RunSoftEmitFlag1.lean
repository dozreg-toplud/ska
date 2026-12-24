import lemmas.RunS.RunSoftEmitStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a tail call on the flag path (Fable 5.2, 2026-12-17, track RN1, twenty-fourth run)

Item B of the plan, debt D23.  A tail call (kind 1) that `+soft-emit` closes with tries on the flag path (`flag`,
Hoon line 5361): the closed code gives the result of the open code with the call open, up to the content of
mean frames in the callee's answer.

1. `flow_hop`, `hardCuts_tops_nolax`, `softFlagLoop_flag`: small facts.
2. `SubjOK`: (SUBJ), the one hypothesis about the path where a part handed on does not fit.
3. `flag1_run`: the law, by `runSoft_sim_le` with `head_step` at the head of the call and `same_step` elsewhere.
   `hSeg` of `head_step` is proved from `flag_seg`: the cuts crash on both sides; or every part fits and both
   sides go on from `plain` with stores that agree below `re-gen`; or a part does not fit and both sides call
   the callee in its subject version, on subjects that are the same on the callee's need ((SUBJ)), so the
   answers are the same for a blind oracle.

Nothing here is executed. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Small facts -/

/-- The open code flows through a block `[~ ~ %hop t]` with no hook and no request. -/
theorem flow_hop {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat} {t : Jmp}
    (hb : HoonMap.get bl x = some ⟨[], [], Termin.hop t⟩) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    (st : σ) (m : Regs) (tr : Trace) :
    Flow O scry bl X rq (.inr (st, m, tr, ⟨[], x⟩)) (.inr (st, m, tr, t)) := by
  refine Flow.step hb ?_ (Flow.done _)
  have e : stepX O scry X ⟨[], [], Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨[], x⟩ =
      blockRest O scry ⟨[], [], Termin.hop t⟩ [] st tr m := by
    rw [stepX_inert hX]
    exact (congrArg (fun l => blockStep O scry ⟨[], [], Termin.hop t⟩ l st m tr ⟨[], x⟩) hrq).trans
      (blockStep_nopar O scry _ rfl [] st m tr x)
  rw [e]
  simp [blockRest, runOps, finStep]

/-- A part that a cut hands on has no `%lax` where the need has none. -/
theorem hardCut_tops_nolax (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (H : HCut),
    hardCut sur k ned v node pre = some H → noLax ned = true → ∀ t ∈ H.tops, noLax t.2.2 = true
  | Need.none, v, node, pre, H, h, _, t, ht => by
    simp only [hardCut, Option.some.injEq] at h; subst h; cases ht
  | Need.lax _ _ _ _, v, node, pre, H, h, _, t, ht => by
    simp only [hardCut, Option.some.injEq] at h; subst h; cases ht
  | Need.this r, v, node, pre, H, h, _, t, ht => by
    simp only [hardCut] at h
    split at h
    · cases h
      simp only [List.mem_singleton] at ht
      subst ht; rfl
    · cases h; cases ht
  | Need.pair hh tt, v, node, pre, H, h, hl, t, ht => by
    have hl' : noLax hh = true ∧ noLax tt = true := by simpa [noLax] using hl
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        rcases List.mem_append.1 ht with h1 | h1
        · exact hardCut_tops_nolax sur k hh a _ _ X hX hl'.1 t h1
        · exact hardCut_tops_nolax sur k tt b _ _ Y hY hl'.2 t h1
  | Need.both d hh tt, v, node, pre, H, h, hl, t, ht => by
    have hl' : noLax hh = true ∧ noLax tt = true := by simpa [noLax] using hl
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        rcases List.mem_append.1 ht with h1 | h1
        · exact hardCut_tops_nolax sur k hh a _ _ X hX hl'.1 t h1
        · exact hardCut_tops_nolax sur k tt b _ _ Y hY hl'.2 t h1

/-- The parts handed on by the cuts of requests whose needs hold no `%lax` hold none. -/
theorem hardCuts_tops_nolax (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (H : HCut), hardCuts sur k og V reqs = some H →
      (∀ q ∈ reqs, noLax q.2.1 = true) → ∀ t ∈ H.tops, noLax t.2.2 = true
  | [], H, h, _, t, ht => by
    simp only [hardCuts, Option.some.injEq] at h; subst h; cases ht
  | q :: rest, H, h, hl, t, ht => by
    simp only [hardCuts] at h
    obtain ⟨X, hX, h⟩ := optB_some h
    obtain ⟨Y, hY, h⟩ := optM_some h
    subst h
    rcases List.mem_append.1 ht with h1 | h1
    · exact hardCut_tops_nolax sur k _ _ _ _ X hX (hl q (List.mem_cons_self ..)) t h1
    · exact hardCuts_tops_nolax sur k og V rest Y hY (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) t h1

/-- The flag that the loop of `flag` answers is the first flag or one of the flags. -/
theorem softFlagLoop_flag (f0 : Nat) : ∀ (L : List (Nat × Nat × Need)) (F : List Nat) (nxt : Nat) (g g' : Gen TM)
    (r : Nat × Nat), softFlagLoop f0 L F nxt g = some (r, g') → r.2 = f0 ∨ r.2 ∈ F
  | [], F, nxt, g, g', r, h => by
    have e : some ((nxt, f0), g) = some (r, g') := h
    cases e
    exact Or.inl rfl
  | _ :: _, [], nxt, g, g', r, h => by
    have e : (Option.none : Option ((Nat × Nat) × Gen TM)) = some (r, g') := h
    cases e
  | (q, rr, ned) :: tops, fl :: fla, nxt, g, g', r, h => by
    unfold softFlagLoop at h
    obtain ⟨n, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨fir', f'⟩, g2, h2, h⟩ := bindC_some h
    have e : some ((fir', fl), g2) = some (r, g') := h
    cases e
    exact Or.inr (List.mem_cons_self ..)

/-! ## 2. (SUBJ) -/

/-- **(SUBJ)**, the path of an open call `e` at the block `o` where a part handed on does not fit, as one
hypothesis (the rows `eSubj*` of harness H38 execute it at sample stores: `SubjBody`, `SubjSome`, `SubjSame`).
`a` is a store at the end of the body of the head, in which the sources of the recorded requests hold the nouns
`V`; the cuts of the ops give `H` and a part does not fit; `mo` is the store of the open code on entry to the
block of the bond (`softFill`: a try per cell); `mc` is a store of the closed code there: `closedFill` below
`re-gen` (a part all or nothing), every part handed on in its register.  Then the body `bodyO` of the block of
the bond does not crash on `mo`; where `softSubj` answers behind it, it answers a subject `S`; and the closed
code runs the body on `mc` with the same trace and state, and behind it the walks `wal` and the ops `kon` of
`+soft-cons` leave in `rub` the noun `S` itself (`KonOK`; the round of 2026-12-20: an equality of subjects). -/
def SubjOK (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall)
    (topsC : List (Nat × Nat × Need)) (N : Nat) (wal : List SoftWalk) (bodyO kon : List Pole) (rub : Nat) :
    Prop :=
  ∀ (V : Nat → Noun) (H : HCut) (st : σ) (tr : Trace) (a mo mc : Regs),
    (∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
      read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1))) →
    hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some H →
    (H.tops.all fun c => fits c.2.2 c.2.1) = false →
    softFill s rq o e a = some (some mo) →
    (∀ y, y < s.g.re → HoonMap.get mc y = HoonMap.get (closedFill H.tops (fillOwn H.own a)) y) →
    All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mc = some c.2.1) topsC H.tops →
    ∀ (t : Tone) (mo3 : Regs) (tr2 : Trace) (st2 : σ),
      runOps O scry st mo tr bodyO = some (t, mo3, tr2, st2) →
      ∃ p, t = Tone.zero p ∧ ∀ w, softSubj s rq o e mo3 = some w → ∃ S, w = some S ∧
        ∃ p' mc3, runOps O scry st mc tr bodyO = some (Tone.zero p', mc3, tr2, st2) ∧
          KonOK O scry (unproxy s.g.cond) N wal kon rub st2 tr2 mc3 S

/-! ## 3. The law -/

set_option maxHeartbeats 6400000 in
/-- **`+soft-emit` for a tail call on the flag path.**  `s` is a `StOK` state with the call `e` open at the
block `o`; `sP0` is the state after `+soft-cons` and the blocks `pes` and `fail0`, `sP` the state after the
walks in front of `fail0`, which give the block `fail` (`k1_static`), and `flag` on `sP` gives `g'`.  `X` has the hooks of `s` at the block of the bond, `X'` has none there, none at `last`, and none at
the new blocks; elsewhere the two respect the stores and jump to no block of the call.  Hypotheses that are not
in the invariant: `ReqOK`, `hsrc` (row `eTrySrc`), `hLP` ((LAST-PRED), row `eLastPred`), `hSB` ((SRC-BOND), row
`eSrcBond`), `hSubj` ((SUBJ), rows `eSubj*`).  A result of the open code from a jump not at the block of the
bond or at `last` is a result of the closed code on stores that agree below `re-gen`, with the same state and the
same outcome up to the content of mean frames. -/
theorem flag1_run {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) (hk : e.kin = 1)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bH bO : Blob} {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 g' : Gen TM} {f fail : Nat}
    {sP0 sP : GenSf TM}
    (hbH : HoonMap.get s.g.blocks e.head = some bH) (hpH : bH.par = []) (hfH : bH.fin = Termin.hop (jmp0 o))
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbL : HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩)
    (hre2 : g1.re ≤ g2.re)
    (hwS : ∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2)
    (hsP : sP0 = emitS (emitS (rew (noSoft s) g2.re) ⟨[], [], jumpOpR e.b e.rin (some rub) []⟩)
      ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩)
    (hW : WalksConc wal (s.g.bo + 1) sP0 sP fail)
    (hflag : softFlag e (bH.body ++ (opsC ++ softMoves topsC)) (softTriesP topsC) (jmp0 o) (jmp0 e.plain)
      fail sP.g = some (f, g'))
    (O : Oracle σ) (scry : Noun)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hSubj : SubjOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub)) :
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
  have hho : e.head ≠ o := fun h => by rw [h] at r1; exact Nat.lt_irrefl _ r1
  have hlo : e.last ≠ o := fun h => by rw [h] at r2; exact Nat.lt_irrefl _ r2
  have hhl : e.head ≠ e.last := fun h => by rw [h] at r1; omega
  have hpo : e.plain ≠ o := fun h => by rw [h] at r3; omega
  have hpl : e.plain ≠ e.last := fun h => by rw [h] at r3; exact Nat.lt_irrefl _ r3
  have lH : e.head < s.g.bo := (hok.lab _ _ hbH).1
  have lO : o < s.g.bo := (hok.lab _ _ hbO).1
  have lL : e.last < s.g.bo := (hok.lab _ _ hbL).1
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  -- the state behind the two blocks and the walks
  obtain ⟨XW, frW, DW, RW⟩ := hW
  have hokP : StOK sP := XW.ok
  have p0Re : sP0.g.re = g2.re := by rw [hsP]; rfl
  have p0Bo : sP0.g.bo = s.g.bo + 2 := by rw [hsP]; rfl
  have p0Cond : sP0.g.cond = s.g.cond := by rw [hsP]; rfl
  have pRe : g2.re ≤ sP.g.re := by rw [← p0Re]; exact XW.re_le
  have pBo : s.g.bo + 2 ≤ sP.g.bo := by rw [← p0Bo]; exact XW.bo_le
  have pCond : sP.g.cond = s.g.cond := XW.cond.trans p0Cond
  have pSoft : ∀ x, HoonMap.get sP.soft x = none := by
    rw [XW.soft, hsP]; exact fun x => HoonMap.get_empty x
  have pBlk : ∀ x, x < s.g.bo + 2 → HoonMap.get sP.g.blocks x =
      if x = s.g.bo + 1 then some ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩
      else if x = s.g.bo then some ⟨[], [], jumpOpR e.b e.rin (some rub) []⟩ else HoonMap.get s.g.blocks x := by
    intro x hx
    rw [frW x (by rw [p0Bo]; exact hx), hsP]
    simp only [emitS, rew, noSoft, HoonMap.get_put]
  have hfb : s.g.bo ≤ fail := by rw [p0Bo] at DW; omega
  -- `flag` unfolded
  obtain ⟨first, gL, hloopC, hg'⟩ := softFlag_static hflag
  have hsA : StOK (rew sP (sP.g.re + 1 + (softTriesP topsC).length)) := StOK_rew hokP (by omega)
  have hloopC' : softFlagLoop sP.g.re (softTriesP topsC).reverse
      (List.range' (sP.g.re + 1) (softTriesP topsC).length).reverse o
      (rew sP (sP.g.re + 1 + (softTriesP topsC).length)).g = some ((first, f), gL) := hloopC
  have hext : GExt (rew sP (sP.g.re + 1 + (softTriesP topsC).length)).g gL :=
    softFlagLoop_ext _ _ _ _ _ _ _ hloopC' hsA.nodrop
  have eg' := hg' hext.drop
  have hloop : liftS (softFlagLoop sP.g.re (softTriesP topsC).reverse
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
  -- the blocks of the closed code
  have gCond : g'.cond = s.g.cond := by rw [eg']; exact hext.cond.trans pCond
  have gBlk : ∀ x, HoonMap.get g'.blocks x =
      if x = e.last then some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩
      else if x = e.head then
        some ⟨[], bH.body ++ (opsC ++ softMoves topsC) ++ [Pole.imm (A 0) sP.g.re], Termin.hop (jmp0 first)⟩
      else HoonMap.get gL.blocks x := by
    intro x
    rw [eg']
    simp only [HoonMap.get_put]
  have gU : ∀ x, HoonMap.get (unpM g') x = (HoonMap.get g'.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x; rw [get_unpM, gCond]
  have gLold : ∀ x, x < s.g.bo + 2 → HoonMap.get gL.blocks x = HoonMap.get sP.g.blocks x := by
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
  have kSame : ∀ x, x ≠ e.head → x ≠ e.last → x < s.g.bo →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := by
    intro x h1 h2 h3
    rw [gU, gBlk, if_neg h2, if_neg h1, gLold x (by omega), pBlk x (by omega), if_neg (by omega),
      if_neg (by omega), get_unpM]
  have kH : HoonMap.get (unpM g') e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++
        ((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) sP.g.re]).map (renPole (unproxy s.g.cond)),
        Termin.hop (jmp0 first)⟩ := by
    rw [gU, gBlk, if_neg hhl, if_pos rfl]
    simp only [Option.map_some, renBlob, List.map_append, List.map_nil, List.append_assoc]
    rfl
  have kO : HoonMap.get (unpM g') o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [kSame o (fun h => hho h.symm) (fun h => hlo h.symm) lO]; exact uO
  have kL : HoonMap.get (unpM g') e.last =
      some ⟨[], [], Termin.brz f (jmp0 e.plain) (jmp0 fail)⟩ := by
    rw [gU, gBlk, if_pos rfl]
    show some (⟨[], [], Termin.brz (unproxy s.g.cond f) (jmp0 e.plain) (jmp0 fail)⟩ : Blob) = _
    rw [huf]
  have kF : HoonMap.get (unpM g') (s.g.bo + 1) =
      some ⟨[], kon.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 s.g.bo)⟩ := by
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), gLold _ (by omega), pBlk _ (by omega), if_pos rfl]
    rfl
  have kP : HoonMap.get (unpM g') s.g.bo =
      some ⟨[], [], jumpOpR e.b e.rin (some (unproxy s.g.cond rub)) []⟩ := by
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), gLold _ (by omega), pBlk _ (by omega),
      if_neg (by omega), if_pos rfl]
    cases e.rin <;> rfl
  have hbl : ∀ y, (rew sP (sP.g.re + 1 + (softTriesP topsC).length)).g.bo ≤ y → y < gL.bo →
      HoonMap.get (unpM g') y = HoonMap.get (unpM (⟨gL, sP.soft, sP.sofp⟩ : GenSf TM).g) y ∧ X'.Inert y ∧
        rq.filter (·.o == y) = [] := by
    intro y hy _
    have hy' : s.g.bo + 2 ≤ y := by
      have : sP.g.bo ≤ y := hy
      omega
    refine ⟨?_, hXn y (by omega)⟩
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), get_unpM]
    show _ = (HoonMap.get gL.blocks y).map (renBlob (unproxy gL.cond))
    rw [hext.cond.trans pCond]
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
      (List.pairwise_reverse.2 ((List.nodup_range' (s := sP.g.re + 1) (n := (softTriesP topsC).length)).imp fun h => Ne.symm h))
      (fun h => by
        have := (List.mem_range'_1.1 (List.mem_reverse.1 h)).1
        omega)
      (by simp)
      (by show o < sP.g.bo; omega)
      hloop O scry (unpM g') X' rq hbl st tr a a' hag V hr
  have hRO := unpM_regs hok uO
  -- the walks in the closed code
  have hWR : WalksRun O scry (unpM g') X' rq (unproxy s.g.cond) g2.re sP.g.re wal fail (s.g.bo + 1) := by
    rw [← p0Cond, ← p0Re]
    refine RW O scry (unpM g') X' rq (fun y hy hy2 => ⟨?_, hXn y (by omega)⟩)
    rw [p0Bo] at hy
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), get_unpM, pCond]
    exact congrArg _ (hext.blocks y hy2)
  have hSeg : ∀ (st1 : σ) (tr1 : Trace) (a3 a3' : Regs) (x : BOut σ), Agree s.g.re a3 a3' →
      restX O scry X o ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ st1 a3 tr1 =
        some x →
      ∃ x2 y, Flow O scry (unpM s.g) X rq x x2 ∧
        (tailK O scry (((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) sP.g.re]).map (renPole (unproxy s.g.cond)))
          (jmp0 first) (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O (unpM g') X' rq scry)) =
          runCont (runSoft O (unpM g') X' rq scry) y ∧
        BRelP (fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2)
          (PAgree s.g.re (fun j => j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re))
          x2 y := by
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
        have hfdst : f ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := by
          intro hmem
          obtain ⟨p, hp1, hd⟩ := List.mem_filterMap.1 hmem
          have := hRO.body p hp1 f (aliasDst_mem hd)
          omega
        cases hall : (H.tops.all fun c => fits c.2.2 c.2.1) with
        | true =>
          have hall' : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true := fun t ht => (List.all_eq_true.1 hall) t ht
          have t0 : C.tries = [] := tC.2 hall'
          have hnl := hardCuts_tops_nolax _ _ _ _ _ H hH (fun q hq => (hr q hq).1)
          obtain ⟨ndC, ownC⟩ := softCuts_own_nodup _ _ _ _ _ C eC hR.nodup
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
              refine ⟨.inr (st2, a, tr2, jmp0 e.plain), .inr (st2, a', tr2, jmp0 e.plain),
                flow_hop uL hXl hrql st2 a tr2, ?_, ⟨rfl, rfl, rfl, hA2, hpo, hpl, fun r hr => by cases hr⟩⟩
              rw [hrun]
              show runSoft O (unpM g') X' rq scry st1 mc tr1 ⟨[], o⟩ =
                runSoft O (unpM g') X' rq scry st2 a' tr2 (jmp0 e.plain)
              rw [runSoft_hopB kO hXo' hrqo e2]
              exact fit_run kL hXl' hrql st2 tr2 (by
                rw [read_congr (hU' f (by omega)), hfl, hall] <;> rfl)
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
              obtain ⟨mW, m2, rW, _, hk2, hrb⟩ := walks_kon hWR (fun j hj => (hwS j hj).1)
                (fun j hj => (hwS j hj).2) hre2 hK mc3 (fun _ _ => rfl)
              rw [hsub] at hx
              simp only [Option.bind_some, if_pos hk] at hx
              cases hcall : O.call st2 e.b true [S] tr2 scry with
              | none => rw [hcall] at hx; cases hx
              | some r0 =>
                rw [hcall] at hx
                simp only [Option.map_some, Option.bind_some] at hx
                have ex := (Option.some.inj hx).symm
                subst ex
                refine ⟨.inl r0, .inl r0, Flow.done _, ?_, ⟨rfl, rfl⟩⟩
                rw [hrun]
                show runSoft O (unpM g') X' rq scry st1 mc tr1 ⟨[], o⟩ = some r0
                rw [runSoft_hopB kO hXo' hrqo hb2, ← hcall]
                show runSoft O (unpM g') X' rq scry st2 mc3 tr2 ⟨[], e.last⟩ = _
                rw [runSoft_brz kL hXl' hrql st2 tr2 (v := A 1)
                  (by rw [read_congr ((runOps_wrote _ _ _ _ _ _ _ _ hb2).1 f hfdst), hfl, hall] <;> rfl),
                  if_neg (by decide)]
                exact rW.trans ((runSoft_hopB kF (hXn _ (by omega)).1 (hXn _ (by omega)).2 hk2).trans
                  (runSoft_jumpS kP (hXn _ (Nat.le_refl _)).1 (hXn _ (Nat.le_refl _)).2 st2 tr2 hrb))
  -- the simulation
  intro st m tr j r hrun m' hC hag
  exact runSoft_sim_le (bl := unpM s.g) (bl' := unpM g') (X := X) (X' := X') (rq := rq) (rq' := rq) (O := O)
    (scry := scry) (fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2)
    (PAgree s.g.re (fun j => j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re))
    (fun st m tr j q r hP hrun => by
      obtain ⟨st', m', tr', j'⟩ := q
      obtain ⟨e1, e2, e3, hag, hC⟩ := hP
      simp only at e1 e2 e3 hag hC
      subst e1; subst e2; subst e3
      by_cases hjh : j.there = e.head
      · exact head_step _ (fun r => ⟨rfl, rfl⟩) _ e.head o e.last first _ _ _ uH kH uO (unpM_regs hok uH) hXh
          hXh' hrqo hSeg hjh hC.2.2 st m m' tr hag r hrun
      · have hex : ∃ b, HoonMap.get (unpM s.g) j.there = some b := by
          cases hb : HoonMap.get (unpM s.g) j.there with
          | none => rw [runSoft_eq, hb] at hrun; cases hrun
          | some b => exact ⟨b, rfl⟩
        obtain ⟨b, hb⟩ := hex
        · have hlt : j.there < s.g.bo := by
            have hb' := hb
            rw [get_unpM] at hb'
            cases hg : HoonMap.get s.g.blocks j.there with
            | none => rw [hg] at hb'; cases hb'
            | some b0 => exact (hok.lab _ _ hg).1
          exact same_step _ (fun r => ⟨rfl, rfl⟩) _ (fun y => y ≠ o ∧ y ≠ e.last) hb
            ((kSame j.there hjh hC.2.1 hlt).trans hb) (unpM_regs hok hb) (hX j.there hC.1) hC.2.2
            (fun j' hj' => by
              rcases hj' with hj' | ⟨⟨h1, h2⟩, h3⟩
              · refine ⟨fun eq => hjh ((hok.dom.predU j.there b hb j' hj' e (by rw [eq]; exact he)).1).symm,
                  fun eq => hC.1 (hLP j.there b hb j' hj' eq),
                  fun r hr => (unpM_regs hok hb).fin r (jmpRegs_finRegs hj' r hr)⟩
              · exact ⟨h1, h2, by rw [h3]; intro r hr; cases hr⟩)
            st m m' tr hag r hrun)
    st m tr j r hrun (st, m', tr, j) ⟨rfl, rfl, rfl, hag, hC⟩

end Formalization.SkaModel.RunSpec
