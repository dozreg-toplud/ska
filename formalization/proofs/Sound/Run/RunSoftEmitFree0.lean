import proofs.Sound.Run.RunSoftEmitFree1
import proofs.Sound.Run.RunStepSet
import proofs.Sound.Run.RunSoftCallParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a call that is no tail call, on the free path

A call of kind 0 (`%call`) that `+soft-emit` closes with tries on the free path
(`+soft-free` says yes).  The closed code has three new blocks and `plain` rewritten (the text is `softEmitRest`
at `kin = 0`, its registers and ops `Text0` of `RunSoftCallParts.lean`): `merge` = `[mer movs %hop ~ out]`, which
moves the parts of the product into the registers `pros`, `plain` = `[~ [call and %rtl into opt] %hop opt merge]`,
`pes` = `[~ [call of the subject version on rub, +conv into pv] %hop pv merge]`, `fail` = `[~ kon %hop ~ pes]`.
After a failed try the open code calls the subject version (`softJump`), writes the parts of the product into
`pros` and goes on from `out`; the two stores then agree only off the registers of the call (`FailD`): the run has
two phases.

1. `BRelP.mono` (the call ops and the block `merge` are in `RunSoftCallParts.lean`).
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
* (PLAIN) `hbP`: `plain` is `[~ [call and %rtl into pros] %hop ~ out]`;
* (PRO-NOPROXY) `hPN`: no register of `pros` is a key of `cond.gen`:
  `softJump` writes them as written, the closed moves into them are read through `cond.gen`;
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

variable {mine : Formalization.SkaModel.Rets}

/-! ## 1. A weaker relation on points -/

/-! The call ops and the block `merge` are in `RunSoftCallParts.lean`. -/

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
the block `o`; `sP0` is the state after `+soft-cons`, the registers of `Text0` (from `g2.re` to `R`) and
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
      some ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩)
    (hre2 : g1.re ≤ g2.re) {R : Nat} {opt mer pv : List Nat} {movs konP : List Pole}
    (T : Text0 e g2.re R opt mer pv movs konP)
    (hwS : ∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2)
    (p0Re : sP0.g.re = R) (p0Bo : sP0.g.bo = s.g.bo + 3) (p0Cond : sP0.g.cond = s.g.cond)
    (p0Soft : ∀ x, HoonMap.get sP0.soft x = none)
    (p0Blk : ∀ x, HoonMap.get sP0.g.blocks x =
      if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
      else if x = s.g.bo + 1 then
        some ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩
      else if x = e.plain then
        some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x)
    (hW : WalksConc wal (s.g.bo + 2) sP0 sP fail)
    (hfold : (softTriesP topsC).foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) e.plain sP.g =
      some (first, gL))
    (hg' : gL.drop = false → g' = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) e.last (Blob.mk [] [] (Termin.hop (jmp0 first))) })
    (hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
    (hkonD : ∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d)
    (hPN : ∀ r ∈ e.pros, HoonMap.get s.g.cond r = none)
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
  have hR3 := T.le
  have pRe : R ≤ sP.g.re := by rw [← p0Re]; exact XW.re_le
  have pBo : s.g.bo + 3 ≤ sP.g.bo := by rw [← p0Bo]; exact XW.bo_le
  have pCond : sP.g.cond = s.g.cond := XW.cond.trans p0Cond
  have pSoft : ∀ x, HoonMap.get sP.soft x = none := by rw [XW.soft]; exact p0Soft
  have pBlk : ∀ x, x < s.g.bo + 3 → HoonMap.get sP.g.blocks x =
      if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
      else if x = s.g.bo + 1 then
        some ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩
      else if x = e.plain then
        some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x := by
    intro x hx
    rw [frW x (by rw [p0Bo]; exact hx)]
    exact p0Blk x
  have hfb : fail < sP.g.bo := by rw [p0Bo] at DW; omega
  -- the registers
  obtain ⟨hproR, hproL⟩ := hok.soft.pros o e he hk
  have hpne : e.pros ≠ [] := fun h => by
    have := T.size_pos
    rw [h] at hproL
    simp only [List.length_nil] at hproL
    omega
  have uPro : ∀ x ∈ e.pros, unproxy s.g.cond x = x := fun x hx => by unfold unproxy; rw [hPN x hx]
  have uNew : ∀ x, g2.re ≤ x → unproxy s.g.cond x = x := fun x hx => unproxy_ge hok (by omega)
  have uNed : ∀ x ∈ flattenNeed e.ned, unproxy s.g.cond x = x := fun x hx => by unfold unproxy; rw [sh.nprox x hx]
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
      some ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩ := by
    rw [get_unpM, hbP]
    refine congrArg some (renBlob_id _ _ (fun x hx => by cases hx) (fun p hp x hx => ?_) rfl (fun x hx => by cases hx))
    rcases softCallAt_regs (c := e) (v := flattenNeed e.ned) hpne p hp x hx with h | h
    · exact uPro x h
    · exact uNed x h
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
      some ⟨[], softCallS e (unproxy s.g.cond rub) (g2.re + 2 * e.ret.size) :: konP,
        Termin.hop ⟨pv.map some, s.g.bo⟩⟩ := by
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), gLold _ (by omega), pBlk _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have h0 : renBlob (unproxy s.g.cond) ⟨[], konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩ =
        ⟨[], konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩ :=
      renBlob_id _ _ (fun x hx => by cases hx) (fun p hp x hx => uNew x (by have := T.konM hp hx; omega)) rfl
        (fun x hx => uNew x (by rw [args_some] at hx; have := T.pvM hx; omega))
    have hb : konP.map (renPole (unproxy s.g.cond)) = konP := congrArg Blob.body h0
    have hf : renFin (unproxy s.g.cond) (Termin.hop ⟨pv.map some, s.g.bo⟩) = Termin.hop ⟨pv.map some, s.g.bo⟩ :=
      congrArg Blob.fin h0
    show some (⟨[], renPole (unproxy s.g.cond) (softCallS e rub (g2.re + 2 * e.ret.size)) ::
      konP.map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) (Termin.hop ⟨pv.map some, s.g.bo⟩)⟩ : Blob) = _
    rw [renPole_softCallS, hb, hf, uNew (g2.re + 2 * e.ret.size) (by omega)]
  have kPl : HoonMap.get (unpM g') e.plain =
      some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩ := by
    rw [gU, gBlk, ite_eq_right hpl, ite_eq_right hph, gLold _ (by omega), pBlk _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
    refine congrArg some (renBlob_id _ _ (fun x hx => by cases hx) (fun p hp x hx => ?_) rfl
      (fun x hx => uNew x (by rw [args_some] at hx; exact (T.optM hx).1)))
    rcases softCallAt_regs (c := e) (v := flattenNeed e.ned) T.optne p hp x hx with h | h
    · exact uNew x (T.optM h).1
    · exact uNed x h
  have kM : HoonMap.get (unpM g') s.g.bo =
      some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩ := by
    rw [gU, gBlk, ite_eq_right (by omega), ite_eq_right (by omega), gLold _ (by omega), pBlk _ (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine congrArg some (renBlob_id _ _ (fun x hx => uNew x (by have := T.merM hx; omega)) (fun p hp x hx => ?_) rfl
      (fun x hx => by cases hx))
    rcases T.movsM hp hx with h | h
    · exact uNew x (by have := T.merM h; omega)
    · exact uPro x h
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
  have hWR : WalksRun O scry (unpM g') X' rq (unproxy s.g.cond) R sP.g.re wal fail (s.g.bo + 2) := by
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
    rcases free_bond hok he hR hc hsrc hbO (B := R) (by omega) pRe hokP pCond pSoft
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
      have hXpes := hXn (s.g.bo + 1) (by omega)
      have hXm := hXn s.g.bo (Nat.le_refl _)
      cases hcall : O.call st2 e.b true [S] tr2 scry with
      | none => rw [hcall] at hw; cases hw
      | some r0 =>
        obtain ⟨t0, s1⟩ := r0
        rw [hcall] at hw
        simp only [Option.bind_some] at hw
        rcases runOps_pes T hrb hcall with ⟨p, vs, m3, rfl, hpp, hr3, hg3, hk3⟩ | ⟨p, m3, rfl, hpp, hr3⟩ | ⟨hz, hr3⟩
        · have ew : w = some (Sum.inr (s1, storeParts e.pros vs mo3, tr2, jmp0 e.out)) := by
            simp only [afterParts, hpp, Option.map_some, Option.some.injEq] at hw
            exact hw.symm
          subst ew
          have ex : x = .inr (s1, storeParts e.pros vs mo3, tr2, jmp0 e.out) := (Option.some.inj hF).symm
          subst ex
          refine ⟨_, .inr (s1, storeParts e.pros vs (storeParts mer vs m3), tr2, jmp0 e.out), Flow.done _, ?_, ?_⟩
          · rw [hK]
            show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo + 1⟩ = _
            rw [runSoft_hopB kPes hXpes.1 hXpes.2 hr3,
              runSoft_mergeN kM hXm.1 hXm.2 T.movsE (by rw [T.merL, T.pvL]) (by rw [T.merL, hproL]) T.merN
                (fun y h1 h2 => by have := T.pvM h1; have := T.merM h2; omega)
                (fun y h1 h2 => by have := T.merM h1; have := hproR y h2; omega) s1 tr2 hg3]
            rfl
          · refine Or.inr ⟨rfl, rfl, rfl, ?_, hAo, fun r hr => by cases hr⟩
            intro y hy
            have hy1 : y < s.g.re := hy.1
            refine storeParts_point _ _ _ _ _ ?_
            rw [storeParts_get _ _ _ _ (fun h => by have := T.merM h; omega), hk3 y (by omega)]
            exact hAD' y hy
        · have ew : w = some (Sum.inl (Tone.two tr2, s1)) := by
            simp only [afterParts, hpp, Option.map_some, Option.some.injEq] at hw
            exact hw.symm
          subst ew
          have ex : x = .inl (Tone.two tr2, s1) := (Option.some.inj hF).symm
          subst ex
          refine ⟨_, .inl (Tone.two tr2, s1), Flow.done _, ?_, ⟨rfl, rfl⟩⟩
          rw [hK]
          show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo + 1⟩ = _
          rw [runSoft_hop_stop kPes hXpes.1 hXpes.2 hr3 (fun v h => by cases h)]
          rfl
        · have ew : w = some (Sum.inl (t0, s1)) := by
            cases t0 with
            | zero p => exact (hz p rfl).elim
            | one b =>
              simp only [afterParts, Option.map_some, Option.some.injEq] at hw
              exact hw.symm
            | two b =>
              simp only [afterParts, Option.map_some, Option.some.injEq] at hw
              exact hw.symm
          subst ew
          have ex : x = .inl (t0, s1) := (Option.some.inj hF).symm
          subst ex
          refine ⟨_, .inl (t0, s1), Flow.done _, ?_, ⟨rfl, rfl⟩⟩
          rw [hK]
          show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo + 1⟩ = _
          rw [runSoft_hop_stop kPes hXpes.1 hXpes.2 hr3 hz]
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
    have hrun' : (stepX O scry X ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩
        (rq.filter (·.o == e.plain)) st m tr ⟨args, e.plain⟩).bind (runCont (runSoft O (unpM s.g) X rq scry)) =
        some r := by
      rw [runSoft_eq] at hrun
      change (HoonMap.get (unpM s.g) e.plain).bind _ = _ at hrun
      rw [uP] at hrun
      exact hrun
    have hst : stepX O scry X ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩
        (rq.filter (·.o == e.plain)) st m tr ⟨args, e.plain⟩ =
        (evalPass args [] m).bind (blockRest O scry
          ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩ [] st tr) := by
      rw [stepX_inert hXp]
      exact (congrArg (fun l => blockStep O scry
        ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩ l st m tr ⟨args, e.plain⟩)
        hrqp).trans (blockStep_rest O scry _ [] st m tr ⟨args, e.plain⟩)
    cases args with
    | cons a l =>
      rw [hst] at hrun'
      simp [evalPass, evalPassLoop] at hrun'
    | nil =>
      have hst0 : stepX O scry X ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩
          (rq.filter (·.o == e.plain)) st m tr ⟨[], e.plain⟩ =
          blockRest O scry ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩ [] st tr m := by
        rw [hst]
        simp [evalPass, evalPassLoop]
      rw [hst0] at hrun'
      have hXm := hXn s.g.bo (Nat.le_refl _)
      cases hro : runOps O scry st m tr (softCallOps e (flattenNeed e.ned)) with
      | none => simp [blockRest, hro] at hrun'
      | some q =>
        rcases runOps_softCallAt (pa := e.pros) (pb := opt) hpne (by rw [T.optL, hproL])
            (mapM_read_agree hag _ hnedR) hro with
          ⟨vs, s0, hlv, rfl, hcl⟩ | ⟨ton, s0, hz, rfl, hcl⟩
        · refine ⟨_, .inr (s0, storeParts e.pros vs m, tr, jmp0 e.out), .inr (s0, storeParts e.pros vs m, tr, jmp0 e.out),
            .inr (s0, storeParts e.pros vs (storeParts mer vs (storeParts opt vs m')), tr, jmp0 e.out), uP, ?_,
            Flow.done _, ?_, ?_⟩
          · rw [hst0]
            simp [blockRest, hro, finStep]
          · rw [runSoft_hopB kPl hXp' hrqp hcl,
              runSoft_mergeN kM hXm.1 hXm.2 T.movsE (by rw [T.merL, T.optL]) (by rw [T.merL, hproL]) T.merN
                (fun y h1 h2 => by have := T.optM h1; have := T.merM h2; omega)
                (fun y h1 h2 => by have := T.merM h1; have := hproR y h2; omega) s0 tr
                (storeParts_hold opt vs m' T.optN (by rw [T.optL, hlv, hproL]))]
            rfl
          · refine Or.inl ⟨rfl, rfl, rfl, ?_, hC1out⟩
            intro y hy
            refine storeParts_point _ _ _ _ _ ?_
            rw [storeParts_get _ _ _ _ (fun h => by have := T.merM h; omega),
              storeParts_get _ _ _ _ (fun h => by have := T.optM h; omega)]
            exact hag y hy
        · refine ⟨_, .inl (ton, s0), .inl (ton, s0), .inl (ton, s0), uP, ?_, Flow.done _, ?_, ⟨rfl, rfl⟩⟩
          · rw [hst0]
            cases ton with
            | zero v => exact (hz v rfl).elim
            | one b => simp [blockRest, hro]
            | two b => simp [blockRest, hro]
          · rw [runSoft_hop_stop kPl hXp' hrqp hcl hz]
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
        · exact head_step E (fun r => ⟨rfl, rfl⟩) P e.head o e.last o _ _ _ (softOps_plain hc _).head uH kH uO (unpM_regs hok uH) hXh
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
only; the registers of `Text0` are taken, from `g2.re` to `R`; the blocks `merge` (at the old
`bo-gen`), `pes` and `fail0` are emitted and `plain` is rewritten, on a well formed state `sP0` without the open
calls; the walks of `+soft-cons` are emitted in front of `fail0` (`WalksConc`: they give the block `fail` and
the state `sP`); the rest goes by `+soft-free` on `sP`.  (PLAIN) `hbP` is needed for the order of the blocks of `sP`:
`plain`, which now jumps to `merge`, jumped to `out` before. -/
theorem kind0_static {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit mine o e s.g = some ((), g')) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    (hbP : HoonMap.get s.g.blocks e.plain =
      some ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩) :
    ∃ bH wal kon rub g2 sP0 fail sP R opt mer pv movs konP, Text0 e g2.re R opt mer pv movs konP ∧
      HoonMap.get s.g.blocks e.head = some bH ∧ bH.par = [] ∧ bH.fin = Termin.hop (jmp0 o) ∧
      HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ ∧
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
        some ((wal, kon, rub), g2) ∧
      g1.re ≤ g2.re ∧ rub < g2.re ∧
      sP0.g.re = R ∧ sP0.g.bo = s.g.bo + 3 ∧ sP0.g.cond = s.g.cond ∧
      (∀ x, HoonMap.get sP0.soft x = none) ∧ StOK sP0 ∧
      (∀ x, HoonMap.get sP0.g.blocks x =
        if x = s.g.bo + 2 then some ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩
        else if x = s.g.bo + 1 then
          some ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩
        else if x = e.plain then
          some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩
        else if x = s.g.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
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
  obtain ⟨opt, ga, ha, hp1⟩ := bindC_some hp1
  obtain ⟨e1, eo⟩ := regsN_spec _ _ _ _ ha
  subst e1
  obtain ⟨mer, gb, hb, hp1⟩ := bindC_some hp1
  obtain ⟨e1, em⟩ := regsN_spec _ _ _ _ hb
  subst e1
  obtain ⟨⟨o0, orest⟩, gl, hl, hp1⟩ := bindC_some hp1
  obtain ⟨eol, e1⟩ : opt = o0 :: orest ∧ gl = { { g2 with re := g2.re + e.ret.size } with
      re := g2.re + e.ret.size + e.ret.size } := by
    cases opt with
    | nil => cases hl
    | cons a l => cases hl; exact ⟨rfl, rfl⟩
  subst e1
  obtain ⟨movs, gc, hmv, hp1⟩ := bindC_some hp1
  obtain ⟨mv, hmv1, hmv2⟩ := Option.map_eq_some_iff.1 (show (movsOf mer e.pros).map _ = some (movs, gc) from hmv)
  cases hmv2
  obtain ⟨merge, gd, hm, hp1⟩ := bindC_some hp1
  obtain ⟨em1, egd⟩ := emitC_at (by exact hd2) hm
  subst em1
  obtain ⟨uu, ge, hem, hp1⟩ := bindC_some hp1
  have hdd : gd.drop = false := by rw [egd]; exact hd2
  have ege := emirC_at hdd hem
  subst egd
  subst ege
  obtain ⟨proPes, gp1, hr1, hp1⟩ := bindC_some hp1
  obtain ⟨e1, e2⟩ := reC_at hr1
  subst e1; subst e2
  obtain ⟨pv, gp2, hr2, hp1⟩ := bindC_some hp1
  obtain ⟨e1, epv⟩ := regsN_spec _ _ _ _ hr2
  subst e1
  obtain ⟨konP, gp3, hcv, hp1⟩ := bindC_some hp1
  have c1 := (conv_regs _ _ _ _ _ _ hcv).1
  generalize hR0 : gp3.re = R at c1
  subst c1
  have hde : g2.drop = false := hd2
  obtain ⟨ep, egp⟩ := emitC_at (by exact hde) hp1
  subst ep
  have T : Text0 e g2.re R opt mer pv movs konP := by
    have e2n : g2.re + e.ret.size + e.ret.size = g2.re + 2 * e.ret.size := by omega
    refine ⟨eo, em, ?_, hmv1, ⟨_, _, (by rw [← e2n]; exact hcv), ?_, rfl⟩⟩
    · rw [← e2n]; exact epv
    · show g2.re + e.ret.size + e.ret.size + 1 + e.ret.size = _
      omega
  have hR3 := T.le
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  have hdp : gp.drop = false := by rw [egp]; exact hde
  obtain ⟨ef, egf⟩ := emitC_at hdp hf1
  subst ef
  have ebp : gp.bo = s.g.bo + 2 := by rw [egp]; show g2.bo + 1 + 1 = _; rw [ebo]
  have egF : gf = { s.g with re := R, bo := s.g.bo + 3, blocks := HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put s.g.blocks s.g.bo (Blob.mk mer movs (Termin.hop (jmp0 e.out)))) e.plain (Blob.mk [] (softCallAt e (flattenNeed e.ned) opt) (Termin.hop ⟨opt.map some, s.g.bo⟩))) (s.g.bo + 1) (Blob.mk [] (softCallS e rub (g2.re + 2 * e.ret.size) :: konP) (Termin.hop ⟨pv.map some, s.g.bo⟩))) (s.g.bo + 2) (Blob.mk [] kon (Termin.hop (jmp0 (s.g.bo + 1)))) } := by
    have e2n : g2.re + 2 * e.ret.size = g2.re + e.ret.size + e.ret.size := by omega
    rw [egf, egp, eol, e2n]
    rw [hg2]
    rfl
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
        some ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩
      else if x = e.plain then
        some ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩
      else if x = s.g.bo then some ⟨mer, movs, Termin.hop (jmp0 e.out)⟩
      else HoonMap.get s.g.blocks x := by
    intro x
    rw [egF]
    simp only [HoonMap.get_put]
  have pRe : gf.re = R := by rw [egF]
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
  have hproR : ∀ r ∈ e.pros, r < s.g.re := (hok.soft.regs o e he).2 hk
  have hnedR : ∀ r ∈ flattenNeed e.ned, r < s.g.re := (hok.soft.regs o e he).1
  -- the blocks of the state, one by one
  have hcase : ∀ x b, HoonMap.get gf.blocks x = some b →
      (x = s.g.bo + 2 ∧ b = ⟨[], kon, Termin.hop (jmp0 (s.g.bo + 1))⟩) ∨
      (x = s.g.bo + 1 ∧ b = ⟨[], softCallS e rub (g2.re + 2 * e.ret.size) :: konP, Termin.hop ⟨pv.map some, s.g.bo⟩⟩) ∨
      (x = e.plain ∧ b = ⟨[], softCallAt e (flattenNeed e.ned) opt, Termin.hop ⟨opt.map some, s.g.bo⟩⟩) ∨
      (x = s.g.bo ∧ b = ⟨mer, movs, Termin.hop (jmp0 e.out)⟩) ∨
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
      SoftDom.ofNone hs0 hp0, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun o e he => (by rw [hs0 o] at he; cases he)⟩,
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
        simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap] at hy
        obtain ⟨p, hp, hd⟩ := hy
        have h1 := aliasDst_regs hd
        rcases List.mem_cons.1 hp with rfl | hp
        · rw [poleRegs_softCallS] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with h | h <;> omega
        · exact (T.konM hp h1).2
      · subst eb
        simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap] at hy
        obtain ⟨p, hp, hd⟩ := hy
        rcases softCallAt_regs T.optne p hp y (aliasDst_regs hd) with h | h
        · have := T.optM h; omega
        · have := hnedR y h; omega
      · subst eb
        simp only [Opt.blockDefs, List.mem_append, List.mem_filterMap] at hy
        rcases hy with h | h | ⟨p, hp, hd⟩
        · have := T.merM h; omega
        · have := T.merM h; omega
        · rcases T.movsM hp (aliasDst_regs hd) with h | h
          · have := T.merM h; omega
          · have := hproR y h; omega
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
        simp only [List.mem_append, List.mem_flatMap] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · rcases List.mem_cons.1 hp with rfl | hp
          · rw [poleRegs_softCallS] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with h | h <;> omega
          · exact (T.konM hp hy).2
        · have hy' : y ∈ pv := by rw [← args_some pv]; exact hy
          have := T.pvM hy'; omega
      · subst eb
        simp only [List.mem_append, List.mem_flatMap] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · rcases softCallAt_regs T.optne p hp y hy with h | h
          · have := T.optM h; omega
          · have := hnedR y h; omega
        · have hy' : y ∈ opt := by rw [← args_some opt]; exact hy
          have := T.optM hy'; omega
      · subst eb
        simp only [List.mem_append, List.mem_flatMap] at hy
        rcases hy with ⟨p, hp, hy⟩ | hy
        · rcases T.movsM hp hy with h | h
          · have := T.merM h; omega
          · have := hproR y h; omega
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
  refine ⟨bH, wal, kon, rub, g2, ⟨gf, HoonMap.empty, HoonMap.empty⟩, fail, _, R, opt, mer, pv,
    movs, konP, T, hbH, hpH, hfH, hbL, hcons, hre2,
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
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit mine o e s.g = some ((), g')) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbP : HoonMap.get s.g.blocks e.plain =
      some ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (jmp0 e.out)⟩)
    (hFY : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
    (hPN : ∀ r ∈ e.pros, HoonMap.get s.g.cond r = none)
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
  obtain ⟨bH, wal, kon, rub, g2, sP0, fail, sP, R, opt, mer, pv, movs, konP, T, hbH, hpH, hfH, hbL, hcons, hre2, hrub, pRe, pBo, pCond, pSoft,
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
      exact free0_run hok he hR hk hc hsrc hbH hpH hfH hbO hbL hbP hre2 T
        (cons_walks_regs hok hre1 hsrc hcons).2
               pRe pBo pCond pSoft pBlk hW hfold hg' hFY' hkonD hPN O scry X X' rq hp hrqo hXo hX hXh hXh' hXo' hXl
        hXl' hrql hXp hXp' hrqp hXn hLP hSB hNP (hSubj wal kon rub g2 hcons) Aft hAo hAn hAj hLive hXD

end Formalization.SkaModel.RunSpec
