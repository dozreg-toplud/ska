import lemmas.Ska.CompGenSix0

/-!
# `[4 p]` and `[3 p]` at an entry-free goal and under `%done`, and the contract on `Frag0`

README Gaps 12.39, item 12 (g).  Under `%next L th` with no entry the `%4`
case of `run` is `+collapse-lazy-atom` (`CollPre`), the block `[inc arg d]
hop th'` and the run of `p` under `%next (lazy-from-reg arg) (jmp0 o)`, a goal
with no entry, so `NextGC0` of `p` applies.  The steps are `four_pre`
(`CompFourLS.lean`), the semantics `incConv`, `collConv`, `toneNec`,
`NecC.anyGoal` (shared with the old relations' `incLB`, `collLS`).  The `%3`
case is the same with `+forl` and the block `[clq arg z o']` (`three_pre`,
`clqConv`, `CompThreeLS.lean`), or the operand at the goal itself when the
goal asks nothing (`wutConv`).

* `AgreeG.mono`.
* **`incG`**: the `RunOKGen` form of `incLB`.  `incLB` cannot be its
  instance: `RunOKGen` is defined in `CompGen.lean`, which imports
  `CompFourLS.lean` (and so do the users of `incLB`, `CompThreeLS.lean` and
  `CompDirectMLS.lean`); the two share their `sem` and `nec` parts instead.
* **`collG`**: the `RunOKGen` form of `collLS` at an entry-free goal (any
  flag `x`: there is no front).  `collLS` is not its instance: it holds at
  goals WITH entries (its fronts `FrontsS` read the collapse's register at
  each entry, `CollPre.at_`), which `collG` does not cover.
* **`closed0_n4 : Closed0N4`**: `[4 p]` at an entry-free goal, `p` in
  `NextGC0`.
* `RunOKGen.wutNone`, **`clqG`** (the `RunOKGen` forms of `RunOKLS.wutNone`
  at an entry-free goal and of `clqLB`, sharing `wutConv`, `clqConv`,
  `toneNec`), **`closed0_n3 : Closed0N3`**.
* **`unaryGD_ok`**: the `RunOKGen` -> `RunOKGD` form of `unaryGTB_ok`
  (sharing `unaryConv`, `CompFourTop.lean`); **`cm2_done_n4`**,
  **`cm2_done_n3`**: `[4 p]`, `[3 p]` under `%done` from `four_done_pre`,
  `three_done_pre` (shared with `four_doneB`, `three_doneB`).
* `OpenAtDone`, `doneGS_frag0`, **`contract_frag0_of6`**: the contract on
  `Frag0` at every root whose `%done` spine (the root, or the `q` of a `[7 p
  q]` root, recursively) is not a `%6`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem AgreeG.mono {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
    {cf : Map (Nat × List Nat)} {ned : Need} {g0 g0' g1 : Gen Map} {laz : Lazy S} {s0 s : Noun}
    (h : AgreeG lib O c gul st t cf ned g0 g1 laz s0 s) (hb : g0.bo ≤ g0'.bo) :
    AgreeG lib O c gul st t cf ned g0' g1 laz s0 s :=
  ⟨fun o h0 h1 hn => h.1 o (by omega) h1 hn, fun o ho l => h.2 o ho (by omega)⟩

/-- **The block of the increment behind the operand's run, `RunOKGen`**
(`incLB` for the new relation, any flags, the result's labels possibly
repeated): `RunOKGen` of the operand under `%next (lazy-from-reg g2.re)
(jmp0 g2.bo)` from the state with the block `[inc g2.re pro] hop th'` at
`g2.bo`, with `GrowU`, is `RunOKGen` of `[4 fb]` under `%next
(lazy-from-reg pro) (jmp0 th')` from the state before. -/
theorem incG {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb : Noun} (M : MinkC4 lib P f fb)
    {g2 g3 g' : Gen Map} {nex : NextL S} {th' pro : Nat} {Q : Wit} {x y : Bool}
    (hpro : pro < g2.re) (hpk : HoonMap.get g2.cond pro = Option.none) (cb2 : CondBelow g2)
    (r3 : g3.re = g2.re + 1) (b3 : g3.bo = g2.bo + 1) (cn3 : g3.cond = g2.cond) (E3 : Ext g2 g3)
    (G3 : GrowU g2 g3) (Gu : GrowU g3 g')
    (k3o : HoonMap.get g3.blocks g2.bo = some ⟨[], [Pole.inc g2.re pro], Termin.hop (jmp0 th')⟩)
    (R : RunOKGen lib N P fb (ofSure (lazyReg g2.re)) (jmp0 g2.bo) Q x g3 g' nex) :
    RunOKGen lib N P f (ofSure (lazyReg pro)) (jmp0 th') atomWit y g2 g' nex := by
  have e0 : entries (ofSure (lazyReg g2.re : Sure S)) = [] := entries_ofSure _
  have e1 : entries (ofSure (lazyReg pro : Sure S)) = [] := entries_ofSure _
  have rl := R.re
  have bl := R.bo
  have kN : HoonMap.get g'.blocks g2.bo = some ⟨[], [Pole.inc g2.re pro], Termin.hop (jmp0 th')⟩ := by
    rw [R.keep _ (by omega) (by rw [e0]; simp)]; exact k3o
  have lab' : ∀ e ∈ entries nex.laz, g3.bo ≤ e.1 := fun e he => by
    rcases (R.labs e he).1 with h | h
    · rw [e0] at h; cases h
    · exact h.1
  have hn2 : g2.bo ∉ (entries nex.laz).map Prod.fst := fun hm => by
    obtain ⟨e, he, ee⟩ := List.mem_map.mp hm; have := lab' e he; omega
  refine { re := by omega, bo := by omega, drop := R.drop.trans E3.2.2.1, keep := fun o ho hn => ?_,
           grow := (G3.trans Gu).toG, cfr := (condFresh_of_eq (by omega) cn3).trans R.cfr, lo := R.lo,
           hi := R.hi, ent := ?_, regs := fun r hr => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun r hr => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨(by have := lab' e he; omega),
             (R.labs e he).1.elim (fun h => (by rw [e0] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := fun s v d w r hq hr => (by obtain ⟨_, rfl⟩ := hq; exact hr.elim),
           ncond := R.ncond, econd := R.econd, fronts := fun e he => (by rw [e1] at he; cases he),
           nec := fun s hs hf => toneNec (T := incTone) (fun _ => rfl) M.fwd M.bwd hs
             (fun _ q h => absurd (fitsS_lazyReg _ q) h) (R.nec s hs hf),
           front := fun a ha => (by simp [e1] at ha),
           sem := ?_, semB := ?_ }
  · rw [R.keep o (by omega) (by rw [e0]; simp), E3.2.2.2 o ho]
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, kN, rfl, rfl⟩
  · rcases R.regs r hr with h | h
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 r hr with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    obtain ⟨n', hn', rb, hb, rfl⟩ := M.fwd hs hm
    exact incConv hpro hpk cb2 r3 cn3 rl R.cfr (by omega) hn2 kN hcf (ag st t).1 hned htr
      (R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn') st t tm s0 s rb hI htr hs hb
        (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rb, hmb, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn res hres
    exact ⟨_, M.bwd hs hmb, incConv hpro hpk cb2 r3 cn3 rl R.cfr (by omega) hn2 kN hcf (ag st t).1 hned htr G⟩

/-- **`+collapse-lazy-atom` in front of the rest of `[4 p]`, `RunOKGen`, at an
entry-free goal** (`collLS` for the new relation, there with no entry):
`CollPre` from `g0` to `g2` with the register `r` and the label `there`, and
`RunOKGen` of the rest under `%next (lazy-from-reg r) (jmp0 there)` with
`GrowU`, give `RunOKGen` under `%next L th` with the witness `fourWit L r`,
any flag. -/
theorem collG {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {g0 g2 g1 gL : Gen Map}
    {r there : Nat} {nex : NextL S} {x : Bool} (CP : CollPre L th g0 g2 r there) (hL : entries L = [])
    (hu : UpBelow g0) (Gu : GrowU g2 g1)
    (hLbo : gL.bo = g2.bo) (hLbl : gL.blocks = g2.blocks) (hLd : gL.drop = g2.drop) (hL0 : g0.re ≤ gL.re)
    (hre : g2.re ≤ g1.re) (hcfr : CondFresh g2 g1)
    (R : RunOKGen lib N P f (ofSure (lazyReg r)) (jmp0 there) atomWit false gL g1 nex) :
    RunOKGen lib N P f L th (fourWit L r) x g0 g1 nex := by
  have e2 : entries (ofSure (lazyReg r : Sure S)) = [] := entries_ofSure _
  have bl : g2.bo ≤ g1.bo := by rw [← hLbo]; exact R.bo
  have Re : Ext g2 g1 := ⟨hre, bl, by rw [R.drop, hLd], fun o ho => by
    rw [R.keep o (by rw [hLbo]; exact ho) (by rw [e2]; simp), hLbl]⟩
  have rl := hre
  have rL := R.re
  have c1 := CP.le
  have c2 := CP.bo1
  have rlt := CP.rlt
  have hth : th.args = [] := CP.args
  have lab' : ∀ e ∈ entries nex.laz, g2.bo ≤ e.1 := fun e he =>
    (R.labs e he).1.elim (fun h => by rw [e2] at h; cases h) (fun h => by rw [← hLbo]; exact h.1)
  refine { re := by omega, bo := by omega, drop := Re.2.2.1.trans CP.drop,
           keep := fun o ho hn' => (by rw [Re.2.2.2 o (by omega), CP.other o ho hn']),
           grow := ((CP.grow.toU hu).trans Gu).toG, cfr := CP.pfor.1.trans hcfr, lo := R.lo, hi := R.hi,
           ent := ?_, regs := fun y hy => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun y hy => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨by have := lab' e he; omega,
             (R.labs e he).1.elim (fun h => (by rw [e2] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := ?_, ncond := R.ncond, econd := R.econd,
           fronts := fun e he => (by rw [hL] at he; cases he),
           nec := fun s hs hf => (R.nec s hs hf).anyGoal,
           front := fun a ha => (by simp [hL] at ha),
           sem := ?_, semB := ?_ }
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rcases CP.shape with ⟨eth, -⟩ | ⟨eth, ebo, -, F, hF, -⟩
      · exact Or.inr (by rw [e, eth]; exact jmp0_of_args hth)
      · rw [e, eth]; exact Or.inl ⟨_, (Re.2.2.2 g0.bo (by omega)).trans hF, rfl, rfl⟩
  · rcases R.regs y hy with h | h
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; subst h
      rcases CP.rreg with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 y hy with ⟨e0, h0, _⟩ | h | h
    · rw [e2] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; subst h
      rcases CP.rreg with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h', by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · intro s v d w y hq hy
    obtain ⟨_, ⟨_, rfl⟩ | ⟨hin, rfl, _⟩⟩ := hq
    · exact hy.elim
    · simp only [NMem] at hy; subst hy; exact ⟨CP.rreg.resolve_left hin, by omega⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    exact collConv CP Re hcfr lab' hL0 hcf (ag st t).1 hned htr
      (R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm
        (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rt, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn res hres
    exact ⟨rt, hm, collConv CP Re hcfr lab' hL0 hcf (ag st t).1 hned htr G⟩

/-- **`[4 p]` at an entry-free goal, no premise**: `four_pre`, the operand's
`NextGC0` under `%next (lazy-from-reg arg) (jmp0 o)` (`premG_ofSure`),
`incG`, `collG`; the tags as `tagCA_callTreeA`'s `%4` case. -/
theorem closed0_n4 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N4 S Map lib N env := by
  intro fb p hp Hp P sup region g0 g1 L th nex H hL hr
  have M : MinkC4 lib P (C (A 4) fb) fb := minkC4_four lib P fb
  have hb0 := H.bo
  have hj := H.goal.jmp
  obtain ⟨a, gA, d, th', g2, gE, hc2, hm, hgE, CP, t1, t2, hreE, hboE, hcnE, hdE, E2E, G2E, hbE, h⟩ :=
    four_pre (p := p) H.drop H.cb (fun x hx => H.goal.sregs x hx) (fun x hx => H.nc x hx) (by rw [hL]; simp)
      (fun e he => by rw [hL] at he; cases he) (fun e he => by rw [hL] at he; cases he) H.bo hj.1 hj.2 hr
  have c1 := CP.le
  have c2 := CP.bo1
  have GU2 : GrowU g0 g2 := CP.grow.toU H.up
  have hu2 : UpBelow g2 := GU2.up H.up
  have GU : GrowU g2 gE := G2E.toU hu2
  have cb2 : CondBelow g2 := CP.pfor.1.below H.cb
  have cbE : CondBelow gE := fun x hx => by rw [hcnE] at hx; have := cb2 x hx; omega
  have Pp : PremG (Map := Map) (ofSure (lazyReg g2.re : Sure S)) (jmp0 g2.bo) gE :=
    premG_ofSure (by omega) (by omega) (by omega) trivial
      (fun x hx => by
        simp only [lazyReg, NMem] at hx; subst hx
        exact ⟨by omega, by rw [hcnE]; exact condBelow_none cb2 (Nat.le_refl _)⟩)
      trivial hdE (GU.up hu2) ((H.clr.growU GU2).growU GU) cbE
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := Hp P Pp (entries_ofSure _) h
  have RA := incG (y := false) M CP.rlt CP.rkey cb2 hreE hboE hcnE E2E GU gup hbE Rp
  have RS := collG (x := false) CP hL H.up (GU.trans gup) rfl rfl rfl CP.le RA.re RA.cfr RA
  -- the tags of the steps before the operand's run
  have Sa := TagCS.of_st (R := region) (collapseL_tag hc2 (fun e he => by rw [hL] at he; cases he))
  have Sb : TagCS region gA g2 := TagCS.of_k (by unfold collPick; kt) (by unfold collPick; kc)
    (by unfold collPick; kd) hm
  have Sc := TagCS.of_k (R := region) KT.re' KC.re' KD.re' (re_apply g2)
  have Sd := TagCS.of_k (R := region) (KT.emit' _) (KC.emit' _) (KD.emit' _)
    (emit_apply ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ { g2 with re := g2.re + 1 })
  rw [← hgE] at Sd
  have hre1 := Rp.re
  refine ⟨_, RS, GU2.trans (GU.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
    Sa.trans (Sb.trans (Sc.trans (Sd.trans Tp))), Ep⟩
  rcases Resp.eat e he y hy with ⟨e0, h0, _⟩ | h | h
  · rw [entries_ofSure] at h0; cases h0
  · simp only [ofSure, sure_mk, lazyReg, NMem] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

/-! ## `[3 p]` at an entry-free goal -/

/-- **`[3 p]` under an entry-free goal that asks nothing, `RunOKGen`**
(`RunOKLS.wutNone` for the new relation, there with no entry, so no front):
the operand's run under the goal itself, with `wutWit`; its `nec` is
`toneNec`, its `sem` `wutConv`. -/
theorem RunOKGen.wutNone {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {x : Bool} {g0 g1 : Gen Map} {nex : NextL S} (M : MinkC3 lib P f fb) (hn : noneEquivalentL L = true)
    (hL : entries L = []) (R : RunOKGen lib N P fb L th Q x g0 g1 nex) :
    RunOKGen lib N P f L th (wutWit Q) x g0 g1 nex := by
  obtain ⟨hsn, hsl⟩ := noneEq_sure hn
  have hfitL : ∀ v, FitsS L.sure v := fun v => ⟨by rw [hsn]; trivial, looks_one hsl v⟩
  refine { R with
           dreg := fun s v d w r hq hr => (by obtain ⟨u, hq, -⟩ := hq; exact R.dreg s u d w r hq hr),
           nec := fun s hs hf => toneNec (T := fun _ => wutTone) (fun _ => rfl) M.fwd M.bwd hs
             (fun _ q h => absurd (hfitL q) h) (R.nec s hs hf),
           front := fun a ha => (by simp [hL] at ha), sem := ?_, semB := ?_ }
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn'
    obtain ⟨n', hn'', rb, hb, rfl⟩ := M.fwd hs hm
    exact wutConv hsn hfitL rb (R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn'') st t tm s0 s rb hI
      htr hs hb ag hned regs hh hn')
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn' res hres
    obtain ⟨rb, hmb, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn'
      res hres
    exact ⟨_, M.bwd hs hmb, wutConv hsn hfitL rb G⟩

/-- **`+forl` and the `clq` block behind the operand's run, `RunOKGen`**
(`clqLB` for the new relation, any flags, the result's labels possibly
repeated, as `incG`); its `sem` is `clqConv`, its `nec` `toneNec`. -/
theorem clqG {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb : Noun} (M : MinkC3 lib P f fb)
    {g2 g3 gE g' : Gen Map} {nex : NextL S} {r there z o' : Nat} {Q : Wit} {x y : Bool}
    (hr : r < g2.re) (hrk : HoonMap.get g2.cond r = Option.none) (cb2 : CondBelow g2) (d2 : g2.drop = false)
    (hF : (forl r there : CM Map (Nat × Nat)) g2 = some ((z, o'), g3)) (c3 : g3.cond = g2.cond)
    (rE : gE.re = g3.re + 1) (bE : gE.bo = g3.bo + 1) (cE : gE.cond = g3.cond) (E3 : Ext g3 gE)
    (G : GrowU g2 gE) (Gu : GrowU gE g')
    (kc : HoonMap.get gE.blocks g3.bo = some ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩)
    (R : RunOKGen lib N P fb (ofSure (lazyReg g3.re)) (jmp0 g3.bo) Q x gE g' nex) :
    RunOKGen lib N P f (ofSure (lazyReg r)) (jmp0 there) atomWit y g2 g' nex := by
  obtain ⟨E23, r3, b3, -⟩ := forl_ok hF hr
  have E2E := E23.trans E3
  have e0 : entries (ofSure (lazyReg g3.re : Sure S)) = [] := entries_ofSure _
  have e1 : entries (ofSure (lazyReg r : Sure S)) = [] := entries_ofSure _
  have rl := R.re
  have bl := R.bo
  have hk : ∀ o, o < gE.bo → HoonMap.get g'.blocks o = HoonMap.get gE.blocks o :=
    fun o ho => R.keep o ho (by rw [e0]; simp)
  have kN : HoonMap.get g'.blocks g3.bo = some ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩ := by
    rw [hk _ (by omega)]; exact kc
  have lab' : ∀ e ∈ entries nex.laz, gE.bo ≤ e.1 := fun e he => by
    rcases (R.labs e he).1 with h | h
    · rw [e0] at h; cases h
    · exact h.1
  refine { re := by omega, bo := by omega, drop := R.drop.trans E2E.2.2.1, keep := fun o ho hn => ?_,
           grow := (G.trans Gu).toG, cfr := (condFresh_of_eq (by omega) (cE.trans c3)).trans R.cfr, lo := R.lo,
           hi := R.hi, ent := ?_, regs := fun r' hr' => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun r' hr' => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨(by have := lab' e he; omega),
             (R.labs e he).1.elim (fun h => (by rw [e0] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := fun s v d w r' hq hr' => (by obtain ⟨_, rfl⟩ := hq; exact hr'.elim),
           ncond := R.ncond, econd := R.econd, fronts := fun e he => (by rw [e1] at he; cases he),
           nec := fun s hs hf => toneNec (T := fun _ => wutTone) (fun _ => rfl) M.fwd M.bwd hs
             (fun _ q h => absurd (fitsS_lazyReg _ q) h) (R.nec s hs hf),
           front := fun a ha => (by simp [e1] at ha), sem := ?_, semB := ?_ }
  · rw [R.keep o (by omega) (by rw [e0]; simp), E2E.2.2.2 o ho]
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, kN, rfl, rfl⟩
  · rcases R.regs r' hr' with h | h
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 r' hr' with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hOF st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    obtain ⟨n', hn', rb, hb, rfl⟩ := M.fwd hs hm
    exact clqConv hr hrk cb2 d2 hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1 hned
      (R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hOF hn') st t tm s0 s rb hI htr hs hb
        (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rb, hmb, G'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn res hres
    exact ⟨_, M.bwd hs hmb, clqConv hr hrk cb2 d2 hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1 hned G'⟩

/-- **`+forl` and the `eqq` block behind the pair's run, `RunOKGen`**
(`eqqLB` for the new relation, any flags; its `sem` is `eqqConv`, its `nec`
`fiveNec`): the result from a state `gL` with the blocks of `g2` and the
registers below `a` (the pair writes `a`, `a+1`). -/
theorem eqqG {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun} (M : MinkC5 lib P f fb fc)
    (hfb : ∃ a b, fb = C a b)
    {g2 g3 gE g' gL : Gen Map} {nex : NextL S} {r there z o' a : Nat} {Q : Wit} {x y : Bool}
    (hr : r < g2.re) (hrk : HoonMap.get g2.cond r = Option.none) (cb2 : CondBelow g2) (d2 : g2.drop = false)
    (ha : a + 2 ≤ g2.re) (hak : HoonMap.get g2.cond a = Option.none)
    (hak1 : HoonMap.get g2.cond (a + 1) = Option.none)
    (hLre : gL.re ≤ a) (hLbo : gL.bo = g2.bo) (hLbl : gL.blocks = g2.blocks) (hLc : gL.cond = g2.cond)
    (hLd : gL.drop = g2.drop)
    (hF : (forl r there : CM Map (Nat × Nat)) g2 = some ((z, o'), g3)) (c3 : g3.cond = g2.cond)
    (rE : gE.re = g3.re) (bE : gE.bo = g3.bo + 1) (cE : gE.cond = g3.cond) (E3 : Ext g3 gE)
    (G : GrowU g2 gE) (Gu : GrowU gE g')
    (kc : HoonMap.get gE.blocks g3.bo = some ⟨[], [], Termin.eqq a (a + 1) (jmp0 z) (jmp0 o')⟩)
    (R : RunOKGen lib N P (C fb fc) (ofSure (pairReg a)) (jmp0 g3.bo) Q x gE g' nex) :
    RunOKGen lib N P f (ofSure (lazyReg r)) (jmp0 there) atomWit y gL g' nex := by
  obtain ⟨E23, r3, b3, -⟩ := forl_ok hF hr
  have E2E := E23.trans E3
  have e0 : entries (ofSure (pairReg a : Sure S)) = [] := entries_ofSure _
  have e1 : entries (ofSure (lazyReg r : Sure S)) = [] := entries_ofSure _
  have rl := R.re
  have bl := R.bo
  have hk : ∀ o, o < gE.bo → HoonMap.get g'.blocks o = HoonMap.get gE.blocks o :=
    fun o ho => R.keep o ho (by rw [e0]; simp)
  have kN : HoonMap.get g'.blocks g3.bo = some ⟨[], [], Termin.eqq a (a + 1) (jmp0 z) (jmp0 o')⟩ := by
    rw [hk _ (by omega)]; exact kc
  have lab' : ∀ e ∈ entries nex.laz, gE.bo ≤ e.1 := fun e he => by
    rcases (R.labs e he).1 with h | h
    · rw [e0] at h; cases h
    · exact h.1
  have GL : GrowU gL gE := growU_congrL hLbo hLbl hLd G
  refine { re := by omega, bo := by omega, drop := R.drop.trans (E2E.2.2.1.trans hLd.symm),
           keep := fun o ho hn => ?_, grow := (GL.trans Gu).toG,
           cfr := condFresh_low ((condFresh_of_eq (by omega) (cE.trans c3)).trans R.cfr) hLc (by omega),
           lo := R.lo, hi := R.hi, ent := ?_, regs := fun r' hr' => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun r' hr' => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨(by have := lab' e he; omega),
             (R.labs e he).1.elim (fun h => (by rw [e0] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := fun s v d w r' hq hr' => (by obtain ⟨_, rfl⟩ := hq; exact hr'.elim),
           ncond := R.ncond, econd := R.econd, fronts := fun e he => (by rw [e1] at he; cases he),
           nec := fun s hs hf => fiveNec M hfb hs (R.nec s hs hf),
           front := fun a ha => (by simp [e1] at ha), sem := ?_, semB := ?_ }
  · rw [R.keep o (by omega) (by rw [e0]; simp), E2E.2.2.2 o (by omega), hLbl]
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, kN, rfl, rfl⟩
  · rcases R.regs r' hr' with h | h
    · simp only [ofSure, sure_mk, pairReg, NMem] at h
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 r' hr' with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · simp only [ofSure, sure_mk, pairReg, NMem] at h
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hOF st t tm s0 s r' hI htr hs hm ag hned regs hh hn
    obtain ⟨n', hn', rb, e1', H⟩ := M.fwd hs hm
    have hF' := oracleFwd_le hOF (show n' + 1 ≤ n by omega)
    have Gp : ∀ r', minkF lib gul (n' + 1) tm s (C fb fc) = some r' → _ := fun r' e =>
      R.sem cf hcf c ned σ Inv ν O (n' + 1) gul hN hS hF' st t tm s0 s r' hI htr hs e
        (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn
    rcases H with ⟨hnz, rfl⟩ | ⟨u, rfl, rc, e2, H⟩
    · exact goalSemCMD_nz hnz (Gp _ ((consStep hfb e1').1 hnz))
    · rcases H with ⟨hnz, rfl⟩ | ⟨v, rfl, rfl⟩
      · exact goalSemCMD_nz hnz (Gp _ (((consStep hfb e1').2 u rfl _ e2).1 hnz))
      · exact eqqConv hr hrk cb2 d2 ha hak hak1 hLre hLbo hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1
          hned (Gp _ (((consStep hfb e1').2 u rfl _ e2).2 v rfl))
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rp, hm, G'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn res hres
    rcases consMink_cases5 M hfb hs hm with ⟨hnz, hmf⟩ | ⟨u, v, rfl, hu, hv⟩
    · exact ⟨rp, hmf, goalSemCMD_nz hnz G'⟩
    · exact ⟨_, ((M.bwd hs hu).2 u _ rfl hv).2 v rfl,
        eqqConv hr hrk cb2 d2 ha hak hak1 hLre hLbo hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1 hned G'⟩

/-- **`[5 fb fc]` at an entry-free goal that asks nothing, `RunOKGen`**
(`equLS` for the new relation, there with no entry, so no front): the block
`[equ a a+1] hop th` at `g0.bo` behind the pair's run under `%next [this a
this a+1] (jmp0 g0.bo)`, `a = g0.re`; its `sem` is `equConv`, its `nec`
`fiveNec`. -/
theorem equG {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun} (M : MinkC5 lib P f fb fc)
    (hfb : ∃ a b, fb = C a b) {L : Lazy S} {th : Jmp} {g0 g3 g' : Gen Map} {nex : NextL S} {Q : Wit} {x y : Bool}
    (hn : noneEquivalentL L = true) (hL : entries L = []) (hta : th.args = []) (cb0 : CondBelow g0)
    (r3 : g3.re = g0.re + 2) (b3 : g3.bo = g0.bo + 1) (cn3 : g3.cond = g0.cond) (E3 : Ext g0 g3)
    (G3 : GrowU g0 g3) (Gu : GrowU g3 g')
    (k3o : HoonMap.get g3.blocks g0.bo = some ⟨[], [Pole.equ g0.re (g0.re + 1)], Termin.hop (jmp0 th.there)⟩)
    (R : RunOKGen lib N P (C fb fc) (ofSure (pairReg g0.re)) (jmp0 g0.bo) Q x g3 g' nex) :
    RunOKGen lib N P f L th atomWit y g0 g' nex := by
  obtain ⟨hsn, hsl⟩ := noneEq_sure hn
  have e0 : entries (ofSure (pairReg g0.re : Sure S)) = [] := entries_ofSure _
  have rl := R.re
  have bl := R.bo
  have kN : HoonMap.get g'.blocks g0.bo = some ⟨[], [Pole.equ g0.re (g0.re + 1)], Termin.hop (jmp0 th.there)⟩ := by
    rw [R.keep _ (by omega) (by rw [e0]; simp)]; exact k3o
  have lab' : ∀ e ∈ entries nex.laz, g3.bo ≤ e.1 := fun e he => by
    rcases (R.labs e he).1 with h | h
    · rw [e0] at h; cases h
    · exact h.1
  refine { re := by omega, bo := by omega, drop := R.drop.trans E3.2.2.1, keep := fun o ho hn' => ?_,
           grow := (G3.trans Gu).toG, cfr := (condFresh_of_eq (by omega) cn3).trans R.cfr, lo := R.lo,
           hi := R.hi, ent := ?_, regs := fun r hr => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun r hr => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨(by have := lab' e he; omega),
             (R.labs e he).1.elim (fun h => (by rw [e0] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := fun s v d w r hq hr => (by obtain ⟨_, rfl⟩ := hq; exact hr.elim),
           ncond := R.ncond, econd := R.econd, fronts := fun e he => (by rw [hL] at he; cases he),
           nec := fun s hs hf => fiveNec M hfb hs (R.nec s hs hf),
           front := fun a ha => (by simp [hL] at ha), sem := ?_, semB := ?_ }
  · rw [R.keep o (by omega) (by rw [e0]; simp), E3.2.2.2 o ho]
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, kN, rfl, rfl⟩
  · rcases R.regs r hr with h | h
    · simp only [ofSure, sure_mk, pairReg, NMem] at h
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 r hr with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · simp only [ofSure, sure_mk, pairReg, NMem] at h
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hOF st t tm s0 s r' hI htr hs hm ag hned regs hh hn0
    obtain ⟨n', hn', rb, e1', H⟩ := M.fwd hs hm
    have hF' := oracleFwd_le hOF (show n' + 1 ≤ n by omega)
    have Gp : ∀ r', minkF lib gul (n' + 1) tm s (C fb fc) = some r' → _ := fun r' e =>
      R.sem cf hcf c ned σ Inv ν O (n' + 1) gul hN hS hF' st t tm s0 s r' hI htr hs e
        (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn0
    rcases H with ⟨hnz, rfl⟩ | ⟨u, rfl, rc, e2, H⟩
    · exact goalSemCMD_nz hnz (Gp _ ((consStep hfb e1').1 hnz))
    · rcases H with ⟨hnz, rfl⟩ | ⟨v, rfl, rfl⟩
      · exact goalSemCMD_nz hnz (Gp _ (((consStep hfb e1').2 u rfl _ e2).1 hnz))
      · exact equConv hn hta cb0 r3 cn3 rl bl R.cfr kN lab' (by omega) hcf (ag st t).1 hned
          (Gp _ (((consStep hfb e1').2 u rfl _ e2).2 v rfl))
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn0 res hres
    obtain ⟨rp, hm, G'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').mono (by omega)) hned regs hh hn0 res hres
    rcases consMink_cases5 M hfb hs hm with ⟨hnz, hmf⟩ | ⟨u, v, rfl, hu, hv⟩
    · exact ⟨rp, hmf, goalSemCMD_nz hnz G'⟩
    · exact ⟨_, ((M.bwd hs hu).2 u _ rfl hv).2 v rfl,
        equConv hn hta cb0 r3 cn3 rl bl R.cfr kN lab' (by omega) hcf (ag st t).1 hned G'⟩

/-- **`[3 p]` at an entry-free goal, no premise**: at a goal that asks
nothing the operand's own `NextGC0` at the goal (`RunOKGen.wutNone`), else
`three_pre`, the operand's `NextGC0` under `%next (lazy-from-reg arg) (jmp0
o)` (`premG_ofSure`), `clqG`, `collG`; the tags as `tagCA_callTreeA`'s `%3`
case. -/
theorem closed0_n3 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N3 S Map lib N env := by
  intro fb p hp Hp P sup region g0 g1 L th nex H hL hr
  have M : MinkC3 lib P (C (A 3) fb) fb := minkC3_three lib P fb
  by_cases en : noneEquivalentL L = true
  · have hr' := hr
    rw [runLC_n3_next, if_pos en] at hr'
    obtain ⟨Q, R, gu, Res, Tg, Te⟩ := Hp P H hL hr'
    exact ⟨_, R.wutNone M en hL, gu, Res, Tg, Te⟩
  have hb0 := H.bo
  have hj := H.goal.jmp
  obtain ⟨r, o, gA, z, o', g3, gE, hc2, h3, hgE, CP, hth', c3, d2, hreE, hboE, hcnE, hdE, E3E, GAE, hbE, h⟩ :=
    three_pre (p := p) H.drop H.cb (fun x hx => H.goal.sregs x hx) (fun x hx => H.nc x hx) (by rw [hL]; simp)
      (fun e he => by rw [hL] at he; cases he) (fun e he => by rw [hL] at he; cases he) H.bo hj.1 hj.2 en hr
  have c1 := CP.le
  have c2 := CP.bo1
  obtain ⟨E23, r3, b3, -⟩ := forl_ok h3 CP.rlt
  have GUA : GrowU g0 gA := CP.grow.toU H.up
  have huA : UpBelow gA := GUA.up H.up
  have GU : GrowU gA gE := GAE.toU huA
  have cbA : CondBelow gA := CP.pfor.1.below H.cb
  have cbE : CondBelow gE := fun x hx => by rw [hcnE, c3] at hx; have := cbA x hx; omega
  have Pp : PremG (Map := Map) (ofSure (lazyReg g3.re : Sure S)) (jmp0 g3.bo) gE :=
    premG_ofSure (by omega) (by omega) (by omega) trivial
      (fun x hx => by
        simp only [lazyReg, NMem] at hx; subst hx
        exact ⟨by omega, by rw [hcnE, c3]; exact condBelow_none cbA (by omega)⟩)
      trivial hdE (GU.up huA) ((H.clr.growU GUA).growU GU) cbE
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := Hp P Pp (entries_ofSure _) h
  have RA := clqG (y := false) M CP.rlt CP.rkey cbA d2 h3 c3 hreE hboE hcnE E3E GU gup hbE Rp
  have RS := collG (x := false) CP hL H.up (GU.trans gup) rfl rfl rfl CP.le RA.re RA.cfr RA
  -- the tags of the steps before the operand's run
  have Sa := TagCS.of_st (R := region) (collapseL_tag hc2 (fun e he => by rw [hL] at he; cases he))
  have Sb := TagCS.of_k (R := region) (kt_forl _ _) (kc_forl _ _) (kd_forl _ _) h3
  have Sc := TagCS.of_k (R := region) KT.re' KC.re' KD.re' (re_apply g3)
  have Sd := TagCS.of_k (R := region) (KT.emit' _) (KC.emit' _) (KD.emit' _)
    (emit_apply ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩ { g3 with re := g3.re + 1 })
  rw [← hgE] at Sd
  have hre1 := Rp.re
  refine ⟨_, RS, GUA.trans (GU.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
    Sa.trans (Sb.trans (Sc.trans (Sd.trans Tp))), Ep⟩
  rcases Resp.eat e he y hy with ⟨e0, h0, _⟩ | h | h
  · rw [entries_ofSure] at h0; cases h0
  · simp only [ofSure, sure_mk, lazyReg, NMem] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

/-! ## `[5 p q]` at an entry-free goal -/

/-- **`[5 p q]` at an entry-free goal, no premise** (`lokS_five_run` for the
new relation): the registers `r-p = g0.re`, `r-q = g0.re + 1`; at a goal
that asks nothing the block `[equ r-p r-q] hop th` (`equG`), else the
collapse (`CollPre.lower` from after the registers), `+forl`, the block
`[eqq r-p r-q z o']` (`eqqG` from the state `gL` after the collapse with
the registers of `g0`), `collG`; the pair `[p q]` under `%next [this r-p
this r-q]` is the cons with given halves (`pairG0`). -/
theorem closed0_n5 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N5 S Map lib N env := by
  intro fp fq p q hp hq Hp Hq P sup region g0 g1 L th nex H hL hr
  have M : MinkC5 lib P (n3 (A 5) fp fq) fp fq := minkC5_five lib P fp fq
  have hfb := genFrag6_cell hp.to6
  have hb0 := H.bo
  have hj := H.goal.jmp
  have hta := H.ta
  obtain ⟨o, gE, nexF, g4, nexF', g5, nexS, g6, hE, k4, k5, k6, k7⟩ := runLC_n5_split hr
  obtain ⟨g0', hg0'⟩ : ∃ g : Gen Map, g = { { g0 with re := g0.re + 1 } with re := g0.re + 1 + 1 } := ⟨_, rfl⟩
  have Sa : TagCS region g0 g0' := by
    rw [hg0']
    exact (TagCS.of_k KT.re' KC.re' KD.re' (re_apply g0)).trans (TagCS.of_k KT.re' KC.re' KD.re' (re_apply _))
  rw [← hg0'] at hE
  have r0' : g0'.re = g0.re + 2 := by rw [hg0']
  have b0' : g0'.bo = g0.bo := by rw [hg0']
  have c0' : g0'.cond = g0.cond := by rw [hg0']
  have d0' : g0'.drop = false := by rw [hg0']; exact H.drop
  have bl0' : g0'.blocks = g0.blocks := by rw [hg0']
  have cb0' : CondBelow g0' := fun k hk => by rw [c0'] at hk; have := H.cb k hk; omega
  have nk0 : ∀ x, g0.re ≤ x → HoonMap.get g0.cond x = Option.none := fun x hx => condBelow_none H.cb hx
  have dP : Distinct (pairReg g0.re : Sure S).ned := by simp [pairReg, Distinct, NMem]
  have cP : Clean (pairReg g0.re : Sure S).ned := by simp [pairReg, Clean]
  obtain ⟨a, gA, hc2, hE⟩ := bind_some hE
  by_cases en : noneEquivalentL L = true
  · -- the goal asks nothing: the block `[equ r-p r-q] hop th`
    rw [collapseL_noneEq hta en, pure_apply] at hc2
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    obtain ⟨rfl, rfl⟩ := hc2
    simp only [if_pos hta, emit_apply, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [Pole.equ g0.re (g0.re + 1)], Termin.hop (jmp0 th.there)⟩ :=
      ⟨_, rfl⟩
    rw [← hblk, b0'] at k4
    have Sd := TagCS.of_k (R := region) (KT.emit' _) (KC.emit' _) (KD.emit' _) (emit_apply blk g0')
    have reE : (g0'.emitted blk).re = g0.re + 2 := by rw [emitted_re, r0']
    have boE : (g0'.emitted blk).bo = g0.bo + 1 := by rw [emitted_bo, b0']
    have cnE : (g0'.emitted blk).cond = g0.cond := by rw [← c0']; rfl
    have dE : (g0'.emitted blk).drop = false := by rw [emitted_drop]; exact d0'
    have kE : HoonMap.get (g0'.emitted blk).blocks g0.bo = some blk := by rw [← b0']; exact emitted_get g0' blk d0'
    have E0 : Ext g0 g0' := by rw [hg0']; exact (ext_re _).trans (ext_re _)
    have EE : Ext g0 (g0'.emitted blk) := E0.trans (ext_emit _ _)
    have G0 : Grow g0 (g0'.emitted blk) := by
      have g00 : Grow g0 g0' := by rw [hg0']; exact (grow_re _).trans (grow_re _)
      exact g00.trans (grow_emit (by rw [hblk, b0']; exact jumpsBelow_hop (j := jmp0 th.there) hj.1 hj.2))
    have GU : GrowU g0 (g0'.emitted blk) := G0.toU H.up
    have cbE : CondBelow (g0'.emitted blk) := fun k hk => by rw [cnE] at hk; have := H.cb k hk; omega
    have Pp : PremG (Map := Map) (ofSure (pairReg g0.re : Sure S)) (jmp0 g0.bo) (g0'.emitted blk) :=
      premG_ofSure (by omega) (by omega) (by omega) dP
        (fun x hx => by
          simp only [pairReg, NMem] at hx
          refine ⟨by omega, ?_⟩
          rw [cnE]; exact nk0 _ (by omega))
        cP dE (GU.up H.up) (H.clr.growU GU) cbE
    obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := pairG0 lib N env hp hq Hp Hq P Pp k4 k5 k6 k7
    have RS := equG (x := false) (y := false) M hfb en hL hta H.cb reE boE cnE EE GU gup (by rw [kE, hblk]) Rp
    have hre1 := Rp.re
    refine ⟨_, RS, GU.trans gup, ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
      Sa.trans (Sd.trans Tp), Ep⟩
    rcases Resp.eat e he y hy with ⟨e0, h0, _⟩ | h | h
    · rw [entries_ofSure] at h0; cases h0
    · simp only [ofSure, sure_mk, pairReg, NMem] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · -- the collapse, `+forl`, the block `[eqq r-p r-q z o']`
    have en' : noneEquivalentL L = false := by simpa using en
    rcases a with _ | ⟨r, o0⟩
    · exact absurd (collapseL_isSome hc2 en') (by simp)
    have CP0 := collapsePre_spec (r := r) (there := o0) hc2 rfl d0' cb0'
      (fun x hx => by have := H.goal.sregs x hx; omega) (fun x hx => by rw [c0']; exact H.nc x hx)
      (by rw [hL]; simp) (fun e he => by rw [hL] at he; cases he) (fun e he => by rw [hL] at he; cases he)
    have CP : CollPre L th g0 gA r o0 := CollPre.lower (k := g0.re + 1 + 1) (by omega) (by subst hg0'; exact CP0)
    have Sb := TagCS.of_st (R := region) (collapseL_tag hc2 (fun e he => by rw [hL] at he; cases he))
    have c1 := CP0.le
    have c2 := CP.bo1
    obtain ⟨⟨z, o'⟩, g3, h3, hE⟩ := bind_some hE
    have Sc := TagCS.of_k (R := region) (kt_forl _ _) (kc_forl _ _) (kd_forl _ _) h3
    simp only [emit_apply, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.eqq g0.re (g0.re + 1) (jmp0 z) (jmp0 o')⟩ := ⟨_, rfl⟩
    rw [← hblk] at k4
    have Sd := TagCS.of_k (R := region) (KT.emit' _) (KC.emit' _) (KD.emit' _) (emit_apply blk g3)
    have hth' : 1 ≤ o0 ∧ o0 < gA.bo := by
      rcases CP.shape with ⟨e, eb, -⟩ | ⟨e, eb, -⟩ <;> (rw [e]; omega)
    obtain ⟨E23, r3, b3, -⟩ := forl_ok h3 CP.rlt
    have Fd := forl_down h3 hth'.1 hth'.2 (by omega)
    have c3 : g3.cond = gA.cond := (kc_forl r o0).keep gA _ g3 h3
    have d2 : gA.drop = false := CP.drop.trans H.drop
    have d3 : g3.drop = false := E23.2.2.1.trans d2
    have reE : (g3.emitted blk).re = g3.re := by rw [emitted_re]
    have boE : (g3.emitted blk).bo = g3.bo + 1 := by rw [emitted_bo]
    have cnE : (g3.emitted blk).cond = g3.cond := rfl
    have dE : (g3.emitted blk).drop = false := by rw [emitted_drop]; exact d3
    have kE : HoonMap.get (g3.emitted blk).blocks g3.bo = some blk := emitted_get g3 blk d3
    have G3E : Grow g3 (g3.emitted blk) := grow_emit (by rw [hblk]; exact jumpsBelow_two rfl Fd.2.1 Fd.2.2)
    have GUA : GrowU g0 gA := CP.grow.toU H.up
    have huA : UpBelow gA := GUA.up H.up
    have GU : GrowU gA (g3.emitted blk) := (Fd.1.trans G3E).toU huA
    have E3E : Ext g3 (g3.emitted blk) := ext_emit _ _
    have cbA : CondBelow gA := CP.pfor.1.below H.cb
    have cbE : CondBelow (g3.emitted blk) := fun x hx => by rw [cnE, c3] at hx; have := cbA x hx; omega
    have hak : ∀ k, k < g0.re + 2 → HoonMap.get gA.cond k = HoonMap.get g0.cond k := fun k hk => by
      rw [CP0.pfor.1.get_lt (by omega), c0']
    have Pp : PremG (Map := Map) (ofSure (pairReg g0.re : Sure S)) (jmp0 g3.bo) (g3.emitted blk) :=
      premG_ofSure (by omega) (by omega) (by omega) dP
        (fun x hx => by
          simp only [pairReg, NMem] at hx
          refine ⟨by omega, ?_⟩
          rw [cnE, c3, hak _ (by omega)]; exact nk0 _ (by omega))
        cP dE (GU.up huA) ((H.clr.growU GUA).growU GU) cbE
    obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := pairG0 lib N env hp hq Hp Hq P Pp k4 k5 k6 k7
    obtain ⟨gL, hgL⟩ : ∃ g : Gen Map, g = { gA with re := g0.re } := ⟨_, rfl⟩
    have RA := eqqG (y := false) M hfb (g2 := gA) (g3 := g3) (gE := g3.emitted blk) (gL := gL) CP.rlt CP.rkey cbA d2
      (by omega) (by rw [hak _ (by omega)]; exact nk0 _ (Nat.le_refl _))
      (by rw [hak _ (by omega)]; exact nk0 _ (by omega))
      (by rw [hgL]; exact Nat.le_refl _) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) h3 c3 reE boE cnE
      E3E GU gup (by rw [kE, hblk]) Rp
    have hre1 := Rp.re
    have RS := collG (x := false) CP hL H.up (GU.trans gup) (by rw [hgL]) (by rw [hgL]) (by rw [hgL])
      (by rw [hgL]; exact Nat.le_refl _) (by omega) ((condFresh_of_eq (by omega) (cnE.trans c3)).trans Rp.cfr) RA
    refine ⟨_, RS, GUA.trans (GU.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
      Sa.trans (Sb.trans (Sc.trans (Sd.trans Tp))), Ep⟩
    rcases Resp.eat e he y hy with ⟨e0, h0, _⟩ | h | h
    · rw [entries_ofSure] at h0; cases h0
    · simp only [ofSure, sure_mk, pairReg, NMem] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

/-! ## `[4 p]` and `[3 p]` under `%done` -/

/-- **A block behind the operand's `RunOKGen` run is `RunOKGD`** (the
`RunOKGen` form of `unaryGTB_ok`, sharing its `sem` `unaryConv`): the
operand's `RunOKGen` (any flag, labels possibly repeated, with `GrowU`)
under `%next u (jmp0 o)`, `u` a sure goal of registers made between `g0`
and `g'` (`ha`), from the state `g'` after the blocks of the parent, those
blocks fixed by unproxying (`hfix`) and the block at `o` turning the
operand's product into `T` of it for the goal (`hblk`; `T` a crash on a
product that does not fit `u`, `hTf`), give `RunOKGD` of the whole for the
goal.  `u` is `lazy-from-reg a` for `%4` and `%3` (`T` the tone of the
operand), `[this a this a+1]` for `%5` (`eqqTone`, the operand the pair). -/
theorem unaryGD_ok {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb : Noun} {T : Trace → Tone → Tone}
    (hT : ∀ tm r, (∀ p, r ≠ Tone.zero p) → T tm r = r)
    (fw : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f = some r →
      ∃ n', n' ≤ n ∧ ∃ rb, minkF lib gul n' tm s fb = some rb ∧ r = T tm rb)
    (bw : ∀ {s gul : Noun} {tm : Trace} {rb : Tone}, P s → Mink lib gul tm s fb rb → Mink lib gul tm s f (T tm rb))
    {goal : CGoal S} {g0 g' g1 : Gen Map} {u : Sure S} {o : Nat} {nexp : NextL S} {Q : Wit} {x : Bool}
    (hTf : ∀ tm x, ¬ FitsS u x → T tm (Tone.zero x) = Tone.two tm)
    (hpre : Ext g0 g') (hgr : GrowU g0 g') (hcnd : g'.cond = g0.cond)
    (ha : ∀ r, NMem u.ned r → g0.re ≤ r ∧ r < g'.re)
    (ho : o < g'.bo) (hfr : Fresh g' (jmp0 o))
    (hp : RunOKGen lib N P fb (ofSure u) (jmp0 o) Q x g' g1 nexp) (Gu : GrowU g' g1)
    (hfix : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
      ∀ k, g0.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (unproxyBlob cf) = HoonMap.get g'.blocks k)
    (hblk : ∀ (c : Straight Map), Agree c g0 g' → ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ)
      (gul : Noun) (st : σ) (regs : Map (Option Noun)) (t tm : Trace) (x : Noun), Inv st →
      Forall2 (FrameRel lib (ν st)) t tm → HoldsN u.ned regs x →
      GoalSemCM lib O c gul Inv ν (Keep g0 g' goal) st regs t tm (jmp0 o) goal (T tm (Tone.zero x))) :
    RunOKGD lib N P f goal g0 g1 nexp := by
  have e0 : entries (ofSure u) = [] := entries_ofSure _
  have l1 := hp.re
  have b1 := hp.bo
  have r0 := hpre.1
  have b0 := hpre.2.1
  have hkb : ∀ o', o' < g'.bo → HoonMap.get g1.blocks o' = HoonMap.get g'.blocks o' :=
    fun o' h => hp.keep o' h (by rw [e0]; simp)
  have lab' : ∀ e ∈ entries nexp.laz, g'.bo ≤ e.1 := fun e he =>
    (hp.labs e he).1.elim (fun h => by rw [e0] at h; cases h) (fun h => h.1)
  refine ⟨hpre.trans ⟨l1, b1, hp.drop, hkb⟩, hgr.trans Gu, (condFresh_of_eq hpre.1 hcnd).trans hp.cfr, hp.lo,
    hp.hi, ?_, fun r hr => ?_, hp.dist, fun e he => ⟨(hp.eregs e he).1, fun r hr => ?_⟩,
    fun e he => ⟨by have := lab' e he; omega,
      (hp.labs e he).1.elim (fun h => by rw [e0] at h; cases h) (fun h => h.2), (hp.labs e he).2⟩,
    hp.labDisj,
    fun s hs hf => toneNec (T := T) (fun tm => hT tm _ (fun _ e => by cases e)) fw bw hs hTf (hp.nec s hs hf),
    hp.ncond, hp.econd, ?_, ?_⟩
  · rcases hp.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]; exact Or.inl (hfr.growU ho Gu)
  · rcases hp.regs r hr with h | h
    · have := ha r h; exact Or.inr ⟨this.1, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (hp.eregs e he).2 r hr with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · have := ha r h; exact ⟨Or.inr this.1, by omega⟩
    · exact ⟨Or.inr (by omega), h.2⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    obtain ⟨n', hn', rb, hb, rfl⟩ := fw hs hm
    exact unaryConv hT hTf hcnd hpre.1 ha l1 b1 hp.cfr hkb lab' hfix hblk hcf (ag st t).1 hned htr
      (goalSemCMD_toCM (hp.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn') st t tm s0 s rb hI htr hs hb
        (fun st' t' => (ag st' t').mono b0) hned regs hh hn))
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rb, hmb, G⟩ := hp.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').mono b0) hned regs hh hn res hres
    exact ⟨_, bw hs hmb, unaryConv hT hTf hcnd hpre.1 ha l1 b1 hp.cfr hkb lab' hfix hblk hcf (ag st t).1 hned
      htr
      (goalSemCMD_toCM G)⟩

/-- **`[4 p]` under `%done`, the operand in `NextGC0`**: `four_done_pre`,
the operand's `NextGC0` under `%next (lazy-from-reg arg) (jmp0 o)`
(`premG_ofSure`), `unaryGD_ok` with `incTone`. -/
theorem cm2_done_n4 (lib : Lib) (N : Needs) (env : CallEnv) {fb : Noun} {p : Nomm}
    (Hp : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fb p) :
    ∀ P, DoneGS S Map lib N env P (C (A 4) fb) (Nomm.n4 p) := by
  intro P sup region g0 g2 nex b0 d0 hu hcl hcb hr
  have M : MinkC4 lib P (C (A 4) fb) fb := minkC4_four lib P fb
  obtain ⟨g', h, E, GU, hc, hre, hbo, hd, hfr, hfix, hblk⟩ := four_done_pre (lib := lib) d0 hu hcb hr
  have Pp : PremG (Map := Map) (ofSure (lazyReg (g0.re + 1) : Sure S)) (jmp0 g0.bo) g' :=
    premG_ofSure (by omega) (by omega) (by omega) trivial
      (fun x hx => by
        simp only [lazyReg, NMem] at hx; subst hx
        exact ⟨by omega, by rw [hc]; exact condBelow_none hcb (by omega)⟩)
      trivial hd (GU.up hu) (hcl.growU GU) (CondFresh.below (condFresh_of_eq (by omega) hc) hcb)
  obtain ⟨Qp, Rp, gup, Resp, -, -⟩ := Hp P Pp (entries_ofSure _) h
  exact ⟨unaryGD_ok (T := incTone) (fun tm r hr => by cases r with
      | zero q => exact absurd rfl (hr q) | one q => rfl | two t => rfl) M.fwd M.bwd
    (fun _ x h => absurd (fitsS_lazyReg _ x) h) E GU hc
    (fun r hr => by have h' : r = g0.re + 1 := hr; subst h'; exact ⟨Nat.le_succ _, by omega⟩) (by omega) hfr Rp gup
    hfix hblk, Resp.lu, Resp.cl, Resp.ecl, Resp.sa⟩

/-- **`[3 p]` under `%done`, the operand in `NextGC0`**: `three_done_pre`,
the operand's `NextGC0` under `%next (lazy-from-reg r) (jmp0 o)`,
`unaryGD_ok` with `wutTone`. -/
theorem cm2_done_n3 (lib : Lib) (N : Needs) (env : CallEnv) {fb : Noun} {p : Nomm}
    (Hp : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fb p) :
    ∀ P, DoneGS S Map lib N env P (C (A 3) fb) (Nomm.n3 p) := by
  intro P sup region g0 g2 nex b0 d0 hu hcl hcb hr
  have M : MinkC3 lib P (C (A 3) fb) fb := minkC3_three lib P fb
  obtain ⟨g', a, o, h, E, GU, hc, ha, ho0, ho, hd, hfr, hfix, hblk⟩ := three_done_pre (lib := lib) b0 d0 hu hcb hr
  have Pp : PremG (Map := Map) (ofSure (lazyReg a : Sure S)) (jmp0 o) g' :=
    premG_ofSure (by omega) (by omega) ho trivial
      (fun x hx => by
        simp only [lazyReg, NMem] at hx; subst hx
        exact ⟨ha.2, by rw [hc]; exact condBelow_none hcb ha.1⟩)
      trivial hd (GU.up hu) (hcl.growU GU) (CondFresh.below (condFresh_of_eq E.1 hc) hcb)
  obtain ⟨Qp, Rp, gup, Resp, -, -⟩ := Hp P Pp (entries_ofSure _) h
  exact ⟨unaryGD_ok (T := fun _ => wutTone) wutTone_keep M.fwd M.bwd (fun _ x h => absurd (fitsS_lazyReg _ x) h)
    E GU hc (fun r hr => by have h' : r = a := hr; subst h'; exact ha) ho hfr Rp gup hfix hblk,
    Resp.lu, Resp.cl, Resp.ecl, Resp.sa⟩

/-- **`[5 p q]` under `%done`, the parts in `NextGC0`**: `five_done_pre`,
the pair under `%next [this r-p this r-q] (jmp0 o)` (`pairG0`),
`unaryGD_ok` with `eqqTone` (`MinkC5.fwdT`, `MinkC5.bwdT`). -/
theorem cm2_done_n5 (lib : Lib) (N : Needs) (env : CallEnv) {fp fq : Noun} {p q : Nomm}
    (hp : Frag0 fp p) (hq : Frag0 fq q)
    (Hp : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fq q) :
    ∀ P, DoneGS S Map lib N env P (n3 (A 5) fp fq) (Nomm.n5 p q) := by
  intro P sup region g0 g2 nex b0 d0 hu hcl hcb hr
  have M : MinkC5 lib P (n3 (A 5) fp fq) fp fq := minkC5_five lib P fp fq
  have hfb := genFrag6_cell hp.to6
  obtain ⟨g', a, o, g4, g5, g6, nexF, nexF', nexS, k4, k5, k6, k7, E, GU, hc, ha, ho0, ho, hd, hfr, hfix, hblk⟩ :=
    five_done_pre (lib := lib) b0 d0 hu hcb hr
  have Pp : PremG (Map := Map) (ofSure (pairReg a : Sure S)) (jmp0 o) g' :=
    premG_ofSure (by omega) (by omega) ho (by simp [pairReg, Distinct, NMem])
      (fun x hx => by
        simp only [pairReg, NMem] at hx
        refine ⟨by omega, ?_⟩
        rw [hc]; exact condBelow_none hcb (by omega))
      (by simp [pairReg, Clean]) hd (GU.up hu) (hcl.growU GU) (CondFresh.below (condFresh_of_eq E.1 hc) hcb)
  obtain ⟨Qp, Rp, gup, Resp, -, -⟩ := pairG0 lib N env hp hq Hp Hq P Pp k4 k5 k6 k7
  refine ⟨unaryGD_ok (T := eqqTone) eqqTone_keep (M.fwdT hfb) (M.bwdT hfb) (fun tm x h => eqqTone_noFit tm x h)
    E GU hc (fun r hr => by simp only [pairReg, NMem] at hr; omega) ho hfr Rp gup hfix ?_,
    Resp.lu, Resp.cl, Resp.ecl, Resp.sa⟩
  intro c hc' σ Inv ν O gul st regs t tm x hI htr hx
  cases x with
  | atom _ => simp [pairReg, HoldsN] at hx
  | cell u v => exact hblk c hc' σ Inv ν O gul st regs t tm u v hI htr hx.1 hx.2

/-! ## The contract on `Frag0` -/

/-- **A nomm on the `%done` spine with no `%done` lemma yet**: the root, or
the `q` of a `[7 p q]` root, recursively, is a `%6` or a `%5` (`+comp` runs
it under `%done`). -/
def OpenAtDone : Nomm → Prop
  | Nomm.n6 _ _ _ => True
  | Nomm.n7 _ q => OpenAtDone q
  | _ => False

/-- **`Frag0` under `%done`** when its `%done` spine is not open
(`OpenAtDone`): a cons or `[0 a]` from `NextGC0` at `[don re]`, `[1 k]`
(`cm2_done_n1`), `[7 p q]` (`cm2_done_n7`: `q` under `%done`, `p` in
`NextGCS`). -/
theorem doneGS_frag0 (lib : Lib) (N : Needs) (env : CallEnv) {f : Noun} {nm : Nomm} (hf : Frag0 f nm)
    (hs : ¬ OpenAtDone nm) : ∀ P, DoneGS S Map lib N env P f nm := by
  revert hs
  induction hf with
  | n0 ha => exact fun _ P => cm2_done_of_next (Or.inr (Or.inr ⟨_, by omega, rfl⟩)) (closedS_n0 lib N env ha P)
  | n1 k => exact fun _ P => cm2_done_n1 lib N env P k
  | cons hp hq _ _ =>
    exact fun _ P => doneGS_of_nextGC0 (Or.inl ⟨_, _, rfl⟩)
      (nextGC0_all_of (closed0_cons lib N env) (closed0_n7 lib N env) (closed0_n6 lib N env)
        (closed0_n4 lib N env) (closed0_n3 lib N env) (closed0_n5 lib N env) (Frag0.cons hp hq) P)
  | n7 hp _ ihq => exact fun hs => cm2_done_n7 lib N env (nextGCS_consFrag lib N env hp) (ihq hs)
  | n6 _ _ _ _ _ => exact fun hs => absurd trivial hs
  | n5 hp hq _ _ => exact fun _ => cm2_done_n5 lib N env hp hq (nextGC0_all_of (closed0_cons lib N env)
      (closed0_n7 lib N env) (closed0_n6 lib N env) (closed0_n4 lib N env) (closed0_n3 lib N env)
      (closed0_n5 lib N env) hp) (nextGC0_all_of (closed0_cons lib N env) (closed0_n7 lib N env)
      (closed0_n6 lib N env) (closed0_n4 lib N env) (closed0_n3 lib N env) (closed0_n5 lib N env) hq)
  | n4 hp _ => exact fun _ => cm2_done_n4 lib N env (nextGC0_all_of (closed0_cons lib N env) (closed0_n7 lib N env)
      (closed0_n6 lib N env) (closed0_n4 lib N env) (closed0_n3 lib N env) (closed0_n5 lib N env) hp)
  | n3 hp _ => exact fun _ => cm2_done_n3 lib N env (nextGC0_all_of (closed0_cons lib N env) (closed0_n7 lib N env)
      (closed0_n6 lib N env) (closed0_n4 lib N env) (closed0_n3 lib N env) (closed0_n5 lib N env) hp)

/-- **The contract on `Frag0` whose `%done` spine is not open, no
premise**: `doneGS_frag0` (the closures of the cons, of `[7 p q]`
(`CompGenClassT.lean`), of `%6` and of `%4`). -/
theorem contract_frag0_of6 (lib : Lib) (env : CallEnv) (N : Needs)
    {f : Noun} {nm : Nomm} (hf : Frag0 f nm) (hs : ¬ OpenAtDone nm)
    {c : Straight Map} (h : finishLUC (S := S) (Map := Map) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  have H := finishLUC_contractGD (P := fun _ => True) lib N
    (fun hr => (doneGS_frag0 (S := S) (Map := Map) lib N env hf hs (fun _ => True) (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr).1) h
  ⟨H.1, fun s => H.2 s trivial⟩

end Comp
end SkaModel
end Formalization
