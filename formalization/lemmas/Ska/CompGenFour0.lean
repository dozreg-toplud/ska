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

* **`incG`**: the `RunOKGen` form of `incLB`.  `incLB` cannot be its
  instance: `RunOKGen` is defined in `CompGen.lean`, which imports
  `CompFourLS.lean` (and so do the users of `incLB`, `CompThreeLS.lean` and
  `CompDirectMLS.lean`); the two share their `sem` and `nec` parts instead.
* **`collG`**: the `RunOKGen` form of `collLS` at a flag-free goal (any
  flag `x`; track B23: at a goal with entries whose sure part asks nothing
  too, where the collapse's ops at each entry read its fresh register).
  `collLS` is not its instance: it also holds where the sure part asks
  (`x = true`, its fronts read a goal register).
* **`nextG7_n4`**: `[4 p]` at flat flag-free goals (`NextG7`, track B23).
* **`closed0_n4 : Closed0N4`**: `[4 p]` at an entry-free goal, `p` in
  `NextGC0`.
* `RunOKGen.wutNone`, **`clqG`** (the `RunOKGen` forms of `RunOKLS.wutNone`
  at an entry-free goal and of `clqLB`, sharing `wutConv`, `clqConv`,
  `toneNec`), **`closed0_n3 : Closed0N3`**.
* **`cm2_done_n4`**, **`cm2_done_n3`**, **`cm2_done_n5`**: `[4 p]`, `[3 p]`,
  `[5 p q]` under `%done` or `%pick` (`pk`, since C12) from `four_done_pre`, `three_done_pre`,
  `five_done_pre` (shared with `four_doneB`, `three_doneB`, `five_doneB`)
  and `unaryGD_ok` (`CompGenClassM.lean`) at `lazy-from-reg a` or, for `%5`,
  `[this a this a+1]` with `eqqTone`.
* `doneGS_leaf`, `nextGC0_leaf` (the leaves of `Frag0`), `WrapL.res`,
  `six_done_res`, **`cm2_done_n6`**: `[6 c a b]` under `%done` (`six_doneGD`,
  the fork small or past `+lazy-max`, and the result side of `DoneGS`).
* **`closed0_n6 : Closed0N6`**: `%6` under `%next` at an entry-free goal
  with a test in the class at `%pick` (`closed0_n6_ent`).
* `cellTone`, **`cm2_pick_cons`**: the cons under `%pick` (the bomb block,
  the parts under `%next` of the goal that asks nothing: `pairG0` at the
  given halves that ask nothing).
* **`frag0_all`**: THE ONE INDUCTION on `Frag0`: every nomm in `NextGC0`,
  under `%done` and (since C13 every nomm, no shape premise) under `%pick`
  with the tag clause; a `%6` test reads its own class from the induction;
  the `p` of a `[7 p q]` in `NextG7` at `q`'s results.
* `doneGS_frag0`, **`contract_frag0_of6`**: the contract on every root of
  `Frag0`, no premise.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The premise on `ned` passes to an operand under a goal without
entries** whose registers are fresh or the whole's own goal registers. -/
theorem NedOK.toSure {lo0 lo lo0' : Nat} {Su Go : Nat → Prop} {ned : Need} {u : Sure S}
    (h : NedOK lo0 lo Su Go ned) (h0 : lo0 ≤ lo0') (hk : ∀ x, NMem u.ned x → x < lo0 → Go x) :
    NedOK lo0' lo Su (GoalReg (ofSure u)) ned :=
  h.mono (Nat.le_refl _) h0 (fun _ _ h => Or.inr (Or.inl h)) (fun x hx hm => by
    rcases hm with hm | ⟨e, he, _⟩
    · exact hk x hm hx
    · rw [entries_ofSure] at he; cases he)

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
    (G3 : GrowU g2 g3) (Gu : GrowR g3 g')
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
  have hKi : ∀ {ned : Need}, NedOK g2.re g'.re (SuOf nex.laz) (GoalReg (ofSure (lazyReg pro : Sure S))) ned → ∀ z,
      KeepN g2.re (SuOf nex.laz) (fun x => NMem (ofSure (lazyReg pro : Sure S)).sure.ned x) ned z →
      z ≠ pro ∧ KeepN g3.re (SuOf nex.laz) (fun x => NMem (ofSure (lazyReg g2.re : Sure S)).sure.ned x) ned z :=
    fun hned z hz => ⟨hz.ne hned (Or.inl (by simp [ofSure, lazyReg, NMem])) (fun su => by
        have := R.regs pro su.mem
        simp only [ofSure, sure_mk, lazyReg, NMem] at this
        omega),
      hz.step hned (by omega) (fun y hy => Or.inr (by
        simp only [ofSure, sure_mk, lazyReg, NMem] at hy; omega))⟩
  refine { re := by omega, bo := by omega, drop := R.drop.trans E3.2.2.1, keep := fun o ho hn => ?_,
           grow := (G3.toR.trans Gu).toG, cfr := (condFresh_of_eq (by omega) cn3).trans R.cfr, lo := R.lo,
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
    exact incConv hpro hpk cb2 r3 cn3 rl R.cfr (by omega) hn2 kN hcf (ag st t).1 (hKi hned) htr
      (R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn') st t tm s0 s rb hI htr hs hb
        (fun st' t' => (ag st' t').restrict (by omega)) (hned.toSure (by omega) (fun x hx h => by simp only [lazyReg, NMem] at hx; omega)) regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rb, hmb, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict (by omega)) (hned.toSure (by omega) (fun x hx h => by simp only [lazyReg, NMem] at hx; omega)) regs hh hn res hres
    exact ⟨_, M.bwd hs hmb, incConv hpro hpk cb2 r3 cn3 rl R.cfr (by omega) hn2 kN hcf (ag st t).1 (hKi hned) htr G⟩

/-- **`+collapse-lazy-atom` in front of the rest of `[4 p]`, `RunOKGen`, at a
flag-free goal** (`collLS` for the new relation): `CollPre` from `g0` to `g2`
with the register `r` and the label `there`, and `RunOKGen` of the rest under
`%next (lazy-from-reg r) (jmp0 there)` with `GrowU`, give `RunOKGen` under
`%next L th` with the witness `fourWit L r`, any flag.  Track B23: at goals
WITH entries too, where the goal's sure part asks nothing (`FlagFree`): the
collapse's ops at each entry (`CollPre.at_`) read the fresh register `r`,
which the witness holds, so the fronts are `collLS`'s at any flag
(`FrontsS.frontsG`: no result entry is at a goal label). -/
theorem collG {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {g0 g2 g1 gL : Gen Map}
    {r there : Nat} {nex : NextL S} {x : Bool} (CP : CollPre L th g0 g2 r there) (G : PremG (Map := Map) L th g0)
    (hfl : FlagFree L) (hnd : ((entries L).map Prod.fst).Nodup) (Gu : GrowR g2 g1)
    (hLbo : gL.bo = g2.bo) (hLbl : gL.blocks = g2.blocks) (hLd : gL.drop = g2.drop) (hL0 : g0.re ≤ gL.re)
    (hre : g2.re ≤ g1.re) (hcfr : CondFresh g2 g1)
    (R : RunOKGen lib N P f (ofSure (lazyReg r)) (jmp0 there) atomWit false gL g1 nex) :
    RunOKGen lib N P f L th (fourWit L r) x g0 g1 nex := by
  have hu := G.up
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
  have hKc : ∀ {ned : Need}, NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned → ∀ z,
      KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned z →
      KeepN gL.re (SuOf nex.laz) (fun x => NMem (ofSure (lazyReg r : Sure S)).sure.ned x) ned z :=
    fun hned z hz => hz.step hned hL0 (fun y hy => by
      have e : y = r := hy
      subst e
      exact CP.rreg.imp id (fun h => ⟨h, by omega⟩))
  have dreg : ∀ s v d w y, fourWit L r s v d w → NMem d y → g0.re ≤ y ∧ y < g1.re := by
    intro s v d w y hq hy
    obtain ⟨_, ⟨_, rfl⟩ | ⟨hin, rfl, _⟩⟩ := hq
    · exact hy.elim
    · simp only [NMem] at hy; subst hy; exact ⟨CP.rreg.resolve_left hin, by omega⟩
  -- no result entry is at a goal label (the rest's are fresh)
  have nG : ∀ e ∈ entries nex.laz, e.1 ∉ (entries L).map Prod.fst := fun e he hm => by
    obtain ⟨e0, he0, e1⟩ := List.mem_map.mp hm
    have := (G.goal.lab e0 he0).2.1
    have := lab' e he
    omega
  -- the fronts at the state level (`collLS`'s): the collapse's ops at an entry read `r`, fresh at a
  -- flag-free goal with entries, which the witness holds
  have FS : FrontsS (Map := Map) (fourWit L r) x g0 g1 L nex := by
    intro e he
    have hnr : ¬ NMem L.sure.ned r := by
      rcases hfl with h | h
      · rw [h]; exact id
      · rw [h] at he; cases he
    obtain ⟨A0, hA, hP⟩ := CP.at_ e he
    have hlt := (G.goal.lab e he).2.1
    have hcf2 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
        ∀ y, y < g2.re → HoonMap.get cf y = HoonMap.get g2.cond y := fun cf hcf y hy =>
      (hcf y (by omega)).trans (hcfr.get_lt hy)
    refine ⟨A0, fun B fin hb => by rw [Re.2.2.2 _ (by omega)]; exact hA B fin hb,
      fun cf hcf => Or.inr ⟨fun hm => nG _ ((List.mem_map.mp hm).choose_spec.1)
        (by rw [(List.mem_map.mp hm).choose_spec.2]; exact List.mem_map_of_mem he), ?_⟩⟩
    refine ⟨fun y hy => by simp [Sure.bunt, NMem] at hy, fun s v d w _ y _ hy => by simp [Sure.bunt, NMem] at hy,
      fun s v d w _ _ => fitsS_bunt s, fun lib σ O c gul st t R0 s v d w hq _ hd hE => ?_⟩
    obtain ⟨⟨m, rfl⟩, hw⟩ := hq
    have hr0 : SkaModel.read r R0 = some (A m) := by
      rcases hw with ⟨hin, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hin hnr
      · exact hd
    obtain ⟨S1, S2⟩ := hP (unproxy cf) (unproxy_none (by rw [hcf2 cf hcf r rlt]; exact CP.rkey))
      (fun y hy => unproxy_none (by
        have hy1 := (G.goal.eregs e he).2 y hy
        rw [hcf2 cf hcf y (by omega), CP.pfor.1.get_lt hy1]; exact G.ec e he y hy))
      (fun y hy => by simp only [unproxy, hcf2 cf hcf y hy]) lib σ O c gul st t R0 m hr0
    refine ⟨fun fv => ?_, S2⟩
    obtain ⟨R2, r2, hh2, k2⟩ := S1 fv
    exact ⟨R2, r2, hh2, fun y _ hn' => k2 y hn'⟩
  refine { re := by omega, bo := by omega, drop := Re.2.2.1.trans CP.drop,
           keep := fun o ho hn' => (by rw [Re.2.2.2 o (by omega), CP.other o ho hn']),
           grow := ((CP.grow.toU hu).toR.trans Gu).toG, cfr := CP.pfor.1.trans hcfr, lo := R.lo, hi := R.hi,
           ent := ?_, regs := fun y hy => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun y hy => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨by have := lab' e he; omega,
             (R.labs e he).1.elim (fun h => (by rw [e2] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := dreg, ncond := R.ncond, econd := R.econd,
           fronts := fun e he => Or.inl (let ⟨F, hb, _⟩ := FS e he; ⟨F, hb⟩),
           nec := fun s hs hf => (R.nec s hs hf).anyGoal,
           front := FS.frontsG (by omega) hnd (fun ⟨e, he, hm⟩ => absurd hm (nG e he)) G.goal.sregs
             (fun e he hm => absurd hm (nG e he)) dreg,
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
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    exact collConv CP Re hcfr lab' hcf (ag st t).1 (hKc hned) htr
      (R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm
        (fun st' t' => (ag st' t').restrict (by omega))
        (hned.toSure hL0 (fun x hx h => by
          simp only [lazyReg, NMem] at hx; subst hx; exact Or.inl (CP.rreg.resolve_right (by omega)))) regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rt, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict (by omega))
      (hned.toSure hL0 (fun x hx h => by
              simp only [lazyReg, NMem] at hx; subst hx; exact Or.inl (CP.rreg.resolve_right (by omega)))) regs hh hn res hres
    exact ⟨rt, hm, collConv CP Re hcfr lab' hcf (ag st t).1 (hKc hned) htr G⟩

/-- **`[4 p]` at a flat goal whose sure part asks nothing, or with no entry, no premise** (`NextG7`
at `Flat` and `FlagFree`; track B23, `closed0_n4` is its instance at the entry-free goals):
`four_pre` (the goal's jump may be at an entry label), the operand's `NextGC0` under `%next
(lazy-from-reg arg) (jmp0 o)` (`premG_ofSure`), `incG`, `collG` (the collapse's ops at the goal's
entries read its fresh register); no goal entry re-pointed (`ca_not_repoint`); the tags as
`tagCA_callTreeA`'s `%4` case. -/
theorem nextG7_n4 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (M : MinkC4 lib P f fb) (Hp : NextGC0 (S := S) (Map := Map) lib N env P fb p) :
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P f (Nomm.n4 p) := by
  intro sup region g0 g1 L th nex H hE hT hr
  have hb0 := H.bo
  have hj := H.goal.jmp
  have hnd : ((entries L).map Prod.fst).Nodup := by
    rw [entries_flat hE.1]; exact (H.lu (0, L) (List.mem_cons_self ..)).1
  obtain ⟨a, gA, d, th', g2, gE, hc2, hm, hgE, CP, t1, t2, hreE, hboE, hcnE, hdE, E2E, G2E, hbE, h⟩ :=
    four_pre (p := p) H.drop H.cb (fun x hx => H.goal.sregs x hx) (fun x hx => H.nc x hx) hnd
      (fun e he => ⟨(H.goal.lab e he).2.1, let ⟨B, _, hb⟩ := (H.goal.lab e he).2.2; ⟨B, _, hb⟩⟩)
      (fun e he x hx => (H.goal.eregs e he).2 x hx) H.bo hj.1 hj.2 hr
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
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := Hp Pp (entries_ofSure _) h
  have RA := incG (y := false) M CP.rlt CP.rkey cb2 hreE hboE hcnE E2E GU gup hbE Rp
  have RS := collG (x := false) CP H hE.2 hnd (GU.toR.trans gup) rfl rfl rfl CP.le RA.re RA.cfr RA
  -- the tags of the steps before the operand's run
  have Sa := TagCS.of_st (R := region) (collapseL_tag hc2 hT)
  have Sb : TagCS region gA g2 := TagCS.of_k (by unfold collPick; kt) (by unfold collPick; kc)
    (by unfold collPick; kd) hm
  have Sc := TagCS.of_k (R := region) KT.re' KC.re' KD.re' (re_apply g2)
  have Sd := TagCS.of_k (R := region) (KT.emit' _) (KC.emit' _) (KD.emit' _)
    (emit_apply ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ { g2 with re := g2.re + 1 })
  rw [← hgE] at Sd
  have hre1 := Rp.re
  have GR : GrowR g0 g1 := GU2.toR.trans (GU.toR.trans gup)
  refine ⟨_, RS, GR.toFrom, ca_not_repoint H.goal H.up GR, ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
    Sa.trans (Sb.trans (Sc.trans (Sd.trans Tp))), Ep⟩
  rcases Resp.eat e he y hy with ⟨e0, h0, _⟩ | h | h
  · rw [entries_ofSure] at h0; cases h0
  · simp only [ofSure, sure_mk, lazyReg, NMem] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

/-- **`[4 p]` at an entry-free goal, no premise** (`nextG7_n4` at the entry-free goals, which are
flat and flag-free). -/
theorem closed0_n4 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N4 S Map lib N env := by
  intro P f fb p M Hp
  exact NextG7.to0 (NextG7.mono (nextG7_n4 lib N env M Hp) fun _ hL => ⟨flat_of_entries hL, Or.inr hL⟩)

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
    (G : GrowU g2 gE) (Gu : GrowR gE g')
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
  have hKq : ∀ {ned : Need}, NedOK g2.re g'.re (SuOf nex.laz) (GoalReg (ofSure (lazyReg r : Sure S))) ned → ∀ z,
      KeepN g2.re (SuOf nex.laz) (fun x => NMem (ofSure (lazyReg r : Sure S)).sure.ned x) ned z →
      z ≠ r ∧ z ≠ g2.re ∧ z ≠ g2.re + 1 ∧
        KeepN gE.re (SuOf nex.laz) (fun x => NMem (ofSure (lazyReg g3.re : Sure S)).sure.ned x) ned z :=
    fun hned z hz => by
      have ns : ∀ w, w < g3.re → ¬ SuOf nex.laz w := fun w hw su => by
        have := R.regs w su.mem
        simp only [ofSure, sure_mk, lazyReg, NMem] at this
        omega
      exact ⟨hz.ne hned (Or.inl (by simp [ofSure, lazyReg, NMem])) (ns r (by omega)),
        hz.ne hned (Or.inr ⟨Nat.le_refl _, by omega⟩) (ns _ (by omega)),
        hz.ne hned (Or.inr ⟨by omega, by omega⟩) (ns _ (by omega)),
        hz.step hned (by omega) (fun y hy => Or.inr (by
          simp only [ofSure, sure_mk, lazyReg, NMem] at hy; omega))⟩
  refine { re := by omega, bo := by omega, drop := R.drop.trans E2E.2.2.1, keep := fun o ho hn => ?_,
           grow := (G.toR.trans Gu).toG, cfr := (condFresh_of_eq (by omega) (cE.trans c3)).trans R.cfr, lo := R.lo,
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
    exact clqConv hr hrk cb2 d2 hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1 (hKq hned)
      (R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hOF hn') st t tm s0 s rb hI htr hs hb
        (fun st' t' => (ag st' t').restrict (by omega)) (hned.toSure (by omega) (fun x hx h => by simp only [lazyReg, NMem] at hx; omega)) regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rb, hmb, G'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict (by omega)) (hned.toSure (by omega) (fun x hx h => by simp only [lazyReg, NMem] at hx; omega)) regs hh hn res hres
    exact ⟨_, M.bwd hs hmb, clqConv hr hrk cb2 d2 hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1 (hKq hned) G'⟩

/-- **`+forl` and the `eqq` block behind the pair's run, `RunOKGen`**
(`eqqLB` for the new relation, any flags; its `sem` is `eqqConv`, its `nec`
`fiveNec`): the result from a state `gL` with the blocks of `g2` and the
registers below `a` (the pair writes `a`, `a+1`). -/
theorem eqqG {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun} (M : MinkC5 lib P f fb fc)
    (hfb : ∃ a b, fb = C a b)
    {g2 g3 gE g' gL : Gen Map} {nex : NextL S} {r there z o' a : Nat} {Q : Wit} {x y : Bool}
    (hr : r < g2.re) (hrk : HoonMap.get g2.cond r = Option.none) (cb2 : CondBelow g2) (d2 : g2.drop = false)
    (ha : a + 2 ≤ g2.re) (hak : HoonMap.get g2.cond a = Option.none)
    (hak1 : HoonMap.get g2.cond (a + 1) = Option.none) (hra : r ≠ a ∧ r ≠ a + 1)
    (hLre : gL.re ≤ a) (hLbo : gL.bo = g2.bo) (hLbl : gL.blocks = g2.blocks) (hLc : gL.cond = g2.cond)
    (hLd : gL.drop = g2.drop)
    (hF : (forl r there : CM Map (Nat × Nat)) g2 = some ((z, o'), g3)) (c3 : g3.cond = g2.cond)
    (rE : gE.re = g3.re) (bE : gE.bo = g3.bo + 1) (cE : gE.cond = g3.cond) (E3 : Ext g3 gE)
    (G : GrowU g2 gE) (Gu : GrowR gE g')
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
  have hKe : ∀ {ned : Need}, NedOK gL.re g'.re (SuOf nex.laz) (GoalReg (ofSure (lazyReg r : Sure S))) ned → ∀ z,
      KeepN gL.re (SuOf nex.laz) (fun x => NMem (ofSure (lazyReg r : Sure S)).sure.ned x) ned z →
      z ≠ r ∧ z ≠ g2.re ∧ z ≠ g2.re + 1 ∧
        KeepN gE.re (SuOf nex.laz) (fun x => NMem (ofSure (pairReg a : Sure S)).sure.ned x) ned z :=
    fun hned z hz => by
      have ns : ∀ w, w < g3.re → w ≠ a → w ≠ a + 1 → ¬ SuOf nex.laz w := fun w hw h1 h2 su => by
        have := R.regs w su.mem
        simp only [ofSure, sure_mk, pairReg, NMem] at this
        omega
      exact ⟨hz.ne hned (Or.inl (by simp [ofSure, lazyReg, NMem])) (ns r (by omega) hra.1 hra.2),
        hz.ne hned (Or.inr ⟨by omega, by omega⟩) (ns _ (by omega) (by omega) (by omega)),
        hz.ne hned (Or.inr ⟨by omega, by omega⟩) (ns _ (by omega) (by omega) (by omega)),
        hz.step hned (by omega) (fun y hy => Or.inr (by
          simp only [ofSure, sure_mk, pairReg, NMem] at hy; omega))⟩
  refine { re := by omega, bo := by omega, drop := R.drop.trans (E2E.2.2.1.trans hLd.symm),
           keep := fun o ho hn => ?_, grow := (GL.toR.trans Gu).toG,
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
        (fun st' t' => (ag st' t').restrict (by omega))
        (hned.toSure (by omega) (fun x hx h => by simp only [pairReg, NMem] at hx; omega)) regs hh hn
    rcases H with ⟨hnz, rfl⟩ | ⟨u, rfl, rc, e2, H⟩
    · exact goalSemCMD_nz hnz (Gp _ ((consStep hfb e1').1 hnz))
    · rcases H with ⟨hnz, rfl⟩ | ⟨v, rfl, rfl⟩
      · exact goalSemCMD_nz hnz (Gp _ (((consStep hfb e1').2 u rfl _ e2).1 hnz))
      · exact eqqConv hr hrk cb2 d2 ha hak hak1 hLre hLbo hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1
          (hKe hned) (Gp _ (((consStep hfb e1').2 u rfl _ e2).2 v rfl))
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rp, hm, G'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict (by omega))
      (hned.toSure (by omega) (fun x hx h => by simp only [pairReg, NMem] at hx; omega)) regs hh hn res hres
    rcases consMink_cases5 M hfb hs hm with ⟨hnz, hmf⟩ | ⟨u, v, rfl, hu, hv⟩
    · exact ⟨rp, hmf, goalSemCMD_nz hnz G'⟩
    · exact ⟨_, ((M.bwd hs hu).2 u _ rfl hv).2 v rfl,
        eqqConv hr hrk cb2 d2 ha hak hak1 hLre hLbo hF c3 rE bE cE E3 kc rl bl R.cfr hk lab' hcf (ag st t).1
          (hKe hned) G'⟩

/-- **`[5 fb fc]` at an entry-free goal that asks nothing, `RunOKGen`**
(`equLS` for the new relation, there with no entry, so no front): the block
`[equ a a+1] hop th` at `g0.bo` behind the pair's run under `%next [this a
this a+1] (jmp0 g0.bo)`, `a = g0.re`; its `sem` is `equConv`, its `nec`
`fiveNec`. -/
theorem equG {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun} (M : MinkC5 lib P f fb fc)
    (hfb : ∃ a b, fb = C a b) {L : Lazy S} {th : Jmp} {g0 g3 g' : Gen Map} {nex : NextL S} {Q : Wit} {x y : Bool}
    (hn : noneEquivalentL L = true) (hL : entries L = []) (hta : th.args = []) (cb0 : CondBelow g0)
    (r3 : g3.re = g0.re + 2) (b3 : g3.bo = g0.bo + 1) (cn3 : g3.cond = g0.cond) (E3 : Ext g0 g3)
    (G3 : GrowU g0 g3) (Gu : GrowR g3 g')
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
           grow := (G3.toR.trans Gu).toG, cfr := (condFresh_of_eq (by omega) cn3).trans R.cfr, lo := R.lo,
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
        (fun st' t' => (ag st' t').restrict (by omega))
        (hned.toSure (by omega) (fun x hx h => by simp only [pairReg, NMem] at hx; omega)) regs hh hn0
    rcases H with ⟨hnz, rfl⟩ | ⟨u, rfl, rc, e2, H⟩
    · exact goalSemCMD_nz hnz (Gp _ ((consStep hfb e1').1 hnz))
    · rcases H with ⟨hnz, rfl⟩ | ⟨v, rfl, rfl⟩
      · exact goalSemCMD_nz hnz (Gp _ (((consStep hfb e1').2 u rfl _ e2).1 hnz))
      · exact equConv hn hta cb0 r3 cn3 rl bl R.cfr kN lab' (by omega) hcf (ag st t).1
          (fun z hz => hz.step hned (by omega) (fun y hy => Or.inr (by
            simp only [ofSure, sure_mk, pairReg, NMem] at hy; omega)))
          (Gp _ (((consStep hfb e1').2 u rfl _ e2).2 v rfl))
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn0 res hres
    obtain ⟨rp, hm, G'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict (by omega))
      (hned.toSure (by omega) (fun x hx h => by simp only [pairReg, NMem] at hx; omega)) regs hh hn0 res hres
    rcases consMink_cases5 M hfb hs hm with ⟨hnz, hmf⟩ | ⟨u, v, rfl, hu, hv⟩
    · exact ⟨rp, hmf, goalSemCMD_nz hnz G'⟩
    · exact ⟨_, ((M.bwd hs hu).2 u _ rfl hv).2 v rfl,
        equConv hn hta cb0 r3 cn3 rl bl R.cfr kN lab' (by omega) hcf (ag st t).1
          (fun z hz => hz.step hned (by omega) (fun y hy => Or.inr (by
            simp only [ofSure, sure_mk, pairReg, NMem] at hy; omega))) G'⟩

/-- **`[3 p]` at an entry-free goal, no premise**: at a goal that asks
nothing the operand's own `NextGC0` at the goal (`RunOKGen.wutNone`), else
`three_pre`, the operand's `NextGC0` under `%next (lazy-from-reg arg) (jmp0
o)` (`premG_ofSure`), `clqG`, `collG`; the tags as `tagCA_callTreeA`'s `%3`
case. -/
theorem closed0_n3 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N3 S Map lib N env := by
  intro P f fb p M Hp sup region g0 g1 L th nex H hL hr
  by_cases en : noneEquivalentL L = true
  · have hr' := hr
    rw [runLC_n3_next, if_pos en] at hr'
    obtain ⟨Q, R, gu, Res, Tg, Te⟩ := Hp H hL hr'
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
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := Hp Pp (entries_ofSure _) h
  have RA := clqG (y := false) M CP.rlt CP.rkey cbA d2 h3 c3 hreE hboE hcnE E3E GU gup hbE Rp
  have RS := collG (x := false) CP H (Or.inr hL) (by rw [hL]; simp) (GU.toR.trans gup) rfl rfl rfl CP.le RA.re RA.cfr RA
  -- the tags of the steps before the operand's run
  have Sa := TagCS.of_st (R := region) (collapseL_tag hc2 (fun e he => by rw [hL] at he; cases he))
  have Sb := TagCS.of_k (R := region) (kt_forl _ _) (kc_forl _ _) (kd_forl _ _) h3
  have Sc := TagCS.of_k (R := region) KT.re' KC.re' KD.re' (re_apply g3)
  have Sd := TagCS.of_k (R := region) (KT.emit' _) (KC.emit' _) (KD.emit' _)
    (emit_apply ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩ { g3 with re := g3.re + 1 })
  rw [← hgE] at Sd
  have hre1 := Rp.re
  refine ⟨_, RS, GUA.toR.trans (GU.toR.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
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
  intro P f fp fq p q M hfb hpp hqp Mp Mq Hp Hq sup region g0 g1 L th nex H hL hr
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
    obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := pairG0 lib N env (minkCC_cons lib P hfb _) hpp Mp Mq Hp Hq (Or.inl ⟨_, rfl, rfl, rfl⟩) Pp k4 k5 k6 k7
    have RS := equG (x := false) (y := false) M hfb en hL hta H.cb reE boE cnE EE GU gup (by rw [kE, hblk]) Rp
    have hre1 := Rp.re
    refine ⟨_, RS, GU.toR.trans gup, ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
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
    obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := pairG0 lib N env (minkCC_cons lib P hfb _) hpp Mp Mq Hp Hq (Or.inl ⟨_, rfl, rfl, rfl⟩) Pp k4 k5 k6 k7
    obtain ⟨gL, hgL⟩ : ∃ g : Gen Map, g = { gA with re := g0.re } := ⟨_, rfl⟩
    have RA := eqqG (y := false) M hfb (g2 := gA) (g3 := g3) (gE := g3.emitted blk) (gL := gL) CP.rlt CP.rkey cbA d2
      (by omega) (by rw [hak _ (by omega)]; exact nk0 _ (Nat.le_refl _))
      (by rw [hak _ (by omega)]; exact nk0 _ (by omega))
      (by
        rcases CP0.rreg with h | h
        · have := H.goal.sregs r h; omega
        · omega)
      (by rw [hgL]; exact Nat.le_refl _) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) h3 c3 reE boE cnE
      E3E GU gup (by rw [kE, hblk]) Rp
    have hre1 := Rp.re
    have RS := collG (x := false) CP H (Or.inr hL) (by rw [hL]; simp) (GU.toR.trans gup) (by rw [hgL]) (by rw [hgL]) (by rw [hgL])
      (by rw [hgL]; exact Nat.le_refl _) (by omega) ((condFresh_of_eq (by omega) (cnE.trans c3)).trans Rp.cfr) RA
    refine ⟨_, RS, GUA.toR.trans (GU.toR.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, fun e he y hy => ?_⟩,
      Sa.trans (Sb.trans (Sc.trans (Sd.trans Tp))), Ep⟩
    rcases Resp.eat e he y hy with ⟨e0, h0, _⟩ | h | h
    · rw [entries_ofSure] at h0; cases h0
    · simp only [ofSure, sure_mk, pairReg, NMem] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

/-! ## `[4 p]` and `[3 p]` under `%done` -/

/-- **`[4 p]` under `%done` or `%pick` (`pk`), the operand in `NextGC0`**: `four_done_pre`,
the operand's `NextGC0` under `%next (lazy-from-reg arg) (jmp0 o)`
(`premG_ofSure`), `unaryGD_ok` with `incTone`. -/
theorem cm2_done_n4 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fb : Noun} {p : Nomm} {pk : Bool}
    (M : MinkC4 lib P f fb) (Hp : NextGC0 (S := S) (Map := Map) lib N env P fb p) :
    DoneGS S Map lib N env P f (Nomm.n4 p) pk := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain ⟨g', h, E, GU, hc, ht, hre, hbo, hd, hfr, hfix, hblk⟩ := four_done_pre (lib := lib) hg d0 hu hcb hr
  have Pp : PremG (Map := Map) (ofSure (lazyReg (g0.re + 1) : Sure S)) (jmp0 g0.bo) g' :=
    premG_ofSure (by omega) (by omega) (by omega) trivial
      (fun x hx => by
        simp only [lazyReg, NMem] at hx; subst hx
        exact ⟨by omega, by rw [hc]; exact condBelow_none hcb (by omega)⟩)
      trivial hd (GU.up hu) (hcl.growU GU) (CondFresh.below (condFresh_of_eq (by omega) hc) hcb)
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := Hp Pp (entries_ofSure _) h
  exact ⟨unaryGD_ok (T := incTone) (fun tm r hr => by cases r with
      | zero q => exact absurd rfl (hr q) | one q => rfl | two t => rfl) M.fwd M.bwd
    (fun _ x h => absurd (fitsS_lazyReg _ x) h) E GU hc
    (fun r hr => by have h' : r = g0.re + 1 := hr; subst h'; exact ⟨Nat.le_succ _, by omega⟩) (by omega) hfr Rp gup
    hfix hblk, Resp.lu, Resp.cl, Resp.ecl, Resp.sa, (TagCS.of_eqs ht hc (hd.trans d0.symm)).trans Tp, Ep⟩

/-- **`[3 p]` under `%done` or `%pick` (`pk`), the operand in `NextGC0`**: `three_done_pre`,
the operand's `NextGC0` under `%next (lazy-from-reg r) (jmp0 o)`,
`unaryGD_ok` with `wutTone`. -/
theorem cm2_done_n3 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fb : Noun} {p : Nomm} {pk : Bool}
    (M : MinkC3 lib P f fb) (Hp : NextGC0 (S := S) (Map := Map) lib N env P fb p) :
    DoneGS S Map lib N env P f (Nomm.n3 p) pk := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain ⟨g', a, o, h, E, GU, hc, ht, ha, ho0, ho, hd, hfr, hfix, hblk⟩ := three_done_pre (lib := lib) hg b0 d0 hu hcb hr
  have Pp : PremG (Map := Map) (ofSure (lazyReg a : Sure S)) (jmp0 o) g' :=
    premG_ofSure (by omega) (by omega) ho trivial
      (fun x hx => by
        simp only [lazyReg, NMem] at hx; subst hx
        exact ⟨ha.2, by rw [hc]; exact condBelow_none hcb ha.1⟩)
      trivial hd (GU.up hu) (hcl.growU GU) (CondFresh.below (condFresh_of_eq E.1 hc) hcb)
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := Hp Pp (entries_ofSure _) h
  exact ⟨unaryGD_ok (T := fun _ => wutTone) wutTone_keep M.fwd M.bwd (fun _ x h => absurd (fitsS_lazyReg _ x) h)
    E GU hc (fun r hr => by have h' : r = a := hr; subst h'; exact ha) ho hfr Rp gup hfix hblk,
    Resp.lu, Resp.cl, Resp.ecl, Resp.sa, (TagCS.of_eqs ht hc (hd.trans d0.symm)).trans Tp, Ep⟩

/-- **`[5 p q]` under `%done` or `%pick` (`pk`), the parts in `NextGC0`**: `five_done_pre`,
the pair under `%next [this r-p this r-q] (jmp0 o)` (`pairG0`),
`unaryGD_ok` with `eqqTone` (`MinkC5.fwdT`, `MinkC5.bwdT`). -/
theorem cm2_done_n5 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm}
    {pk : Bool} (M : MinkC5 lib P f fp fq) (hfb : ∃ a b, fp = C a b) (hpp : p.pure = true)
    (Mp : MinkEq lib P fp p) (Mq : MinkEq lib P fq q)
    (Hp : NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q) :
    DoneGS S Map lib N env P f (Nomm.n5 p q) pk := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain ⟨g', a, o, g4, g5, g6, nexF, nexF', nexS, k4, k5, k6, k7, E, GU, hc, ht, ha, ho0, ho, hd, hfr, hfix, hblk⟩ :=
    five_done_pre (lib := lib) hg b0 d0 hu hcb hr
  have Pp : PremG (Map := Map) (ofSure (pairReg a : Sure S)) (jmp0 o) g' :=
    premG_ofSure (by omega) (by omega) ho (by simp [pairReg, Distinct, NMem])
      (fun x hx => by
        simp only [pairReg, NMem] at hx
        refine ⟨by omega, ?_⟩
        rw [hc]; exact condBelow_none hcb (by omega))
      (by simp [pairReg, Clean]) hd (GU.up hu) (hcl.growU GU) (CondFresh.below (condFresh_of_eq E.1 hc) hcb)
  obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := pairG0 lib N env (minkCC_cons lib P hfb _) hpp Mp Mq Hp Hq (Or.inl ⟨_, rfl, rfl, rfl⟩) Pp k4 k5 k6 k7
  refine ⟨unaryGD_ok (T := eqqTone) eqqTone_keep (M.fwdT hfb) (M.bwdT hfb) (fun tm x h => eqqTone_noFit tm x h)
    E GU hc (fun r hr => by simp only [pairReg, NMem] at hr; omega) ho hfr Rp gup hfix ?_,
    Resp.lu, Resp.cl, Resp.ecl, Resp.sa, (TagCS.of_eqs ht hc (hd.trans d0.symm)).trans Tp, Ep⟩
  intro c hc' σ Inv ν O gul st regs t tm x hI htr hx
  cases x with
  | atom _ => simp [pairReg, HoldsN] at hx
  | cell u v => exact hblk c hc' σ Inv ν O gul st regs t tm u v hI htr hx.1 hx.2

/-! ## The cons under `%pick` -/

/-- **The tone of a cons as a test**: its product is a cell; an atom would
be a crash (the block of a cons under `%pick` is the bomb). -/
def cellTone (tm : Trace) : Tone → Tone
  | Tone.zero (Noun.atom _) => Tone.two tm
  | r => r

theorem cellTone_cons {lib : Lib} {P : Noun → Prop} {gul : Noun} {n : Nat} {tm : Trace} {s f fh ft : Noun}
    {r : Tone} (M : MinkCC lib P consK f fh ft) (hs : P s) (h : minkF lib gul n tm s f = some r) :
    cellTone tm r = r := by
  obtain ⟨n', _, rh, _, H⟩ := M.fwd hs h
  rcases H with ⟨hnz, rfl⟩ | ⟨x, rfl, rt, _, ⟨hnz, rfl⟩ | ⟨y, rfl, rfl⟩⟩
  · cases r with
    | zero q => exact absurd rfl (hnz q)
    | one _ => rfl
    | two _ => rfl
  · cases r with
    | zero q => exact absurd rfl (hnz q)
    | one _ => rfl
    | two _ => rfl
  · rfl

/-- **The cons under `%pick`, the parts in `NextGC0`** (a cons as the test
of a `%6`): the bomb block at `g0.bo`, the parts under `%next` of the goal
that asks nothing into it (`pairG0` with the given halves that ask nothing),
`unaryGD_ok` with `cellTone` (the product is a cell, the pick of a cell is a
crash, the bomb crashes). -/
theorem cm2_pick_cons (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm}
    (M : MinkCC lib P consK f fp fq) (hpp : p.pure = true) (Mp : MinkEq lib P fp p) (Mq : MinkEq lib P fq q)
    (Hp : NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q) :
    DoneGS S Map lib N env P f (Nomm.cons p q) true := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  cases goal with
  | next _ _ => exact hg.elim
  | done => exact absurd (show true = false from hg) (by decide)
  | pick z o =>
    have e : (runLC env sup (Nomm.cons p q) (CGoalL.pick z o : CGoalL S) region : CM Map (NextL S)) = (do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        let nex2 ← runLC env sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
        let nex2 ← pastL env.cod nex2 p region
        let nex1 ← runLC env sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
        copyL nex1 nex2.laz) := rfl
    simp only [CGoal.toL] at hr
    rw [e] at hr
    obtain ⟨o', g', he, hr⟩ := bind_some hr
    rw [emit_apply] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨nq, g4, k4, hr⟩ := bind_some hr
    obtain ⟨nq', g5, k5, hr⟩ := bind_some hr
    obtain ⟨np, g6, k6, k7⟩ := bind_some hr
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.bom Option.none⟩ := ⟨_, rfl⟩
    rw [← hblk] at k4
    have E : Ext g0 (g0.emitted blk) := ext_emit _ _
    have GU : GrowU g0 (g0.emitted blk) :=
      (grow_emit (g := g0) (b := blk) (fun j hj => by rw [hblk] at hj; simp [finJumps] at hj)).toU hu
    have dE : (g0.emitted blk).drop = false := by rw [emitted_drop]; exact d0
    have boE : (g0.emitted blk).bo = g0.bo + 1 := emitted_bo _ _
    have Pp : PremG (Map := Map) (ofSure (Sure.bunt : Sure S)) (jmp0 g0.bo) (g0.emitted blk) :=
      premG_ofSure (by omega) b0 (by omega) trivial (fun x hx => hx.elim) trivial dE (GU.up hu) (hcl.growU GU)
        (CondFresh.below (condFresh_of_eq (Nat.le_refl _) rfl) hcb)
    obtain ⟨Qp, Rp, gup, Resp, Tp, Ep⟩ := pairG0 lib N env M hpp Mp Mq Hp Hq (Or.inr ⟨rfl, rfl, rfl⟩) Pp k4 k5 k6 k7
    refine ⟨unaryGD_ok (T := cellTone) (f := f) (fb := f) (u := Sure.bunt)
        (fun tm r hr => by cases r with
          | zero q => exact absurd rfl (hr q)
          | one q => rfl
          | two t => rfl)
        (fun hs hm => ⟨_, Nat.le_refl _, _, hm, (cellTone_cons M hs hm).symm⟩)
        (fun hs hm => by obtain ⟨n, hn⟩ := hm; rw [cellTone_cons M hs hn]; exact ⟨n, hn⟩)
        (fun _ x h => absurd (fitsS_bunt x) h) E GU rfl (fun r hr => hr.elim) (by rw [boE]; exact Nat.lt_succ_self _)
        (fresh_emitted d0 (by rw [hblk]) rfl) Rp gup
        (fix_of_keeps (gs := g0) rfl (keepsA_emitted d0 (by rw [hblk]; exact blobIn_fin trivial))
          (keeps_emitted d0 (by rw [hblk]; exact blobIn_fin trivial))) ?_,
      Resp.lu, Resp.cl, Resp.ecl, Resp.sa, TagCS.trans (by exact TagCS.of_eqs rfl rfl rfl) Tp, Ep⟩
    intro c hc σ Inv ν O gul st regs t tm x hI htr hx
    have hb := emitted_get' d0 (hc _ (Nat.le_refl _) (by omega))
    have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
    rw [hblk, execBlob_bom'] at hj
    cases x with
    | atom n => exact ⟨Tone.two t, st, hI, Needs.le_refl _, hj, ToneRel.two htr⟩
    | cell u v =>
      exact ⟨fun e => (by cases e), fun e => (by cases e),
        fun _ _ => ⟨Tone.two t, st, hI, Needs.le_refl _, hj, ToneRel.two htr⟩⟩

/-! ## `[6 c a b]` under `%done` -/

/-- **A call-free nomm without `%6` is in the class under `%done` and under
`%pick`** (`pk`; the leaves of `Frag0`: `[0 0]` and `%10` included): the old
tower's unary relation (`uok_x` on `FragX.frag`: `UOKC.run` at `%done`,
`pickD_of_uok` at `%pick`), a result without entry (`entries_pure_any`) and
with a clean need (`runX_clean`), the tags by `tagCS_leaf`. -/
theorem doneGS_leaf (lib : Lib) (N : Needs) (env : CallEnv) {f : Noun} {nm : Nomm} (hp : nm.pure = true)
    (h6 : noSix nm = true) {P : Noun → Prop} (M : MinkEq lib P f nm) {pk : Bool} :
    DoneGS S Map lib N env P f nm pk := by
  intro sup region g0 g1 nex goal hg b0 d0 hu hcl hcb h
  have hfx : FragX (S := S) nm := FragX.frag (frag_of_pure_noSix nm hp h6)
  have hc0 := sixCount_pure_noSix nm hp h6
  have e0 : entries nex.laz = [] := entries_pure_any env hp h6 (goal := goal) h
  have hx := eq_ofSure_of_entries e0
  have nE : ∀ e, e ∉ entries nex.laz := fun e he => by rw [e0] at he; cases he
  have hrL := h
  rw [runLC_eq env nm (Nomm.noCall_of_pure nm hp)] at hrL
  have gi : GoalIn g0.re goal := by
    cases goal with
    | done => trivial
    | pick z o => exact ⟨fun x hx => by simp [hg.2.1] at hx, fun x hx => by simp [hg.2.2.1] at hx⟩
    | next _ _ => exact hg.elim
  have gc : GClean goal := by
    cases goal with
    | done => trivial
    | pick _ _ => trivial
    | next _ _ => exact hg.elim
  have T := tagCS_leaf env hp h6 goal gi d0 h
  have RD : RunOKGD (Map := Map) lib N P f goal g0 g1 nex := by
    cases goal with
    | next _ _ => exact hg.elim
    | pick z o =>
      have hk : pk = true := hg.1
      subst hk
      have HP : PickD (S := S) (Map := Map) lib N env P f nm 0 := by
        intro sup' region' g0' g1' nex' z' o' hz' ho' hj' b0' d0' hu' hcl' hcb' h'
        have := pickD_of_uok (S := S) (Map := Map) (N := N) (P := P) lib env (uok_x lib hfx) M (by rw [hc0]; omega)
          z' o' hz' ho' hj' b0' d0' hu' hcl' hcb' h'
        rwa [hc0] at this
      exact PickD.toG HP (CGoal.pick z o) hg b0 d0 hu hcl hcb h
    | done =>
      have U := uokc_of_uok (S := S) (Map := Map) lib env (uok_x lib hfx) M
      have R := U.run (sup := sup) (goal := CGoal.done) (region := region) trivial trivial trivial trivial trivial
        (by rw [hc0]; omega) b0 d0 hu hcl hcb (fun r hr => hr.elim) h
      exact (R.toB (N := N)).toGD e0 (fun _ h => h.off)
  exact ⟨RD, by rw [hx]; exact Raw.labUniq_ofSure _, runX_clean hfx (goal := goal) gc hrL,
    fun e he => absurd he (nE e), fun e he => absurd he (nE e), T.1, fun e he => absurd he (nE e)⟩

/-- **A call-free nomm without `%6` is in `NextGC0`**: at an entry-free goal
the old tower's relation (`lokSE_of_uok`) is `RunOKGen` (`RunOKLS.toGen`),
the result has no entry. -/
theorem nextGC0_leaf (lib : Lib) (N : Needs) (env : CallEnv) {f : Noun} {nm : Nomm} (hp : nm.pure = true)
    (h6 : noSix nm = true) {P : Noun → Prop} (M : MinkEq lib P f nm) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  intro sup region g0 g1 L th nex H hL hr
  have hfx : FragX (S := S) nm := FragX.frag (frag_of_pure_noSix nm hp h6)
  have hc0 := sixCount_pure_noSix nm hp h6
  have E := lokSE_of_uok (N := N) lib env (uok_x (S := S) (Map := Map) lib hfx) M hc0
  obtain ⟨⟨Q, R⟩, -, -, -⟩ := E.run hL (by rw [hc0]; omega) H.bo H.drop H.up H.clr H.cb H.goal.jmp.1 H.goal.jmp.2
    H.ta H.goal.dist (fun x hx => ⟨H.goal.sregs x hx, H.nc x hx⟩) H.cl hr
  have eL := eq_ofSure_of_entries hL
  have hr' : runLC env sup nm (CGoal.toL (CGoal.next L.sure th)) region g0 = some (nex, g1) := by
    simp only [CGoal.toL]; rw [← eL]; exact hr
  have e0 : entries nex.laz = [] := entries_pure_any env hp h6 (goal := CGoal.next L.sure th) hr'
  have nE : ∀ e, e ∉ entries nex.laz := fun e he => by rw [e0] at he; cases he
  have T := tagCS_leaf env hp h6 (CGoal.next L.sure th) ⟨fun r hr => H.goal.sregs r hr, jmpIn_nil H.ta⟩ H.drop hr'
  exact ⟨Q, R.toGen (frontsG_nil hL) (fun e he => absurd he (nE e)) (fun _ h => h.off), R.grow.toR,
    ⟨by rw [eq_ofSure_of_entries e0]; exact Raw.labUniq_ofSure _, E.clean hL H.cl hr, fun e he => absurd he (nE e),
      fun e he => absurd he (nE e), fun e he => absurd he (nE e)⟩, T.1, fun e he => absurd he (nE e)⟩

/-- **A branch's tree at the fork, plain or wrapped** (`WrapL`): its labels
apart per node, its needs clean, its registers below `lim`. -/
theorem WrapL.res {y : Nat} {x l : Lazy S} (h : WrapL y x l) (lu : Raw.LabUniq x) (cl : Clean x.sure.ned)
    (ecl : ∀ e ∈ entries x, Clean e.2.sure.ned) {lim : Nat} (hr : ∀ r, NMem x.sure.ned r → r < lim)
    (her : ∀ e ∈ entries x, ∀ r, NMem e.2.sure.ned r → r < lim) :
    ∀ e ∈ (y, l) :: entries l, ((e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup) ∧
      Clean e.2.sure.ned ∧ ∀ r, NMem e.2.sure.ned r → r < lim := by
  have hx : ∀ e ∈ (y, x) :: entries x, ((e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup) ∧
      Clean e.2.sure.ned ∧ ∀ r, NMem e.2.sure.ned r → r < lim := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨lu (0, x) List.mem_cons_self, cl, hr⟩
    · exact ⟨lu e (List.mem_cons_of_mem _ he), ecl e he, her e he⟩
  rcases h with rfl | rfl
  · exact hx
  · intro e he
    rw [entries_wrap] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨by simp [bond_mk], by simp [fork_mk]⟩, by simp [sure_mk, Sure.bunt, Clean],
        fun r h => by simp [sure_mk, Sure.bunt, NMem] at h⟩
    · exact hx e he

/-- **The result side of `[6 c a b]` under `%done` or `%pick`** (`DoneGS`'s
`LabUniq`, `Clean`, `SureApart`): when the fork is small the result is the
copy of the test's with the fork, whose branch trees have their registers
below the test's; past `+lazy-max` it is the test's with the shut register
added to its sure need (`copyL_sure`). -/
theorem six_done_res (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {fc fa fb : Noun} {c a b : Nomm}
    {pk : Bool} (Hc : DoneGS S Map lib N env P fc c true)
    (Ha : DoneGS S Map lib N env P fa a pk) (Hb : DoneGS S Map lib N env P fb b pk)
    {sup : Option Nomm} {region : List Nat} {g0 g4 : Gen Map} {nex : NextL S} {goal : CGoal S}
    (hg : SixGoal pk g0.bo goal)
    (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0) (hcl0 : Clear g0) (hcb0 : CondBelow g0)
    (h : runLC env sup (Nomm.n6 c a b) goal.toL region g0 = some (nex, g4)) :
    Raw.LabUniq nex.laz ∧ Clean nex.laz.sure.ned ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) ∧
      SureApart nex.laz ∧ TagCS region g0 g4 ∧ ∀ e ∈ entries nex.laz, TagOK region g4 e.1 := by
  have gm : ∀ r, ¬ GMem goal r := hg.noMem
  obtain ⟨x1, x0, xc, g1, g2, g3, l0, l1, h1, h2, hx0a, hx1a, h3, hl01, hrest⟩ :=
    runLC_six_done_apartW env sup hg.toL h
  obtain ⟨Rb, lub, clb, eclb, -, T1, E1⟩ := Hb goal hg b0 d0 hu hcl0 hcb0 h1
  have b1 : 1 ≤ g1.bo := Nat.le_trans b0 Rb.ext.2.1
  have d1 : g1.drop = false := Rb.ext.2.2.1.trans d0
  have u1 : UpBelow g1 := Rb.grow.up hu
  have cl1 : Clear g1 := hcl0.growR Rb.grow
  have cb1 : CondBelow g1 := Rb.cfr.below hcb0
  obtain ⟨Ra, lua, cla, ecla, -, T2, E2⟩ := Ha goal (hg.mono Rb.ext.2.1) b1 d1 u1 cl1 cb1 h2
  have u2 : UpBelow g2 := Ra.grow.up u1
  have d2 : g2.drop = false := Ra.ext.2.2.1.trans d1
  have b12 : g1.bo ≤ g2.bo := Ra.ext.2.1
  have hi1 : x1.th.there < g1.bo := Rb.hi
  have GU : GrowU g2 (sixGenL g2 x0.th x1.th region) := (grow_sixGenL region (jumpsBelow_hop Ra.lo Ra.hi)
    (jumpsBelow_hop Rb.lo (by omega))).toU u2
  have cb2 : CondBelow g2 := Ra.cfr.below cb1
  obtain ⟨Rc, luc, clc, eclc, sac, T3, E3⟩ := Hc (CGoal.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1)))
    ⟨rfl, rfl, rfl, ⟨by simp only [jmp0]; omega, by simp only [jmp0, sixGenL_bo]; omega⟩,
      by simp only [jmp0]; omega, by simp only [jmp0, sixGenL_bo]; omega⟩
    (by simp only [sixGenL_bo]; omega) (by simp [d2]) (GU.up u2) ((cl1.growR Ra.grow).growU GU)
    (fun k hk => by simp only [sixGenL_cond, sixGenL_re] at hk ⊢; exact cb2 k hk) h3
  have re01 : g0.re ≤ g1.re := Rb.ext.1
  have re12 : g1.re ≤ g2.re := Ra.ext.1
  have rc : ∀ r, NMem xc.laz.sure.ned r → g2.re ≤ r := fun r hr => by
    have := (Rc.regs r hr).resolve_left (fun e => e); simp only [sixGenL_re] at this; exact this.1
  have ec : ∀ e ∈ entries xc.laz, ∀ r, NMem e.2.sure.ned r → r < g3.re := fun e he r hr =>
    ((Rc.eregs e he).2 r hr).2
  have hap : ∀ e ∈ xc.laz.fork, e.1.1 ≠ g2.bo := fun e he => by
    have hm : e.1 ∈ entries xc.laz := by rw [entries_eq]; exact List.mem_append_right _ (fork_mem_entries he)
    have := (Rc.labs _ hm).1; simp only [sixGenL_bo] at this; omega
  have w0 : WrapL g2.bo x0.laz l0 := hl01.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have w1 : WrapL (g2.bo + 1) x1.laz l1 := hl01.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  -- the tags: the branches', the fork blocks' (`sixGenL`), the test's
  have TG : TagCS region g2 (sixGenL g2 x0.th x1.th region) :=
    ⟨tagStep_sixGenL (sfx_refl region) g2 x0.th x1.th, CondTag.of_eq (sixGenL_cond _ _ _ _),
      sixGenL_drop _ _ _ _⟩
  have ty := tags_sixGenL_y (g2 := g2) x0.th x1.th region d2
  have dt3 : g3.drop = false := T3.drop.trans (by simp [d2])
  have Tf : ∀ e ∈ entries (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] []),
      TagOK region g3 e.1 := by
    have ok0 : TagOK region (sixGenL g2 x0.th x1.th region) g2.bo := fun t e => by
      rw [ty.1] at e; cases e; exact sfx_refl region
    have ok1 : TagOK region (sixGenL g2 x0.th x1.th region) (g2.bo + 1) := fun t e => by
      rw [ty.2] at e; cases e; exact sfx_refl region
    intro e he
    rw [entries_six] at he
    rcases List.mem_append.mp he with he | he
    · rcases w0.cases e he with ⟨hy, _⟩ | rfl | he
      · rw [hy]; exact ok0.cs T3
      · exact ok0.cs T3
      · exact ((E2 e he).cs TG).cs T3
    · rcases w1.cases e he with ⟨hy, _⟩ | rfl | he
      · rw [hy]; exact ok1.cs T3
      · exact ok1.cs T3
      · exact (((E1 e he).cs T2).cs TG).cs T3
  have T03 : TagCS region g0 g3 := T1.trans (T2.trans (TG.trans T3))
  cases hbg : lazyBig (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])
  · -- small: the copy of the test's result with the fork
    have hc := sixTail_small hrest hbg
    obtain ⟨T4, E4⟩ := copyL_tagC hc E3 Tf
    rw [copyL_six_apart xc l0 l1 g2.bo (g2.bo + 1) g3 hap] at hc
    obtain ⟨⟨u, g4'⟩, hadd, e4⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at e4
    obtain ⟨rfl, -⟩ := e4
    have en := entries_copy_six xc.laz (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      g2.bo (g2.bo + 1) l0 l1
    have T0 := w0.res lua cla ecla (lim := g2.re) (fun r hr => ((Ra.regs r hr).resolve_left (gm r)).2)
      (fun e he r hr => ((Ra.eregs e he).2 r hr).2)
    have T1 := w1.res lub clb eclb (lim := g2.re)
      (fun r hr => by have := ((Rb.regs r hr).resolve_left (gm r)).2; omega)
      (fun e he r hr => by have := ((Rb.eregs e he).2 r hr).2; omega)
    have T : ∀ e ∈ (g2.bo, l0) :: entries l0 ++ ((g2.bo + 1, l1) :: entries l1),
        ((e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup) ∧
        Clean e.2.sure.ned ∧ ∀ r, NMem e.2.sure.ned r → r < g2.re := fun e he =>
      (List.mem_append.mp he).elim (T0 e) (T1 e)
    refine ⟨?_, clc, ?_, ?_, T03.trans T4, E4⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨n1, n2⟩ := luc (0, xc.laz) List.mem_cons_self
        refine ⟨n1, ?_⟩
        show ((xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]).map (·.1.1)).Nodup
        rw [List.map_append]
        refine List.nodup_append.mpr ⟨n2, by simp, fun x hx y hy => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        rw [hy]; exact hap e he
      · rw [en] at he
        rcases List.mem_append.mp he with h | h
        · exact luc e (List.mem_cons_of_mem _ h)
        · exact (T e h).1
    · intro e he
      rw [en] at he
      rcases List.mem_append.mp he with h | h
      · exact eclc e h
      · exact (T e h).2.1
    · intro e he r hr hr'
      rw [en] at he
      rcases List.mem_append.mp he with h | h
      · exact sac e h r hr hr'
      · have := (T e h).2.2 r hr; have := rc r hr'; omega
  · -- past `+lazy-max`: the test's result with the shut register
    rw [hbg] at hrest
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    have h12 := bind_eq_of (emit_apply ⟨[], [], Termin.hop xc.th⟩ g3) hrest
    obtain ⟨lz', gL, hL', h13⟩ := bind_some h12
    unfold lazyShut at hL'
    rw [softLess_noSoft, hbg] at hL'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL'
    obtain ⟨rk, gK, hK, hP⟩ := bind_some hL'
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have TE : TagCS region g3 (g3.emitted ⟨[], [], Termin.hop xc.th⟩) :=
      TagCS.of_k (KT.emit' _) (KC.emit' _) (KD.emit' _) (emit_apply _ g3)
    have TK := kern_tagCS hK (by simp [Gen.emitted, dt3]) (fun e he => (Tf e he).cs TE)
    obtain ⟨T5, E5⟩ := copyL_tagC h13 (fun e he => ((E3 e he).cs TE).cs TK) (noEntries_ofSure _)
    have cl9 := clean_copyL h13 clc (by simp [ofSure, Clean])
    have d3 : g3.drop = false := Rc.ext.2.2.1.trans (by simp [d2])
    have cb3 : CondBelow g3 := Rc.cfr.below (fun k hk => by
      simp only [sixGenL_cond, sixGenL_re] at hk ⊢; exact cb2 k hk)
    obtain ⟨rfl, Wk⟩ := kern_specBunt hK (by simp [Gen.emitted, d3])
      (fun k hk => by rw [emitted_cond] at hk; rw [emitted_re]; exact cb3 k hk)
    have reK : (g3.emitted ⟨[], [], Termin.hop xc.th⟩).re + 1 ≤ gK.re := Wk.le
    rw [emitted_re] at reK
    rw [copyL_sure, map_apply] at h13
    obtain ⟨⟨nexO, g9'⟩, hcO, e9⟩ := Option.map_eq_some_iff.mp h13
    simp only [Prod.mk.injEq] at e9
    obtain ⟨rfl, -⟩ := e9
    obtain ⟨-, -, -, regO, -⟩ := copy_ok hcO
    have eN : entries (mk nexO.laz xc.laz.fork xc.laz.bond) = entries xc.laz := by
      rw [entries_eq, entries_eq xc.laz]; rfl
    refine ⟨?_, cl9, ?_, ?_, T03.trans (TE.trans (TK.trans T5)), E5⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact luc (0, xc.laz) List.mem_cons_self
      · rw [eN] at he; exact luc e (List.mem_cons_of_mem _ he)
    · intro e he; rw [eN] at he; exact eclc e he
    · intro e he r hr hr'
      rw [eN] at he
      have := ec e he r hr
      rcases regO r hr' with h' | h' | h'
      · exact sac e he r hr h'
      · simp only [NMem, emitted_re] at h'; omega
      · omega

/-- **`[6 c a b]` under `%done` or `%pick`** (`pk`), the test in the class at
`%pick`, the branches at the `%6`'s goal: `six_doneGD` (any fork,
`+lazy-shut` past `+lazy-max`) and `six_done_res`.  At `pk` true this is the
class at `%pick` of a `%6`: a `%6` test may hold a `%6`. -/
theorem cm2_done_n6 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fc fa fb : Noun} {c a b : Nomm}
    {pk : Bool} (M : MinkC6 lib P f fc fa fb) (Hc : DoneGS S Map lib N env P fc c true)
    (Ha : DoneGS S Map lib N env P fa a pk) (Hb : DoneGS S Map lib N env P fb b pk) :
    DoneGS S Map lib N env P f (Nomm.n6 c a b) pk := by
  intro sup region g0 g4 nex goal hg b0 d0 hu hcl hcb hr
  exact ⟨six_doneGD lib env M (fun goal hg b0 d0 hu hcl hcb hr => (Hc goal hg b0 d0 hu hcl hcb hr).1)
        (fun goal hg b0 d0 hu hcl hcb hr => (Ha goal hg b0 d0 hu hcl hcb hr).1)
        (fun goal hg b0 d0 hu hcl hcb hr => (Hb goal hg b0 d0 hu hcl hcb hr).1)
        (Or.inl fun goal hg b0 d0 hu hcl hcb hr =>
          ⟨(Hc goal hg b0 d0 hu hcl hcb hr).2.2.1, (Hc goal hg b0 d0 hu hcl hcb hr).2.2.2.2.1⟩)
        goal hg b0 d0 hu hcl hcb hr,
      six_done_res lib N env Hc Ha Hb hg b0 d0 hu hcl hcb hr⟩

/-- **`%6` under `%next` at an entry-free goal**: the test in `Frag0` and in
the class at `%pick` (`closed0_n6_ent`). -/
theorem closed0_n6 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N6 S Map lib N env :=
  fun M hc Hc Ha Hb => closed0_n6_ent lib N env M hc Hc Ha Hb

/-! ## The contract on `Frag0` -/

/-- **`[0 0]`, the bomb, is in `NextGCS`** (at any goal, for any formula
that crashes as `[0 0]` does, an atom formula included): the run emits the
block `[bom]` and touches no goal entry; its result asks nothing and has no
entry; it never returns a product, so its witness is empty and the fronts
of the goal's entries (no op) are vacuous. -/
theorem closedS_bomb (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f : Noun}
    (M0 : MinkEq lib P f (Nomm.n0 0)) : NextGCS (S := S) (Map := Map) lib N env P f (Nomm.n0 0) := by
  intro sup region g0 g1 L th nex H h
  rw [runLC_n0_nextT, if_pos rfl] at h
  unfold bombL at h
  obtain ⟨o, g', h1, h2⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rw [emit_apply] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.bom (some th.there)⟩ := ⟨_, rfl⟩
  rw [← hblk]
  have d0 := H.drop
  have hb0 := H.bo
  have hj := H.goal.jmp
  have GU : GrowU g0 (g0.emitted blk) :=
    (grow_emit (g := g0) (b := blk) (fun j hj' => by
      rw [hblk] at hj'
      first
        | (simp [finJumps] at hj'; done)
        | (simp only [finJumps, List.mem_singleton] at hj'; subst hj'; exact ⟨hj.1, hj.2⟩))).toU H.up
  have bE : HoonMap.get (g0.emitted blk).blocks g0.bo = some blk := by simp [Gen.emitted, d0, HoonMap.get_put]
  have oE : ∀ o, o ≠ g0.bo → HoonMap.get (g0.emitted blk).blocks o = HoonMap.get g0.blocks o := fun o ho => by
    simp [Gen.emitted, d0, HoonMap.get_put, ho]
  have boE : (g0.emitted blk).bo = g0.bo + 1 := emitted_bo _ _
  have e0 : entries (ofSure (Sure.bunt : Sure S)) = [] := entries_ofSure _
  have nb : ∀ r, ¬ NMem (Sure.bunt : Sure S).ned r := fun r hr => by simp [Sure.bunt, NMem] at hr
  have nlab : ∀ e ∈ entries L, e.1 ≠ g0.bo := fun e he => by have := (H.goal.lab e he).2.1; omega
  have fb : ∀ a ∈ (entries L).map Prod.fst, FrontBlk g0 (g0.emitted blk) a [] := fun a ha B fin hb => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    rw [oE _ (nlab e he)]; simpa using hb
  have hld : LabDisj (ofSure (Sure.bunt : Sure S)) := by unfold LabDisj; rw [e0]; exact List.Pairwise.nil
  have hpe : ∀ s, pureEval (Nomm.n0 0) s = none := fun s => slot?_zero s
  -- a jump to the new block is a crash with the trace as it is
  have ret : ∀ (cf : Map (Nat × List Nat)) (c : Straight Map) (ned : Need) (σ : Type) (Inv : σ → Prop) (ν : σ → Needs)
      (O : Oracle σ) (gul : Noun) (st : σ) (t tm : Trace) (s0 s : Noun), Inv st → Forall2 (FrameRel lib (ν st)) t tm →
      (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 (g0.emitted blk) (ofSure (Sure.bunt : Sure S)) s0 s) →
      ∀ regs, ReturnsC lib O c gul Inv ν st regs t (jmp0 g0.bo) (Tone.two tm) := by
    intro cf c ned σ Inv ν O gul st t tm s0 s hI htr ag regs
    have hc : HoonMap.get c.blocks g0.bo = some ⟨[], [], Termin.bom (some th.there)⟩ := by
      rw [(ag st t).1 g0.bo (Nat.le_refl _) (by omega) (by rw [e0]; simp), bE, hblk]
      rfl
    refine ⟨Tone.two t, st, hI, Needs.le_refl _, ?_, ToneRel.two htr⟩
    rw [goJ_jmp0 _ _ _ _ hc, execBlob_bom']
  refine ⟨fun _ _ _ _ => False,
    { re := Nat.le_refl _, bo := by omega, drop := emitted_drop _ _, keep := fun o ho _ => oE o (by omega),
      grow := GU.toG, cfr := condFresh_of_eq (Nat.le_refl _) rfl, lo := hb0, hi := by simp only [jmp0]; omega,
      ent := Or.inl ⟨blk, bE, by rw [hblk], rfl⟩, regs := fun r hr => absurd hr (nb r), dist := trivial,
      eregs := fun e he => (by rw [e0] at he; cases he), labs := fun e he => (by rw [e0] at he; cases he),
      labDisj := hld, dreg := fun s v d w r hq _ => hq.elim, ncond := fun r hr => absurd hr (nb r),
      econd := fun e he => (by rw [e0] at he; cases he),
      fronts := fun e he => Or.inl ⟨[], fb e.1 (List.mem_map_of_mem he)⟩,
      nec := fun s hs _ => necC_of_pure M0 hs (Or.inl (hpe s)), front := ?_, sem := ?_, semB := ?_ },
    GU.toR, ca_not_repoint H.goal H.up GU.toR, ca_resG_ofSure (by simp [Sure.bunt, Clean]), ?_⟩
  · intro a ha
    exact Or.inl ⟨[], fb a ha, fun cf _ lib σ O c gul st t ned A s0 s v d w _ hq _ => hq.elim⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    have er : r = Tone.two tm := by rw [(M0 s hs gul tm r).mp ⟨n, hm⟩, hpe s]; rfl
    subst er
    exact goalSemCMD_ret (fun _ e => by cases e) (ret cf c ned σ Inv ν O gul st t tm s0 s hI htr ag regs)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    refine ⟨Tone.two tm, (M0 s hs gul tm _).mpr (by rw [hpe s]; rfl), ?_⟩
    exact goalSemCMD_ret (fun _ e => by cases e) (ret cf c ned σ Inv ν O gul st t tm s0 s hI htr ag regs)
  · intro a ha
    refine ⟨[], fb a ha, fun cf _ => ?_⟩
    rw [suresAt_nil (by rw [e0]; simp)]
    exact ⟨fun _ h => by simp at h, fun _ _ _ _ hq => hq.elim, fun _ _ _ _ hq => hq.elim,
      fun _ _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim⟩

/-- **A nomm of the class with `consShape` is in `NextGCS`** (at any goal,
no re-pointing): `closedS_n0`, `closedS_bomb`, `closedS_n1`, `closedS_cons_of`,
`closedS_n7`, each for any formula that runs as the nomm. -/
theorem nextGCS_shape (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hf : Frag0 lib P f nm) (hs : consShape nm = true) : NextGCS (S := S) (Map := Map) lib N env P f nm := by
  have HX : ConsSemPreOf S Map lib := consSemPre_of lib
  have HF : FrontsSGConsOf S Map := frontsSG_consG
  induction hf with
  | @n0 P f a M =>
    intro sup region g0 g1 L th nex H h
    by_cases ha : a = 0
    · subst ha; exact closedS_bomb (S := S) (Map := Map) lib N env M H h
    · exact closedS_n0 (S := S) (Map := Map) lib N env (by omega) M H h
  | n1 M =>
    intro sup region g0 g1 L th nex H h
    exact closedS_n1 (S := S) (Map := Map) lib N env M H h
  | n10 _ _ _ _ _ _ _ => simp [consShape] at hs
  | cons _ M hp hq ihp ihq =>
    simp only [consShape, Bool.and_eq_true] at hs
    intro sup region g0 g1 L th nex H h
    exact closedS_cons_of (S := S) (Map := Map) lib N env HX HF hp.pure hq.pure M hp.minkEq hq.minkEq
      (ihp hs.1) (ihq hs.2) H h
  | n7 _ M _ _ _ ihp ihq =>
    simp only [consShape, Bool.and_eq_true] at hs
    intro sup region g0 g1 L th nex H h
    exact closedS_n7 (S := S) (Map := Map) lib N env M (ihp hs.1) (ihq hs.2) H h
  | n6 _ _ _ _ _ _ _ _ => simp [consShape] at hs
  | n4 _ _ _ _ => simp [consShape] at hs
  | n3 _ _ _ _ => simp [consShape] at hs
  | n5 _ _ _ _ _ _ _ => simp [consShape] at hs

/-- **The tag clause of a nomm of `consShape`** (`tagCA_callTreeA`: the
shape is in `CallTreeA` with its own formula). -/
theorem tagCA_shape (env : CallEnv) {nm : Nomm} (h : consShape nm = true) : TagCA (S := S) (Map := Map) env nm := by
  have H : ∀ nm : Nomm, consShape nm = true → ∃ f, CallTreeA true f nm ∧ ∃ a b, f = C a b := by
    intro nm
    induction nm with
    | n0 a => exact fun _ => ⟨_, CallTreeA.n0 a, _, _, rfl⟩
    | n1 k => exact fun _ => ⟨_, CallTreeA.n1 k, _, _, rfl⟩
    | cons p q ihp ihq =>
      intro h
      simp only [consShape, Bool.and_eq_true] at h
      obtain ⟨fp, tp, a1, a2, rfl⟩ := ihp h.1
      obtain ⟨fq, tq, _⟩ := ihq h.2
      exact ⟨_, by simpa using CallTreeA.cons tp tq, _, _, rfl⟩
    | n7 p q ihp ihq =>
      intro h
      simp only [consShape, Bool.and_eq_true] at h
      obtain ⟨fp, tp, _⟩ := ihp h.1
      obtain ⟨fq, tq, _⟩ := ihq h.2
      exact ⟨_, CallTreeA.seven tp tq, _, _, rfl⟩
    | _ => intro h; simp [consShape] at h
  obtain ⟨f, t, _⟩ := H nm h
  intro sup L th region g0 g1 nex d0 he hr
  exact tagCA_callTreeA (S := S) (Map := Map) env t d0 he hr

/-- **THE ONE INDUCTION ON `Frag0`**: every nomm of `Frag0` is in the class
at entry-free goals (`NextGC0`: the closures `closed0_cons`, `closed0_n7`,
`closed0_n6`, `closed0_n4`, `closed0_n3`, `closed0_n5`), under `%done`, and
under `%pick`, on the subjects of `P` and with its formula read through
`+mink` only (a leaf, `[0 a]` or `[1 k]`: under `%next` by `nextGCS_shape`,
the direct proofs `closedS_n0`, `closedS_bomb`, `closedS_n1`, which keep
the sure registers (since C18); under `%done` and `%pick` by
`doneGS_leaf`, the old tower's unary relation; `[10 [a v] q]` by
`closed0_n10` and, under `%done` and `%pick`, `doneGS_of_simple`; the cons
under `%done` from `NextGC0` at `[don re]`, under `%pick` by
`cm2_pick_cons`; `[7 p q]`, `[6 c a b]`, `[4 p]`, `[3 p]`, `[5 p q]` at both
goals by `cm2_done_n7`, `cm2_done_n6`, `cm2_done_n4`, `cm2_done_n3`,
`cm2_done_n5`).  A `%6` test reads its own class at `%pick` from the
induction; the `p` of a `[7 p q]` is in `NextG7` at `q`'s results: of
`consShape` at any result (`nextGCS_shape`), or any nomm of the class at an
entry-free result (`q` without `%6`, `entries_pure_any`). -/
theorem frag0_all (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hf : Frag0 lib P f nm) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm ∧ DoneGS S Map lib N env P f nm false ∧
      DoneGS S Map lib N env P f nm true := by
  induction hf with
  | n0 M =>
    exact ⟨NextGCS.to0 (nextGCS_shape lib N env (Frag0.n0 M) rfl) (tagCA_shape env rfl), doneGS_leaf lib N env rfl rfl M,
      doneGS_leaf lib N env rfl rfl M⟩
  | n1 M =>
    exact ⟨NextGCS.to0 (nextGCS_shape lib N env (Frag0.n1 M) rfl) (tagCA_shape env rfl), doneGS_leaf lib N env rfl rfl M,
      doneGS_leaf lib N env rfl rfl M⟩
  | @n10 P f fv fq a v q _ ha M hv hq ihv ihq =>
    have H : NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n10 a v q) :=
      closed0_n10 lib N env ha M hv.pure hq.pure hv.minkEq hq.minkEq ihv.1 ihq.1
    exact ⟨H, doneGS_of_simple (fun sup region g0 goal hg => runLC_n10_simple env sup a v q region g0 goal hg) H,
      doneGS_of_simple (fun sup region g0 goal hg => runLC_n10_simple env sup a v q region g0 goal hg) H⟩
  | @cons P f fp fq p q _ M hp hq ihp ihq =>
    have H : NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.cons p q) :=
      closed0_cons lib N env M hp.pure hq.pure hp.minkEq hq.minkEq ihp.1 ihq.1
    exact ⟨H, doneGS_of_nextGC0 (Or.inl ⟨_, _, rfl⟩) H,
      cm2_pick_cons lib N env M hp.pure hp.minkEq hq.minkEq ihp.1 ihq.1⟩
  | @n7 P f fb fc p q _ M hp hq hs ihp ihq =>
    rcases hs with hc | h6
    · have Hp : NextG7 (S := S) (Map := Map) (fun _ => True) lib N env P fb p :=
        NextGCS.to7 (nextGCS_shape lib N env hp hc) (tagCA_shape env hc)
      exact ⟨closed0_n7 lib N env M Hp (fun _ => trivial) ihq.1, cm2_done_n7 lib N env M Hp (fun _ => trivial) ihq.2.1,
        cm2_done_n7 lib N env M Hp (fun _ => trivial) ihq.2.2⟩
    · have Hp : NextG7 (S := S) (Map := Map) (fun L => entries L = []) lib N env P fb p :=
        NextGC0.to7 ihp.1
      have hE : ∀ {sup : Option Nomm} {goal : CGoal S} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
          runLC env sup q goal.toL region g0 = some (nex, g1) → entries nex.laz = [] :=
        fun h => entries_pure_any env hq.pure h6 h
      exact ⟨closed0_n7 lib N env M Hp hE ihq.1, cm2_done_n7 lib N env M Hp hE ihq.2.1,
        cm2_done_n7 lib N env M Hp hE ihq.2.2⟩
  | n6 _ M hc ha hb ihc iha ihb =>
    exact ⟨closed0_n6 lib N env M hc.pure ihc.2.2 iha.1 ihb.1, cm2_done_n6 lib N env M ihc.2.2 iha.2.1 ihb.2.1,
      cm2_done_n6 lib N env M ihc.2.2 iha.2.2 ihb.2.2⟩
  | n4 _ M hp ihp =>
    exact ⟨closed0_n4 lib N env M ihp.1, cm2_done_n4 lib N env M ihp.1, cm2_done_n4 lib N env M ihp.1⟩
  | n3 _ M hp ihp =>
    exact ⟨closed0_n3 lib N env M ihp.1, cm2_done_n3 lib N env M ihp.1, cm2_done_n3 lib N env M ihp.1⟩
  | n5 _ M hfb hp hq ihp ihq =>
    exact ⟨closed0_n5 lib N env M hfb hp.pure hq.pure hp.minkEq hq.minkEq ihp.1 ihq.1,
      cm2_done_n5 lib N env M hfb hp.pure hp.minkEq hq.minkEq ihp.1 ihq.1,
      cm2_done_n5 lib N env M hfb hp.pure hp.minkEq hq.minkEq ihp.1 ihq.1⟩

/-- **`Frag0` under `%done`** (`frag0_all`). -/
theorem doneGS_frag0 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hf : Frag0 lib P f nm) : DoneGS S Map lib N env P f nm false :=
  (frag0_all lib N env hf).2.1

/-- **The contract on `Frag0`, no premise**, on the subjects of `P`:
`doneGS_frag0` (the closures of the cons, of `[7 p q]`
(`CompGenClassT.lean`), of `%6` (under `%next` and under `%done`), of `%4`,
`%3`, `%5`). -/
theorem contract_frag0_of6 (lib : Lib) (env : CallEnv) (N : Needs) {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (hf : Frag0 lib P f nm)
    {c : Straight Map} (h : finishLUC (S := S) (Map := Map) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  finishLUC_contractGD (P := P) lib N
    (fun hr => (doneGS_frag0 (S := S) (Map := Map) lib N env hf CGoal.done rfl (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr).1) h

#check @collG
#check @nextG7_n4
#check @closed0_n4

end Comp
end SkaModel
end Formalization
