import lemmas.RunS.RunMono
import lemmas.RunS.RunVwKit4
import lemmas.RunS.RunVwSix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view across the blocks of the call at `mono` `&` (track VL, 2026-12-24)

The call at `mono` `&` (Hoon `+mono-try-call`, line 7483, and the blocks in front of it, lines 4054 to 4090) is
made by a group of blocks: the optimistic call block `opt`, the pessimistic one `pes`, toward a goal with a need
the block `merge` that both hop into, and the blocks of the loop that take the subject apart toward `opt` and go
to `pes` where a cell is wanted and an atom is there.  Both sites run from a state with NO OPEN SOFT CALL, so the
view at a new label is the block of the open code, and the three view clauses are read off the blocks:

* `mono_loopG`: the blocks of `monoTryLoop` are `TryG` (`RunVwKit4.lean`) on every graph that shows the new
  blocks of the open code, and every jump of a block of the loop passes nothing (by the recursion of
  `mono_loopU`);
* `viewE_newAt`, `viewE_oldTry`, `gFrom_oldTry`, `DefB.oldTry`, `Live.oldTry`, `ArgND.extTry`,
  `SrcSide.of_noCall`: the view behind new blocks in a state with no soft call open;
* **`tryN_vw`** (TRY-N): between the side `([], out, [pro])` before and the side `([], o, [sub-pes])` behind, for
  the blocks `merge`, `opt`, `pes` and the loop;
* **`tryF_vw`** (TRY-F): from the flat side with no head to the side `([], o, [sub-pes])`, for the blocks `opt`,
  `pes` (two jump ops) and the loop;
* `VwHG.base`: the flat form from a base state with the same view.

The site lemmas `mono_mid_vw` and `mono_tail_vw` are in `RunMonoCall.lean` (they read `monoMid_cases` and
`monoTail_cases`).

(LIVE-REL): what is live at the block handed back is `sub-pes` (read by the tests, by the splits and by `pes`), or
is live at `opt` and no register of the callee's need, or is live at `pes` (`Live.tryG`).  `opt` reads the
registers of the callee's need; `pes` reads `sub-pes`; behind them `merge` defines `pro`, so the rest is live at
`out` before and is not `pro`.  (ARG-ND): the two hops into `merge` pass the new registers `pro-opt`, `pro-pes`;
at or below `merge` are `merged`, `pro` and the definitions of the old blocks, which are below `re-gen` of the
state before.  (ARG-NS): nothing jumps to the block handed back.  The SRC third: no call is open.

The refutation attempt for the two universal statements (TRY-N), (TRY-F), written before the proof: the only
free values are the entries in flight `F` and the riders `X`.  An entry in flight at a NEW label would put fills
into a new block: excluded by `FlightOK` (labels below `bo-gen` before).  An entry in flight at a soft label
whose call has its head at a new block: there is no call.  An entry in flight whose need names `pro-opt`: its
fill would be a definition at or below `merge` only if its block is at or below `out`, and its registers are
below `re-gen` before (the hypothesis of the `arg` clause), `pro-opt` is not.  A rider `X` in the sure registers
behind: (ARG-NS) and (SRC-NS) toward `o` hold for any registers, since nothing jumps to `o` and no bond exists.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. The blocks of `+mono-try-call` in the open code -/

/-- One `+emit` in the open code: the block at `bo-gen` is the block emitted, when its registers are no
proxies; a block at another label is a block of the state before. -/
theorem unpM_emit_cases {s : GenSf TM} {b : Blob} (hren : renBlob (unproxy s.g.cond) b = b) {y : Nat} {bk : Blob}
    (h : HoonMap.get (unpM (emitS s b).g) y = some bk) :
    (y = s.g.bo ∧ bk = b) ∨ (y ≠ s.g.bo ∧ HoonMap.get (unpM s.g) y = some bk) := by
  rw [get_unpM_emitS] at h
  by_cases e : y = s.g.bo
  · rw [if_pos e, hren] at h
    exact Or.inl ⟨e, (Option.some.inj h).symm⟩
  · rw [if_neg e] at h
    exact Or.inr ⟨e, h⟩

/-- **The last two blocks of a step of `+mono-try-call` in the open code**: the block that takes the cell apart
(`body`, of registers that are no proxies) at `bo-gen`, the test at `bo-gen + 1`; the blocks below are kept;
every jump of the two passes nothing. -/
theorem mono_lastTwo {sH : GenSf TM} (hokH : StOK sH) (body : List Pole) {oh fail r : Nat}
    (hbody : body.map (renPole (unproxy sH.g.cond)) = body) (hr : unproxy sH.g.cond r = r) :
    HoonMap.get (unpM (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
        ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩).g) sH.g.bo =
      some ⟨[], body, Termin.hop (jmp0 oh)⟩ ∧
    HoonMap.get (unpM (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
        ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩).g) (sH.g.bo + 1) =
      some ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩ ∧
    (∀ y, y < sH.g.bo → HoonMap.get (unpM (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
        ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩).g) y = HoonMap.get (unpM sH.g) y) ∧
    ∀ y bk, sH.g.bo ≤ y → HoonMap.get (unpM (emitS (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩)
        ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩).g) y = some bk →
      ∀ j ∈ getJmps bk.fin, j.args = [] := by
  have e1 : renBlob (unproxy sH.g.cond) ⟨[], body, Termin.hop (jmp0 oh)⟩ = ⟨[], body, Termin.hop (jmp0 oh)⟩ := by
    show (⟨[], body.map (renPole (unproxy sH.g.cond)), Termin.hop (jmp0 oh)⟩ : Blob) = _
    rw [hbody]
  have e2 : renBlob (unproxy (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩).g.cond)
      ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩ = ⟨[], [], Termin.clq r (jmp0 sH.g.bo) (jmp0 fail)⟩ := by
    show (⟨[], [], Termin.clq (unproxy sH.g.cond r) (jmp0 sH.g.bo) (jmp0 fail)⟩ : Blob) = _
    rw [hr]
  refine ⟨?_, get_unpM_emit_self _ _ e2, fun y hy => ?_, fun y bk hy h => ?_⟩
  · rw [get_unpM_emit_old _ _ (show sH.g.bo < (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩).g.bo from
      Nat.lt_succ_self _)]
    exact get_unpM_emit_self _ _ e1
  · rw [get_unpM_emit_old _ _ (show y < (emitS sH ⟨[], body, Termin.hop (jmp0 oh)⟩).g.bo from
      Nat.lt_succ_of_lt hy), get_unpM_emit_old _ _ hy]
  · rcases unpM_emit_cases e2 h with ⟨_, rfl⟩ | ⟨_, h⟩
    · intro j hj
      have hj' : j = jmp0 sH.g.bo ∨ j = jmp0 fail := by simpa [getJmps] using hj
      rcases hj' with e | e <;> rw [e] <;> rfl
    · rcases unpM_emit_cases e1 h with ⟨_, rfl⟩ | ⟨hne, h⟩
      · intro j hj
        have hj' : j = jmp0 oh := by simpa [getJmps] using hj
        rw [hj']; rfl
      · exact absurd (unpM_lt hokH (by rw [h]; rfl)) (by omega)

set_option maxHeartbeats 1600000 in
/-- **The blocks of `+mono-try-call` are `TryG`** on every graph that shows the new blocks of the open code, and
every jump of a new block passes nothing.  By the recursion of `mono_loopU`; the register `r` is no proxy, so the
blocks of the open code are the blocks as emitted. -/
theorem mono_loopG (fail : Nat) : ∀ (ned : Need) (r o : Nat) (s s' : GenSf TM) (o' : Nat),
    liftS (monoTryLoop fail ned r o) s = some (o', s') → StOK s →
    (HoonMap.get s.soft o = none ∧ HoonMap.get s.soft fail = none) → r < s.g.re →
    HoonMap.get s.g.cond r = none →
    (∀ k ∈ flattenNeed ned, k < s.g.re) →
    (∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) → o < s.g.bo → fail < s.g.bo →
    (∀ G : BG, (∀ y, s.g.bo ≤ y → y < s'.g.bo → G y = HoonMap.get (unpM s'.g) y) → TryG G fail ned r o o') ∧
      ∀ y bk, s.g.bo ≤ y → HoonMap.get (unpM s'.g) y = some bk → ∀ j ∈ getJmps bk.fin, j.args = []
  | Need.none, r, o, s, s', o', hrun, hok, _, _, _, _, _, _, _ => by
    have h' : some (o, s) = some (o', s') := hrun
    cases h'
    exact ⟨fun G _ => TryG.none r o, fun y bk hy h => absurd (unpM_lt hok (by rw [h]; rfl)) (by omega)⟩
  | Need.lax _ _ _ _, r, o, s, s', o', hrun, _, _, _, _, _, _, _, _ => by
    simp [monoTryLoop, liftS, crashM] at hrun
  | Need.this rn, r, o, s, s', o', hrun, hok, hsn, hr, hcr, hreg, hcn, ho, hfl => by
    by_cases hrn : r = rn
    · simp [monoTryLoop, hrn, liftS, crashM] at hrun
    · have hrun' : liftS (emit ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩) s = some (o', s') := by
        simpa [monoTryLoop, hrn] using hrun
      cases (emit_eq s _ hok.nodrop).symm.trans hrun'
      have e1 : renBlob (unproxy s.g.cond) ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩ =
          ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩ := by
        show (⟨[], [Pole.mov (unproxy s.g.cond r) (unproxy s.g.cond rn)], Termin.hop (jmp0 o)⟩ : Blob) = _
        rw [unproxy_fix hcr, unproxy_fix (hcn rn (by simp [flattenNeed]))]
      refine ⟨fun G hG => TryG.this (by
        rw [hG s.g.bo (Nat.le_refl _) (Nat.lt_succ_self _)]
        exact get_unpM_emit_self _ _ e1), fun y bk hy h => ?_⟩
      rcases unpM_emit_cases e1 h with ⟨_, rfl⟩ | ⟨_, h⟩
      · intro j hj
        have hj' : j = jmp0 o := by simpa [getJmps] using hj
        rw [hj']; rfl
      · exact absurd (unpM_lt hok (by rw [h]; rfl)) (by omega)
  | Need.pair h t, r, o, s, s', o', hrun, hok, hsn, hr, hcr, hreg, hcn, ho, hfl => by
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (re_eq s).symm.trans h1
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (re_eq (reS s)).symm.trans h2
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    have eB : (reS (reS s)).g.re = s.g.re + 2 := rfl
    have eBo : (reS (reS s)).g.bo = s.g.bo := rfl
    have eRh : (reS s).g.re = s.g.re + 1 := rfl
    rw [eRh] at hlh hrun
    have hrh : ∀ k ∈ flattenNeed h, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    have hrt : ∀ k ∈ flattenNeed t, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨Xt, Jt⟩, Dt, Pt⟩ := mono_loopU fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      (by rw [eB]; omega) (fun k hk => by rw [eB]; have := hrt k hk; omega)
      (fun k hk => hcn k (by simp [flattenNeed, hk])) ho hfl
    have hreT : s.g.re + 2 ≤ sT.g.re := Xt.re_le
    have hboT : s.g.bo ≤ sT.g.bo := Xt.bo_le
    have hcT : sT.g.cond = s.g.cond := Xt.cond
    have hot : ot < sT.g.bo := by
      rcases Dt with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    have hsot : HoonMap.get sT.soft ot = none := by
      rw [Xt.soft]
      rcases Dt with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsn.1
      · exact soft_none_of_ge hok h'
    have hsfT : HoonMap.get sT.soft fail = none := by rw [Xt.soft]; exact hsn.2
    obtain ⟨⟨Xh, Jh⟩, Dh, Ph⟩ := mono_loopU fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ (by omega)
      (fun k hk => by have := hrh k hk; omega)
      (fun k hk => by rw [hcT]; exact hcn k (by simp [flattenNeed, hk])) hot (by omega)
    have hreH : sT.g.re ≤ sH.g.re := Xh.re_le
    have hboH : sT.g.bo ≤ sH.g.bo := Xh.bo_le
    have hcH : sH.g.cond = s.g.cond := Xh.cond.trans hcT
    have hoh : oh < sH.g.bo := by
      rcases Dh with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    have hsoh : HoonMap.get sH.soft oh = none := by
      rw [Xh.soft]
      rcases Dh with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsot
      · exact soft_none_of_ge Xt.ok h'
    have hc0 : HoonMap.get s.g.cond s.g.re = none := cond_none_of_ge hok (Nat.le_refl _)
    have hc1 : HoonMap.get s.g.cond (s.g.re + 1) = none := cond_none_of_ge hok (Nat.le_succ _)
    obtain ⟨Tt, At⟩ := mono_loopG fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      (by rw [eB]; omega) hc0
      (fun k hk => by rw [eB]; have := hrt k hk; omega)
      (fun k hk => hcn k (by simp [flattenNeed, hk])) ho hfl
    obtain ⟨Th, Ah⟩ := mono_loopG fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ (by omega)
      (by rw [hcT]; exact hc1)
      (fun k hk => by have := hrh k hk; omega)
      (fun k hk => by rw [hcT]; exact hcn k (by simp [flattenNeed, hk])) hot (by omega)
    obtain ⟨os, sO, he, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq sH _ Xh.ok.nodrop).symm.trans he
    have XS := MonoExt.emit' Xh.ok ⟨[], [Pole.hed r (s.g.re + 1), Pole.tal r s.g.re], Termin.hop (jmp0 oh)⟩
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsoh)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega)
    cases (emit_eq _ _ XS.ok.nodrop).symm.trans hrun
    obtain ⟨b1, b2, fr, ar⟩ := mono_lastTwo Xh.ok [Pole.hed r (s.g.re + 1), Pole.tal r s.g.re] (oh := oh)
      (fail := fail) (r := r)
      (by
        show [Pole.hed (unproxy sH.g.cond r) (unproxy sH.g.cond (s.g.re + 1)),
          Pole.tal (unproxy sH.g.cond r) (unproxy sH.g.cond s.g.re)] = _
        rw [hcH, unproxy_fix hcr, unproxy_fix hc0, unproxy_fix hc1])
      (by rw [hcH]; exact unproxy_fix hcr)
    refine ⟨fun G hG => ?_, fun y bk hy hb => ?_⟩
    · refine TryG.pair (os := sH.g.bo) (Tt G (fun y hy hy' => ?_)) (Th G (fun y hy hy' => ?_)) ?_ ?_
      · have hy1 : s.g.bo ≤ y := hy
        exact (hG y hy1 (by show y < sH.g.bo + 1 + 1; omega)).trans ((fr y (by omega)).trans (Xh.frame y hy'))
      · exact (hG y (by omega) (by show y < sH.g.bo + 1 + 1; omega)).trans (fr y hy')
      · exact (hG sH.g.bo (by omega) (by show sH.g.bo < sH.g.bo + 1 + 1; omega)).trans b1
      · exact (hG (sH.g.bo + 1) (by omega) (by show sH.g.bo + 1 < sH.g.bo + 1 + 1; omega)).trans b2
    · by_cases hyT : y < sT.g.bo
      · rw [fr y (by omega), Xh.frame y hyT] at hb
        exact At y bk hy hb
      · by_cases hyH : y < sH.g.bo
        · rw [fr y hyH] at hb
          exact Ah y bk (by omega) hb
        · exact ar y bk (by omega) hb
  | Need.both rn h t, r, o, s, s', o', hrun, hok, hsn, hr, hcr, hreg, hcn, ho, hfl => by
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    cases (re_eq s).symm.trans h1
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    cases (re_eq (reS s)).symm.trans h2
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    have eB : (reS (reS s)).g.re = s.g.re + 2 := rfl
    have eBo : (reS (reS s)).g.bo = s.g.bo := rfl
    have eRh : (reS s).g.re = s.g.re + 1 := rfl
    rw [eRh] at hlh hrun
    have hrnlt : rn < s.g.re := hreg rn (by simp [flattenNeed])
    have hrh : ∀ k ∈ flattenNeed h, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    have hrt : ∀ k ∈ flattenNeed t, k < s.g.re := fun k hk => hreg k (by simp [flattenNeed, hk])
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨Xt, Jt⟩, Dt, Pt⟩ := mono_loopU fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      (by rw [eB]; omega) (fun k hk => by rw [eB]; have := hrt k hk; omega)
      (fun k hk => hcn k (by simp [flattenNeed, hk])) ho hfl
    have hreT : s.g.re + 2 ≤ sT.g.re := Xt.re_le
    have hboT : s.g.bo ≤ sT.g.bo := Xt.bo_le
    have hcT : sT.g.cond = s.g.cond := Xt.cond
    have hot : ot < sT.g.bo := by
      rcases Dt with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    have hsot : HoonMap.get sT.soft ot = none := by
      rw [Xt.soft]
      rcases Dt with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsn.1
      · exact soft_none_of_ge hok h'
    have hsfT : HoonMap.get sT.soft fail = none := by rw [Xt.soft]; exact hsn.2
    obtain ⟨⟨Xh, Jh⟩, Dh, Ph⟩ := mono_loopU fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ (by omega)
      (fun k hk => by have := hrh k hk; omega)
      (fun k hk => by rw [hcT]; exact hcn k (by simp [flattenNeed, hk])) hot (by omega)
    have hreH : sT.g.re ≤ sH.g.re := Xh.re_le
    have hboH : sT.g.bo ≤ sH.g.bo := Xh.bo_le
    have hcH : sH.g.cond = s.g.cond := Xh.cond.trans hcT
    have hoh : oh < sH.g.bo := by
      rcases Dh with ⟨e, _⟩ | ⟨_, h', _⟩
      · omega
      · exact h'
    by_cases hrn : r = rn
    · simp [hrn, liftS, crashM] at hrun
    rw [if_neg hrn] at hrun
    have hsoh : HoonMap.get sH.soft oh = none := by
      rw [Xh.soft]
      rcases Dh with ⟨e, _⟩ | ⟨h', _⟩
      · rw [e]; exact hsot
      · exact soft_none_of_ge Xt.ok h'
    have hc0 : HoonMap.get s.g.cond s.g.re = none := cond_none_of_ge hok (Nat.le_refl _)
    have hc1 : HoonMap.get s.g.cond (s.g.re + 1) = none := cond_none_of_ge hok (Nat.le_succ _)
    obtain ⟨Tt, At⟩ := mono_loopG fail t s.g.re o (reS (reS s)) sT ot hlt (StOK_re (StOK_re hok)) hsn
      (by rw [eB]; omega) hc0
      (fun k hk => by rw [eB]; have := hrt k hk; omega)
      (fun k hk => hcn k (by simp [flattenNeed, hk])) ho hfl
    obtain ⟨Th, Ah⟩ := mono_loopG fail h (s.g.re + 1) ot sT sH oh hlh Xt.ok ⟨hsot, hsfT⟩ (by omega)
      (by rw [hcT]; exact hc1)
      (fun k hk => by have := hrh k hk; omega)
      (fun k hk => by rw [hcT]; exact hcn k (by simp [flattenNeed, hk])) hot (by omega)
    obtain ⟨os, sO, he, hrun⟩ := liftS_bind_some hrun
    cases (emit_eq sH _ Xh.ok.nodrop).symm.trans he
    have XS := MonoExt.emit' Xh.ok
      ⟨[], [Pole.hed r (s.g.re + 1), Pole.tal r s.g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hsoh)
      (by intro t ht; simp [finTargets, jmp0] at ht; omega)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; omega)
    cases (emit_eq _ _ XS.ok.nodrop).symm.trans hrun
    obtain ⟨b1, b2, fr, ar⟩ := mono_lastTwo Xh.ok
      [Pole.hed r (s.g.re + 1), Pole.tal r s.g.re, Pole.mov r rn] (oh := oh) (fail := fail) (r := r)
      (by
        show [Pole.hed (unproxy sH.g.cond r) (unproxy sH.g.cond (s.g.re + 1)),
          Pole.tal (unproxy sH.g.cond r) (unproxy sH.g.cond s.g.re),
          Pole.mov (unproxy sH.g.cond r) (unproxy sH.g.cond rn)] = _
        rw [hcH, unproxy_fix hcr, unproxy_fix hc0, unproxy_fix hc1,
          unproxy_fix (hcn rn (by simp [flattenNeed]))])
      (by rw [hcH]; exact unproxy_fix hcr)
    refine ⟨fun G hG => ?_, fun y bk hy hb => ?_⟩
    · refine TryG.both (os := sH.g.bo) (Tt G (fun y hy hy' => ?_)) (Th G (fun y hy hy' => ?_)) ?_ ?_
      · have hy1 : s.g.bo ≤ y := hy
        exact (hG y hy1 (by show y < sH.g.bo + 1 + 1; omega)).trans ((fr y (by omega)).trans (Xh.frame y hy'))
      · exact (hG y (by omega) (by show y < sH.g.bo + 1 + 1; omega)).trans (fr y hy')
      · exact (hG sH.g.bo (by omega) (by show sH.g.bo < sH.g.bo + 1 + 1; omega)).trans b1
      · exact (hG (sH.g.bo + 1) (by omega) (by show sH.g.bo + 1 < sH.g.bo + 1 + 1; omega)).trans b2
    · by_cases hyT : y < sT.g.bo
      · rw [fr y (by omega), Xh.frame y hyT] at hb
        exact At y bk hy hb
      · by_cases hyH : y < sH.g.bo
        · rw [fr y hyH] at hb
          exact Ah y bk (by omega) hb
        · exact ar y bk (by omega) hb

/-! ## 2. The view behind new blocks in a state with no soft call open -/

section Frame

variable {s1 s3 : GenSf TM} {F : List (LazyEnt LS)}

/-- **The view at a new label is the block of the open code**, in a state with no soft call open: no entry in
flight is at the label, no request op and no fill of an entry at a soft label is shown. -/
theorem viewE_newAt (hF : FlightOK s1 F) (hsn : ∀ t, HoonMap.get s3.soft t = none) {y : Nat}
    (hy : s1.g.bo ≤ y) (hy0 : y ≠ 0) : viewE F s3 y = HoonMap.get (unpM s3.g) y := by
  have hreq : reqOps s3.soft y = [] := reqOps_nil (fun o c hc => by rw [hsn o] at hc; cases hc)
  have hown : entOwnL F s3 y = [] := List.eq_nil_iff_forall_not_mem.2 (fun x hx => by
    obtain ⟨e, he, _, heo, _⟩ := mem_entOwnL.1 hx
    have := hF e he
    omega)
  have hsoft : entSoftL F s3 y = [] := List.eq_nil_iff_forall_not_mem.2 (fun x hx => by
    obtain ⟨e, he, hh, _⟩ := mem_entSoftL.1 hx
    unfold softHome at hh
    cases hp : HoonMap.get s3.sofp e.o with
    | none => rw [hp] at hh; cases hh
    | some p =>
      rw [hp] at hh
      have hh' : (HoonMap.get s3.soft p.o).map (·.head) = some y := hh
      rw [hsn p.o] at hh'
      cases hh')
  rw [get_unpM]
  cases hraw : HoonMap.get s3.g.blocks y with
  | none =>
    have e := viewE_ne F s3 hy0
    rw [hraw] at e
    exact e
  | some b0 => exact viewE_rawAt hy0 hraw hreq hown hsoft

/-- **The view at an old label is the view before**: the blocks below `bo-gen`, the proxies, the calls and the
soft labels are the same (`MonoExt`). -/
theorem viewE_oldTry (hok1 : StOK s1) (X : MonoExt s1 s3) (hF : FlightOK s1 F) {k : Nat} (hk : k < s1.g.bo) :
    viewE F s3 k = viewE F s1 k :=
  viewE_flatOld (E := []) hok1 X.ok X.frame (fun o _ => by rw [X.soft]) (fun l _ => by rw [X.sofp])
    (fun k _ => by rw [X.cond]) (fun e he => by cases he) (fun e he => by cases he) hF hk

/-- A path of the view behind from an old block stays among the old blocks, and is a path of the view before. -/
theorem gFrom_oldTry (hok1 : StOK s1) (X : MonoExt s1 s3) (hF : FlightOK s1 F) {x z : Nat}
    (h : GFrom (viewE F s3) x z) (hx : x < s1.g.bo) : GFrom (viewE F s1) x z ∧ z < s1.g.bo := by
  induction h with
  | refl x => exact ⟨GFrom.refl x, hx⟩
  | step hb hj _ ih =>
    rw [viewE_oldTry hok1 X hF hx] at hb
    obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf F s1 hb
    obtain ⟨g, hz⟩ := ih ((hok1.lab _ b0 hb0).2 _ (hjj _ hj))
    exact ⟨GFrom.step hb hj g, hz⟩

/-- What is defined at or below an old block behind was defined at or below it before. -/
theorem DefB.oldTry (hok1 : StOK s1) (X : MonoExt s1 s3) (hF : FlightOK s1 F) {x r : Nat}
    (h : DefB (viewE F s3) x r) (hx : x < s1.g.bo) : DefB (viewE F s1) x r := by
  obtain ⟨z, bz, hg, hz, hd⟩ := h
  obtain ⟨g, hzl⟩ := gFrom_oldTry hok1 X hF hg hx
  exact ⟨z, bz, g, by rw [← viewE_oldTry hok1 X hF hzl]; exact hz, hd⟩

/-- What is live at an old block behind was live there before. -/
theorem Live.oldTry (hok1 : StOK s1) (X : MonoExt s1 s3) (hF : FlightOK s1 F) {k r : Nat} (hk : k < s1.g.bo)
    (h : Live (viewE F s3) k r) : Live (viewE F s1) k r :=
  Live.flatOld (E := []) hok1 X.ok X.frame (fun o _ => by rw [X.soft]) (fun l _ => by rw [X.sofp])
    (fun k _ => by rw [X.cond]) (fun e he => by cases he) (fun e he => by cases he) hF hk h

/-- **(ARG-ND) behind new blocks**, from (ARG-ND) before: no new block passes a register that is defined at or
below the target of its jump. -/
theorem ArgND.extTry (hok1 : StOK s1) (X : MonoExt s1 s3) (hF : FlightOK s1 F)
    (hsn : ∀ t, HoonMap.get s3.soft t = none)
    (hnew : ∀ y b j, s1.g.bo ≤ y → HoonMap.get (unpM s3.g) y = some b → j ∈ getJmps b.fin →
      ∀ r, some r ∈ j.args → ¬ DefB (viewE F s3) j.there r)
    (hND : ArgND (viewE F s1)) : ArgND (viewE F s3) := by
  intro y b j hb hj r hr hd
  by_cases hy : y < s1.g.bo
  · rw [viewE_oldTry hok1 X hF hy] at hb
    obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf F s1 hb
    exact hND y b j hb hj r hr (DefB.oldTry hok1 X hF hd ((hok1.lab _ b0 hb0).2 _ (hjj _ hj)))
  · have hy0 : y ≠ 0 := fun e => by rw [e, viewE_zero] at hb; cases hb
    rw [viewE_newAt hF hsn (Nat.le_of_not_lt hy) hy0] at hb
    exact hnew y b j (Nat.le_of_not_lt hy) hb hj r hr hd

end Frame

/-- **The SRC third of a side with no entry in a state with no soft call open**: every conjunct is over the
open calls or over the entries of the side. -/
theorem SrcSide.of_noCall {s : GenSf TM} (h0 : ∀ o, HoonMap.get s.soft o = none) (F : List (LazyEnt LS))
    (t : Nat) (g : List Nat) : SrcSide s [] F t g :=
  ⟨⟨fun o c hc => (by rw [h0 o] at hc; cases hc), SrcAp.of_noCall h0⟩,
    fun o c hc => (by rw [h0 o] at hc; cases hc), EntFar.nil _ _ _⟩

/-- **The clauses from a flat side, from a base state with the same view and `re-gen` not above** (the twin of
`VwG.rewBase` of `RunCallVw.lean` for the flat form). -/
theorem VwHG.base {sa sa' sb : GenSf TM} {H : List Nat} {Eb : List (LazyEnt LS)} {tb : Nat} {gb : List Nat}
    (h : VwHG sa' sb H Eb tb gb) (hbl : sa'.g.blocks = sa.g.blocks) (hc : sa'.g.cond = sa.g.cond)
    (hso : sa'.soft = sa.soft) (hsp : sa'.sofp = sa.sofp) (hbo : sa'.g.bo = sa.g.bo)
    (hre : sa.g.re ≤ sa'.g.re) : VwHG sa sb H Eb tb gb := by
  have hV : ∀ F : List (LazyEnt LS), viewE F sa' = viewE F sa := fun F => viewE_eq hbl hc hso hsp
  have hF' : ∀ F : List (LazyEnt LS), FlightOK sa F → FlightOK sa' F := fun F hF e he => by
    rw [hbo]; exact hF e he
  refine ⟨fun F hF => ?_, fun F X hF hFr hX hND hNS => ?_, fun F X hF hFr hX h0 hS => ?_⟩
  · have := h.live F (hF' F hF)
    rw [hV F] at this
    exact this
  · exact h.arg F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre) (by rw [hV F]; exact hND)
      (fun h' hh => by rw [hV F]; exact hNS h' hh)
  · exact h.src F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre)
      ⟨by rw [hV F]; exact SrcNDv.eq hc hso h0.1, SrcAp.eq hc hso hsp h0.2⟩
      (fun h' hh => by rw [hV F]; exact SrcNS.eq hc hso (hS h' hh))

/-! ## 3. (TRY-N): the blocks `merge`, `opt`, `pes` and the loop, toward a goal with a need -/

set_option maxHeartbeats 1600000 in
/-- **(TRY-N)**.  From `s1`, a state with no soft call open, the block `merge` at `bo-gen` (parameter `merged`,
`[%mov merged pro]`, hop to `out`), the block `opt` at `bo-gen + 1` (the call op `plO` into `pro-opt`, which
reads registers of the callee's need; hop into `merge` with `pro-opt`), the block `pes` at `bo-gen + 2` (the call
op `plP` into `pro-pes`, which reads `sub-pes`; hop into `merge` with `pro-pes`): the state `s2`; then the loop of
`+mono-try-call` toward `opt`, failing to `pes`, from `s2` to `s3`, handing back the block `o` that nothing jumps
to.  The three view clauses between the side `([], out, [pro])` before and the side `([], o, [sub-pes])`
behind.  No scaffold, no goal. -/
theorem tryN_vw {s1 s2 s3 : GenSf TM} {subNed : Need} {out pro o : Nat} {plO plP : Pole}
    (hok1 : StOK s1) (hsn : ∀ t, HoonMap.get s1.soft t = none) (hout : out < s1.g.bo) (hpro : pro < s1.g.re)
    (X2 : MonoExt s1 s2) (hbo2 : s2.g.bo = s1.g.bo + 3) (hre2 : s2.g.re = s1.g.re + 4)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (hlt : liftS (monoTryLoop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1)) s2 = some (o, s3))
    (hbM : HoonMap.get (unpM s2.g) s1.g.bo =
      some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩)
    (hbO : HoonMap.get (unpM s2.g) (s1.g.bo + 1) =
      some ⟨[], [plO], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩)
    (hbP : HoonMap.get (unpM s2.g) (s1.g.bo + 2) =
      some ⟨[], [plP], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩)
    (hdO : aliasDst plO = some (s1.g.re + 2)) (hrO : ∀ x ∈ aliasReads plO, x ∈ flattenNeed subNed)
    (hdP : aliasDst plP = some (s1.g.re + 3)) (hrP : ∀ x ∈ aliasReads plP, x = s1.g.re + 1)
    (hnj : NoJmp s3 o) :
    VwG s1 s3 [] out [pro] [] o [s1.g.re + 1] := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsn2 : ∀ t, HoonMap.get s2.soft t = none := fun t => by rw [X2.soft]; exact hsn t
  have hc2 : s2.g.cond = s1.g.cond := X2.cond
  have a1 : s1.g.re + 1 < s2.g.re := by omega
  have a2 : HoonMap.get s2.g.cond (s1.g.re + 1) = none := by
    rw [hc2]; exact cond_none_of_ge hok1 (Nat.le_succ _)
  have a3 : ∀ k ∈ flattenNeed subNed, k < s2.g.re := fun k hk => by have := hsr k hk; omega
  have a4 : ∀ k ∈ flattenNeed subNed, HoonMap.get s2.g.cond k = none := fun k hk => by rw [hc2]; exact hsc k hk
  have a5 : s1.g.bo + 1 < s2.g.bo := by omega
  have a6 : s1.g.bo + 2 < s2.g.bo := by omega
  obtain ⟨⟨XL, _⟩, _, _⟩ := mono_loop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) s2 s3 o hlt X2.ok hsn2
    a1 a3 a2 a4 a5 a6
  obtain ⟨TG, AG⟩ := mono_loopG (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) s2 s3 o hlt X2.ok
    ⟨hsn2 _, hsn2 _⟩ a1 a2 a3 a4 a5 a6
  have X : MonoExt s1 s3 := X2.trans XL
  have hsn3 : ∀ t, HoonMap.get s3.soft t = none := fun t => by rw [X.soft]; exact hsn t
  -- the three blocks of the call in the open code behind
  have hbM3 : HoonMap.get (unpM s3.g) s1.g.bo =
      some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
    rw [XL.frame _ (by omega)]; exact hbM
  have hbO3 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) =
      some ⟨[], [plO], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ := by
    rw [XL.frame _ (by omega)]; exact hbO
  have hbP3 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) =
      some ⟨[], [plP], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩ := by
    rw [XL.frame _ (by omega)]; exact hbP
  -- the view at the new labels
  have hnew : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ y, s1.g.bo ≤ y →
      viewE F s3 y = HoonMap.get (unpM s3.g) y :=
    fun F hF y hy => viewE_newAt hF hsn3 hy (by omega)
  -- what is live at `merge` is live at `out` before and is not `pro`
  have liveM : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ x, Live (viewE F s3) s1.g.bo x →
      x ≠ pro ∧ Live (viewE F s1) out x := by
    intro F hF x hl
    have hb : viewE F s3 s1.g.bo = some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
      rw [hnew F hF _ (Nat.le_refl _)]; exact hbM3
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_op_or_fin hr with ⟨op, hop, hx⟩ | hx
      · have e : op = Pole.mov s1.g.re pro := by simpa using hop
        rw [e] at hx
        exact absurd (List.mem_singleton.2 (aliasReads_mov hx)) hp
      · have : False := by simpa [finRegs, Opt.jmpRegs] using hx
        exact this.elim
    · have e : j = ⟨[], out⟩ := by simpa [getJmps] using hj
      rw [e] at hlj
      exact ⟨fun e' => hd (by simp [blockDefs, aliasDst, e']), Live.oldTry hok1 X hF hout hlj⟩
  -- what is live at `opt`
  have liveO : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ x, Live (viewE F s3) (s1.g.bo + 1) x →
      x ∈ flattenNeed subNed ∨ (x ≠ pro ∧ Live (viewE F s1) out x) := by
    intro F hF x hl
    have hb : viewE F s3 (s1.g.bo + 1) = some ⟨[], [plO], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ := by
      rw [hnew F hF _ (Nat.le_succ _)]; exact hbO3
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_iff.1 hr with ⟨op, hop, hx⟩ | ⟨ei, hx⟩
      · have e : op = plO := List.mem_singleton.1 (List.mem_of_getElem? hop)
        rw [e] at hx
        exact Or.inl (hrO x hx)
      · have ex : x = s1.g.re + 2 := by simpa [finRegs, Opt.jmpRegs] using hx
        have ei' : i = 1 := ei
        rw [ei'] at hd
        exact absurd (by simp [hdO, ex]) hd
    · have e : j = ⟨[some (s1.g.re + 2)], s1.g.bo⟩ := by simpa [getJmps] using hj
      rw [e] at hlj
      exact Or.inr (liveM F hF x hlj)
  -- what is live at `pes`
  have liveP : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ x, Live (viewE F s3) (s1.g.bo + 2) x →
      x = s1.g.re + 1 ∨ (x ≠ pro ∧ Live (viewE F s1) out x) := by
    intro F hF x hl
    have hb : viewE F s3 (s1.g.bo + 2) = some ⟨[], [plP], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩ := by
      rw [hnew F hF _ (by omega)]; exact hbP3
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_iff.1 hr with ⟨op, hop, hx⟩ | ⟨ei, hx⟩
      · have e : op = plP := List.mem_singleton.1 (List.mem_of_getElem? hop)
        rw [e] at hx
        exact Or.inl (hrP x hx)
      · have ex : x = s1.g.re + 3 := by simpa [finRegs, Opt.jmpRegs] using hx
        have ei' : i = 1 := ei
        rw [ei'] at hd
        exact absurd (by simp [hdP, ex]) hd
    · have e : j = ⟨[some (s1.g.re + 3)], s1.g.bo⟩ := by simpa [getJmps] using hj
      rw [e] at hlj
      exact Or.inr (liveM F hF x hlj)
  -- what is defined at or below `merge`
  have defM : ∀ (F : List (LazyEnt LS)), FlightOK s1 F →
      (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s1.g.re) → ∀ r, DefB (viewE F s3) s1.g.bo r →
      r = s1.g.re ∨ r < s1.g.re := by
    intro F hF hFr r hd
    have hb : viewE F s3 s1.g.bo = some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
      rw [hnew F hF _ (Nat.le_refl _)]; exact hbM3
    obtain ⟨z, bz, hg, hz, hdz⟩ := hd
    rcases gFrom_inv hg with e | ⟨b, j, hb', hj, hg'⟩
    · rw [e, hb] at hz
      cases hz
      have : r = s1.g.re ∨ r = pro := by simpa [blockDefs, aliasDst] using hdz
      rcases this with e' | e'
      · exact Or.inl e'
      · exact Or.inr (by rw [e']; exact hpro)
    · rw [hb] at hb'
      cases hb'
      have e : j = ⟨[], out⟩ := by simpa [getJmps] using hj
      rw [e] at hg'
      obtain ⟨_, hzl⟩ := gFrom_oldTry hok1 X hF hg' hout
      rw [viewE_oldTry hok1 X hF hzl] at hz
      exact Or.inr (viewE_defs_lt hok1 hFr hz hdz)
  refine ⟨fun F hF hA => ?_, fun F X' hF hA hFr hX hND hNS => ⟨?_, ArgNS.of_noJmp hnj.blk _⟩,
    fun F X' hF hA hFr hX h0 => SrcSide.of_noCall hsn3 F o _⟩
  · -- (LIVE-REL)
    show LiveRel (viewE F s1) (viewE F s3) [out] [pro] [o] [s1.g.re + 1]
    intro h' hh' x hx
    rw [List.mem_singleton.1 hh'] at hx
    have T := TG (viewE F s3) (fun y hy _ => hnew F hF y (by omega))
    rcases Live.tryG T hx with e | ⟨hn, hl⟩ | hl
    · exact Or.inl (List.mem_singleton.2 e)
    · rcases liveO F hF x hl with h1 | ⟨h1, h2⟩
      · exact absurd h1 hn
      · exact Or.inr ⟨fun hm => h1 (List.mem_singleton.1 hm), out, List.mem_singleton.2 rfl, h2⟩
    · rcases liveP F hF x hl with h1 | ⟨h1, h2⟩
      · exact Or.inl (List.mem_singleton.2 h1)
      · exact Or.inr ⟨fun hm => h1 (List.mem_singleton.1 hm), out, List.mem_singleton.2 rfl, h2⟩
  · -- (ARG-ND)
    show ArgND (viewE F s3)
    refine ArgND.extTry hok1 X hF hsn3 (fun y b j hy hb hj r hr hd => ?_) hND
    by_cases hy3 : y < s1.g.bo + 3
    · have hy' : y = s1.g.bo ∨ y = s1.g.bo + 1 ∨ y = s1.g.bo + 2 := by omega
      rcases hy' with e | e | e
      · rw [e, hbM3] at hb
        cases hb
        have ej : j = ⟨[], out⟩ := by simpa [getJmps] using hj
        rw [ej] at hr
        cases hr
      · rw [e, hbO3] at hb
        cases hb
        have ej : j = ⟨[some (s1.g.re + 2)], s1.g.bo⟩ := by simpa [getJmps] using hj
        rw [ej] at hr hd
        have er : r = s1.g.re + 2 := by simpa using hr
        rcases defM F hF hFr r hd with h1 | h1 <;> omega
      · rw [e, hbP3] at hb
        cases hb
        have ej : j = ⟨[some (s1.g.re + 3)], s1.g.bo⟩ := by simpa [getJmps] using hj
        rw [ej] at hr hd
        have er : r = s1.g.re + 3 := by simpa using hr
        rcases defM F hF hFr r hd with h1 | h1 <;> omega
    · rw [AG y b (by omega) hb j hj] at hr
      cases hr

/-! ## 4. (TRY-F): the blocks `opt`, `pes` and the loop of the tail call, toward `%done` -/

set_option maxHeartbeats 1600000 in
/-- **(TRY-F)**.  From `s0`, a state with no soft call open, the block `opt` at `bo-gen` (the jump op `finO`
alone, which reads registers of the callee's need) and the block `pes` at `bo-gen + 1` (the jump op `finP` alone,
which reads `sub-pes`): the state `s2`; then the loop of `+mono-try-call` toward `opt`, failing to `pes`, from
`s2` to `s3`, handing back the block `o` that nothing jumps to.  The three view clauses from the flat side with
no head to the side `([], o, [sub-pes])`.  (`bo-gen` may be 0: the view shows no block at the label 0, and then
nothing is live at `opt`.) -/
theorem tryF_vw {s0 s2 s3 : GenSf TM} {subNed : Need} {o : Nat} {finO finP : Termin}
    (hok0 : StOK s0) (hsn : ∀ t, HoonMap.get s0.soft t = none)
    (X2 : MonoExt s0 s2) (hbo2 : s2.g.bo = s0.g.bo + 2) (hre2 : s2.g.re = s0.g.re + 1)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s0.g.re)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s0.g.cond r = none)
    (hlt : liftS (monoTryLoop (s0.g.bo + 1) subNed s0.g.re s0.g.bo) s2 = some (o, s3))
    (hbO : HoonMap.get (unpM s2.g) s0.g.bo = some ⟨[], [], finO⟩)
    (hbP : HoonMap.get (unpM s2.g) (s0.g.bo + 1) = some ⟨[], [], finP⟩)
    (hjO : getJmps finO = []) (hrO : ∀ x ∈ finRegs finO, x ∈ flattenNeed subNed)
    (hjP : getJmps finP = []) (hrP : ∀ x ∈ finRegs finP, x = s0.g.re)
    (hnj : NoJmp s3 o) :
    VwHG s0 s3 [] [] o [s0.g.re] := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsn2 : ∀ t, HoonMap.get s2.soft t = none := fun t => by rw [X2.soft]; exact hsn t
  have hc2 : s2.g.cond = s0.g.cond := X2.cond
  have a1 : s0.g.re < s2.g.re := by omega
  have a2 : HoonMap.get s2.g.cond s0.g.re = none := by
    rw [hc2]; exact cond_none_of_ge hok0 (Nat.le_refl _)
  have a3 : ∀ k ∈ flattenNeed subNed, k < s2.g.re := fun k hk => by have := hsr k hk; omega
  have a4 : ∀ k ∈ flattenNeed subNed, HoonMap.get s2.g.cond k = none := fun k hk => by rw [hc2]; exact hsc k hk
  have a5 : s0.g.bo < s2.g.bo := by omega
  have a6 : s0.g.bo + 1 < s2.g.bo := by omega
  obtain ⟨⟨XL, _⟩, _, _⟩ := mono_loop (s0.g.bo + 1) subNed s0.g.re s0.g.bo s2 s3 o hlt X2.ok hsn2
    a1 a3 a2 a4 a5 a6
  obtain ⟨TG, AG⟩ := mono_loopG (s0.g.bo + 1) subNed s0.g.re s0.g.bo s2 s3 o hlt X2.ok
    ⟨hsn2 _, hsn2 _⟩ a1 a2 a3 a4 a5 a6
  have X : MonoExt s0 s3 := X2.trans XL
  have hsn3 : ∀ t, HoonMap.get s3.soft t = none := fun t => by rw [X.soft]; exact hsn t
  have hbO3 : HoonMap.get (unpM s3.g) s0.g.bo = some ⟨[], [], finO⟩ := by
    rw [XL.frame _ (by omega)]; exact hbO
  have hbP3 : HoonMap.get (unpM s3.g) (s0.g.bo + 1) = some ⟨[], [], finP⟩ := by
    rw [XL.frame _ (by omega)]; exact hbP
  -- what is live at a block that is a jump op alone is read by the jump op
  have liveJ : ∀ (G : BG) (k : Nat) (fin : Termin), G k = some ⟨[], [], fin⟩ → getJmps fin = [] →
      ∀ x, Live G k x → x ∈ finRegs fin := by
    intro G k fin hb hj0 x hl
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_op_or_fin hr with ⟨op, hop, hx⟩ | hx
      · cases hop
      · exact hx
    · have hj' : j ∈ getJmps fin := hj
      rw [hj0] at hj'
      cases hj'
  refine ⟨fun F hF => ?_, fun F X' hF hFr hX hND hNS => ⟨?_, ArgNS.of_noJmp hnj.blk _⟩,
    fun F X' hF hFr hX h0 hS => SrcSide.of_noCall hsn3 F o _⟩
  · -- (LIVE-REL)
    show LiveRel (viewE F s0) (viewE F s3) [] [] [o] [s0.g.re]
    intro h' hh' x hx
    rw [List.mem_singleton.1 hh'] at hx
    have T := TG (viewE F s3) (fun y hy _ => viewE_newAt hF hsn3 (by omega) (by omega))
    refine Or.inl (List.mem_singleton.2 ?_)
    rcases Live.tryG T hx with e | ⟨hn, hl⟩ | hl
    · exact e
    · by_cases h0 : s0.g.bo = 0
      · obtain ⟨b, hb⟩ := Live.some hl
        rw [h0, viewE_zero] at hb
        cases hb
      · have hb : viewE F s3 s0.g.bo = some ⟨[], [], finO⟩ := by
          rw [viewE_newAt hF hsn3 (Nat.le_refl _) h0]; exact hbO3
        exact absurd (hrO x (liveJ _ _ _ hb hjO x hl)) hn
    · have hb : viewE F s3 (s0.g.bo + 1) = some ⟨[], [], finP⟩ := by
        rw [viewE_newAt hF hsn3 (Nat.le_succ _) (Nat.succ_ne_zero _)]; exact hbP3
      exact hrP x (liveJ _ _ _ hb hjP x hl)
  · -- (ARG-ND)
    show ArgND (viewE F s3)
    refine ArgND.extTry hok0 X hF hsn3 (fun y b j hy hb hj r hr hd => ?_) hND
    by_cases hy2 : y < s0.g.bo + 2
    · have hy' : y = s0.g.bo ∨ y = s0.g.bo + 1 := by omega
      rcases hy' with e | e
      · rw [e, hbO3] at hb
        cases hb
        have hj' : j ∈ getJmps finO := hj
        rw [hjO] at hj'
        cases hj'
      · rw [e, hbP3] at hb
        cases hb
        have hj' : j ∈ getJmps finP := hj
        rw [hjP] at hj'
        cases hj'
    · rw [AG y b (by omega) hb j hj] at hr
      cases hr

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.mono_loopG
#print axioms Formalization.SkaModel.Total.viewE_newAt
#print axioms Formalization.SkaModel.Total.ArgND.extTry
#print axioms Formalization.SkaModel.Total.SrcSide.of_noCall
#print axioms Formalization.SkaModel.Total.VwHG.base
#print axioms Formalization.SkaModel.Total.tryN_vw
#print axioms Formalization.SkaModel.Total.tryF_vw
