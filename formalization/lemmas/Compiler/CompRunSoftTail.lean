import lemmas.Compiler.CompRunSoftCall
import lemmas.Compiler.CompSofPush
import lemmas.Compiler.CompRunTNClass
import lemmas.Compiler.CompKernSoft
import lemmas.Ska.SoftRunRes

/-! # The corpus's soft tail call with its three side conditions discharged (README Gaps 19 (g))

`comp_run_n2_softTail` (`CompRunSoftCall.lean`) took three hypotheses.  Here:

* **`sof_push_val`**: the push of `sof` at any `mono` is `loob (!s && (t || hp || hq))` from the
  values `s` of `+sound-far` and `t` of `+need-soft` (`sof_push` with the value kept);
  `SofRetS`: the push gives `&` at `mono` `|`; **`sofRetS_of`** from `+sound-far` giving `|` and
  `+need-soft` giving `&`; `callNounS_of_read` (`CallNounM` at `SOF = A 0`, the copy of
  `callNounN_of_read`);
* **`softBond_spec`**: `+soft-bond` keeps `re` and returns the lazy need
  `[bunt ~ [[o (lazy-from-sure sure.laz)] ~]]` (one bond at the middle block);
* `walkP_softBond`: the lock walk of that need (`WalkP lok0`), from `lok` empty in the call's
  `[sub-ned ~]`;
* `copyH_softTail`: `CopyH` of the corpus call (`p = [0 1]` returns its goal, `q` a quote
  skipped), from the registers of `sub-ned` below `re` (`needOrdAllocRegs_spec`);
* **`comp_run_n2_softTailR`**: the corpus call `[2 [0 1] [1 f] [~ b ~]]` under `%done` with only
  the facts of the callee: its `call.cole` entry, `jets-hot`, the need read (`NeedRead`), the
  `sure.cache` entry (`SureNoun`), `SofRetS`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **The push of `sof` with its value**, at any `mono` and (track K31) any noun `RIN` at `rin`
(the push does not read it): `sof_push` with the loobeans of `+sound-far` (`s`) and `+need-soft`
(`t`) given. -/
theorem sof_push_val (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (env : CallEnv)
    (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd) (x : GenRest) (mono : Noun)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) (s t : Bool)
    (hs : nock (C sfBat (C (C (made p msup).toNoun (C nb.toNoun (C cod (A 3)))) compK)) sfBat = some (loob s))
    (ht : nock (C nsBat (C (C nb.toNoun (C (env.sure b).toNoun b.less.toNoun)) compK)) nsBat = some (loob t))
    (RIN : Noun := A 0) :
    ∃ hp hq : Bool, ∀ (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun),
      nock (C (env.sure b).toNoun (C SV (C SN (C nb.toNoun (C RIN (C PV (crSubj mono (crdN p q b) goalN regionN
        (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some (loob (!s && (t || hp || hq))) := by
  obtain ⟨hp, ehp⟩ := hinted_code p hcp
  obtain ⟨hq, ehq⟩ := hinted_code q hcq
  have hdp := hd_gateR cod env p hp hcp ehp
  have hdq := hd_gateR cod env q hq hcq ehq
  have hK := compK_hd
  have hN := compK_ns
  have hM := comp_made_at
  have hS := comp_sound_at
  refine ⟨hp, hq, fun g SV SN PV goalN regionN => ?_⟩
  have hsnd := snd_gate h7 hcode g x (made p msup).toNoun nb.toNoun
  have hmd := made_gate (compCore g x ctx) p msup
  rw [hs] at hsnd
  simp only [compCore] at hsnd hmd
  unfold crDKc6
  simp only [compCore]
  generalize comp.door = Dr at hM hS hsnd hmd ⊢
  cases s <;> cases t <;> cases hp <;> cases hq <;>
    simp [nock_exec, crSubj, Bell.toNoun, h7, hcode, hK, hN, hM, hS, hd_arm, ns_arm, snd_arm, madArm, hsnd,
      hmd, hdp, hdq, ht, loob]

/-- **The push of `sof` gives the loobean of `sof`** (default `&`) at the rest `x` (`mono` `|`): what
the call asks of the pill's `sof` (line 4001), on the subject that holds the callee's ring `rin`
(track K31; the default is no ring, the old statement: `unitNoun id none` is `A 0`).  It is the
field `sof` of `CallNounMTG .. (A 1) (loob sof) rin`.  Track K34: the value is a parameter (it was
`&`, the default; at `|` and no ring it is `SofRetN`). -/
def SofRetS (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (x : GenRest) (rin : Option Noun := Option.none) (sof : Bool := true) : Prop :=
  ∀ (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun),
    nock (C (env.sure b).toNoun (C SV (C SN (C nb.toNoun (C (unitNoun id rin) (C PV (crSubj (A 1) (crdN p q b)
      goalN regionN (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some (loob sof)

/-- **`SofRetS` from the two arms**: `+sound-far` gives `|` on `(made p sup)` and the callee's
need, `+need-soft` gives `&` on the need, `b-sur` and `less` of the callee, and the callees of
`p` and `q` have their code entries.  It holds at every rest and (K31) at every ring. -/
theorem sofRetS_of (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (env : CallEnv)
    (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q)
    (hs : nock (C sfBat (C (C (made p msup).toNoun (C nb.toNoun (C cod (A 3)))) compK)) sfBat = some (loob false))
    (ht : nock (C nsBat (C (C nb.toNoun (C (env.sure b).toNoun b.less.toNoun)) compK)) nsBat = some (loob true))
    (x : GenRest) (rin : Option Noun := Option.none) : SofRetS env msup ctx p q b nb x rin := by
  obtain ⟨hp, hq, h⟩ := sof_push_val h7 hcode env msup p q b nb x (A 1) hcp hcq false true hs ht (unitNoun id rin)
  intro g SV SN PV goalN regionN
  rw [h g SV SN PV goalN regionN]
  simp [loob]

/-- **`CallNounM` at `SOF = A 0` of a callee read at the rest** (the copy of
`callNounN_of_read` with `SofRetS`). -/
theorem callNounS_of_read (h7 : slot? 7 ctx = some compK) {env : CallEnv} {msup : Option Nomm} {p q : Nomm}
    {b : Bell} {nb : NeedOrd} {x : GenRest}
    (hcole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0))
    (hhot : ∃ jh, slot? 54 ctx = some jh) (hr : NeedRead ctx x b nb) (hs : SureNoun env b x)
    (hso : SofRetS env msup ctx p q b nb x) :
    CallNounM msup ctx p q b nb (env.sure b).toNoun x (A 1) (A 0) :=
  ⟨hcole, hhot, cne_read h7 b nb x hcole hhot hr, csu_gate (comp_ctx_pill ctx h7).1 env b x hs, hso⟩

/-- **What `+soft-bond` returns**: `re` kept, the lazy need one bond at a block `o`, holding
`(lazy-from-sure sure.laz.nex)`. -/
theorem softBond_spec {nex : NextL CSet} {region : List Nat} {s s' : GenSf (TreapMap mugF)} {r : NextL CSet}
    (h : softBond nex region s = some (r, s')) :
    s'.g.re = s.g.re ∧ ∃ o, r.laz = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure nex.laz.sure)] := by
  unfold softBond at h
  simp only [bind, StateT.bind, liftS, cf_emit_g, Option.map_some, Option.bind_some, setTag] at h
  cases e : HoonMap.get s.soft nex.th.there with
  | none => simp [e] at h
  | some c =>
    simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, _, rfl⟩
    simp only [cfEmitG]
    repeat (first | rfl | split)

/-- The lock walk of the lazy need `+soft-bond` returns for a call: every sure need it visits
looks at no axis `0` (the bunt and `[sub-ned ~]` have no lock). -/
theorem walkP_softBond (subNed : Need) (cb : Nat) {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    {r : NextL CSet} (h : softBond (crdArg subNed cb) region s = some (r, s')) : WalkP lok0 0 r.laz := by
  obtain ⟨-, o, hl⟩ := softBond_spec h
  rw [hl]
  simp only [crdArg, Lazy.ofSure, WalkP, WalkPF, WalkPB, lok0, Sure.bunt]
  refine ⟨fun y hy => absurd hy (HoonSet.mem_empty y), trivial,
    ⟨fun y hy => absurd hy (HoonSet.mem_empty y), trivial, trivial⟩, trivial⟩

/-- **What the need of the callee is after the block** (`softArgS`): `re` kept, and the lazy need
either the callee's sure need as it is (the block is not soft) or one bond holding it
(`+soft-bond`). -/
theorem softArgS_spec {subNed : Need} {cb : Nat} {region : List Nat} {s s' : GenSf (TreapMap mugF)} {r : NextL CSet}
    (h : softArgS subNed cb region s = some (r, s')) :
    s'.g.re = s.g.re ∧ (r.laz = (crdArg subNed cb).laz ∨
      ∃ o, r.laz = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure (crdArg subNed cb).laz.sure)]) := by
  cases hh : (HoonMap.get s.soft cb).isSome with
  | false =>
    rw [softArgS_hard hh] at h
    cases h
    exact ⟨rfl, Or.inl rfl⟩
  | true =>
    rw [softArgS_soft hh] at h
    obtain ⟨hre, o, hl⟩ := softBond_spec h
    exact ⟨hre, Or.inr ⟨o, hl⟩⟩

/-- The lock walk of the lazy need of the callee after the block (`softArgS`): no sure need it
visits looks at axis `0`. -/
theorem walkP_softArg (subNed : Need) (cb : Nat) {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    {r : NextL CSet} (h : softArgS subNed cb region s = some (r, s')) : WalkP lok0 0 r.laz := by
  cases hh : (HoonMap.get s.soft cb).isSome with
  | false =>
    rw [softArgS_hard hh] at h
    cases h
    simp only [crdArg, Lazy.ofSure, WalkP, WalkPF, WalkPB, lok0]
    exact ⟨fun y hy => absurd hy (HoonSet.mem_empty y), trivial, trivial⟩
  | true =>
    rw [softArgS_soft hh] at h
    exact walkP_softBond subNed cb h

/-- **Step `7` of a direct call with no key on a `%next` or `%pick` goal** (track K27; `crd_blk_next`
at ANY soft map; K31: through the callee's ring `rin`, a ring noun; K34: `sof` a parameter, it was
`&`): the test of `%done` fails, `+simple-next` (`comp_simple_next`), `+kerf` at the soft map
(`comp_kerfS`: at a soft block of the goal's need it asks), one `+emit` of
`[~ [(call-op ~ pro)]~ %hop ~ out]` (`[%caf b sub-v pro u]` for `rin = [~ u]`), then at `sof` `&`
`+soft-new` of kind `%call` with `rin`, `pro` and `out` (`comp_soft_new`). -/
theorem crd_blk_nextS (h7 : slot? 7 ctx = some compK) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (hx : x.soft = softMapNoun gs.soft) (sur : NeedOrd) (V2 PV : Noun) (subNed : Need) (p q : Nomm) (b : Bell)
    (rin : Option Noun) (hrin : RinOkN rin)
    (region : List Nat) (sup : Noun) (goal : CGoalL CSet) (hgd : goal ≠ CGoalL.done) (hinv : GInv gs.g goal)
    (sof : Bool) :
    nock (crdS6mR (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
      (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx))) crDKc7
      = (softBlkS sof b rin subNed sur goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  obtain ⟨g, sm⟩ := gs
  simp only at hx hinv ⊢
  have hxz : czSx x sm = x := by unfold czSx; rw [← hx]
  have hmod : softBlkS sof b rin subNed sur goal = (do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let o ← liftS (emit ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩)
      if sof then softNew o 0 b rin subNed sur pro out
      pure o : CMS (TreapMap mugF) Nat) := by
    cases goal with
    | done => exact absurd rfl hgd
    | _ => rfl
  have htd : ∃ k, goal.toNoun = C (A k) (crdGoalT goal) ∧ k ≠ 0x656e6f64 := by
    cases goal with
    | done => exact absurd rfl hgd
    | next laz th => exact ⟨_, rfl, by decide⟩
    | pick z o => exact ⟨_, rfl, by decide⟩
  obtain ⟨k, hk, hkd⟩ := htd
  have hkd' : (0x656e6f64 : Nat) ≠ k := fun h => hkd h.symm
  have hsn := comp_simple_next hc x g goal (A 1) (crdN p q b) (listNoun A region) sup
  rw [hmod]
  simp only [crSubj, compCore] at hsn ⊢
  cases e : simpleNextL (S := CSet) (Map := TreapMap mugF) goal g with
  | none =>
    rw [e] at hsn
    simp only [Option.map_none] at hsn
    rw [hk] at hsn ⊢
    generalize comp.door = Dr at hsn ⊢
    unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0
    simp [nock_exec, crdS6mR, hsn, cr_bat_sn, hkd, hkd', bind, StateT.bind, liftS, e]
  | some r =>
    obtain ⟨nex0, g1⟩ := r
    rw [e] at hsn
    simp only [Option.map_some] at hsn
    obtain ⟨-, -, hi1, -⟩ := simpleNextL_res hinv e
    have hkf := comp_kerfS hc hl hm x ⟨g1, sm⟩ nex0
      (crInvL_lok (crInvL_of_gInv (laz := nex0.laz) (th := nex0.th) hi1) g1.bo)
    simp only [hxz] at hkf
    have hD1 := comp_kerf_at
    have hD3 := comp_emit_at
    have hD2 := comp_sn_at
    have hU := sn_arm
    rw [cr_next_nounL] at hsn
    simp only [compCore] at hkf
    cases ek : kerfS nex0 (⟨g1, sm⟩ : GenSf (TreapMap mugF)) with
    | none =>
      rw [ek] at hkf
      rw [hk] at hsn ⊢
      generalize comp.door = Dr at hsn hkf hD1 hD3 ⊢
      unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1
      simp [nock_exec, crdS6mR, hsn, cr_bat_sn, hkd, hkd', hD1, comp_kerf_arm, hkf, bind, StateT.bind, liftS, e, ek]
    | some r2 =>
      obtain ⟨⟨out, pro⟩, gs2⟩ := r2
      rw [ek] at hkf
      simp only [Option.map_some] at hkf
      have he := cf_emit (x := czSx x gs2.soft) hc gs2.g
        ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩
      have hsn2 := comp_soft_new hc
        ⟨cfEmitG ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ gs2.g,
          gs2.soft⟩
        (czSx x gs2.soft) rfl gs2.g.bo 0 b rin subNed sur pro out (A 0x6c6c6163) b.toNoun (unitNoun id rin)
        subNed.toNoun sur.toNoun Option.none (by cases rin <;> rfl)
      have hz : ∀ S : Noun, ({ czSx x gs2.soft with soft := S } : GenRest) = { x with soft := S } := fun _ => rfl
      simp only [softNew, Option.map_some, hz] at hsn2
      rw [hk] at hsn ⊢
      obtain ⟨U, hU⟩ := hU (C comp.door (C (genNoun
        (cfEmitG ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ gs2.g)
        (czSx x gs2.soft)) ctx))
      -- the two ops of `call-op`: `%cal` without a ring, `%caf` with the ring noun
      rcases rin with _ | u
      all_goals
        first
          | (have hu : (ringOfNoun u).toNoun = u := hrin
             simp only [callOpR] at he
             rw [crd_blob_caf, hu] at he)
          | (simp only [callOpR] at he
             rw [crd_blob_cal] at he)
      -- track K34: at `sof` `|` the `=?  gen  sof` is not taken
      all_goals cases sof
      all_goals
        simp only [loob, Bool.false_eq_true, if_false, if_true] at ⊢
        simp only [compCore, snSample, auxNoun, callOpR, unitNoun, id] at he hsn2 hU ⊢
        generalize comp.door = Dr at hsn hkf hD1 hD3 he hsn2 hD2 hU ⊢
        generalize snArm = SA at hD2 hU
        unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1 crD7Ne crD7Vr0 crD7Vc0 crD7Vr1
        simp [nock_exec, crdS6mR, hsn, cr_bat_sn, hkd, hkd', hD1, comp_kerf_arm, hkf, bind, StateT.bind, liftS, e, ek,
          hD3, comp_emit_arm, he, cf_emit_g, hD2, hU, hsn2, softNew, pure, StateT.pure]
        all_goals rfl

/-- **Step `7` of a direct call with no key on every goal, through the callee's ring, soft or not**
(`crd_blk_doneS` under `%done`, `crd_blk_nextS` under a goal with the invariant). -/
theorem crd_blkS (h7 : slot? 7 ctx = some compK) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (hx : x.soft = softMapNoun gs.soft) (sur : NeedOrd) (V2 PV : Noun) (subNed : Need) (p q : Nomm) (b : Bell)
    (rin : Option Noun) (hrin : RinOkN rin)
    (region : List Nat) (sup : Noun) (goal : CGoalL CSet) (hinv : goal ≠ CGoalL.done → GInv gs.g goal)
    (sof : Bool) :
    nock (crdS6mR (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
      (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx))) crDKc7
      = (softBlkS sof b rin subNed sur goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) := by
  by_cases hgd : goal = CGoalL.done
  · subst hgd
    exact crd_blk_doneS (comp_ctx_pill ctx h7).1 gs x hx sur V2 PV subNed p q b rin hrin region sup sof
  · exact crd_blk_nextS h7 gs x hx sur V2 PV subNed p q b rin hrin region sup goal hgd (hinv hgd) sof

/-- The block step of a direct call does not lower the counters and keeps `drop`
(`softCallBlock_keep` of track S1, any `sof`, any ring). -/
theorem softBlkS_keep {sof : Bool} {b : Bell} {rin : Option Noun} {subNed : Need} {sur : NeedOrd} {goal : CGoalL CSet}
    {s s' : GenSf (TreapMap mugF)}
    {cb : Nat} (h : softBlkS sof b rin subNed sur goal s = some (cb, s')) :
    s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop := by
  cases goal with
  | done => exact softCallBlock_keep (sof := sof) (rin := rin) (goal := CGoalL.done) h
  | next laz th => exact softCallBlock_keep (sof := sof) (rin := rin) (goal := CGoalL.next laz th) h
  | pick z o => exact softCallBlock_keep (sof := sof) (rin := rin) (goal := CGoalL.pick z o) h

/-- **`CopyH` of the corpus's direct call, on every goal** (K27; it was `%done`), **soft or not**
(K34): `q = [1 f]` is skipped, `+past` over `[0 1]` keeps the bunt, `[0 1]` returns its goal, so
`+copy` is of the need of the callee, as it is or in the bond `+soft-bond` returns (the registers of
`sub-ned`, below `re`: the block step does not lower `re`, `softBlkS_keep`), with the bunt. -/
theorem copyH_softTail (env : CallEnv) (msup : Option Nomm) (f : Noun) (b : Bell) (nb : NeedOrd)
    (goal : CGoalL CSet) (gs : GenSf (TreapMap mugF)) (region : List Nat) (sof : Bool) :
    ∀ subNed nexB gs2, SoftPre sof nb b (env.ring b) (env.sure b) goal region gs subNed nexB gs2 →
      ∀ nexF g2 nexF' g3 nexS g4, crdFqR (runLC env msup) (Nomm.n1 f) nexB.th region gs2.g = some (nexF, g2) →
      pastL env.cod nexF (Nomm.n0 1) region g2 = some (nexF', g3) →
      runLC env msup (Nomm.n0 1) (CGoalL.next nexB.laz nexF'.th) region g3 = some (nexS, g4) →
      CopyH g4.re nexS.laz nexF'.laz := by
  intro subNed nexB gs2 hpre nexF g2 nexF' g3 nexS g4 e3 e4 e5
  obtain ⟨g1, cb, gs1, e1, eb, e2⟩ := hpre
  obtain ⟨-, -, -, hmem⟩ := needOrdAllocRegs_spec nb gs.g g1 subNed e1
  obtain ⟨hre, hl⟩ := softArgS_spec e2
  have hsq : safeFolFol (Nomm.n1 f) = true := rfl
  simp only [crdFqR, hsq, if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  have hpb : (pastL env.cod (⟨Lazy.ofSure Sure.bunt, nexB.th⟩ : NextL CSet) (Nomm.n0 1) region :
      CM (TreapMap mugF) (NextL CSet)) = pure ⟨Lazy.ofSure Sure.bunt, nexB.th⟩ := by
    unfold pastL
    rw [if_pos ⟨rfl, small_empty, rfl⟩]
  rw [hpb] at e4
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  rw [runLC_n0] at e5
  simp only [runL, simpleNextL, pure, StateT.pure, bind, StateT.bind, Option.bind_some, if_true,
    Option.some.injEq, Prod.mk.injEq] at e5
  obtain ⟨rfl, rfl⟩ := e5
  have hre1 : g1.re ≤ gs2.g.re := by
    rw [hre]; exact (softBlkS_keep eb).1
  apply copyH_of_regs
  · intro r hr
    rcases hl with hl | ⟨o, hl⟩
    all_goals
      simp only [hl, lregs, fregs, bregs, crdArg, Lazy.ofSure, Sure.bunt, flattenNeed, List.nil_append,
        List.append_nil] at hr
      exact Nat.lt_of_lt_of_le ((hmem r ((mem_flat subNed r).1 hr))).2 hre1
  · intro r hr
    simp [Lazy.ofSure, lregs, fregs, bregs, Sure.bunt, flattenNeed] at hr
  · intro r _ hr
    simp [Lazy.ofSure, lregs, fregs, bregs, Sure.bunt, flattenNeed] at hr

/-- **The direct call of real code, soft or not, side conditions discharged, on every goal where it
is not dropped** (`[2 [0 1] [1 f] [~ b ~]]`; K27: the goal was `%done`; K34: `sof` is the model's
own value `env.sof ..`, it was `&`, so the call that is NOT soft is linked at ANY soft map, and a
nomm with a soft call beside direct calls is inside the class; EXECUTED, `tools/hoon/regsoft.txt`:
every one of the 1,535 direct calls of the 480 one-bell compiles of the registered corpus has this
form, 32 with `sof` `&`): `comp_run_n2_softTail`
with step `7` from `crd_blkS` (a goal that is not `%done` has its invariant), the lock walk from
`walkP_softBond` and `CopyH` from `copyH_softTail`.  K26: the call's nouns are those of a need step
from the rest `x` to the rest `x0` that `+callee-need` returns (`Y x x0`, `soft` kept); on a hit
`x0 = x` and they are `callNounS_of_read` (`callNounMT_of_m`).  K31 (F7): the callee may be
REGISTERED: the nouns are `CallNounMTG` at the ring `env.ring b` (`RinAt`: its `call.cole` entry, no
hot driver), a ring noun (`RinOkN`); the block is `%jmf` / `%caf` and the entry of `+soft-new` holds
the ring.  The old statement (`env.ring b = none`, `CallNounMT`) is the instance through
`callNounMTG_of_mt`. -/
theorem comp_run_n2_softTailR (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun)
    (hpn : PastAt ctx env.cod (Nomm.n0 1)) (b : Bell) (hcd : CodePure cod env b) (nb : NeedOrd)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hinv : goal ≠ CGoalL.done → GInv gs.g goal) (hdr : crdDrop (env.pure b) goal = false)
    (hrin : RinOkN (env.ring b)) (hnb : env.need b = some nb)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (hsY : ∀ {x y : GenRest} (s : Noun), Y x y → Y x { y with soft := s })
    (x x0 : GenRest) (hy0 : Y x x0) (hx0 : x0.soft = softMapNoun gs.soft)
    (hn : CallNounMTG msup ctx (Nomm.n0 1) (Nomm.n1 f) b nb (env.sure b).toNoun x x0 (A 1)
      (loob (env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb)) (env.ring b)) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))).toNoun
        goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (runLCS (S := CSet) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) goal
          region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) :=
  comp_run_n2_softTail h7 hcode env snd msup f hpn b hcd nb goal region gs hdr hnb hr ht hsY x x0 hy0 hx0 hn
    (fun subNed g1 e => crd_blkS h7 ⟨g1, gs.soft⟩ x0 hx0 (env.sure b) nb.toNoun _ subNed _ _ b (env.ring b) hrin region _ goal
      (fun hgd => ginv_noar (hinv hgd) e) _)
    (fun subNed nexB gs2 hpre => by
      obtain ⟨g1, cb, gs1, -, -, e2⟩ := hpre
      exact walkP_softArg subNed cb e2)
    (copyH_softTail env msup f b nb goal gs region _)

/-- **The DROPPED soft call** (track K31; K30's 7.2: `[2 [0 1] [1 f] [~ b ~]]` with a PURE callee
under `%next` with a none-equivalent need, lines 3966 to 3975).  The test of the drop stands before
the read of `rin` and before `sof`: nothing of the soft call runs (no `+callee-need`, no block, no
`+soft-new`), so only the code entry is asked.  The formula `[1 f]` is skipped by `+safe-fol-fol`
and the subject `[0 1]` returns its goal, so the run does not read `soft.gen`: the link is
`comp_run_n2_dropNTR` at the plain model `runLCM env false msup` at ANY rest (its `hq` is asked only
when the formula runs), and the soft model is the lift of the same tail (`callLS_tailK` at the
bunt need). -/
theorem comp_run_n2_softDrop (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun)
    (hpn : PastAt ctx env.cod (Nomm.n0 1)) (b : Bell) (hcd : CodePure cod env b)
    (laz : Lazy CSet) (th : Jmp) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hpu : env.pure b = true) (hne : Lazy.noneEquivalentL laz = true)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (x : GenRest) (hx : x.soft = softMapNoun gs.soft) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))).toNoun
        (CGoalL.next laz th).toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (runLCS (S := CSet) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)))
          (CGoalL.next laz th) region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) := by
  have hsq : safeFolFol (Nomm.n1 f) = true := rfl
  have hn0 : ∀ (goal : CGoalL CSet) (rg : List Nat),
      (runLCM env false msup (Nomm.n0 1) goal rg : CM (TreapMap mugF) (NextL CSet)) = runL (Nomm.n0 1) goal rg :=
    fun _ _ => rfl
  -- the model: the tail of the call at the bunt need, lifted
  have hmod : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup
      (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) (CGoalL.next laz th) region gs
      = (crdTailMR (runLCM env false msup) env.cod (Nomm.n0 1) (Nomm.n1 f) ⟨Lazy.ofSure Sure.bunt, th⟩ region
          gs.g).map fun u => (u.1, (⟨u.2, gs.soft⟩ : GenSf (TreapMap mugF))) := by
    have h0 : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n0 1)
        = fun g r => liftS (runLCM env false msup (Nomm.n0 1) g r) := by
      funext g r; rfl
    have hc : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup
        (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) (CGoalL.next laz th) region
        = callLS env (fun g r => liftS (runLCM env false msup (Nomm.n0 1) g r)) (runLCS env snd msup (Nomm.n1 f))
            (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)) msup (CGoalL.next laz th) region := by
      rw [← h0]; rfl
    rw [hc]
    simp only [callLS, hpu, hne, Bool.and_self, if_true]
    exact callLS_tailK env.cod (runLCM env false msup) _ (Nomm.n0 1) (Nomm.n1 f) hsq ⟨Lazy.ofSure Sure.bunt, th⟩ region gs
  have hpb : ∀ t : Jmp, (pastL env.cod (⟨Lazy.ofSure Sure.bunt, t⟩ : NextL CSet) (Nomm.n0 1) region :
      CM (TreapMap mugF) (NextL CSet)) = pure ⟨Lazy.ofSure Sure.bunt, t⟩ := by
    intro t
    unfold pastL
    rw [if_pos ⟨rfl, small_empty, rfl⟩]
  obtain ⟨x', ⟨hy, hs'⟩, hrun⟩ := comp_run_n2_dropNTR (Y := fun a c => Y a c ∧ c.soft = a.soft) h7 hcode env msup
    (R := runLCM env false msup) (Nomm.n0 1) (Nomm.n1 f) hpn b Option.none hcd laz th region gs.g hpu hne x (A 1)
    (unitNoun Nomm.toNoun msup) (crd_model_dropN env msup (Nomm.n0 1) (Nomm.n1 f) b Option.none laz th region hpu hne)
    (fun a => ⟨hr a, rfl⟩) (fun h1 h2 => ⟨ht h1.1 h2.1, h2.2.trans h1.2⟩)
    (fun h => absurd (hsq.symm.trans h) (by decide))
    (fun x1 hy1 nexF g2 nexF' g3 e e3 => ⟨x1, ⟨hr x1, rfl⟩, by
      rw [hn0]
      refine comp_run_n0_next h7 1 _ nexF'.th region g3 ?_ x1 _ _
      simp only [Lazy.ofSure, WalkP, WalkPF, WalkPB, lok0, Sure.bunt]
      exact ⟨fun y hy => absurd hy (HoonSet.mem_empty y), trivial, trivial⟩⟩)
    (fun nexF g2 nexF' g3 nexS g4 e e3 e5 => by
      simp only [crdFqR, hsq, if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [hpb] at e3
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl⟩ := e3
      rw [hn0] at e5
      simp only [runL, simpleNextL, pure, StateT.pure, bind, StateT.bind, Option.bind_some, if_true,
        Option.some.injEq, Prod.mk.injEq] at e5
      obtain ⟨rfl, rfl⟩ := e5
      apply copyH_of_regs
      · intro r hr
        simp [Lazy.ofSure, lregs, fregs, bregs, Sure.bunt, flattenNeed] at hr
      · intro r hr
        simp [Lazy.ofSure, lregs, fregs, bregs, Sure.bunt, flattenNeed] at hr
      · intro r hr
        simp [Lazy.ofSure, lregs, fregs, bregs, Sure.bunt, flattenNeed] at hr)
  refine ⟨x', hy, ?_⟩
  have hx' : ({ x' with soft := softMapNoun gs.soft } : GenRest) = x' := by
    obtain ⟨c', s', f'⟩ := x'
    simp only at hs' ⊢
    rw [hs', hx]
  rw [hrun, hmod, crd_model_dropN env msup (Nomm.n0 1) (Nomm.n1 f) b Option.none laz th region hpu hne]
  simp only [Option.map_map, Function.comp_def, hx']

end Compiler
end Formalization
