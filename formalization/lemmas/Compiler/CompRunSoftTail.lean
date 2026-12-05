import lemmas.Compiler.CompRunSoftCall
import lemmas.Compiler.CompSofPush
import lemmas.Compiler.CompRunTNClass
import lemmas.Compiler.CompKernSoft
import lemmas.Ska.SoftRunRes
import lemmas.Compiler.CompRunStKey
import lemmas.Compiler.CompRunStCall

/-! # The direct call at a soft map: the chain over `p`, `q` and the memo key (README Gaps 19 (g))

Track K49: the chain of the direct call (`crd_from7NTS`, `crd_callNTS`, `callLS_soft_tailK`,
`comp_run_n2_softNT`) lives here (it was in `CompRunSoftCall.lean`, below the soft run state `MS`),
over any `p`, `q` and any memo key, with `comp_run_n2_softPart` (the parts as `PartM MS`) for the
walk of the class and `comp_run_n2_softTailR` (the corpus's call) as its instance.  Also here:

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
      = (softBlkS sof b rin Option.none subNed sur goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  obtain ⟨g, sm⟩ := gs
  simp only at hx hinv ⊢
  have hxz : czSx x sm = x := by unfold czSx; rw [← hx]
  have hmod : softBlkS sof b rin Option.none subNed sur goal = (do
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

/-- **Step `7` of a direct call on every goal, through the callee's ring, soft or not, at any memo
key** (`crd_blk_doneS` under `%done`, `crd_blk_nextS` under a goal with the invariant; track K49:
at a key it is `crd_blk_keyS`, K48's link of the repaired block, under EVERY goal, on the subject
where the push of `sof` gave `|`, `?=(~ key)` being its first conjunct).  The invariant of the
goal is asked where `+kerf` runs: everywhere but under `%done` with no key. -/
theorem crd_blkS (h7 : slot? 7 ctx = some compK) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (hx : x.soft = softMapNoun gs.soft) (sur : NeedOrd) (V2 PV : Noun) (subNed : Need) (p q : Nomm) (b : Bell)
    (rin : Option Noun) (hrin : RinOkN rin) (key : Option Noun) (hck : CellKeyArgs key (flattenNeed subNed))
    (region : List Nat) (sup : Noun) (goal : CGoalL CSet)
    (hinv : goal ≠ CGoalL.done ∨ key.isSome = true → GInv gs.g goal) (sof : Bool) :
    nock (crdS6mR (loob (key.isNone && sof)) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2
      (unitNoun id rin) PV
      (crSubj (A 1) (crdN p q b (unitNoun id key)) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx))) crDKc7
      = (softBlkS (key.isNone && sof) b rin key subNed sur goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) := by
  cases key with
  | some k =>
    exact crd_blk_keyS h7 gs x hx sur.toNoun V2 PV subNed p q b rin k hck region sup goal (hinv (Or.inr rfl))
  | none =>
    by_cases hgd : goal = CGoalL.done
    · subst hgd
      exact crd_blk_doneS (comp_ctx_pill ctx h7).1 gs x hx sur V2 PV subNed p q b rin hrin region sup sof
    · exact crd_blk_nextS h7 gs x hx sur V2 PV subNed p q b rin hrin region sup goal hgd (hinv (Or.inl hgd)) sof

/-- The block step of a direct call does not lower the counters and keeps `drop`
(`softCallBlock_keep` of track S1, any `sof`, any ring; at a memo key `keyBlockS_keep`). -/
theorem softBlkS_keep {sof : Bool} {b : Bell} {rin key : Option Noun} {subNed : Need} {sur : NeedOrd}
    {goal : CGoalL CSet} {s s' : GenSf (TreapMap mugF)}
    {cb : Nat} (h : softBlkS sof b rin key subNed sur goal s = some (cb, s')) :
    s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop := by
  cases key with
  | some k => exact keyBlockS_keep h
  | none =>
    cases goal with
    | done => exact softCallBlock_keep (sof := sof) (rin := rin) (goal := CGoalL.done) h
    | next laz th => exact softCallBlock_keep (sof := sof) (rin := rin) (goal := CGoalL.next laz th) h
    | pick z o => exact softCallBlock_keep (sof := sof) (rin := rin) (goal := CGoalL.pick z o) h

/-- **`CopyH` of the corpus's direct call, on every goal** (K27; it was `%done`), **soft or not**
(K34): `q = [1 f]` is skipped, `+past` over `[0 1]` keeps the bunt, `[0 1]` returns its goal, so
`+copy` is of the need of the callee, as it is or in the bond `+soft-bond` returns (the registers of
`sub-ned`, below `re`: the block step does not lower `re`, `softBlkS_keep`), with the bunt.  Track
K49: stated on the runs of the soft model (`callFqM MS`, `runLCS`), as the chain now is. -/
theorem copyH_softTail (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun) (b : Bell)
    (nb : NeedOrd) (goal : CGoalL CSet) (gs : GenSf (TreapMap mugF)) (region : List Nat) (sof : Bool) :
    ∀ subNed nexB gs2, SoftPre sof nb b (env.ring b) Option.none (env.sure b) goal region gs subNed nexB gs2 →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4 nexS (s5 : GenSf (TreapMap mugF)),
      callFqM MS (runLCS env snd msup (Nomm.n1 f)) (Nomm.n1 f) nexB.th region gs2 = some (nexF, s3) →
      pastL env.cod nexF (Nomm.n0 1) region s3.g = some (nexF', g4) →
      runLCS env snd msup (Nomm.n0 1) (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩ = some (nexS, s5) →
      CopyH s5.g.re nexS.laz nexF'.laz := by
  intro subNed nexB gs2 hpre nexF s3 nexF' g4 nexS s5 e3 e4 e5
  obtain ⟨g1, cb, gs1, e1, eb, e2⟩ := hpre
  obtain ⟨-, -, -, hmem⟩ := needOrdAllocRegs_spec nb gs.g g1 subNed e1
  obtain ⟨hre, hl⟩ := softArgS_spec e2
  have hsq : safeFolFol (Nomm.n1 f) = true := rfl
  simp only [callFqM, hsq, if_true] at e3
  have e3' : some ((⟨Lazy.ofSure Sure.bunt, nexB.th⟩ : NextL CSet), gs2) = some (nexF, s3) := e3
  cases e3'
  have hpb : (pastL env.cod (⟨Lazy.ofSure Sure.bunt, nexB.th⟩ : NextL CSet) (Nomm.n0 1) region :
      CM (TreapMap mugF) (NextL CSet)) = pure ⟨Lazy.ofSure Sure.bunt, nexB.th⟩ := by
    unfold pastL
    rw [if_pos ⟨rfl, small_empty, rfl⟩]
  rw [hpb] at e4
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have e5a : liftS (runLC env msup (Nomm.n0 1) _ region) (_ : GenSf (TreapMap mugF)) = some (nexS, s5) := e5
  obtain ⟨g5, e5', rfl⟩ := liftS_some e5a
  rw [runLC_n0] at e5'
  simp only [runL, simpleNextL, pure, StateT.pure, bind, StateT.bind, Option.bind_some, if_true,
    Option.some.injEq, Prod.mk.injEq] at e5'
  obtain ⟨rfl, rfl⟩ := e5'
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

/-- **A case that does not read `soft.gen`** (`CompRunAny`) **in the soft shape**: at any soft
map, where the model is the lift of `runL` (track K19; moved here from `CompRunSoftChain2.lean` by
K49, for the subject `[%0 1]` of the corpus's call). -/
theorem crxts_of_any {R : Nomm → CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x) {n : Nomm}
    {goal : CGoalL CSet} {region : List Nat} {gs : GenSf (TreapMap mugF)}
    (he : R n goal region gs = liftS (runL n goal region) gs) (h : CompRunAny ctx n goal region gs.g) :
    CompRunAtXTS R ctx X Y n goal region gs := by
  intro x mono sup hs hX
  refine ⟨x, hYr x, ?_⟩
  rw [h x mono sup, he]
  cases x
  simp only at hs
  subst hs
  cases e : runL n goal region gs.g <;> simp [liftS, e]

/-! ## The chain of the direct call at a soft map, over `p`, `q` and the memo key (track K49)

Until K49 the chain below was at `[%2 p q [~ b ~]]` with `q` skipped and the run of `p` a lifted
run that does not read `soft.gen`, which is the corpus's call `[%2 [%0 1] [%1 f] [~ b ~]]`.  It is
now over any `p`, any `q` and any memo key, IN PLACE: the two runs are functions `rp`, `rq` on the
soft state with their links as hypotheses (`LinkM MS`), the tail is `callTailM MS`
(`CompRunStCall.lean`), the block is `softBlkS` at the key, the rest is threaded by `YOkM MS X Y`.
The corpus's call is the instance `comp_run_n2_softTailR` (its statement is unchanged); the walk of
the class uses `comp_run_n2_softPart`, where the parts are `PartM MS`. -/

/-- **The tail of a direct call at the soft state** (`linkM_callTail` at `MS`, the statement
written out). -/
theorem linkS_callTail {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MS X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool)
    (rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (p q : Nomm) (hpn : PastAt ctx cd p)
    (region : List Nat) (x : GenRest) (gs : GenSf (TreapMap mugF)) (hx : x.soft = softMapNoun gs.soft)
    (I sup goalN : Noun) (nexA : NextL CSet) (V8 V7 V6 V5 V4 V3 V2 V1 PV : Noun) (hX : X x (A 1) sup)
    (hq : safeFolFol q = false →
      LinkM MS (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure Sure.bunt) nexA.th) region gs)
    (hp : ∀ nexF (s2 : GenSf (TreapMap mugF)) nexF' g3, callFqM MS rq q nexA.th region gs = some (nexF, s2) →
      pastL cd nexF p region s2.g = some (nexF', g3) →
      LinkM MS (fun _ => rp) ctx X Y p (CGoalL.next nexA.laz nexF'.th) region ⟨g3, s2.soft⟩)
    (hcp : ∀ nexF (s2 : GenSf (TreapMap mugF)) nexF' g3 nexS (s4 : GenSf (TreapMap mugF)),
      callFqM MS rq q nexA.th region gs = some (nexF, s2) →
      pastL cd nexF p region s2.g = some (nexF', g3) →
      rp (CGoalL.next nexA.laz nexF'.th) region ⟨g3, s2.soft⟩ = some (nexS, s4) →
      CopyH s4.g.re nexS.laz nexF'.laz) :
    ∃ x', Y x x' ∧ nock (crdS9 nexA.goal.toNoun V8 V7 V6 V5 V4 V3 V2 V1 PV
      (crSubj (A 1) (C (A 2) (C p.toNoun (C q.toNoun I))) goalN (listNoun A region) sup (compCore gs.g x ctx))) crDKr10
      = (callTailM MS cd rp rq p q nexA region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) :=
  linkM_callTail MS (fun s x (hp : x.soft = softMapNoun s.soft) => by cases x; simp only at hp; subst hp; rfl) hYk
    h7 hcode cd rp rq p q hpn region x gs hx (A 1) I sup goalN nexA V8 V7 V6 V5 V4 V3 V2 V1 PV hX hq hp hcp

/-- **Steps `7` to `14` of a direct call at `mono` `|`, on every goal and at ANY soft map**
(`crd_from7NT` in the soft shape; K27: the goal is a parameter and step `7` a hypothesis; K34:
`sof` is a parameter, it was `&`; K49: any `p`, `q`, any memo key, the runs on the soft state): the
block (`hblk`: `crd_blkS`), `call-blocks` an atom, `~(has by soft.gen) call-block` (`crn_hasS`: yes
after `+soft-new`, `softBlkS_has`; at a call that is not soft, and at a memo key, whatever the map
answers), `+soft-bond` (`comp_soft_bond`) where it is yes, then the tail (`linkS_callTail`) from
the rest whose `soft` is the noun of the map these steps leave. -/
theorem crd_from7NTS {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MS X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool)
    (rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (p q : Nomm)
    (hpn : PastAt ctx cd p) (region : List Nat) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (sur : NeedOrd) (V2 PV sup : Noun) (hX : X x (A 1) sup) (subNed : Need) (b : Bell) (rin key : Option Noun)
    (goal : CGoalL CSet) (sof : Bool) (SOF : Noun)
    (hblk : nock (crdS6mR SOF sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
        (crSubj (A 1) (crdN p q b (unitNoun id key)) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx))) crDKc7
      = (softBlkS sof b rin key subNed sur goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }))
    (hq : safeFolFol q = false → ∀ cb gs1 nexB gs2, softBlkS sof b rin key subNed sur goal gs = some (cb, gs1) →
      softArgS subNed cb region gs1 = some (nexB, gs2) →
      LinkM MS (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) region gs2)
    (hp : ∀ cb gs1 nexB gs2, softBlkS sof b rin key subNed sur goal gs = some (cb, gs1) →
      softArgS subNed cb region gs1 = some (nexB, gs2) →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4, callFqM MS rq q nexB.th region gs2 = some (nexF, s3) →
      pastL cd nexF p region s3.g = some (nexF', g4) →
      LinkM MS (fun _ => rp) ctx X Y p (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩)
    (hcp : ∀ cb gs1 nexB gs2, softBlkS sof b rin key subNed sur goal gs = some (cb, gs1) →
      softArgS subNed cb region gs1 = some (nexB, gs2) →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4 nexS (s5 : GenSf (TreapMap mugF)),
      callFqM MS rq q nexB.th region gs2 = some (nexF, s3) →
      pastL cd nexF p region s3.g = some (nexF', g4) →
      rp (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩ = some (nexS, s5) →
      CopyH s5.g.re nexS.laz nexF'.laz) :
    ∃ x', Y x x' ∧
      nock (crdS6mR SOF sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
        (crSubj (A 1) (crdN p q b (unitNoun id key)) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx)))
        crDKr7
      = (softBlkS sof b rin key subNed sur goal gs).bind fun c =>
          (softArgS subNed c.1 region c.2).bind fun r =>
            (callTailM MS cd rp rq p q r.1 region r.2).map fun t =>
              C t.1.goal.toNoun (genNoun t.2.g { x' with soft := softMapNoun t.2.soft }) := by
  have h15 := cr_ctx15 h7
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  cases eb0 : softBlkS sof b rin key subNed sur goal gs with
  | none =>
    rw [eb0] at hblk
    refine ⟨x, hYk.refl x, ?_⟩
    simp only [crSubj, compCore, crdS6mR, Option.map_none] at hblk ⊢
    generalize comp.door = Dr at hblk ⊢
    unfold crDKr7
    simp [nock_exec, hblk]
  | some r0 =>
    obtain ⟨cb, gs1⟩ := r0
    rw [eb0] at hblk
    simp only [Option.map_some] at hblk
    simp only [Option.bind_some]
    have hs := crn_hasS gs1.soft cb
    cases hh : (HoonMap.get gs1.soft cb).isSome with
    | false =>
      -- the block is not a key of `soft.gen` (a call that is not soft): the need is handed on
      rw [hh] at hs
      simp only [Bool.false_eq_true, if_false] at hs
      have ea := softArgS_hard (subNed := subNed) (region := region) hh
      obtain ⟨x', hy, ht'⟩ := linkS_callTail hYk h7 hcode cd rp rq p q hpn region { x with soft := softMapNoun gs1.soft }
        gs1 rfl (C (A 0) (C b.toNoun (unitNoun id key))) sup goal.toNoun (crdArg subNed cb) (C subNed.toNoun (A cb))
        (A cb) SOF sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
        (hYk.outX gs1 hX)
        (fun hs => hq hs cb gs1 _ gs1 eb0 ea) (hp cb gs1 _ gs1 eb0 ea) (hcp cb gs1 _ gs1 eb0 ea)
      refine ⟨x', hYk.trans (hYk.outY gs1 (hYk.refl x)) hy, ?_⟩
      rw [ea]
      simp only [Option.bind_some]
      rw [crd_arg_noun] at ht'
      simp only [crSubj, compCore, crdS9, crdS6mR] at hblk ht' ⊢
      generalize comp.door = Dr at hblk ht' ⊢
      unfold crDKr7 crDKr8 crDKc8 crDKr9 crDKc9
      simp [nock_exec, hblk, h15, hc, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, by_arm, by.arm_at, by.has.arm_at, has_arm,
        hs, ht']
    | true =>
    rw [hh] at hs
    simp only [if_true] at hs
    have ea := softArgS_soft (subNed := subNed) (region := region) hh
    rw [ea]
    have hsb := comp_soft_bond hc gs1 { x with soft := softMapNoun gs1.soft } rfl (crdArg subNed cb) region
    have hD2 := comp_sb_at
    have hU := sb_arm
    rw [crd_arg_noun] at hsb
    cases eb : softBond (crdArg subNed cb) region gs1 with
    | none =>
      rw [eb] at hsb
      refine ⟨x, hYk.refl x, ?_⟩
      simp only [crSubj, compCore, crdS6mR] at hblk hsb ⊢
      generalize comp.door = Dr at hblk hsb hD2 ⊢
      generalize sbArm = SA at hD2 hU
      obtain ⟨U, hU⟩ := hU (C Dr (C (genNoun gs1.g { x with soft := softMapNoun gs1.soft }) ctx))
      unfold crDKr7 crDKr8 crDKc8 crDKr9 crDKc9
      simp [nock_exec, hblk, h15, hc, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, by_arm, by.arm_at, by.has.arm_at, has_arm,
        hs, hD2, hU, hsb]
    | some r =>
      obtain ⟨nexB, gs2⟩ := r
      rw [eb] at hsb
      simp only [Option.map_some] at hsb
      have ea2 : softArgS subNed cb region gs1 = some (nexB, gs2) := ea.trans eb
      obtain ⟨x', hy, ht'⟩ := linkS_callTail hYk h7 hcode cd rp rq p q hpn region { x with soft := softMapNoun gs2.soft }
        gs2 rfl (C (A 0) (C b.toNoun (unitNoun id key))) sup goal.toNoun nexB (C subNed.toNoun (A cb))
        (A cb) SOF sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
        (hYk.outX gs2 hX)
        (fun hs => hq hs cb gs1 nexB gs2 eb0 ea2) (hp cb gs1 nexB gs2 eb0 ea2) (hcp cb gs1 nexB gs2 eb0 ea2)
      refine ⟨x', hYk.trans (hYk.outY gs2 (hYk.refl x)) hy, ?_⟩
      simp only [Option.bind_some]
      simp only [crSubj, compCore, crdS9, crdS6mR] at hblk hsb ht' ⊢
      generalize comp.door = Dr at hblk hsb hD2 ht' ⊢
      generalize sbArm = SA at hD2 hU
      obtain ⟨U, hU⟩ := hU (C Dr (C (genNoun gs1.g { x with soft := softMapNoun gs1.soft }) ctx))
      unfold crDKr7 crDKr8 crDKc8 crDKr9 crDKc9
      simp [nock_exec, hblk, h15, hc, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, by_arm, by.arm_at, by.has.arm_at, has_arm,
        hs, hD2, hU, hsb, ht']

/-- **A direct call at `mono` `|`, steps `0` to `14`, on every goal** (`crd_head6MTG` with the push
of `sof`, then `crd_from7NTS`).  K26: `+callee-need` may change the rest from `x` to `x0` (a miss
compiles the callee's SCC, `CallNounMTG` at the ring `rin`, K31); the steps after it run at `x0`.
K27: any goal, step `7` being `hblk`.  K49: any `p`, `q`, any memo key (`crd_head6MTG` took the key
already: step `2` reads it, `KeyNeed`). -/
theorem crd_callNTS {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MS X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool)
    (rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (msup : Option Nomm) (p q : Nomm) (hpn : PastAt ctx cd p) (b : Bell) (nb sur : NeedOrd)
    (gs : GenSf (TreapMap mugF)) (x x0 : GenRest) (rin key : Option Noun) (sof : Bool) (SOF : Noun)
    (hn : CallNounMTG msup ctx p q b nb sur.toNoun x x0 (A 1) SOF rin key) (PV : Noun) (goal : CGoalL CSet)
    (region : List Nat) (hX0 : X x0 (A 1) (unitNoun Nomm.toNoun msup))
    (hblk : ∀ subNed g1, needOrdAllocRegs nb gs.g = some (subNed, g1) →
      nock (crdS6mR SOF sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun nb.toNoun (unitNoun id rin) PV
        (crSubj (A 1) (crdN p q b (unitNoun id key)) goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup)
          (compCore g1 x0 ctx)))
        crDKc7
      = (softBlkS sof b rin key subNed sur goal ⟨g1, gs.soft⟩).map fun r =>
          C (A r.1) (genNoun r.2.g { x0 with soft := softMapNoun r.2.soft }))
    (hq : safeFolFol q = false → ∀ subNed nexB gs2, SoftPre sof nb b rin key sur goal region gs subNed nexB gs2 →
      LinkM MS (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) region gs2)
    (hp : ∀ subNed nexB gs2, SoftPre sof nb b rin key sur goal region gs subNed nexB gs2 →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4, callFqM MS rq q nexB.th region gs2 = some (nexF, s3) →
      pastL cd nexF p region s3.g = some (nexF', g4) →
      LinkM MS (fun _ => rp) ctx X Y p (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩)
    (hcp : ∀ subNed nexB gs2, SoftPre sof nb b rin key sur goal region gs subNed nexB gs2 →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4 nexS (s5 : GenSf (TreapMap mugF)),
      callFqM MS rq q nexB.th region gs2 = some (nexF, s3) →
      pastL cd nexF p region s3.g = some (nexF', g4) →
      rp (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩ = some (nexS, s5) →
      CopyH s5.g.re nexS.laz nexF'.laz) :
    ∃ x', Y x0 x' ∧
      nock (C PV (crSubj (A 1) (crdN p q b (unitNoun id key)) goal.toNoun (listNoun A region)
        (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx))) crDCall
      = (needOrdAllocRegs nb gs.g).bind fun r =>
          (softBlkS sof b rin key r.1 sur goal ⟨r.2, gs.soft⟩).bind fun c =>
            (softArgS r.1 c.1 region c.2).bind fun s =>
              (callTailM MS cd rp rq p q s.1 region s.2).map fun t =>
                C t.1.goal.toNoun (genNoun t.2.g { x' with soft := softMapNoun t.2.soft }) := by
  have h6 := crd_head6MTG h7 msup p q b nb sur.toNoun x x0 (A 1) SOF rin key hn PV goal.toNoun region gs.g
  rw [h6]
  cases e : needOrdAllocRegs nb gs.g with
  | none => exact ⟨x0, hYk.refl x0, rfl⟩
  | some r =>
    obtain ⟨subNed, g1⟩ := r
    obtain ⟨x', hy, hc⟩ := crd_from7NTS hYk h7 hcode cd rp rq p q hpn region ⟨g1, gs.soft⟩ x0 sur nb.toNoun PV
      (unitNoun Nomm.toNoun msup) hX0 subNed b rin key goal sof SOF (hblk subNed g1 e)
      (fun hs cb gs1 nB g2 h1 h2 => hq hs subNed nB g2 ⟨g1, cb, gs1, e, h1, h2⟩)
      (fun cb gs1 nB g2 h1 h2 => hp subNed nB g2 ⟨g1, cb, gs1, e, h1, h2⟩)
      (fun cb gs1 nB g2 h1 h2 => hcp subNed nB g2 ⟨g1, cb, gs1, e, h1, h2⟩)
    exact ⟨x', hy, by simpa only [Option.bind_some] using hc⟩

/-- **The model on a direct call that is not dropped** (K27: on every goal; K34: `sof` is the
model's own value; K49: any `p`, `q`, any runs `rp`, `rq`, any memo key, from `b-ned` by the key,
`memoNeed`): `needOrdAllocRegs`, the block (`softBlkS`: with `+soft-new` at `sof` `&`, where `sof`
is `|` at a key; `keyBlockS` at a key), the need of the callee (`softArgS`: `+soft-bond` at a soft
block), then the tail `callTailM MS`. -/
theorem callLS_soft_tailK (env : CallEnv) (rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (p q : Nomm) (b : Bell) (key : Option Noun) (sup : Option Nomm)
    (goal : CGoalL CSet) (region : List Nat) (bNed : NeedOrd) (hdr : crdDrop (env.pure b) goal = false)
    (hnb : memoNeed key (env.need b) = some bNed) (s : GenSf (TreapMap mugF)) :
    callLS env rp rq p q (some (b, key)) sup goal region s =
      (needOrdAllocRegs bNed s.g).bind fun r =>
        (softBlkS (key.isNone && env.sof (made p sup) p q b bNed) b (env.ring b) key r.1 (env.sure b) goal
          ⟨r.2, s.soft⟩).bind fun c =>
          (softArgS r.1 c.1 region c.2).bind fun t => callTailM MS env.cod rp rq p q t.1 region t.2 := by
  have hcall : callLS env rp rq p q (some (b, key)) sup goal region
      = (do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let cb ← softBlkS (key.isNone && env.sof (made p sup) p q b bNed) b (env.ring b) key subNed (env.sure b) goal
        let nexArg ← softArgS subNed cb region
        callTailM MS env.cod rp rq p q nexArg region : CMS (TreapMap mugF) (NextL CSet)) := by
    cases key with
    | none =>
      rw [memoNeed_none] at hnb
      cases goal with
      | next laz th =>
        simp only [crdDrop] at hdr
        simp only [callLS, hdr, hnb, Bool.false_eq_true, if_false]
        rfl
      | done =>
        simp only [callLS, hnb]
        rfl
      | pick z o =>
        simp only [callLS, hnb]
        rfl
    | some k =>
      cases goal with
      | next laz th =>
        simp only [crdDrop] at hdr
        simp only [callLS, hdr, hnb, Bool.false_eq_true, if_false]
        rfl
      | done =>
        simp only [callLS, hnb]
        rfl
      | pick z o =>
        simp only [callLS, hnb]
        rfl
  have stS : ∀ {α β : Type} (m : CMS (TreapMap mugF) α) (f : α → CMS (TreapMap mugF) β) (s : GenSf (TreapMap mugF)),
      (m >>= f) s = (m s).bind fun r => f r.1 r.2 := fun _ _ _ => rfl
  rw [hcall, stS]
  cases h1 : needOrdAllocRegs bNed s.g with
  | none => simp [liftS, h1]
  | some r =>
    obtain ⟨subNed, g1⟩ := r
    rw [show liftS (needOrdAllocRegs bNed) s = some (subNed, ⟨g1, s.soft⟩) from by simp [liftS, h1]]
    simp only [Option.bind_some]
    rw [stS]
    cases h2 : softBlkS (key.isNone && env.sof (made p sup) p q b bNed) b (env.ring b) key subNed (env.sure b) goal
        ⟨g1, s.soft⟩ with
    | none => rfl
    | some r2 =>
      obtain ⟨cb, gs1⟩ := r2
      simp only [Option.bind_some]
      rfl

/-- **The case `%2` on a direct call at `mono` `|`, on every goal where the call is not dropped, at
any `p`, `q` and any memo key** (track K49; README Gaps 19 (g); it was at `q` skipped by
`+safe-fol-fol`, the run of `p` a lifted run, no key): from a rest whose `soft` is the noun of the
model's map, the pill's `$` of `+run` is `callLS env rp rq` on `[2 p q [~ b key]]`
(`callLS_soft_tailK`), `+callee-need` taking the rest from `x` to `x0` (`CallNounMTG` at
`env.ring b` and the key), step `7` being `hblk`, the runs of `q` (unless skipped) and of `p`
linked from the states the steps before them leave (`SoftPre`).  It is stated on `callLS` with any
two runs, so it serves `runLCS` and `runLCS2`. -/
theorem comp_run_n2_softNT {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MS X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm)
    (rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (hpn : PastAt ctx env.cod p) (b : Bell) (key : Option Noun) (hcd : CodePure cod env b) (nb : NeedOrd)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hdr : crdDrop (env.pure b) goal = false)
    (hnb : memoNeed key (env.need b) = some nb)
    (x x0 : GenRest) (hX : X x (A 1) (unitNoun Nomm.toNoun msup)) (hy0 : Y x x0)
    (hn : CallNounMTG msup ctx p q b nb (env.sure b).toNoun x x0 (A 1)
      (loob (key.isNone && env.sof (made p msup) p q b nb)) (env.ring b) key)
    (hblk : ∀ subNed g1, needOrdAllocRegs nb gs.g = some (subNed, g1) →
      nock (crdS6mR (loob (key.isNone && env.sof (made p msup) p q b nb)) (env.sure b).toNoun
        (listNoun A (flattenNeed subNed)) subNed.toNoun nb.toNoun
        (unitNoun id (env.ring b)) (loob (env.pure b)) (crSubj (A 1) (crdN p q b (unitNoun id key)) goal.toNoun
          (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore g1 x0 ctx))) crDKc7
      = (softBlkS (key.isNone && env.sof (made p msup) p q b nb) b (env.ring b) key subNed (env.sure b) goal
          ⟨g1, gs.soft⟩).map fun r =>
          C (A r.1) (genNoun r.2.g { x0 with soft := softMapNoun r.2.soft }))
    (hq : safeFolFol q = false → ∀ subNed nexB gs2,
      SoftPre (key.isNone && env.sof (made p msup) p q b nb) nb b (env.ring b) key (env.sure b) goal region gs subNed
        nexB gs2 →
      LinkM MS (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) region gs2)
    (hp : ∀ subNed nexB gs2,
      SoftPre (key.isNone && env.sof (made p msup) p q b nb) nb b (env.ring b) key (env.sure b) goal region gs subNed
        nexB gs2 →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4, callFqM MS rq q nexB.th region gs2 = some (nexF, s3) →
      pastL env.cod nexF p region s3.g = some (nexF', g4) →
      LinkM MS (fun _ => rp) ctx X Y p (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩)
    (hcp : ∀ subNed nexB gs2,
      SoftPre (key.isNone && env.sof (made p msup) p q b nb) nb b (env.ring b) key (env.sure b) goal region gs subNed
        nexB gs2 →
      ∀ nexF (s3 : GenSf (TreapMap mugF)) nexF' g4 nexS (s5 : GenSf (TreapMap mugF)),
      callFqM MS rq q nexB.th region gs2 = some (nexF, s3) →
      pastL env.cod nexF p region s3.g = some (nexF', g4) →
      rp (CGoalL.next nexB.laz nexF'.th) region ⟨g4, s3.soft⟩ = some (nexS, s5) →
      CopyH s5.g.re nexS.laz nexF'.laz) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 p q (some (b, key))).toNoun goal.toNoun
        (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (callLS env rp rq p q (some (b, key)) msup goal region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  obtain ⟨V, hgot, hv⟩ := hcd
  obtain ⟨x', hy, hcall⟩ := crd_callNTS hYk h7 hcode env.cod rp rq msup p q hpn b nb (env.sure b) gs x x0 (env.ring b)
    key (key.isNone && env.sof (made p msup) p q b nb) _ hn (loob (env.pure b)) goal region (hYk.pres hX hy0) hblk
    hq hp hcp
  refine ⟨x', hYk.trans hy0 hy, ?_⟩
  rw [callLS_soft_tailK env rp rq p q b key msup goal region nb hdr hnb gs]
  have hpure := crd_pure hc hcode p.toNoun q.toNoun b.toNoun (unitNoun id key) V _ (A 1)
    goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) gs.g x hgot hv
  have ht0 := crd_test_all h7 (C (A 2) (C p.toNoun (C q.toNoun (C (A 0) (C b.toNoun (unitNoun id key))))))
    (A 1) (listNoun A region) (unitNoun Nomm.toNoun msup) (env.pure b) goal gs.g x
  have hl : loob false = A 1 := rfl
  rw [hdr] at ht0
  rw [hl] at ht0
  simp only [crdN] at hcall
  have hstep : nock (crSubj (A 1) (Nomm.n2 p q (some (b, key))).toNoun goal.toNoun
      (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = nock (C (loob (env.pure b)) (crSubj (A 1)
          (C (A 2) (C p.toNoun (C q.toNoun (C (A 0) (C b.toNoun (unitNoun id key))))))
        goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)))
        crDCall := by
    rw [crd_noun, cr_disp_n2, cr2_dir, crd_eq]
    unfold crDHead
    simp [nock_exec, hpure, ht0]
  rw [hstep, hcall]
  simp only [Option.map_bind, Function.comp_def]

/-- **The goals of the two parts of a direct call meet their invariants** (track K49): after the
registers, the block and the need of the callee (`SoftPre`), from a state with `drop` off, the goal
of `q` (`[%next bunt th]`) meets `GInv` and the need of the callee meets `LInv`
(`needOrdAllocRegs_spec`, `softBlkS_keep`, `softArg_inv`). -/
theorem softPre_inv {sof : Bool} {nb : NeedOrd} {b : Bell} {rin key : Option Noun} {sur : NeedOrd}
    {goal : CGoalL CSet} {region : List Nat} {gs : GenSf (TreapMap mugF)} {subNed : Need} {nexB : NextL CSet}
    {gs2 : GenSf (TreapMap mugF)} (hd : gs.g.drop = false)
    (h : SoftPre sof nb b rin key sur goal region gs subNed nexB gs2) :
    GInv gs2.g (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) ∧ LInv gs2.g.re gs2.g.bo nexB.laz := by
  obtain ⟨g1, cb, gs1, e1, eb, e2⟩ := h
  obtain ⟨⟨k, hk⟩, hre, hdist, hmem⟩ := needOrdAllocRegs_spec _ _ _ _ e1
  have K := softBlkS_keep eb
  have hd1 : g1.drop = gs.g.drop := by rw [hk]
  have hds : gs1.g.drop = false := K.2.2.trans (hd1.trans hd)
  have hp : LInv gs1.g.re gs1.g.bo (Lazy.ofSure (⟨subNed, HoonSet.empty⟩ : Sure CSet)) :=
    linv_need (fun r hr => Nat.lt_of_lt_of_le (hmem r hr).2 K.1) hdist
  obtain ⟨-, -, d1, j1, i1, -⟩ := softArg_inv hp hds e2
  exact ⟨⟨linv_bunt _ _, d1, j1⟩, i1⟩

/-- **A direct call at a soft map with its parts as `PartM MS`, side conditions discharged, on
every goal with the invariant where it is not dropped, at any `p`, `q` and any memo key** (track
K49; K47's 3.2 and K48's 3.1 in one statement): `comp_run_n2_softNT` with step `7` from `crd_blkS`
(at a key `crd_blk_keyS`), the links of the two runs from the parts at the goals `SoftPre` leaves
(`softPre_inv`, `tail_pgoal`), and `CopyH` from what the parts return (`tail_copyH`), as
`linkM_indKf` does for the indirect call.  `q` is asked only where it is run. -/
theorem comp_run_n2_softPart {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MS X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm)
    (rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (region : List Nat)
    (P : PartM MS rp ctx env.cod X Y p region) (Q : safeFolFol q = false → PartM MS rq ctx env.cod X Y q region)
    (b : Bell) (key : Option Noun) (hcd : CodePure cod env b) (nb : NeedOrd)
    (goal : CGoalL CSet) (gs : GenSf (TreapMap mugF))
    (hi : GInv gs.g goal) (hdr : crdDrop (env.pure b) goal = false)
    (hrin : RinOkN (env.ring b)) (hnb : memoNeed key (env.need b) = some nb)
    (x x0 : GenRest) (hX : X x (A 1) (unitNoun Nomm.toNoun msup)) (hy0 : Y x x0)
    (hx0 : x0.soft = softMapNoun gs.soft)
    (hn : CallNounMTG msup ctx p q b nb (env.sure b).toNoun x x0 (A 1)
      (loob (key.isNone && env.sof (made p msup) p q b nb)) (env.ring b) key) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 p q (some (b, key))).toNoun goal.toNoun
        (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (callLS env rp rq p q (some (b, key)) msup goal region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) := by
  have hd := ginv_drop hi
  have hQr : safeFolFol q = false → ∀ goal (s : GenSf (TreapMap mugF)) nex (s' : GenSf (TreapMap mugF)),
      GInv (MS.g s) goal → rq goal region s = some (nex, s') → GRes (MS.g s) goal (MS.g s') nex :=
    fun hs => (Q hs).res
  refine comp_run_n2_softNT hYk h7 hcode env msup p q rp rq P.past b key hcd nb goal region gs hdr hnb x x0 hX hy0 hn
    (fun subNed g1 e => crd_blkS h7 ⟨g1, gs.soft⟩ x0 hx0 (env.sure b) nb.toNoun _ subNed p q b (env.ring b) hrin key
      (cellKeyArgs_of hnb e) region _ goal (fun _ => ginv_noar hi e) _)
    (fun hs subNed nexB gs2 hpre => (Q hs).link _ gs2 (softPre_inv hd hpre).1)
    (fun subNed nexB gs2 hpre nexF s3 nexF' g4 e e3 => ?_)
    (fun subNed nexB gs2 hpre nexF s3 nexF' g4 nexS s5 e e3 e4 => ?_)
  · obtain ⟨iq, lp⟩ := softPre_inv hd hpre
    have R2 : GRes gs2.g (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) s3.g nexF := callFqM_res (M := MS) hQr iq e
    exact P.link _ ⟨g4, s3.soft⟩ (tail_pgoal iq lp R2 e3).1
  · obtain ⟨iq, lp⟩ := softPre_inv hd hpre
    have R2 : GRes gs2.g (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) s3.g nexF := callFqM_res (M := MS) hQr iq e
    have ap : (lregs nexB.laz ++ lregs (Lazy.ofSure (Sure.bunt : Sure CSet))).Nodup := by
      rw [lregs_bunt, List.append_nil]; exact lp.2.1
    have R1 : GRes g4 (CGoalL.next nexB.laz nexF'.th) s5.g nexS :=
      P.res _ ⟨g4, s3.soft⟩ _ _ (tail_pgoal iq lp R2 e3).1 e4
    exact (tail_copyH iq lp ap R2 e3 R1).1

/-- **The direct call of real code, soft or not, side conditions discharged, on every goal where it
is not dropped** (`[2 [0 1] [1 f] [~ b ~]]`; K27: the goal was `%done`; K34: `sof` is the model's
own value `env.sof ..`, it was `&`, so the call that is NOT soft is linked at ANY soft map, and a
nomm with a soft call beside direct calls is inside the class; EXECUTED, `tools/hoon/regsoft.txt`:
every one of the 1,535 direct calls of the 480 one-bell compiles of the registered corpus has this
form, 32 with `sof` `&`).  K26: the call's nouns are those of a need step
from the rest `x` to the rest `x0` that `+callee-need` returns (`Y x x0`, `soft` kept); on a hit
`x0 = x` and they are `callNounS_of_read` (`callNounMT_of_m`).  K31 (F7): the callee may be
REGISTERED: the nouns are `CallNounMTG` at the ring `env.ring b` (`RinAt`: its `call.cole` entry, no
hot driver), a ring noun (`RinOkN`); the block is `%jmf` / `%caf` and the entry of `+soft-new` holds
the ring.  The old statement (`env.ring b = none`, `CallNounMT`) is the instance through
`callNounMTG_of_mt`.  Track K49: the statement is unchanged; it is now the instance of
`comp_run_n2_softNT` at `[%0 1]`, `[%1 f]`, no key (`q` skipped, `[%0 1]` by `comp_run_n0_next`
from the lock walk `walkP_softArg`, `CopyH` by `copyH_softTail`, step `7` by `crd_blkS`), and it
asks the invariant of the goal only where the goal is not `%done`, which the chain under `%done`
of `CompRunSoftChain.lean` needs; `comp_run_n2_softTail` (the same conclusion with step `7`, the
lock walk and `CopyH` as hypotheses) is folded into it. -/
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
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) := by
  have hYk : YOkM MS (fun _ _ _ => True) Y :=
    ⟨hr, ht, fun _ _ => trivial, fun _ _ _ => rfl, fun _ hy => hsY _ hy, fun _ _ => trivial⟩
  have hmod : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup
      (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) goal region gs
      = callLS env (runLCS env snd msup (Nomm.n0 1)) (runLCS env snd msup (Nomm.n1 f)) (Nomm.n0 1) (Nomm.n1 f)
          (some (b, Option.none)) msup goal region gs := by
    simp only [runLCS]
  rw [hmod]
  exact comp_run_n2_softNT hYk h7 hcode env msup (Nomm.n0 1) (Nomm.n1 f) _ _ hpn b Option.none hcd nb goal region gs
    hdr hnb x x0 trivial hy0 hn
    (fun subNed g1 e => crd_blkS h7 ⟨g1, gs.soft⟩ x0 hx0 (env.sure b) nb.toNoun _ subNed _ _ b (env.ring b) hrin
      Option.none (fun _ _ h => by cases h) region _ goal
      (fun hg => ginv_noar (hinv (hg.resolve_right (by simp))) e) _)
    (fun h => Bool.noConfusion ((rfl : safeFolFol (Nomm.n1 f) = true).symm.trans h))
    (fun subNed nexB gs2 hpre nexF s3 nexF' g4 e3 e4 => by
      obtain ⟨g1, cb, gs1, -, -, e2⟩ := hpre
      exact crxts_of_any (R := fun _ => runLCS env snd msup (Nomm.n0 1)) (X := fun _ _ _ => True) (Y := Y) hr rfl
        (comp_run_n0_next h7 1 nexB.laz nexF'.th region g4 (walkP_softArg subNed cb e2)))
    (copyH_softTail env snd msup f b nb goal gs region _)

/-- **The DROPPED soft call** (track K31; K30's 7.2: `[2 [0 1] [1 f] [~ b ~]]` with a PURE callee
under `%next` with a none-equivalent need, lines 3966 to 3975).  The test of the drop stands before
the read of `rin` and before `sof`: nothing of the soft call runs (no `+callee-need`, no block, no
`+soft-new`), so only the code entry is asked.  The formula `[1 f]` is skipped by `+safe-fol-fol`
and the subject `[0 1]` returns its goal, so the run does not read `soft.gen`: the link is
`comp_run_n2_dropNTR` at the plain model `runLCM env false msup` at ANY rest (its `hq` is asked only
when the formula runs), and the soft model is the lift of the same tail (`callLS_tailK` at the
bunt need).  Track K50: AT ANY MEMO KEY (the test of the drop stands before the read of the key
too, in the Hoon and in the model; `comp_run_n2_dropNTR` is at any key).  EXECUTED first: `~+` around
a pure callee whose product is not used, at an empty and at a non-empty soft map (inputs `v5`, `v6`
of the track): the compiler drops the call and never compiles the callee, the model agrees. -/
theorem comp_run_n2_softDrop (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun)
    (hpn : PastAt ctx env.cod (Nomm.n0 1)) (b : Bell) (key : Option Noun) (hcd : CodePure cod env b)
    (laz : Lazy CSet) (th : Jmp) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hpu : env.pure b = true) (hne : Lazy.noneEquivalentL laz = true)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (x : GenRest) (hx : x.soft = softMapNoun gs.soft) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, key))).toNoun
        (CGoalL.next laz th).toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (runLCS (S := CSet) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, key)))
          (CGoalL.next laz th) region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) := by
  have hsq : safeFolFol (Nomm.n1 f) = true := rfl
  have hn0 : ∀ (goal : CGoalL CSet) (rg : List Nat),
      (runLCM env false msup (Nomm.n0 1) goal rg : CM (TreapMap mugF) (NextL CSet)) = runL (Nomm.n0 1) goal rg :=
    fun _ _ => rfl
  -- the model: the tail of the call at the bunt need, lifted
  have hmod : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup
      (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, key))) (CGoalL.next laz th) region gs
      = (crdTailMR (runLCM env false msup) env.cod (Nomm.n0 1) (Nomm.n1 f) ⟨Lazy.ofSure Sure.bunt, th⟩ region
          gs.g).map fun u => (u.1, (⟨u.2, gs.soft⟩ : GenSf (TreapMap mugF))) := by
    have h0 : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n0 1)
        = fun g r => liftS (runLCM env false msup (Nomm.n0 1) g r) := by
      funext g r; rfl
    have hc : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup
        (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, key))) (CGoalL.next laz th) region
        = callLS env (fun g r => liftS (runLCM env false msup (Nomm.n0 1) g r)) (runLCS env snd msup (Nomm.n1 f))
            (Nomm.n0 1) (Nomm.n1 f) (some (b, key)) msup (CGoalL.next laz th) region := by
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
    (R := runLCM env false msup) (Nomm.n0 1) (Nomm.n1 f) hpn b key hcd laz th region gs.g hpu hne x (A 1)
    (unitNoun Nomm.toNoun msup) (crd_model_dropN env msup (Nomm.n0 1) (Nomm.n1 f) b key laz th region hpu hne)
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
  rw [hrun, hmod, crd_model_dropN env msup (Nomm.n0 1) (Nomm.n1 f) b key laz th region hpu hne]
  simp only [Option.map_map, Function.comp_def, hx']

end Compiler
end Formalization
