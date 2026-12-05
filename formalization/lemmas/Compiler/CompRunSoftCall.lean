import lemmas.Compiler.CompRunSoftDefs
import lemmas.Compiler.CompRunTNCall
import lemmas.Compiler.CompRunTCallQ
import lemmas.Compiler.CompRunDirectRingN

/-! # The soft direct call in the pill: the blocks (README Gaps 19 (g), track K)

The soft branch of a direct call at `mono` `|` under `%done` with no key (lines 4004 to 4047):
the push of `sof` gives `&` (`A 0`), step `7` emits `[~ ~ (jump-op ~)]` and then runs
`+soft-new` (the `=?  gen  sof (soft-new ..)` of `crD7Ur1`), so the entry of the call's block is
in `soft.gen` when step `9` asks `~(has by soft.gen) call-block` (yes, `crn_hasS`) and runs
`+soft-bond`.

* `sn_arm`, `sb_arm`: the arms of `+soft-new` / `+soft-bond` build their gates;
* **`crn_hasS`**: `+has:by` of the noun of any soft map, at any block (K15; yes at a key just put);
* **`crd_blk_doneS`**: step `7` on `%done` with `sof` `&`: the `+emit` of `crd_blk_done`, then
  `+soft-new` (`comp_soft_new`) at the emitted block with `kin` `%tail` (`1`), the callee's ring
  (track K31: `rin`, any ring noun with no hot driver; the Hoon reads `rin` at line 3977, BEFORE
  the test `sof` of line 4001, and the soft branch hands it to `jump-op` / `call-op` and to
  `+soft-new`), the
  call's `sub-ned` and `b-sur`, `pro` and `out` `0`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- The arm of `+soft-new` builds its gate (sample the bunt). -/
theorem sn_arm (d : Noun) : ∃ U, nock d snArm = some (C snBat (C U d)) := by
  unfold snArm; generalize snBat = B; simp [nock_exec]

/-- The arm of `+soft-bond` builds its gate (sample the bunt). -/
theorem sb_arm (d : Noun) : ∃ U, nock d sbArm = some (C sbBat (C U d)) := by
  unfold sbArm; generalize sbBat = B; simp [nock_exec]

/-- **`+has:by` on the noun of any model soft map**, at any block: yes (`A 0`) exactly where the
map has the key (the old statement, "at the key just put", is the instance at `put sm o c`). -/
theorem crn_hasS (sm : TreapMap mugF SoftCall) (o : Nat) :
    nock (C by.has.battery (C (A o) (C by.battery (C (softMapNoun sm) layer2)))) by.has.battery
      = some (if (HoonMap.get sm o).isSome then A 0 else A 1) := by
  have hg := getF_hoonMap SoftCall.toNoun sm o
  rw [softMapNoun, has_gate layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ (A o) _ _ hg]
  cases HoonMap.get sm o <;> simp [unitNoun, loob]

/-- The entry `+soft-new` puts for a soft tail call at the block `o`, the callee's ring `rin`
(track K31: it was no ring). -/
abbrev softTailEntry (o : Nat) (b : Bell) (rin : Option Noun) (subNed : Need) (sur : NeedOrd) : SoftCall :=
  ⟨1, b, rin, subNed, sur, o, o, o, 0, 0, Option.none, []⟩

/-- The model's state after step `7` of a tail call (the block is `(jump-op ~)` of the ring:
`%jmp` without, `%jmf` with); the entry of `+soft-new` is put when the call is soft (`sof`, track
K34: it was `&` only). -/
abbrev softGs1 (sof : Bool) (gs : GenSf (TreapMap mugF)) (b : Bell) (rin : Option Noun) (subNed : Need)
    (sur : NeedOrd) : GenSf (TreapMap mugF) :=
  ⟨cfEmitG ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩ gs.g,
    if sof then HoonMap.put gs.soft gs.g.bo (softTailEntry gs.g.bo b rin subNed sur) else gs.soft⟩

/-- **The model of step `7` of a soft call** (`sof` `&`, no key, the callee's ring `rin`) **on
every goal** (track K27; K31: the ring is a parameter, it was none): the block of the call and
`+soft-new` at it, the text of `callLS`.  Under `%done` one block `[~ ~ (jump-op ~)]` (`%jmp b sub-v`
without a ring, `%jmf b sub-v u` with the ring `u`) and the entry of kind `%tail`; under another
goal `+simple-next`, `+kerf` (at a soft block of the goal's need it asks), the block
`[~ [(call-op ~ pro)]~ %hop ~ out]` (`%cal` / `%caf`) and the entry of kind `%call` with `pro` and
`out`.  The entry holds `rin`.  Track K34: `sof` is a parameter (the value of the test, lines 4001 to
4008; it was `&`): at `|` the same block and NO `+soft-new` (`=?  gen  sof`), which is the direct
call that is not soft at ANY soft map (`+kerf` still asks at a soft block of the goal's need).
Track K49: the memo key is a parameter (it was none): at `[~ k]` the step is the model's `keyBlockS`
under EVERY goal (a memo-keyed call is never a tail call and has no `sof`: lines 4035, 4002), which
is the keyed branch of `callLS`; `sof` and the ring are not read there. -/
noncomputable def softBlkS (sof : Bool) (b : Bell) (rin : Option Noun) (key : Option Noun) (subNed : Need)
    (sur : NeedOrd) (goal : CGoalL CSet) : CMS (TreapMap mugF) Nat :=
  match key with
  | some k => keyBlockS b k (flattenNeed subNed) goal
  | Option.none =>
    match goal with
    | CGoalL.done => do
        let o ← liftS (emit ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩)
        if sof then softNew o 1 b rin subNed sur 0 0
        pure o
    | g => do
        let nex ← liftS (simpleNextL g)
        let (out, pro) ← kerfS nex
        let o ← liftS (emit ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro],
          Termin.hop (jmp0 out)⟩)
        if sof then softNew o 0 b rin subNed sur pro out
        pure o

/-- **The need of the callee after the block** (`nex-arg`, lines 4076 to 4079; the text of `callLS`):
bound at a block before the call (`+soft-bond`) when the block of the call is a key of `soft.gen`,
handed on as it is otherwise.  After a soft call's block it is `+soft-bond` (`softBlkS_has`). -/
noncomputable def softArgS (subNed : Need) (cb : Nat) (region : List Nat) : CMS (TreapMap mugF) (NextL CSet) :=
  withSoft fun sf => if sf cb then softBond (crdArg subNed cb) region else pure (crdArg subNed cb)

theorem softArgS_soft {subNed : Need} {cb : Nat} {region : List Nat} {gs : GenSf (TreapMap mugF)}
    (h : (HoonMap.get gs.soft cb).isSome = true) :
    softArgS subNed cb region gs = softBond (crdArg subNed cb) region gs := by
  simp only [softArgS, withSoft, GenSf.isSoft, h, if_true]

theorem softArgS_hard {subNed : Need} {cb : Nat} {region : List Nat} {gs : GenSf (TreapMap mugF)}
    (h : (HoonMap.get gs.soft cb).isSome = false) :
    softArgS subNed cb region gs = some (crdArg subNed cb, gs) := by
  simp only [softArgS, withSoft, GenSf.isSoft, h, Bool.false_eq_true, if_false]
  rfl

/-- Under `%done` the block step is one `+emit` and the entry of kind `%tail`. -/
theorem softBlkS_done (sof : Bool) (b : Bell) (rin : Option Noun) (subNed : Need) (sur : NeedOrd)
    (gs : GenSf (TreapMap mugF)) :
    softBlkS sof b rin Option.none subNed sur CGoalL.done gs = some (gs.g.bo, softGs1 sof gs b rin subNed sur) := by
  cases sof <;> simp [softBlkS, liftS, cf_emit_g, softNew, bind, StateT.bind, pure, StateT.pure]

/-- **The block the step of a soft call returns is soft**: `+soft-new` has just put its entry. -/
theorem softBlkS_has {b : Bell} {rin : Option Noun} {subNed : Need} {sur : NeedOrd} {goal : CGoalL CSet}
    {gs gs1 : GenSf (TreapMap mugF)}
    {cb : Nat} (h : softBlkS true b rin Option.none subNed sur goal gs = some (cb, gs1)) :
    (HoonMap.get gs1.soft cb).isSome = true := by
  have stb : ∀ {α β : Type} {m : CMS (TreapMap mugF) α} {f : α → CMS (TreapMap mugF) β} {s : GenSf (TreapMap mugF)}
      {r : β × GenSf (TreapMap mugF)}, (m >>= f) s = some r → ∃ a s', m s = some (a, s') ∧ f a s' = some r := by
    intro α β m f s r h
    obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨a, s', h1, h2⟩
  have fin : ∀ (o kin pro out : Nat) (s : GenSf (TreapMap mugF)),
      ((if (true : Bool) then softNew o kin b rin subNed sur pro out else pure PUnit.unit) >>= fun _ =>
        (pure o : CMS (TreapMap mugF) Nat)) s
        = some (cb, gs1) → (HoonMap.get gs1.soft cb).isSome = true := by
    intro o kin pro out s h
    simp [softNew, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [HoonMap.get_put]
  have next : ∀ g : CGoalL CSet, (do
      let nex ← liftS (simpleNextL g)
      let (out, pro) ← kerfS nex
      let o ← liftS (emit ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩)
      if (true : Bool) then softNew o 0 b rin subNed sur pro out
      pure o : CMS (TreapMap mugF) Nat) gs = some (cb, gs1) → (HoonMap.get gs1.soft cb).isSome = true := by
    intro g h
    obtain ⟨nex, s1, -, h⟩ := stb h
    obtain ⟨⟨out, pro⟩, s2, -, h⟩ := stb h
    obtain ⟨o, s3, -, h⟩ := stb h
    exact fin _ _ _ _ _ h
  cases goal with
  | done =>
    rw [softBlkS_done] at h
    cases h
    simp [HoonMap.get_put]
  | next laz th => exact next _ h
  | pick z o => exact next _ h

/-- **Step `7` on `%done` with `sof` `&`**, through the callee's ring `rin` (track K31; a ring
noun, `RinOkN`): one `+emit` of `[~ ~ (jump-op ~)]` (`[%jmf b sub-v u]` for `rin = [~ u]`), then
`+soft-new` with `rin` at the emitted block `o = g.bo` (the model's `emit` then
`softNew o 1 b rin sub-ned b-sur 0 0`). -/
theorem crd_blk_doneS (hc : CompIn ctx) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (hx : x.soft = softMapNoun gs.soft) (sur : NeedOrd) (V2 PV : Noun) (subNed : Need) (p q : Nomm) (b : Bell)
    (rin : Option Noun) (hrin : RinOkN rin) (region : List Nat) (sup : Noun) (sof : Bool) :
    nock (crdS6mR (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
      (crSubj (A 1) (crdN p q b) (CGoalL.done : CGoalL CSet).toNoun (listNoun A region) sup (compCore gs.g x ctx)))
      crDKc7
      = (softBlkS sof b rin Option.none subNed sur CGoalL.done gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) := by
  rw [softBlkS_done]
  cases sof with
  | false =>
    -- track K34: `sof` `|`: the `+emit` alone (`crd_blk_doneR`), `soft.gen` kept
    have hxx : ({ x with soft := softMapNoun gs.soft } : GenRest) = x := by
      obtain ⟨c', s', f'⟩ := x
      simp only at hx ⊢
      rw [hx]
    have h := crd_blk_doneR hc x sur.toNoun V2 PV subNed p q b rin hrin region sup gs.g
    rw [show loob false = A 1 from rfl, h]
    simp only [crdBlockMR, cf_emit_g, Option.map_some, softGs1, Bool.false_eq_true, if_false, hxx]
  | true =>
  rw [show loob true = A 0 from rfl]
  show _ = some (C (A gs.g.bo) (genNoun (cfEmitG ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩ gs.g)
    { x with soft := softMapNoun (HoonMap.put gs.soft gs.g.bo (softTailEntry gs.g.bo b rin subNed sur)) }))
  have he := cf_emit (x := x) hc gs.g ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩
  have hD := comp_emit_at
  have hsn := comp_soft_new hc ⟨cfEmitG ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩ gs.g, gs.soft⟩ x hx
    gs.g.bo 1 b rin subNed sur 0 0 (A 0x6c696174) b.toNoun (unitNoun id rin) subNed.toNoun sur.toNoun Option.none
    (by cases rin <;> rfl)
  simp only [softNew, Option.map_some] at hsn
  have hD2 := comp_sn_at
  obtain ⟨U, hU⟩ := sn_arm (C comp.door (C (genNoun
    (cfEmitG ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩ gs.g) x) ctx))
  -- the two ops of `jump-op`: `%jmp` without a ring, `%jmf` with the ring noun
  rcases rin with _ | u
  all_goals
    first
      | (have hu : (ringOfNoun u).toNoun = u := hrin
         simp only [jumpOpR, Blob.toNoun, listNoun, Termin.toNoun, Tag.jmf, hu] at he)
      | simp only [jumpOpR, Blob.toNoun, listNoun, Termin.toNoun, Tag.jmp] at he
    simp only [crSubj, compCore, snSample, auxNoun, crdS6mR, jumpOpR, unitNoun, id] at he hsn hU ⊢
    generalize comp.door = Dr at he hD hsn hD2 hU ⊢
    generalize snArm = SA at hD2 hU
    unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7D crD7Ur0 crD7Uc0 crD7Ur1
    simp [nock_exec, CGoalL.toNoun, hD, comp_emit_arm, he, hD2, hU, hsn]

/-- **The model's steps of a direct call before its tail**, from the state `gs`: the registers of
the callee's need, the block (`softBlkS`: with `+soft-new` when the call is soft; `keyBlockS` at a
memo key, track K49), and the need of the callee, bound by `+soft-bond` at a soft block
(`softArgS`). -/
abbrev SoftPre (sof : Bool) (nb : NeedOrd) (b : Bell) (rin : Option Noun) (key : Option Noun) (sur : NeedOrd)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF)) (subNed : Need) (nexB : NextL CSet)
    (gs2 : GenSf (TreapMap mugF)) : Prop :=
  ∃ g1 cb gs1, needOrdAllocRegs nb gs.g = some (subNed, g1) ∧
    softBlkS sof b rin key subNed sur goal ⟨g1, gs.soft⟩ = some (cb, gs1) ∧
    softArgS subNed cb region gs1 = some (nexB, gs2)

/-- The tail of a call whose formula is skipped (`safe-fol-fol`) and whose subject runs as a lifted
`R`, in the soft monad, is the lift of `crdTailMR R`. -/
theorem callLS_tailK (cod : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (p q : Nomm) (hsq : safeFolFol q = true)
    (nexArg : NextL CSet) (region : List Nat) (s : GenSf (TreapMap mugF)) :
    (do
      let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS (TreapMap mugF) (NextL CSet))
      let nexFol ← liftS (pastL cod nexFol p region)
      let nexSub ← liftS (R p (CGoalL.next nexArg.laz nexFol.th) region)
      liftS (copyL nexSub nexFol.laz) : CMS (TreapMap mugF) (NextL CSet)) s
      = (crdTailMR R cod p q nexArg region s.g).map fun u => (u.1, (⟨u.2, s.soft⟩ : GenSf (TreapMap mugF))) := by
  unfold crdTailMR crdFqR
  cases h3 : pastL cod (⟨Lazy.ofSure Sure.bunt, nexArg.th⟩ : NextL CSet) p region s.g with
  | none => simp [bind, StateT.bind, liftS, hsq, pure, StateT.pure, h3]
  | some r3 =>
    obtain ⟨nexF, g3⟩ := r3
    cases h4 : R p (CGoalL.next nexArg.laz nexF.th) region g3 with
    | none => simp [bind, StateT.bind, liftS, hsq, pure, StateT.pure, h3, h4]
    | some r4 =>
      obtain ⟨nexS, g4⟩ := r4
      cases h5 : copyL nexS nexF.laz g4 with
      | none => simp [bind, StateT.bind, liftS, hsq, pure, StateT.pure, h3, h4, h5]
      | some r5 => simp [bind, StateT.bind, liftS, hsq, pure, StateT.pure, h3, h4, h5]

theorem runLC_n0 (env : CallEnv) (sup : Option Nomm) (ax : Nat) (goal : CGoalL CSet) (region : List Nat) :
    (runLC env sup (Nomm.n0 ax) goal region : CM (TreapMap mugF) (NextL CSet)) = runL (Nomm.n0 ax) goal region := rfl

end Compiler
end Formalization
