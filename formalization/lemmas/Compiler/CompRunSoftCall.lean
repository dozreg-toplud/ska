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
call that is not soft at ANY soft map (`+kerf` still asks at a soft block of the goal's need). -/
noncomputable def softBlkS (sof : Bool) (b : Bell) (rin : Option Noun) (subNed : Need) (sur : NeedOrd) :
    CGoalL CSet → CMS (TreapMap mugF) Nat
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
    softBlkS sof b rin subNed sur CGoalL.done gs = some (gs.g.bo, softGs1 sof gs b rin subNed sur) := by
  cases sof <;> simp [softBlkS, liftS, cf_emit_g, softNew, bind, StateT.bind, pure, StateT.pure]

/-- **The block the step of a soft call returns is soft**: `+soft-new` has just put its entry. -/
theorem softBlkS_has {b : Bell} {rin : Option Noun} {subNed : Need} {sur : NeedOrd} {goal : CGoalL CSet}
    {gs gs1 : GenSf (TreapMap mugF)}
    {cb : Nat} (h : softBlkS true b rin subNed sur goal gs = some (cb, gs1)) : (HoonMap.get gs1.soft cb).isSome = true := by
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
      = (softBlkS sof b rin subNed sur CGoalL.done gs).map fun r =>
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

/-- **The model's steps of a direct call with no key before its tail**, from the state `gs`: the
registers of the callee's need, the block, with `+soft-new` when the call is soft (`softBlkS sof`),
and the need of the callee, bound by `+soft-bond` at a soft block (`softArgS`). -/
abbrev SoftPre (sof : Bool) (nb : NeedOrd) (b : Bell) (rin : Option Noun) (sur : NeedOrd) (goal : CGoalL CSet)
    (region : List Nat) (gs : GenSf (TreapMap mugF)) (subNed : Need) (nexB : NextL CSet)
    (gs2 : GenSf (TreapMap mugF)) : Prop :=
  ∃ g1 cb gs1, needOrdAllocRegs nb gs.g = some (subNed, g1) ∧
    softBlkS sof b rin subNed sur goal ⟨g1, gs.soft⟩ = some (cb, gs1) ∧
    softArgS subNed cb region gs1 = some (nexB, gs2)

/-- **Steps `7` to `14` of a direct call with no key at `mono` `|`, on every goal and at ANY soft
map** (`crd_from7NT` in the soft shape; K27: the goal is a parameter and step `7` a hypothesis; K34:
`sof` is a parameter, it was `&`): the block, with `+soft-new` when the call is soft (`hblk`:
`crd_blkS`), `call-blocks` an atom, `~(has by soft.gen) call-block` (`crn_hasS`: yes after
`+soft-new`, `softBlkS_has`; at a call that is not soft whatever the map answers), `+soft-bond`
(`comp_soft_bond`) where it is yes, then the tail (`crd_ctailRTQ`) from the rest whose `soft` is
the noun of the map these steps leave. -/
theorem crd_from7NTS (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (cd : Bell → Option Bool) (p q : Nomm)
    (hpn : PastAt ctx cd p) (region : List Nat) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (sur : NeedOrd) (V2 PV sup : Noun) (subNed : Need) (b : Bell) (rin : Option Noun) (goal : CGoalL CSet)
    (sof : Bool)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (hblk : nock (crdS6mR (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
        (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx))) crDKc7
      = (softBlkS sof b rin subNed sur goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }))
    (hq : safeFolFol q = false → ∀ cb gs1 nexB gs2, softBlkS sof b rin subNed sur goal gs = some (cb, gs1) →
      softArgS subNed cb region gs1 = some (nexB, gs2) →
      RunAtRT R ctx Y { x with soft := softMapNoun gs2.soft } (A 1) sup q
        (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) region gs2.g)
    (hp : ∀ cb gs1 nexB gs2, softBlkS sof b rin subNed sur goal gs = some (cb, gs1) →
      softArgS subNed cb region gs1 = some (nexB, gs2) →
      ∀ x1, Y { x with soft := softMapNoun gs2.soft } x1 → ∀ nexF g2 nexF' g3,
      crdFqR R q nexB.th region gs2.g = some (nexF, g2) → pastL cd nexF p region g2 = some (nexF', g3) →
      RunAtRT R ctx Y x1 (A 1) sup p (CGoalL.next nexB.laz nexF'.th) region g3)
    (hcp : ∀ cb gs1 nexB gs2, softBlkS sof b rin subNed sur goal gs = some (cb, gs1) →
      softArgS subNed cb region gs1 = some (nexB, gs2) →
      ∀ nexF g2 nexF' g3 nexS g4, crdFqR R q nexB.th region gs2.g = some (nexF, g2) →
      pastL cd nexF p region g2 = some (nexF', g3) →
      R p (CGoalL.next nexB.laz nexF'.th) region g3 = some (nexS, g4) → CopyH g4.re nexS.laz nexF'.laz) :
    ∃ x', (∀ cb gs1 nexB gs2, softBlkS sof b rin subNed sur goal gs = some (cb, gs1) →
        softArgS subNed cb region gs1 = some (nexB, gs2) →
        Y { x with soft := softMapNoun gs2.soft } x') ∧
      nock (crdS6mR (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
        (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx)))
        crDKr7
      = (softBlkS sof b rin subNed sur goal gs).bind fun c =>
          (softArgS subNed c.1 region c.2).bind fun r =>
            (crdTailMR R cd p q r.1 region r.2.g).map fun t => C t.1.goal.toNoun (genNoun t.2 x') := by
  have h15 := cr_ctx15 h7
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  cases eb0 : softBlkS sof b rin subNed sur goal gs with
  | none =>
    rw [eb0] at hblk
    refine ⟨x, (fun _ _ _ _ h => by cases h), ?_⟩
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
      obtain ⟨x', hy, ht'⟩ := crd_ctailRTQ h7 hcode R cd p q hpn region { x with soft := softMapNoun gs1.soft } (A 1)
        (C (A 0) (C b.toNoun (A 0))) sup goal.toNoun (crdArg subNed cb) (C subNed.toNoun (A cb))
        (A cb) (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV gs1.g hr ht
        (fun hs => hq hs cb gs1 _ gs1 eb0 ea) (hp cb gs1 _ gs1 eb0 ea) (hcp cb gs1 _ gs1 eb0 ea)
      refine ⟨x', (fun _ _ n' g' h h2 => by cases h; rw [ea] at h2; cases h2; exact hy), ?_⟩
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
      refine ⟨x, (fun _ _ _ _ h h2 => by cases h; rw [ea, eb] at h2; cases h2), ?_⟩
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
      obtain ⟨x', hy, ht'⟩ := crd_ctailRTQ h7 hcode R cd p q hpn region { x with soft := softMapNoun gs2.soft } (A 1)
        (C (A 0) (C b.toNoun (A 0))) sup goal.toNoun nexB (C subNed.toNoun (A cb))
        (A cb) (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV gs2.g hr ht
        (fun hs => hq hs cb gs1 nexB gs2 eb0 ea2) (hp cb gs1 nexB gs2 eb0 ea2) (hcp cb gs1 nexB gs2 eb0 ea2)
      refine ⟨x', (fun _ _ n' g' h h2 => by cases h; rw [ea2] at h2; cases h2; exact hy), ?_⟩
      simp only [Option.bind_some]
      simp only [crSubj, compCore, crdS9, crdS6mR] at hblk hsb ht' ⊢
      generalize comp.door = Dr at hblk hsb hD2 ht' ⊢
      generalize sbArm = SA at hD2 hU
      obtain ⟨U, hU⟩ := hU (C Dr (C (genNoun gs1.g { x with soft := softMapNoun gs1.soft }) ctx))
      unfold crDKr7 crDKr8 crDKc8 crDKr9 crDKc9
      simp [nock_exec, hblk, h15, hc, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, by_arm, by.arm_at, by.has.arm_at, has_arm,
        hs, hD2, hU, hsb, ht']

/-- **A soft call at `mono` `|`, steps `0` to `14`, on every goal** (`crd_head6MTG` with the push of
`sof` giving `&`, then `crd_from7NTS`).  K26: `+callee-need` may change the rest from `x` to `x0` (a
miss compiles the callee's SCC, `CallNounMTG` at the ring `rin`, K31); the steps after it run at `x0`, whose `soft` is still
the noun of the model's map.  K27: any goal, step `7` being `hblk`. -/
theorem crd_callNTS (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (cd : Bell → Option Bool)
    (msup : Option Nomm) (p q : Nomm) (hpn : PastAt ctx cd p) (b : Bell) (nb sur : NeedOrd)
    (gs : GenSf (TreapMap mugF)) (x x0 : GenRest) (rin : Option Noun) (sof : Bool)
    (hn : CallNounMTG msup ctx p q b nb sur.toNoun x x0 (A 1) (loob sof) rin) (PV : Noun) (goal : CGoalL CSet)
    (region : List Nat)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (hblk : ∀ subNed g1, needOrdAllocRegs nb gs.g = some (subNed, g1) →
      nock (crdS6mR (loob sof) sur.toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun nb.toNoun (unitNoun id rin) PV
        (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore g1 x0 ctx)))
        crDKc7
      = (softBlkS sof b rin subNed sur goal ⟨g1, gs.soft⟩).map fun r =>
          C (A r.1) (genNoun r.2.g { x0 with soft := softMapNoun r.2.soft }))
    (hq : safeFolFol q = false → ∀ subNed nexB gs2, SoftPre sof nb b rin sur goal region gs subNed nexB gs2 →
      RunAtRT R ctx Y { x0 with soft := softMapNoun gs2.soft } (A 1) (unitNoun Nomm.toNoun msup) q
        (CGoalL.next (Lazy.ofSure Sure.bunt) nexB.th) region gs2.g)
    (hp : ∀ subNed nexB gs2, SoftPre sof nb b rin sur goal region gs subNed nexB gs2 →
      ∀ x1, Y { x0 with soft := softMapNoun gs2.soft } x1 → ∀ nexF g2 nexF' g3,
      crdFqR R q nexB.th region gs2.g = some (nexF, g2) → pastL cd nexF p region g2 = some (nexF', g3) →
      RunAtRT R ctx Y x1 (A 1) (unitNoun Nomm.toNoun msup) p (CGoalL.next nexB.laz nexF'.th) region g3)
    (hcp : ∀ subNed nexB gs2, SoftPre sof nb b rin sur goal region gs subNed nexB gs2 →
      ∀ nexF g2 nexF' g3 nexS g4, crdFqR R q nexB.th region gs2.g = some (nexF, g2) →
      pastL cd nexF p region g2 = some (nexF', g3) →
      R p (CGoalL.next nexB.laz nexF'.th) region g3 = some (nexS, g4) → CopyH g4.re nexS.laz nexF'.laz) :
    ∃ x', (∀ subNed nexB gs2, SoftPre sof nb b rin sur goal region gs subNed nexB gs2 →
        Y { x0 with soft := softMapNoun gs2.soft } x') ∧
      nock (C PV (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region)
        (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx))) crDCall
      = (needOrdAllocRegs nb gs.g).bind fun r =>
          (softBlkS sof b rin r.1 sur goal ⟨r.2, gs.soft⟩).bind fun c =>
            (softArgS r.1 c.1 region c.2).bind fun s =>
              (crdTailMR R cd p q s.1 region s.2.g).map fun t => C t.1.goal.toNoun (genNoun t.2 x') := by
  have h6 := crd_head6MTG h7 msup p q b nb sur.toNoun x x0 (A 1) (loob sof) rin Option.none hn PV goal.toNoun region gs.g
  rw [show unitNoun (id : Noun → Noun) Option.none = A 0 from rfl] at h6
  rw [h6]
  cases e : needOrdAllocRegs nb gs.g with
  | none => exact ⟨x0, (fun _ _ _ h => by obtain ⟨_, _, _, h, _⟩ := h; rw [e] at h; cases h), rfl⟩
  | some r =>
    obtain ⟨subNed, g1⟩ := r
    obtain ⟨x', hy, hc⟩ := crd_from7NTS h7 hcode R cd p q hpn region ⟨g1, gs.soft⟩ x0 sur nb.toNoun PV
      (unitNoun Nomm.toNoun msup) subNed b rin goal sof hr ht (hblk subNed g1 e)
      (fun hs cb gs1 nB g2 h1 h2 => hq hs subNed nB g2 ⟨g1, cb, gs1, e, h1, h2⟩)
      (fun cb gs1 nB g2 h1 h2 => hp subNed nB g2 ⟨g1, cb, gs1, e, h1, h2⟩)
      (fun cb gs1 nB g2 h1 h2 => hcp subNed nB g2 ⟨g1, cb, gs1, e, h1, h2⟩)
    refine ⟨x', (fun s' nB g2 h => by
      obtain ⟨g1', cb, gs1, h, h1, h2⟩ := h
      rw [e] at h
      cases h
      exact hy cb gs1 nB g2 h1 h2), ?_⟩
    simpa only [Option.bind_some] using hc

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

/-- **The model on a direct call with no key whose formula is skipped** (`safe-fol-fol`) and whose
subject runs as a lifted `R` (no read of `soft.gen`), **on every goal where the call is not dropped**
(K27), **soft or not** (K34: `sof` is the model's own value, it was `&`): `needOrdAllocRegs`, the
block, with `+soft-new` at `sof` `&` (`softBlkS`), the need of the callee (`softArgS`: `+soft-bond`
at a soft block), then `crdTailMR R` with the soft map kept. -/
theorem callLS_soft_tailK (env : CallEnv) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (p q : Nomm) (b : Bell) (sup : Option Nomm)
    (goal : CGoalL CSet) (region : List Nat) (bNed : NeedOrd) (hdr : crdDrop (env.pure b) goal = false)
    (hnb : env.need b = some bNed) (hsq : safeFolFol q = true) (s : GenSf (TreapMap mugF)) :
    callLS env (fun g r => liftS (R p g r)) rq p q (some (b, Option.none)) sup goal region s =
      (needOrdAllocRegs bNed s.g).bind fun r =>
        (softBlkS (env.sof (made p sup) p q b bNed) b (env.ring b) r.1 (env.sure b) goal ⟨r.2, s.soft⟩).bind fun c =>
          (softArgS r.1 c.1 region c.2).bind fun t =>
            (crdTailMR R env.cod p q t.1 region t.2.g).map fun u => (u.1, (⟨u.2, t.2.soft⟩ : GenSf (TreapMap mugF))) := by
  have hcall : callLS env (fun g r => liftS (R p g r)) rq p q (some (b, Option.none)) sup goal region
      = (do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let cb ← softBlkS (env.sof (made p sup) p q b bNed) b (env.ring b) subNed (env.sure b) goal
        let nexArg ← softArgS subNed cb region
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS (TreapMap mugF) (NextL CSet))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← liftS (R p (CGoalL.next nexArg.laz nexFol.th) region)
        liftS (copyL nexSub nexFol.laz) : CMS (TreapMap mugF) (NextL CSet)) := by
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
    cases h2 : softBlkS (env.sof (made p sup) p q b bNed) b (env.ring b) subNed (env.sure b) goal ⟨g1, s.soft⟩ with
    | none => rfl
    | some r2 =>
      obtain ⟨cb, gs1⟩ := r2
      simp only [Option.bind_some]
      rw [stS]
      cases h3 : softArgS subNed cb region gs1 with
      | none => rfl
      | some r3 =>
        obtain ⟨nexB, gs2⟩ := r3
        simp only [Option.bind_some]
        exact callLS_tailK env.cod R rq p q hsq nexB region gs2

/-- **The case `%2` on a soft call at `mono` `|`, on every goal where the call is not dropped**
(README Gaps 19 (g), the corpus shape: `safe-fol-fol` holds of the formula `q`, the run of the
subject `p` is a lifted `R` that does not read `soft.gen`): from a rest whose `soft` is the noun of
the model's map, the pill's `$` of `+run` is `runLCS env snd msup` on `[2 p q [~ b ~]]`
(`callLS_soft_tailK`), `+callee-need` taking the rest from `x` to `x0` (`CallNounMTG` at `env.ring b`, `Y x x0`,
`soft` kept), step `7` being `hblk`, the run of `p` threading the rest at `Y` with `soft` kept (the
run of `q` is skipped), the rest returned related to `x` by `Y` (blind to `soft`).  K27: the goal is
a parameter (it was `%done`). -/
theorem comp_run_n2_softNT (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (p q : Nomm)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (hrp : ∀ goal region, runLCS (S := CSet) (Map := TreapMap mugF) env snd msup p goal region
      = liftS (R p goal region))
    (hsq : safeFolFol q = true) (hpn : PastAt ctx env.cod p) (b : Bell) (hcd : CodePure cod env b) (nb : NeedOrd)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hdr : crdDrop (env.pure b) goal = false)
    (hnb : env.need b = some nb)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (hsY : ∀ {x y : GenRest} (s : Noun), Y x y → Y x { y with soft := s })
    (x x0 : GenRest) (hy0 : Y x x0) (hx0 : x0.soft = softMapNoun gs.soft)
    (hn : CallNounMTG msup ctx p q b nb (env.sure b).toNoun x x0 (A 1) (loob (env.sof (made p msup) p q b nb)) (env.ring b))
    (hblk : ∀ subNed g1, needOrdAllocRegs nb gs.g = some (subNed, g1) →
      nock (crdS6mR (loob (env.sof (made p msup) p q b nb)) (env.sure b).toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun nb.toNoun
        (unitNoun id (env.ring b)) (loob (env.pure b)) (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup)
          (compCore g1 x0 ctx))) crDKc7
      = (softBlkS (env.sof (made p msup) p q b nb) b (env.ring b) subNed (env.sure b) goal ⟨g1, gs.soft⟩).map fun r =>
          C (A r.1) (genNoun r.2.g { x0 with soft := softMapNoun r.2.soft }))
    (hp : ∀ subNed nexB gs2, SoftPre (env.sof (made p msup) p q b nb) nb b (env.ring b) (env.sure b) goal region gs subNed nexB gs2 →
      ∀ x1, (Y { x0 with soft := softMapNoun gs2.soft } x1 ∧ x1.soft = softMapNoun gs2.soft) →
      ∀ nexF g2 nexF' g3, crdFqR R q nexB.th region gs2.g = some (nexF, g2) →
      pastL env.cod nexF p region g2 = some (nexF', g3) →
      RunAtRT R ctx (fun a c => Y a c ∧ c.soft = a.soft) x1 (A 1) (unitNoun Nomm.toNoun msup) p
        (CGoalL.next nexB.laz nexF'.th) region g3)
    (hcp : ∀ subNed nexB gs2, SoftPre (env.sof (made p msup) p q b nb) nb b (env.ring b) (env.sure b) goal region gs subNed nexB gs2 →
      ∀ nexF g2 nexF' g3 nexS g4, crdFqR R q nexB.th region gs2.g = some (nexF, g2) →
      pastL env.cod nexF p region g2 = some (nexF', g3) →
      R p (CGoalL.next nexB.laz nexF'.th) region g3 = some (nexS, g4) → CopyH g4.re nexS.laz nexF'.laz) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 p q (some (b, Option.none))).toNoun goal.toNoun
        (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (runLCS (S := CSet) env snd msup (Nomm.n2 p q (some (b, Option.none))) goal region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  obtain ⟨V, hgot, hv⟩ := hcd
  obtain ⟨x', hy, hcall⟩ := crd_callNTS (Y := fun a c => Y a c ∧ c.soft = a.soft) h7 hcode R env.cod msup p q hpn b
    nb (env.sure b) gs x x0 (env.ring b) (env.sof (made p msup) p q b nb) hn (loob (env.pure b)) goal region (fun a => ⟨hr a, rfl⟩)
    (fun h1 h2 => ⟨ht h1.1 h2.1, h2.2.trans h1.2⟩) hblk (fun h => absurd (hsq.symm.trans h) (by decide))
    (fun s n g2 h x1 hx1 => hp s n g2 h x1 hx1) hcp
  have hmod : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n2 p q (some (b, Option.none)))
      goal region gs = callLS env (fun g r => liftS (R p g r)) (runLCS env snd msup q) p q
        (some (b, Option.none)) msup goal region gs := by
    simp only [runLCS]
    have : runLCS (S := CSet) (Map := TreapMap mugF) env snd msup p = fun g r => liftS (R p g r) := by
      funext g r; exact hrp g r
    rw [this]
  rw [hmod, callLS_soft_tailK env R _ p q b msup goal region nb hdr hnb hsq gs]
  have hpure := crd_pure hc hcode p.toNoun q.toNoun b.toNoun (unitNoun id Option.none) V _ (A 1)
    goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) gs.g x hgot hv
  have ht0 := crd_test_all h7 (C (A 2) (C p.toNoun (C q.toNoun (C (A 0) (C b.toNoun (unitNoun id Option.none))))))
    (A 1) (listNoun A region) (unitNoun Nomm.toNoun msup) (env.pure b) goal gs.g x
  have hu : unitNoun (id : Noun → Noun) Option.none = A 0 := rfl
  have hl : loob false = A 1 := rfl
  rw [hdr] at ht0
  rw [hu] at hpure ht0
  rw [hl] at ht0
  simp only [crdN] at hcall
  have hstep : nock (crSubj (A 1) (Nomm.n2 p q (some (b, Option.none))).toNoun goal.toNoun
      (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = nock (C (loob (env.pure b)) (crSubj (A 1) (C (A 2) (C p.toNoun (C q.toNoun (C (A 0) (C b.toNoun (A 0))))))
        goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)))
        crDCall := by
    rw [crd_noun, cr_disp_n2, cr2_dir, crd_eq, hu]
    unfold crDHead
    simp [nock_exec, hpure, ht0]
  rw [hstep, hcall]
  cases e1 : needOrdAllocRegs nb gs.g with
  | none => exact ⟨x, hr x, rfl⟩
  | some r =>
    obtain ⟨subNed, g1⟩ := r
    cases e2 : softBlkS (env.sof (made p msup) p q b nb) b (env.ring b) subNed (env.sure b) goal ⟨g1, gs.soft⟩ with
    | none => exact ⟨x, hr x, by simp [e2]⟩
    | some r2 =>
      obtain ⟨cb, gs1⟩ := r2
      cases e3 : softArgS subNed cb region gs1 with
      | none => exact ⟨x, hr x, by simp [e2, e3]⟩
      | some r3 =>
        obtain ⟨nexB, gs2⟩ := r3
        obtain ⟨hy1, hs1⟩ := hy subNed nexB gs2 ⟨g1, cb, gs1, e1, e2, e3⟩
        refine ⟨x', ht (hsY _ hy0) hy1, ?_⟩
        have hx' : { x' with soft := softMapNoun gs2.soft } = x' := by
          obtain ⟨c', s', f'⟩ := x'
          simp only at hs1 ⊢
          rw [hs1]
        simp only [Option.bind_some, e2, e3, Option.map_map, Option.map_some, Function.comp_def, hx']

theorem runLC_n0 (env : CallEnv) (sup : Option Nomm) (ax : Nat) (goal : CGoalL CSet) (region : List Nat) :
    (runLC env sup (Nomm.n0 ax) goal region : CM (TreapMap mugF) (NextL CSet)) = runL (Nomm.n0 ax) goal region := rfl

/-- **The soft call of the corpus** (`[2 [0 1] [1 f] [~ b ~]]`, `sof` `&`), **on every goal where it
is not dropped** (K27; it was `%done`): `comp_run_n2_softNT` with `R := runLC env msup`, the run of
`[0 1]` by `comp_run_n0_next` (it returns its goal; the rest kept), `[1 f]` skipped by
`+safe-fol-fol`.  Left: `CallNounMTG` (K31: through the callee's ring) from `x` to the rest `x0` that `+callee-need` returns (K26: a
miss compiles the callee), with the push of `sof` giving `&`, step `7` (`hblk`), the lock walk of
the lazy need `+soft-bond` returns, and the `+copy` side condition. -/
theorem comp_run_n2_softTail (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun)
    (hpn : PastAt ctx env.cod (Nomm.n0 1)) (b : Bell) (hcd : CodePure cod env b) (nb : NeedOrd)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hdr : crdDrop (env.pure b) goal = false)
    (hnb : env.need b = some nb)
    {Y : GenRest → GenRest → Prop} (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (hsY : ∀ {x y : GenRest} (s : Noun), Y x y → Y x { y with soft := s })
    (x x0 : GenRest) (hy0 : Y x x0) (hx0 : x0.soft = softMapNoun gs.soft)
    (hn : CallNounMTG msup ctx (Nomm.n0 1) (Nomm.n1 f) b nb (env.sure b).toNoun x x0 (A 1)
      (loob (env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb)) (env.ring b))
    (hblk : ∀ subNed g1, needOrdAllocRegs nb gs.g = some (subNed, g1) →
      nock (crdS6mR (loob (env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb)) (env.sure b).toNoun (listNoun A (flattenNeed subNed)) subNed.toNoun nb.toNoun
        (unitNoun id (env.ring b)) (loob (env.pure b)) (crSubj (A 1) (crdN (Nomm.n0 1) (Nomm.n1 f) b) goal.toNoun (listNoun A region)
          (unitNoun Nomm.toNoun msup) (compCore g1 x0 ctx))) crDKc7
      = (softBlkS (env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb) b (env.ring b) subNed (env.sure b) goal ⟨g1, gs.soft⟩).map fun r =>
          C (A r.1) (genNoun r.2.g { x0 with soft := softMapNoun r.2.soft }))
    (hlok : ∀ subNed nexB gs2, SoftPre (env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb) nb b (env.ring b) (env.sure b) goal region gs subNed nexB gs2 → WalkP lok0 0 nexB.laz)
    (hcp : ∀ subNed nexB gs2, SoftPre (env.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) b nb) nb b (env.ring b) (env.sure b) goal region gs subNed nexB gs2 →
      ∀ nexF g2 nexF' g3 nexS g4, crdFqR (runLC env msup) (Nomm.n1 f) nexB.th region gs2.g = some (nexF, g2) →
      pastL env.cod nexF (Nomm.n0 1) region g2 = some (nexF', g3) →
      runLC env msup (Nomm.n0 1) (CGoalL.next nexB.laz nexF'.th) region g3 = some (nexS, g4) →
      CopyH g4.re nexS.laz nexF'.laz) :
    ∃ x', Y x x' ∧
      nock (crSubj (A 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))).toNoun
        goal.toNoun (listNoun A region) (unitNoun Nomm.toNoun msup) (compCore gs.g x ctx)) crDol
      = (runLCS (S := CSet) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none))) goal
          region gs).map
          fun r => C r.1.goal.toNoun (genNoun r.2.g { x' with soft := softMapNoun r.2.soft }) :=
  comp_run_n2_softNT h7 hcode env snd msup (Nomm.n0 1) (Nomm.n1 f) (runLC env msup) (fun _ _ => rfl) rfl hpn b hcd
    nb goal region gs hdr hnb hr ht hsY x x0 hy0 hx0 hn hblk
    (fun subNed nexB gs2 hpre x1 hx1 nexF g2 nexF' g3 h3 h4 => ⟨x1, ⟨hr x1, rfl⟩, by
      rw [runLC_n0]; exact comp_run_n0_next h7 1 nexB.laz nexF'.th region g3 (hlok subNed nexB gs2 hpre) x1 _ _⟩)
    hcp

end Compiler
end Formalization
