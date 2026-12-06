import lemmas.Ska.SccLoopSoft2
import lemmas.Compiler.CompSccLoopSoftCoerce
import lemmas.Compiler.CompKernGen
import lemmas.Compiler.CompClaGen
import lemmas.Compiler.CompRunSoftCall

/-! # `+kern` and `+kerf` at ANY `soft.gen` (track K15)

The pill links of `+kern` and `+kerf` against the soft model's `kernS` / `kerfS`
(`Ska/SccLoopSoft.lean`), at a rest whose `soft` is the noun of any model soft map: at a soft
block the gate of `+kern` calls `+soft-ask` (`sask_gate`) in place of `+kern-need` and `+add-ops`.
Nothing is proved twice: the gate (`kern_gate_all`), the walk (`comp_walk_lazy_all`), the arm
(`comp_kern_walk`) and `+kerf` (`comp_kerf_of`) are the lemmas that also give the links on the
`Gen` alone; here are their instances.

* `walkEqs_S`: `walkLazyS` is a walk (`WalkEqs`);
* `kernSoft_S`: what the gate reads of `softMapNoun sm` (`KernSoft`): `+has:by` (`crn_hasS`) and
  the product of `+soft-ask` (`sask_gate`);
* `kernGS`, `kernS_eq`, `kernGN_S`: the gate of `kernS`, named, is the gate's function;
* **`comp_kernS`**, **`comp_kerfS`**: the two arms on every lazy need, at any soft map;
* **`comp_crashNeedS`**: `+crash-need` at any soft map (`comp_crash_need` at `kernSoft_S`);
* (K19) `MS`, `lift_S`: the soft shape as a run state (`RunSt`); `medeLoopM_S`,
  **`comp_medeS`**: `+mede` at any soft map against `medeLS` (`comp_mede_walk` at `MS`);
* (K40) `collapseGateN_S`, `collapseLazyAtomN_S`, **`comp_claS`**: `+collapse-lazy-atom` at any soft
  map against `collapseLazyAtomLS` (`comp_cla_walk` with the walk of the soft model, the gate by
  `cla_gate_all` at `kernSoft_S`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- The state of `CompRunAtXTS` (track K14; moved here from `CompRunSoftChain2.lean` by K19): the
`Gen` and the soft map, a rest whose `soft` is the noun of the map, the rest with the noun of the
final map. -/
abbrev MS : RunSt := ⟨GenSf (TreapMap mugF), fun s => s.g, fun s g => ⟨g, s.soft⟩,
  fun s x => x.soft = softMapNoun s.soft, fun s x => { x with soft := softMapNoun s.soft },
  fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem lift_S {α : Type} (n : CM (TreapMap mugF) α) : MS.lift n = liftS n := rfl

/-- The walk of the soft model. -/
theorem walkEqs_S (f : Nat → Sure CSet → CMS (TreapMap mugF) Unit) :
    WalkEqs f (walkLazyS f) (walkForksS f) (walkBondsS f) :=
  ⟨fun _ _ _ _ => by rw [walkLazyS], by rw [walkForksS], fun _ _ _ _ _ => by rw [walkForksS],
    by rw [walkBondsS], fun _ _ _ => by rw [walkBondsS]⟩

/-- The head of the entry `+got:by` finds in the noun of a model soft map (`+crash-need`, track L1):
the model's `head`. -/
theorem softHeadN_S (sm : TreapMap mugF SoftCall) (o : Nat) :
    softHeadN (softMapNoun sm) o = (HoonMap.get sm o).map (·.head) := by
  unfold softHeadN
  rw [softMapNoun, getF_hoonMap]
  cases HoonMap.get sm o <;> rfl

/-- **What the gate of `+kern` reads of the noun of a model soft map** at a block: the test is
`has` of the map, and `+soft-ask` gives the noun of the model's `softAsk`; the entry `+got:by`
finds is the noun of the model's (track L1). -/
noncomputable def kernSoft_S (hc : CompIn ctx) (x : GenRest) (sm : TreapMap mugF SoftCall) (oLaz : Nat) :
    KernSoft ctx (czSx x sm) oLaz where
  sf := (HoonMap.get sm oLaz).isSome
  K := fun src ned g => (softAsk oLaz src ned ⟨g, sm⟩).map fun p => genNoun p.2.g (czSx x p.2.soft)
  has := crn_hasS sm oLaz
  got := fun h => by
    obtain ⟨c, hget⟩ := Option.isSome_iff_exists.1 h
    refine ⟨Compiler.SoftCall.toNoun c, c.head, ?_, rfl⟩
    simp only [czSx, softMapNoun, getF_hoonMap, hget, unitNoun]
  ask := fun h => by
    obtain ⟨c, hget⟩ := Option.isSome_iff_exists.1 h
    exact ⟨saskArm, saskBody, C (A 0) (C (A 0) (C (A 0x656e6f6e) (A 0))), sask_at,
      fun d => by unfold saskArm saskBunt; generalize saskBody = B; simp [nock_exec],
      fun src ned g => sask_gate hc x ⟨g, sm⟩ oLaz src ned c hget⟩

/-- **`+crash-need` at ANY `soft.gen`** is the soft model's `crashNeedS`: at a soft block it asks
(`+soft-ask`; for an immediate after `[%imm n r]` into a new register), elsewhere `crashNeed`. -/
theorem comp_crashNeedS (hc : CompIn ctx) (x : GenRest) (gs : GenSf (TreapMap mugF)) (o : Nat)
    (atom : Sum Nat Nat) (ned : Need) :
    nock (C crnBat (C (C (A o) (C (crnAtomNoun atom) ned.toNoun)) (compCore gs.g (czSx x gs.soft) ctx))) crnBat
      = (crashNeedS o atom ned gs).map fun p => genNoun p.2.g (czSx x p.2.soft) := by
  obtain ⟨g, sm⟩ := gs
  rw [comp_crash_need hc (czSx x sm) g o atom ned (kernSoft_S hc x sm o)]
  show crashNeedN (czSx x sm) (HoonMap.get sm o).isSome
    (fun src ned g => (softAsk o src ned ⟨g, sm⟩).map fun p => genNoun p.2.g (czSx x p.2.soft)) o atom ned g = _
  unfold crashNeedN crashNeedS
  have hhd : (czSx x sm).soft = softMapNoun sm := rfl
  rw [hhd, softHeadN_S]
  cases hg : HoonMap.get sm o with
  | none =>
    cases atom with
    | inr r =>
      cases e : crashNeed o (Sum.inr r) ned g <;>
        simp [liftS, withSoft, GenSf.isSoft, hg, e, bind, StateT.bind, czSx]
    | inl n =>
      cases e2 : addOps o (Pole.imm (A n) g.re :: Pole.cel g.re :: (flattenNeed ned).map fun y => Pole.imm (A 0) y)
        { g with re := g.re + 1 } <;>
        simp [liftS, withSoft, GenSf.isSoft, hg, e2, re, crashNeed, bind, StateT.bind, czSx]
  | some c =>
    cases atom with
    | inr r => simp [liftS, withSoft, GenSf.isSoft, hg, bind, StateT.bind, czSx]
    | inl n =>
      cases e : addOps c.head [Pole.imm (A n) g.re] { g with re := g.re + 1 } <;>
        simp [liftS, withSoft, GenSf.isSoft, hg, e, re, softHead, bind, StateT.bind, czSx]

/-- The gate the model's `kernS` walks with. -/
noncomputable def kernGS (r o : Nat) (oLaz : Nat) (sur : Sure CSet) : CMS (TreapMap mugF) Unit := do
  let ned ← liftS (sureRequireLook sur)
  if ned = Need.none then pure () else do
  let src ← (if oLaz = o then pure r else liftS (proxy r oLaz) : CMS (TreapMap mugF) Nat)
  withSoft fun sf => if sf oLaz then softAsk oLaz src ned else do
  let ops ← liftS (kernNeed src ned)
  liftS (addOps oLaz ops)

/-- The model's `kernS`, with its gate named. -/
theorem kernS_eq (o : Nat) (laz : Lazy CSet) (gs : GenSf (TreapMap mugF)) :
    kernS o laz gs = (do
      let r ← liftS re
      let s ← get
      if s.g.drop then pure r else do
        walkLazyS (kernGS r o) o laz
        pure r : CMS (TreapMap mugF) Nat) gs := rfl

/-- **The gate's function at the noun of a soft map is the gate of `kernS`.** -/
theorem kernGN_S (hc : CompIn ctx) (x : GenRest) (r o oLaz : Nat) (sur : Sure CSet)
    (gs : GenSf (TreapMap mugF)) :
    kernGN (czSx x gs.soft) (kernSoft_S hc x gs.soft oLaz).sf (kernSoft_S hc x gs.soft oLaz).K r o oLaz sur gs.g
      = (kernGS r o oLaz sur gs).map fun p => genNoun p.2.g (czSx x p.2.soft) := by
  obtain ⟨g, sm⟩ := gs
  have hsrc : (if oLaz = o then pure r else liftS (proxy r oLaz) : CMS (TreapMap mugF) Nat)
      = liftS (if oLaz = o then pure r else proxy r oLaz) := by
    split
    · rfl
    · rfl
  show kernGN (czSx x sm) (HoonMap.get sm oLaz).isSome
    (fun src ned g => (softAsk oLaz src ned ⟨g, sm⟩).map fun p => genNoun p.2.g (czSx x p.2.soft)) r o oLaz sur g = _
  unfold kernGN kernGS
  rw [hsrc]
  cases e : sureRequireLook sur g with
  | none => simp [liftS, e, bind, StateT.bind]
  | some p =>
    obtain ⟨ned, g1⟩ := p
    by_cases hn : ned = Need.none
    · simp [liftS, e, hn, bind, StateT.bind, pure, StateT.pure, czSx]
    · cases ep : (if oLaz = o then pure r else proxy r oLaz : CM (TreapMap mugF) Nat) g1 with
      | none => simp [liftS, e, hn, ep, bind, StateT.bind]
      | some q =>
        obtain ⟨src, g2⟩ := q
        cases hsf : (HoonMap.get sm oLaz).isSome with
        | true => simp [liftS, withSoft, GenSf.isSoft, e, hn, ep, hsf, bind, StateT.bind]
        | false =>
          cases e2 : kernNeed src ned g2 with
          | none => simp [liftS, withSoft, GenSf.isSoft, e, hn, ep, hsf, e2, bind, StateT.bind]
          | some q2 =>
            obtain ⟨ops, g3⟩ := q2
            cases e3 : addOps oLaz ops g3 <;>
              simp [liftS, withSoft, GenSf.isSoft, e, hn, ep, hsf, e2, e3, bind, StateT.bind, czSx]

/-- **`+kern` on every lazy need at ANY `soft.gen`** is the soft model's `kernS`: on a rest whose
`soft` is the noun of the model's soft map, where no sure need looks at axis `0`.  At a soft
block the walk asks (`+soft-ask`), elsewhere it takes the noun apart there. -/
theorem comp_kernS (hc : CompIn ctx) (hl : CompLib ctx) (hm : CompMolds ctx) (x : GenRest)
    (gs : GenSf (TreapMap mugF)) (o : Nat) (laz : Lazy CSet) (hP : WalkP lok0 o laz) :
    nock (C kernBat (C (C (A o) laz.toNoun) (compCore gs.g (czSx x gs.soft) ctx))) kernBat
      = (kernS o laz gs).map fun p => C (A p.1) (genNoun p.2.g (czSx x p.2.soft)) := by
  obtain ⟨g, sm⟩ := gs
  rw [comp_kern_walk hc hm (czSx x sm) g o laz
    (fun st : GenSf (TreapMap mugF) => genNoun st.g (czSx x st.soft)) (kernGS g.re o) lok0 (walkEqs_S _)
    ⟨{ g with re := g.re + 1 }, sm⟩ rfl
    (fun oLaz s st hp => by
      have h := kern_gate_all hc hl (czSx x st.soft) (genNoun { g with re := g.re + 1 } (czSx x sm)) laz.toNoun
        o oLaz g.re s st.g (kernSoft_S hc x st.soft oLaz) hp
      rw [kernGN_S] at h
      exact h) hP, kernS_eq]
  cases hdr : g.drop
  · cases ew : walkLazyS (kernGS g.re o) o laz ⟨{ g with re := g.re + 1 }, sm⟩ with
    | none =>
      have ew' := ew
      simp only [hdr] at ew'
      simp [liftS, re, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hdr,
        ew, ew']
    | some u =>
      have ew' := ew
      simp only [hdr] at ew'
      simp [liftS, re, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hdr,
        ew, ew']
  · simp [liftS, re, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hdr]

/-- **`+kerf` on every `next` at ANY `soft.gen`** is the soft model's `kerfS`. -/
theorem comp_kerfS (hc : CompIn ctx) (hl : CompLib ctx) (hm : CompMolds ctx) (x : GenRest)
    (gs : GenSf (TreapMap mugF)) (n : NextL CSet) (hP : WalkP lok0 gs.g.bo n.laz) :
    nock (C kerfBat (C (C (A 0x7478656e) (C n.laz.toNoun n.th.toNoun)) (compCore gs.g (czSx x gs.soft) ctx))) kerfBat
      = (kerfS n gs).map fun p => C (C (A p.1.1) (A p.1.2)) (genNoun p.2.g (czSx x p.2.soft)) := by
  obtain ⟨g, sm⟩ := gs
  rw [comp_kerf_of hc (czSx x sm) g n
    ((kernS g.bo n.laz ⟨cfEmitG ⟨[], [], Termin.hop n.th⟩ g, sm⟩).map fun p => (p.1, genNoun p.2.g (czSx x p.2.soft)))
    (by
      rw [comp_kernS hc hl hm x ⟨cfEmitG ⟨[], [], Termin.hop n.th⟩ g, sm⟩ g.bo n.laz hP]
      cases kernS g.bo n.laz ⟨cfEmitG ⟨[], [], Termin.hop n.th⟩ g, sm⟩ <;> rfl)]
  cases e : kernS g.bo n.laz ⟨cfEmitG ⟨[], [], Termin.hop n.th⟩ g, sm⟩ <;>
    simp [kerfS, liftS, cf_emit_g, bind, StateT.bind, e, pure, StateT.pure]

/-- The loop of `+mede` on the soft state is the soft model's `medeLoopS`. -/
theorem medeLoopM_S (o : Nat) : ∀ (ned : Need) (som : Noun),
    medeLoopM MS (fun n ned => crashNeedS o (Sum.inl n) ned) o som ned = medeLoopS o som ned := by
  intro ned
  induction ned with
  | none => intro som; simp only [medeLoopM, medeLoopS]
  | this r => intro som; simp only [medeLoopM, medeLoopS, lift_S]
  | pair p q ihp ihq => intro som; cases som <;> simp only [medeLoopM, medeLoopS, ihp, ihq]
  | both r h t ihh iht => intro som; cases som <;> simp only [medeLoopM, medeLoopS, ihh, iht, lift_S]

/-- **`+mede` on every lazy need at ANY `soft.gen`** is the soft model's `medeLS` (track K19): the
instance of `comp_mede_walk` at `MS`, with `+crash-need` asking at a soft block
(`comp_crashNeedS`), where no sure need looks at axis `0`. -/
theorem comp_medeS (hc : CompIn ctx) (hl : CompLib ctx) (hm : CompMolds ctx) (x : GenRest)
    (gs : GenSf (TreapMap mugF)) (th : Jmp) (som : Noun) (laz : Lazy CSet) (hP : WalkP lok0 gs.g.bo laz) :
    nock (C mdBat (C (C th.toNoun (C som laz.toNoun)) (compCore gs.g (czSx x gs.soft) ctx))) mdBat
      = (medeLS th som laz gs).map fun p => C (A p.1) (genNoun p.2.g (czSx x p.2.soft)) := by
  have hf : (fun (o : Nat) (sur : Sure CSet) => (do
        let ned ← MS.lift (sureRequireLook sur)
        medeLoopM MS (fun n ned => crashNeedS o (Sum.inl n) ned) o som ned : MS.M Unit))
      = (fun o sur => do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned) := by
    funext o sur
    simp only [medeLoopM_S, lift_S]
  have hw := walkEqs_S (fun o sur => do
    let ned ← liftS (sureRequireLook sur); medeLoopS (Map := TreapMap mugF) o som ned)
  exact comp_mede_walk MS hc hl hm x gs th som laz (fun o n ned => crashNeedS o (Sum.inl n) ned) (fun _ => True)
    (fun o _ s n ned => comp_crashNeedS hc x s o (Sum.inl n) ned)
    (W := walkLazyS (fun o sur => do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned))
    (by rw [hf]; exact hw) (walkP_mono (fun _ _ h => ⟨fun _ _ _ _ => Or.inl trivial, h⟩) _ _ hP)

/-- **The function of the gate of `+collapse-lazy-atom` at the noun of a soft map is the gate of the
soft model** (track K40; as `kernGN_S`). -/
theorem collapseGateN_S (hc : CompIn ctx) (x : GenRest) (r o oLaz : Nat) (sur : Sure CSet)
    (gs : GenSf (TreapMap mugF)) :
    collapseGateN (czSx x gs.soft) (kernSoft_S hc x gs.soft oLaz).sf (kernSoft_S hc x gs.soft oLaz).K r o oLaz sur gs.g
      = (collapseGateS r o oLaz sur gs).map fun p => genNoun p.2.g (czSx x p.2.soft) := by
  obtain ⟨g, sm⟩ := gs
  have hcn : ∀ (src : Nat) (ned : Need) (g2 : Gen (TreapMap mugF)),
      crashNeedN (czSx x sm) (kernSoft_S hc x sm oLaz).sf (kernSoft_S hc x sm oLaz).K oLaz (Sum.inr src) ned g2
        = (crashNeedS oLaz (Sum.inr src) ned ⟨g2, sm⟩).map fun p => genNoun p.2.g (czSx x p.2.soft) :=
    fun src ned g2 => (comp_crash_need hc (czSx x sm) g2 oLaz (Sum.inr src) ned (kernSoft_S hc x sm oLaz)).symm.trans
      (comp_crashNeedS hc x ⟨g2, sm⟩ oLaz (Sum.inr src) ned)
  unfold collapseGateN collapseGateS
  cases e : sureRequireLook sur g with
  | none => simp [liftS, e, bind, StateT.bind]
  | some p =>
    obtain ⟨ned, g1⟩ := p
    cases ned with
    | none => simp [liftS, e, bind, StateT.bind, pure, StateT.pure, czSx]
    | this r' =>
      by_cases hr : r = r'
      · simp [liftS, e, hr, bind, StateT.bind, pure, StateT.pure, czSx]
      · cases ep : (if oLaz = o then pure r else proxy r oLaz : CM (TreapMap mugF) Nat) g1 with
        | none => simp [liftS, e, hr, ep, bind, StateT.bind]
        | some q =>
          obtain ⟨src, g2⟩ := q
          cases ea : addOps oLaz [Pole.mov src r'] g2 <;>
            simp [liftS, e, hr, ep, ea, bind, StateT.bind, czSx]
    | pair p q =>
      cases ep : (if oLaz = o then pure r else proxy r oLaz : CM (TreapMap mugF) Nat) g1 with
      | none => simp [liftS, e, ep, bind, StateT.bind]
      | some q' =>
        obtain ⟨src, g2⟩ := q'
        simp [liftS, e, ep, bind, StateT.bind, hcn]
    | both rb hh tt =>
      cases ep : (if oLaz = o then pure r else proxy r oLaz : CM (TreapMap mugF) Nat) g1 with
      | none => simp [liftS, e, ep, bind, StateT.bind]
      | some q' =>
        obtain ⟨src, g2⟩ := q'
        simp [liftS, e, ep, bind, StateT.bind, hcn]

/-- The walk of the soft model: `collapseLazyAtomN` at the noun of the soft map is the noun of
`collapseLazyAtomLS` (track K40). -/
theorem collapseLazyAtomN_S (x : GenRest) (nex : NextL CSet) (gs : GenSf (TreapMap mugF)) :
    collapseLazyAtomN (czSx x gs.soft) (fun r o g2 => (walkLazyS (collapseGateS r o) o
        (Lazy.mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) ⟨g2, gs.soft⟩).map
          fun p => genNoun p.2.g (czSx x p.2.soft)) nex gs.g
      = (collapseLazyAtomLS nex gs).map fun p =>
          C (unitNoun (fun q => C (A q.1) (A q.2)) p.1) (genNoun p.2.g (czSx x p.2.soft)) := by
  obtain ⟨g, sm⟩ := gs
  unfold collapseLazyAtomN collapseLazyAtomLS
  by_cases ha' : ¬ nex.th.args = []
  · simp [ha']
  have ha : nex.th.args = [] := Classical.not_not.1 ha'
  cases hn : Lazy.noneEquivalentL nex.laz
  case true =>
    simp [ha, hn, pure, StateT.pure, unitNoun, czSx]
  case false =>
  cases e : sureRequireLook nex.laz.sure g with
  | none => simp [liftS, ha, hn, e, bind, StateT.bind]
  | some p =>
    obtain ⟨ned, g1⟩ := p
    cases ned with
    | this r =>
      cases hdr : g1.drop
      · cases ew : walkLazyS (collapseGateS (r) (nex.th.there)) (nex.th.there)
          (Lazy.mk ⟨Need.this (r), nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) ⟨g1, sm⟩ <;>
          (have ew' := ew; try simp only [hdr] at ew'
           simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx, ew, ew'])
      · simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx]
    | none =>
      cases hdr : g1.drop
      · cases ew : walkLazyS (collapseGateS (g1.re) (nex.th.there)) (nex.th.there)
          (Lazy.mk ⟨Need.this (g1.re), nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) ⟨{ g1 with re := g1.re + 1 }, sm⟩ <;>
          (have ew' := ew; try simp only [hdr] at ew'
           simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx, ew, ew'])
      · simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx]
    | pair p q =>
      cases hdr : g1.drop
      · cases ew : walkLazyS (collapseGateS (g1.re) (g1.bo)) (g1.bo)
          (Lazy.mk ⟨Need.this (g1.re), nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) ⟨cfEmitG ⟨[], [], Termin.bom none⟩ { g1 with re := g1.re + 1 }, sm⟩ <;>
          (have ew' := ew; try simp only [hdr] at ew'
           simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx, ew, ew'])
      · simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx]
    | both rb hh tt =>
      cases hdr : g1.drop
      · cases ew : walkLazyS (collapseGateS (rb) (g1.bo)) (g1.bo)
          (Lazy.mk ⟨Need.this (rb), nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) ⟨cfEmitG ⟨[], [], Termin.bom none⟩ g1, sm⟩ <;>
          (have ew' := ew; try simp only [hdr] at ew'
           simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx, ew, ew'])
      · simp [liftS, collapseHead, ha, hn, e, hdr, re, cf_emit_g, cla_emit_drop, bind, StateT.bind, pure, StateT.pure, get, getThe,
            MonadStateOf.get, StateT.get, unitNoun, czSx]

/-- **`+collapse-lazy-atom` on every lazy need at ANY `soft.gen`** is the soft model's
`collapseLazyAtomLS` (track K40): the instance of `comp_cla_walk` at the walk of the soft model, the
gate by `cla_gate_all` at `kernSoft_S` (at a soft block `+crash-need` asks), where no sure need
looks at axis `0`. -/
theorem comp_claS (h7 : slot? 7 ctx = some compK) (x : GenRest) (gs : GenSf (TreapMap mugF)) (nex : NextL CSet)
    (hP : WalkP lok0 0 nex.laz) :
    nock (C claBat (C (C (A 0x7478656e) (C nex.laz.toNoun nex.th.toNoun)) (compCore gs.g (czSx x gs.soft) ctx))) claBat
      = (collapseLazyAtomLS nex gs).map fun p =>
          C (unitNoun (fun q => C (A q.1) (A q.2)) p.1) (genNoun p.2.g (czSx x p.2.soft)) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  obtain ⟨g, sm⟩ := gs
  obtain ⟨⟨sur, fk, bd⟩, th⟩ := nex
  obtain ⟨h0, hF, hB⟩ := hP
  rw [comp_cla_walk h7 (czSx x sm) g sur fk bd th h0
    (fun r o g2 => (walkLazyS (collapseGateS r o) o (Lazy.mk ⟨Need.this r, sur.lok⟩ fk bd) ⟨g2, sm⟩).map
      fun p => genNoun p.2.g (czSx x p.2.soft)) (fun _ => True)
    (fun r o g2 NED NEX _ => by
      have := comp_walk_lazy_all hc hm.1 (fun st : GenSf (TreapMap mugF) => genNoun st.g (czSx x st.soft)) claG
        (C (A 0) (C ctSuBunt (genNoun g2 (czSx x sm))))
        (C (A o) (C (A r) (C NED (C claBat (C NEX (C comp.door (C (genNoun g2 (czSx x sm)) ctx)))))))
        comp.door (collapseGateS r o) lok0
        (fun o' s st hp => (cla_gate_all hc hl (czSx x st.soft) r o o' s st.g (genNoun g2 (czSx x sm)) NED claBat NEX
          (kernSoft_S hc x st.soft o') hp).trans (collapseGateN_S hc x r o o' s st))
        (walkEqs_S _) (Lazy.mk ⟨Need.this r, sur.lok⟩ fk bd) o ⟨g2, sm⟩ ⟨h0, hF, hB⟩
      rw [lazy_toNoun_mk] at this
      exact this) trivial (fun _ _ _ => trivial)]
  exact collapseLazyAtomN_S x ⟨Lazy.mk sur fk bd, th⟩ ⟨g, sm⟩

end Compiler
end Formalization

#check @Formalization.Compiler.collapseLazyAtomN
#check @Formalization.Compiler.comp_cla_walk
#check @Formalization.Compiler.collapseLazyAtomN_T
#check @Formalization.Compiler.comp_collapse_lazy_atom_all
#check @Formalization.Compiler.collapseGateN_S
#check @Formalization.Compiler.collapseLazyAtomN_S
#check @Formalization.Compiler.comp_claS
#print axioms Formalization.Compiler.comp_cla_walk
#print axioms Formalization.Compiler.comp_collapse_lazy_atom_all
#print axioms Formalization.Compiler.comp_claS
