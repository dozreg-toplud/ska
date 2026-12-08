import lemmas.Ska.RawInvCLKURunS
import lemmas.Ska.RawInvCLKIMidU

/-!
# The count through every case of the soft run (track O22)

README Gaps 14, `GX` through `runLCS2` (O19 section 7.1, O21 section 7).  The count of `kurT` case
by case on the texts of `RawStCases.lean` (`consG`, `n3G`, ..., written once over a lift `lf` with
`KULift π lf` noD Xq), so each case is proved once for every monad that has the texts; then the soft run's
own cases (`callLS`, `meanS`, `%6` on `%next`: `kurs_sixNext`), the induction **`kurs_run`**, and
**`gx_runLCS2`** (in `RawInvCLKUStepsS.lean` since track O28, where `KUStepsS` is proved): the
registers of the result's whole lazy tree are distinct and below `re` when the goal's are (the
executed mode 64 of `RawStRunCheck`), from the freshness of `re`.

* `kur_pastIfL`, `kur_lazyBound`: `+past-if` and `+lazy-bound` keep the count and `LL`.
* `kur_emitF`: `+emit` over a lift, with its label below the new `bo`, keeping a `BoMono` fact.
* `kur_consG`, `kur_n3G`, `kur_n4G`, `kur_n5G`, `kur_n6G` (a goal with no register: `%pick`,
  `%done`), `kur_n10G`, `kur_n11sG`, `kur_n11dG`, `kur_n12G`.
* `kurs_callLS`, `kurs_meanS`, **`kurs_run`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {I : GenSf Map → Prop}
  {Rq : Map SoftCall → List Nat} {Hr : Prop} {Rk : SixRunK S Map} {Nw : Bool} {Hh : Bool}

/-! ## `+past-if` and `+lazy-bound` -/

theorem rb_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    RB (Map := Map) (pastIfL snd nex nom region) := by
  unfold pastIfL
  exact rb_ite _ (rb_pure _) (rb_bind (rb_emit _) fun _ => rb_bind (rb_setTag _ _) fun _ => rb_pure _)

theorem sarR_pastIf (s : Sure S) (f : List (ForkE S)) (b : List (Nat × Lazy S)) (o : Nat) :
    sarR (mk Sure.bunt f ((o, mk s [] []) :: b)) = sarR (mk s f b) := by
  rw [sarR_mk, sarR_mk, regsL_bond_cons, sarR_mk]
  simp [Sure.bunt, flattenNeed, bondEntries, forkEntries, regsL]

theorem labUniq_pastIf {s : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)} {o : Nat}
    (hu : LabUniq (mk s f b)) (hb : ∀ e ∈ entries (mk s f b), e.1 < o) :
    LabUniq (mk Sure.bunt f ((o, mk s [] []) :: b)) := by
  intro e he
  have hent : entries (mk Sure.bunt f ((o, mk s [] []) :: b)) = (o, mk s [] []) :: entries (mk s f b) := by
    simp [entries, bondEntries, forkEntries]
  rw [hent] at he
  have root := hu _ (List.mem_cons_self ..)
  rcases List.mem_cons.mp he with rfl | he
  · simp only [bond_mk, fork_mk, List.map_cons, List.nodup_cons] at root ⊢
    refine ⟨⟨fun hm => ?_, root.1⟩, root.2⟩
    obtain ⟨e', hb', ho⟩ := List.mem_map.mp hm
    have := hb e' (by simp only [entries, List.mem_append]; exact Or.inl (bond_mem_entries hb'))
    exact absurd ho (Nat.ne_of_lt this)
  · rcases List.mem_cons.mp he with rfl | he
    · simp
    · exact hu e (List.mem_cons_of_mem _ he)

/-- **`+past-if`**: the lazy itself, or its sure need under a new bond and the rest beside it. -/
theorem kur_pastIfL {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (snd : Nomm → NeedOrd → Bool)
    (nex : NextL S) (nom : Nomm) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL nex.laz g) (sarR nex.laz) (pastIfL snd nex nom region)
      (fun x g => LL x.laz g) (fun x => sarR x.laz) D := by
  refine kur_qOf (Q' := fun _ _ => True) ?_ (ri' := sarR nex.laz) (ro' := fun x => sarR x.laz) (D' := noD) (X' := fun _ => []) ?_
  · unfold pastIfL
    refine kur_ite _ (kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _) ?_
    refine kur_bind (kur_conseq (Dx.emit0 _ rfl (sarR nex.laz)) (fun _ _ => trivial) (fun _ _ h => h)
      (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun o => ?_
    refine kur_bind (kurs_rb (π := id) (Dx.setTag o region) (ri := sarR nex.laz) (ro := fun _ => sarR nex.laz)
      fun _ _ => Nat.le_refl _) fun _ => kur_pure (fun _ _ => trivial) fun y => ?_
    rcases nex with ⟨⟨s, f, b⟩, th⟩
    show (sarR (mk Sure.bunt f ((o, mk s [] []) :: b))).count y ≤ _
    rw [sarR_pastIf]; exact Nat.le_refl _
  intro g x g' p e
  obtain ⟨l, k⟩ := rb_pastIfL snd nex nom region g x g' e
  have hq := pastIfL_lab (Q := (· < g'.bo)) e (fun e he => Nat.lt_of_lt_of_le (p.2 e he) k) (fun h => h)
  unfold pastIfL at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨l, k, fun y => Nat.le_add_right _ _, ⟨p.1, hq⟩, fun _ _ => trivial⟩
  · obtain ⟨o, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := emit_lab e1
    obtain ⟨_, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rcases nex with ⟨⟨s, f, b⟩, th⟩
    refine ⟨l, k, cnt_noD fun y => ?_, ⟨labUniq_pastIf p.1 p.2, hq⟩, fun _ _ => trivial⟩
    show (sarR (mk Sure.bunt f ((g.bo, mk s [] []) :: b))).count y ≤ _
    rw [sarR_pastIf]; exact Nat.le_add_right _ _

/-- **`+emit` over a lift**: its label is below the new `bo`, and a `BoMono` fact is kept (track G1c:
with the post-invariant `J'` of the block's step). -/
theorem kur_emitF {σ : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {F : σ → Prop}
    (hF : BoMono π F) (ri : List Nat) (b : Blob) (hb : blockDefs b = []) {J' : Nat → σ → Prop}
    (hk : KeepI π J (fun _ => True) [] (lf (emit b)) noD (fun _ => []) J') :
    kurT π J F ri (lf (emit b)) (fun o s => o < (π s).bo ∧ F s) (fun _ => ri) D Xq J' :=
  kur_conseq (kur_frame (kur_addI (hl (kur_emit Dx ri b hb)) (keepI_ofNoD (keepI_nil hk))) [] (F := F) hF)
    (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (fun y => by simp) (fun _ y => by simp)

/-- **`+lazy-bound`**: the lazy under one new bond. -/
theorem kur_lazyBound {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL nex.laz g) (sarR nex.laz) (lazyBound nex region)
      (fun x g => LL x.laz g) (fun x => sarR x.laz) D := by
  unfold lazyBound
  refine kur_bind (kur_emitF Dx kuLift_id (boMono_ll (π := id) nex.laz) _ _ rfl keepI_true) fun o => ?_
  refine kur_bind (kurs_rbF (π := id) (F := fun g => o < g.bo ∧ LL nex.laz g)
    (fun g g' k h => ⟨Nat.lt_of_lt_of_le h.1 k, kur_ll_up _ _ k h.2⟩)
    (rbs_liftS kuLift_id (kuStepsI_true (S := S)) (NC.setTag' _ _) (Dx.setTag _ _)) _) fun _ => ?_
  refine kur_ite _ (kur_pure (fun g h => ll_bond1 h.1 h.2) fun y => ?_) kur_fail
  show (sarR (mk Sure.bunt [] [(o, nex.laz)])).count y ≤ _
  rw [sarR_bond1]; exact Nat.le_refl _

theorem sarR_fork1 (y n : Nat) (l0 l1 : Lazy S) :
    sarR (mk Sure.bunt [((y, l0), (n, l1))] []) = sarR l0 ++ sarR l1 := by
  rw [sarR_mk, regsL_fork_cons]
  simp [Sure.bunt, flattenNeed, bondEntries, forkEntries, regsL]

/-! ## The invariant's steps (track O26) -/

theorem KUStepsI.emitK {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} (Ki : KUStepsI S Map π lf J) (b : Blob) (hb : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) :
    KeepI π J (fun _ => True) [] (lf (emit (Map := Map) b)) :=
  Ki.neutral (P := fun _ => True) (NC.emit' hb hj) fun g x g' _ e => rb_emit b g x g' e

/-- **`+forl`** with `I`: its join's parameter `r` is counted in. -/
theorem KUStepsI.forlK {σ : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} (Ki : KUStepsI S Map π lf J) {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D Xq) (St : KUSteps S Map D) (r o : Nat) :
    kurT π J (fun _ => True) [r] (lf (Comp.forl r o)) (fun _ _ => True) (fun _ => []) D Xq :=
  kur_addI (hl (St.forl r o)) (keepI_ofNoD (Ki.forl trivial r o))

theorem qm_needOrdAllocRegs : ∀ (bNed : NeedOrd), QM (Map := Map) (needOrdAllocRegs bNed)
  | NeedOrd.none => by unfold needOrdAllocRegs; exact QM.pure' _
  | NeedOrd.this => by unfold needOrdAllocRegs; exact QM.bind' QM.re' fun _ => QM.pure' _
  | NeedOrd.pair p q => by
    unfold needOrdAllocRegs
    exact QM.bind' (qm_needOrdAllocRegs p) fun _ => QM.bind' (qm_needOrdAllocRegs q) fun _ =>
      QM.ite' _ QM.crash (QM.pure' _)
  | NeedOrd.both p q => by
    unfold needOrdAllocRegs
    exact QM.bind' QM.re' fun _ => QM.bind' (qm_needOrdAllocRegs p) fun _ => QM.bind' (qm_needOrdAllocRegs q) fun _ =>
      QM.ite' _ QM.crash (QM.pure' _)

/-- `+need-ord-alloc-regs` keeps what `MeanTie` reads (track C9f): it only allocates registers. -/
theorem tieGrow_needOrdAllocRegs : ∀ (bNed : NeedOrd), TieGrow (Map := Map) (needOrdAllocRegs bNed)
  | NeedOrd.none => by unfold needOrdAllocRegs; exact TieGrow.pure' _
  | NeedOrd.this => by
    unfold needOrdAllocRegs; exact TieGrow.bind' TieGrow.re' (Raw.FreshNJ.ofQM QM.re') fun _ => TieGrow.pure' _
  | NeedOrd.pair p q => by
    unfold needOrdAllocRegs
    exact TieGrow.bind' (tieGrow_needOrdAllocRegs p) (Raw.FreshNJ.ofQM (qm_needOrdAllocRegs p)) fun _ =>
      TieGrow.bind' (tieGrow_needOrdAllocRegs q) (Raw.FreshNJ.ofQM (qm_needOrdAllocRegs q)) fun _ =>
        TieGrow.ite' _ TieGrow.crash (TieGrow.pure' _)
  | NeedOrd.both p q => by
    unfold needOrdAllocRegs
    exact TieGrow.bind' TieGrow.re' (Raw.FreshNJ.ofQM QM.re') fun _ =>
      TieGrow.bind' (tieGrow_needOrdAllocRegs p) (Raw.FreshNJ.ofQM (qm_needOrdAllocRegs p)) fun _ =>
        TieGrow.bind' (tieGrow_needOrdAllocRegs q) (Raw.FreshNJ.ofQM (qm_needOrdAllocRegs q)) fun _ =>
          TieGrow.ite' _ TieGrow.crash (TieGrow.pure' _)

/-- `+need-ord-alloc-regs` is neutral (track C9r: one induction for every field of `NC`, `sim` included). -/
theorem nc_needOrdAllocRegs : ∀ (bNed : NeedOrd), NC (Map := Map) (needOrdAllocRegs bNed)
  | NeedOrd.none => by unfold needOrdAllocRegs; exact NC.pure' _
  | NeedOrd.this => by unfold needOrdAllocRegs; exact NC.bind' NC.re' fun _ => NC.pure' _
  | NeedOrd.pair p q => by
    unfold needOrdAllocRegs
    exact NC.bind' (nc_needOrdAllocRegs p) fun _ => NC.bind' (nc_needOrdAllocRegs q) fun _ =>
      NC.ite' _ NC.fail (NC.pure' _)
  | NeedOrd.both p q => by
    unfold needOrdAllocRegs
    exact NC.bind' NC.re' fun _ => NC.bind' (nc_needOrdAllocRegs p) fun _ => NC.bind' (nc_needOrdAllocRegs q) fun _ =>
      NC.ite' _ NC.fail (NC.pure' _)

theorem keepOps_ite {P : Pole → Prop} {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : KeepSt (fun g => OpsIn P g.blocks) a)
    (hb : KeepSt (fun g => OpsIn P g.blocks) b) : KeepSt (fun g => OpsIn P g.blocks) (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- `+need-ord-alloc-regs` makes no trace-hint op (track C9u): it keeps the blocks (track C10: so every op class). -/
theorem keepOps_needOrdAllocRegs {P : Pole → Prop} : ∀ (bNed : NeedOrd), KeepSt (fun g => OpsIn P g.blocks) (needOrdAllocRegs bNed : CM Map Need)
  | NeedOrd.none => by unfold needOrdAllocRegs; exact keepOps_blocks fun _ _ _ e => by cases e; rfl
  | NeedOrd.this => by
    unfold needOrdAllocRegs
    exact keepOps_bind (keepOps_blocks fun _ _ _ e => by cases e; rfl) fun _ => keepOps_blocks fun _ _ _ e => by
      cases e; rfl
  | NeedOrd.pair p q => by
    unfold needOrdAllocRegs
    exact keepOps_bind (keepOps_needOrdAllocRegs p) fun _ => keepOps_bind (keepOps_needOrdAllocRegs q) fun _ =>
      keepOps_ite _ (keepOps_blocks fun _ _ _ e => by cases e) (keepOps_blocks fun _ _ _ e => by cases e; rfl)
  | NeedOrd.both p q => by
    unfold needOrdAllocRegs
    exact keepOps_bind (keepOps_blocks fun _ _ _ e => by cases e; rfl) fun _ =>
      keepOps_bind (keepOps_needOrdAllocRegs p) fun _ => keepOps_bind (keepOps_needOrdAllocRegs q) fun _ =>
      keepOps_ite _ (keepOps_blocks fun _ _ _ e => by cases e) (keepOps_blocks fun _ _ _ e => by cases e; rfl)

theorem ncrh_needOrdAllocRegs {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ns : Bool} (bNed : NeedOrd) :
    NCRh Hh (needOrdAllocRegs bNed : CM Map Need) Op Kc Option.none Ns :=
  nsAnd_of (m := (needOrdAllocRegs bNed : CM Map Need)) (X := NCRh Hh (needOrdAllocRegs bNed : CM Map Need) Op Kc)
    (NCR.hh ⟨nc_needOrdAllocRegs bNed, RGK.ofQM (qm_needOrdAllocRegs bNed)⟩ (keepOps_needOrdAllocRegs bNed) (kc_needOrdAllocRegs bNed))
    (.ofNeedOrd bNed)

@[simp] theorem trOp_callOp (b : Bell) (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    trOp (callOp b key pes subV pro) = false := by
  unfold callOp; split <;> rfl

@[simp] theorem trOp_callOpR (b : Bell) (rin key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    trOp (callOpR b rin key pes subV pro) = false := by
  unfold callOpR; split <;> (try split) <;> rfl

/-- `BlobOk` with an entry gives it with none. -/
theorem BlobOk.none {Hh : Bool} {b : Blob} {c : Option SoftCall} {Op : Option (Pole → Prop)} (h : BlobOk Hh b c Op) :
    BlobOk Hh b Option.none Op :=
  blobOk_of h.par h.ops fun _ h => by cases h

/-- `BlobOk` of a block of one op with no trace hint. -/
theorem blobOk_one {Hh : Bool} {Op : Option (Pole → Prop)} [OpBase Hh Op] {o : Pole} {fin : Termin} {c : Option SoftCall}
    (h : trOp o = false) (hc : ∀ e ∈ c, e.kin ≠ 2) : BlobOk Hh ⟨[], [o], fin⟩ c Op :=
  blobOk_base rfl (by simp only [List.mem_singleton, forall_eq]; exact h) hc

/-- The direct call's entry is no `%mean` entry when its kind is not 2. -/
theorem kin_ite {e : SoftCall} (sof : Bool) (h : e.kin ≠ 2) :
    ∀ e' ∈ (if sof then some e else Option.none), e'.kin ≠ 2 := by
  intro e' he
  cases sof <;> simp only [Bool.false_eq_true, if_false, if_true, Option.mem_def, reduceCtorEq] at he
  cases he; exact h

theorem nc_runLC_n0 (env : CallEnv) (sup : Option Nomm) (ax : Nat) (goal : CGoalL S) (region : List Nat)
    (hgj : GoalJ NoA goal) : NC (Map := Map) (runLC env sup (Nomm.n0 ax) goal region) := by
  unfold runLC
  refine NC.ite' _ (nc_bombL _) (NC.bind' (nc_simpleNextL _ hgj) fun nex => NC.ite' _ (NC.pure' _) ?_)
  split <;> first | exact NC.pure' _ | exact NC.fail

theorem nc_runLC_n1 (env : CallEnv) (sup : Option Nomm) (k : Noun) (goal : CGoalL S) (region : List Nat)
    (hg : ∀ laz th, goal ≠ CGoalL.next laz th) : NC (Map := Map) (runLC env sup (Nomm.n1 k) goal region) := by
  unfold runLC
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | done => exact NC.bind' NC.re' fun _ => NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _
  | pick z o => exact NC.ite' _ (NC.pure' _) (NC.ite' _ (NC.pure' _) (nc_bombL _))

/-- A fact that every growth of `re` keeps rides along a step that grows `re` (over any projection). -/
theorem kurs_rbRe {σ α : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {J : σ → Prop} {F : σ → Prop}
    (hF : ∀ s s' : σ, (π s).re ≤ (π s').re → F s → F s') {m : StateT σ Option α}
    (h : kurT π J (fun _ => True) [] m (fun _ _ => True) (fun _ => []) noD Xq) (ri : List Nat) :
    kurT π J F ri m (fun _ s => F s) (fun _ => ri) noD Xq := by
  intro s x s' p e
  obtain ⟨l, b, c, -, i⟩ := h s x s' trivial e
  exact ⟨l, b, fun y => by have := c y; simp only [noD_apply, List.count_nil] at this ⊢; omega, hF s s' l p,
    fun a gx => i a (gxd_appSub gx fun y => by simp)⟩

/-- **The register of `+collapse-lazy-atom`** (soft run) is a register of the tree or fresh: counted
from the tree (so `+forl` gets its join's parameter distinct and below `re` from `GX`), at every measure
(track O37: the count at `D` is `kurs_collapseLazyAtomLSD`, which passes the root's register through the
root gate; `I` is kept as at `noD`, `kurs_collapseLazyAtomLS0`). -/
theorem kurs_collapseLazyAtomLS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) :
    kurT GenSf.g I (fun _ => True) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex) (fun _ _ => True)
      (fun x => x.elim [] fun p => [p.1]) D (softX Rq) :=
  kur_addI (kurs_collapseLazyAtomLSD Ki.pot Dx nex) (keepI_ofNoD (kur_keepI (kurs_collapseLazyAtomLS0 Ki nex)))

/-- **`+collapse-lazy-atom` on the top goal** (track C9c: the stack-level field `collapse`), with its
count and the label `+forl` joins at (`ForlAt`).  Track CU5 (CALC-COL): with registers `E` held outside counted along,
to the invariant `ColJ`: the family at the collapse's ghost at the default `Cs = false`; at `true` the collapse's start
rides when it answered a register (the family is asked after the step that takes the atom, `colForl` / `colInc`). -/
theorem KUStepsGS.collapseK {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (E : List Nat) :
    kurT GenSf.g (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz ++ E) (collapseLazyAtomLS (Map := Map) nex)
      (fun x s => (∀ p, x = some p → ForlAt p.2 nex.th s.g) ∧ (x = Option.none → sarR nex.laz = []))
      (fun x => (x.elim [] fun p => [p.1]) ++ E) D (softX Rq)
      (ColJ Cs GenSf.g (softX Rq) D IG (collapseLazyAtomLS (Map := Map)) Ac nex R γ Gs E) := by
  intro s x s' p e
  obtain ⟨l, b, c, -, -⟩ := kur_frame (kurs_collapseLazyAtomLSD (Kg.sameS []).pot Dx nex) E (F := fun _ => True)
    (fun _ _ _ _ => trivial) s x s' ⟨trivial, trivial⟩ e
  refine ⟨l, b, c, ⟨collapseLazyAtomLS_forlAt e, fun hx => by subst hx; exact (collapseLazyAtomLS_none e).2⟩,
    fun i gx => ?_⟩
  cases Cs with
  | false =>
    exact Kg.collapse nex R γ Gs s x s' p e i (gxd_of_gxl (gxl_of_gxd (gxd_sub gx fun y => by
      simp only [List.count_append]; omega)))
  | true =>
    cases x with
    | none => obtain rfl := (collapseLazyAtomLS_none e).1; exact i
    | some q => exact ⟨s, i, p, gx, e⟩

/-- **The composite fields at every measure** (track CU5, CALC-COL): `colForl` and `colInc` are asked at `noD`. -/
theorem KUStepsGS.colForlK {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) [MsOk Ms] (D : Comp.Gen Map → Nat → Nat) :
    SmSel Cs True (ColForlAt GenSf.g (fun m => liftS m) IG (collapseLazyAtomLS (Map := Map)) Hh Op D (softX Rq)
      fun R Gs _ => TieD Dl Sm R Gs D) := by
  cases Cs with
  | false => exact trivial
  | true =>
    cases Ms with
    | none =>
      exact fun r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 _ l0 g0 e0 fa g1 e =>
        Kg.colForl r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 trivial l0 (gxd_of_gxl (gxl_of_gxd g0)) e0 fa
          (gxd_of_gxl (gxl_of_gxd g1)) e
    | some q =>
      exact fun r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 hT l0 g0 e0 fa g1 e =>
        Kg.colForl D r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 ⟨hT, MsOk.all q rfl s0⟩ l0 g0 e0 fa g1 e

theorem KUStepsGS.colIncK {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) [MsOk Ms] (D : Comp.Gen Map → Nat → Nat) :
    SmSel Cs True (ColIncAt GenSf.g (fun m => liftS m) IG (collapseLazyAtomLS (Map := Map)) Hh Op D (softX Rq)
      fun R Gs _ => TieD Dl Sm R Gs D) := by
  cases Cs with
  | false => exact trivial
  | true =>
    cases Ms with
    | none =>
      exact fun pro o laz th R γ Gs hn hb s0 s1 x s' i0 _ l0 g0 e0 fa g1 e =>
        Kg.colInc pro o laz th R γ Gs hn hb s0 s1 x s' i0 trivial l0 (gxd_of_gxl (gxl_of_gxd g0)) e0 fa
          (gxd_of_gxl (gxl_of_gxd g1)) e
    | some q =>
      exact fun pro o laz th R γ Gs hn hb s0 s1 x s' i0 hT l0 g0 e0 fa g1 e =>
        Kg.colInc D pro o laz th R γ Gs hn hb s0 s1 x s' i0 ⟨hT, MsOk.all q rfl s0⟩ l0 g0 e0 fa g1 e

theorem aliasDst_callOpR (b : Bell) (rin key : Option Noun) (pes : Option Nat) (v : List Nat) (pro : Nat) :
    aliasDst (callOpR b rin key pes v pro) = some pro := by
  unfold callOpR
  rcases key with _ | (a | ⟨h, t⟩) <;> rcases pes with _ | s <;> try rfl
  all_goals rcases rin with _ | u <;> rfl

/-! ## Where the block of `tail` jumps (track C9e) -/

theorem tailJ_nil {G : CGoalL S} {b : Blob} {g : Comp.Gen Map} (h : getJmps b.fin = []) : TailJ G b g :=
  fun j hj => by rw [h] at hj; cases hj

theorem tailJ_goal {G : CGoalL S} {b : Blob} {g : Comp.Gen Map} (h : getJmps b.fin = goalJmps G) : TailJ G b g :=
  fun j hj => Or.inl (h ▸ hj)

/-- Two fresh blocks with no parameter (`+forl`'s, `doneBlocks`'). -/
theorem tailJ_two {G : CGoalL S} {b : Blob} {z o : Nat} {g : Comp.Gen Map} (h : getJmps b.fin = [jmp0 z, jmp0 o])
    (hl : LabNil z g ∧ LabNil o g) : TailJ G b g := fun j hj => by
  rw [h] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact Or.inr hl.1
  · exact Or.inr hl.2

/-- A hop to a label `ForlAt` the goal's target. -/
theorem tailJ_hop {laz : Lazy S} {th : Jmp} {o : Nat} {b : Blob} {g : Comp.Gen Map} (hf : b.fin = Termin.hop (jmp0 o))
    (hn : NoA th) (h : ForlAt o th g) : TailJ (CGoalL.next laz th) b g := fun j hj => by
  rw [hf] at hj
  simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
  subst hj
  rcases h with h | h
  · left; subst h; rcases th with ⟨a, t⟩; simp only [NoA] at hn; subst hn; simp [goalJmps, jmp0]
  · exact Or.inr h

/-- **`+emit` of a block with no parameter**: its label is `LabNil`, and so stays one below the old `bo`. -/
theorem labNil_emit {b : Blob} (hb : b.par = []) {g g' : Comp.Gen Map} {o : Nat}
    (e : (emit b : CM Map Nat) g = some (o, g')) : LabNil o g' ∧ ∀ x, x < g.bo → LabNil x g → LabNil x g' := by
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases hd : g.drop
  · refine ⟨Or.inr ⟨b, by simp [Gen.emitted, hd, HoonMap.get_put], hb⟩, fun x hx h => ?_⟩
    rcases h with h | ⟨c, hc, hp⟩
    · rw [hd] at h; cases h
    · exact Or.inr ⟨c, by simp [Gen.emitted, hd, HoonMap.get_put, Nat.ne_of_lt hx, hc], hp⟩
  · exact ⟨Or.inl (by simp [Gen.emitted, hd]), fun _ _ _ => Or.inl (by simp [Gen.emitted, hd])⟩

theorem emit_lt {b : Blob} {g g' : Comp.Gen Map} {o : Nat} (e : (emit b : CM Map Nat) g = some (o, g')) : o < g'.bo := by
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp [Gen.emitted]

/-- `doneBlocks` returns two `LabNil` labels. -/
theorem labNil_doneBlocks {g g' : Comp.Gen Map} {x : Nat × Nat} (e : (doneBlocks : CM Map (Nat × Nat)) g = some (x, g')) :
    LabNil x.1 g' ∧ LabNil x.2 g' := by
  unfold doneBlocks at e
  obtain ⟨_, g1, -, e⟩ := bind_some e
  obtain ⟨_, g2, -, e⟩ := bind_some e
  obtain ⟨o0, g3, e3, e⟩ := bind_some e
  obtain ⟨o1, g4, e4, e⟩ := bind_some e
  cases e
  exact ⟨(labNil_emit rfl e4).2 o0 (emit_lt e3) (labNil_emit rfl e3).1, (labNil_emit rfl e4).1⟩

/-- **`+emit` of an end block** (track CU6, CALC-TAIL): its label is `EndLab`, and so stays one below the old `bo`. -/
theorem endLab_emit {b : Blob} (hb : b.par = []) (hj : getJmps b.fin = []) (hr : ∀ z, ¬ BlockRF b z) {g g' : Comp.Gen Map}
    {o : Nat} (e : (emit b : CM Map Nat) g = some (o, g')) : EndLab o g' ∧ ∀ x, x < g.bo → EndLab x g → EndLab x g' := by
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases hd : g.drop
  · refine ⟨Or.inr ⟨b, by simp [Gen.emitted, hd, HoonMap.get_put], hb, hj, hr⟩, fun x hx h => ?_⟩
    rcases h with h | ⟨c, hc, hp⟩
    · rw [hd] at h; cases h
    · exact Or.inr ⟨c, by simp [Gen.emitted, hd, HoonMap.get_put, Nat.ne_of_lt hx, hc], hp⟩
  · exact ⟨Or.inl (by simp [Gen.emitted, hd]), fun _ _ _ => Or.inl (by simp [Gen.emitted, hd])⟩

/-- `doneBlocks` returns two `EndLab` labels (track CU6, CALC-TAIL): each block defines the register it returns. -/
theorem endLab_doneBlocks {g g' : Comp.Gen Map} {x : Nat × Nat} (e : (doneBlocks : CM Map (Nat × Nat)) g = some (x, g')) :
    EndLab x.1 g' ∧ EndLab x.2 g' := by
  unfold doneBlocks at e
  obtain ⟨r0, g1, -, e⟩ := bind_some e
  obtain ⟨r1, g2, -, e⟩ := bind_some e
  obtain ⟨o0, g3, e3, e⟩ := bind_some e
  obtain ⟨o1, g4, e4, e⟩ := bind_some e
  cases e
  have hr : ∀ k (r z : Nat), ¬ BlockRF ⟨[], [Pole.imm k r], Termin.don r⟩ z := fun k r z h => by
    simp [BlockRF, OpsRF, aliasReads, aliasDst, Opt.poleRegs, defsOf, finRegs] at h
  exact ⟨(endLab_emit rfl rfl (hr _ _) e4).2 o0 (emit_lt e3) (endLab_emit rfl rfl (hr _ _) e3).1,
    (endLab_emit rfl rfl (hr _ _) e4).1⟩

theorem tailJE_nil {G : CGoalL S} {b : Blob} {g : Comp.Gen Map} (h : getJmps b.fin = []) : TailJE G b g :=
  fun j hj => by rw [h] at hj; cases hj

theorem tailJE_goal {G : CGoalL S} {b : Blob} {g : Comp.Gen Map} (h : getJmps b.fin = goalJmps G) : TailJE G b g :=
  fun j hj => Or.inl (h ▸ hj)

theorem tailJE_two {G : CGoalL S} {b : Blob} {z o : Nat} {g : Comp.Gen Map} (h : getJmps b.fin = [jmp0 z, jmp0 o])
    (hl : EndLab z g ∧ EndLab o g) : TailJE G b g := fun j hj => by
  rw [h] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact Or.inr hl.1
  · exact Or.inr hl.2

/-- A hop to the goal's target (track CU6, CALC-TAIL). -/
theorem tailJE_hop {laz : Lazy S} {th : Jmp} {o : Nat} {b : Blob} {g : Comp.Gen Map} (hf : b.fin = Termin.hop (jmp0 o))
    (hn : NoA th) (h : o = th.there) : TailJE (CGoalL.next laz th) b g := fun j hj => by
  rw [hf] at hj
  simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
  subst hj
  left; subst h; rcases th with ⟨a, t⟩; simp only [NoA] at hn; subst hn; simp [goalJmps, jmp0]

/-- The site form of a concrete block (track CU6, CALC-TAIL): the three clauses of `TailSite` by `simp`. -/
macro "tail_site" : tactic => `(tactic| (
  refine ⟨fun z hz => ?_, fun d hd => ?_, fun o q hq => ?_⟩ <;>
  simp [BlockRF, OpsRF, aliasReads, aliasDst, Opt.poleRegs, defsOf, finRegs, blockDefs, tailRegs, lazyReg, flattenNeed,
    sarG, sarR_ofSure, Sure.bunt, getJmps, jmp0, jmpRegs] at * <;> grind))

/-- `+forl` returns two `LabNil` labels. -/
theorem labNil_forl {r o : Nat} {g g' : Comp.Gen Map} {x : Nat × Nat}
    (e : (Comp.forl r o : CM Map (Nat × Nat)) g = some (x, g')) : LabNil x.1 g' ∧ LabNil x.2 g' := by
  unfold Comp.forl at e
  obtain ⟨_, g1, -, e⟩ := bind_some e
  obtain ⟨_, g2, -, e⟩ := bind_some e
  obtain ⟨_, g3, -, e⟩ := bind_some e
  obtain ⟨o0, g4, e4, e⟩ := bind_some e
  obtain ⟨o1, g5, e5, e⟩ := bind_some e
  cases e
  exact ⟨(labNil_emit rfl e5).2 o0 (emit_lt e4) (labNil_emit rfl e4).1, (labNil_emit rfl e5).1⟩

/-- **`+need-ord-alloc-regs` makes fresh registers**: each is below the new `re` (track C9e). -/
theorem needOrdAllocRegs_lt : ∀ (ord : NeedOrd) {g g' : Comp.Gen Map} {n : Need},
    (needOrdAllocRegs ord : CM Map Need) g = some (n, g') → ∀ q ∈ flattenNeed n, q < g'.re
  | NeedOrd.none, g, g', n, e => by
    unfold needOrdAllocRegs at e; cases e; simp [flattenNeed]
  | NeedOrd.this, g, g', n, e => by
    unfold needOrdAllocRegs at e
    obtain ⟨r, g1, e1, e⟩ := bind_some e
    rw [re_apply] at e1; cases e1; cases e
    intro q hq; simp only [flattenNeed, List.mem_singleton] at hq; subst hq; show g.re < g.re + 1; omega
  | NeedOrd.pair p q, g, g', n, e => by
    unfold needOrdAllocRegs at e
    obtain ⟨h, g1, e1, e⟩ := bind_some e
    obtain ⟨t, g2, e2, e⟩ := bind_some e
    split at e
    · cases e
    · cases e
      have l2 := (kum_needOrdAllocRegs q _ _ _ e2).1
      intro x hx; simp only [flattenNeed, List.mem_append] at hx
      rcases hx with hx | hx
      · exact Nat.lt_of_lt_of_le (needOrdAllocRegs_lt p e1 x hx) l2
      · exact needOrdAllocRegs_lt q e2 x hx
  | NeedOrd.both p q, g, g', n, e => by
    unfold needOrdAllocRegs at e
    obtain ⟨r, g0, e0, e⟩ := bind_some e
    rw [re_apply] at e0; cases e0
    obtain ⟨h, g1, e1, e⟩ := bind_some e
    obtain ⟨t, g2, e2, e⟩ := bind_some e
    split at e
    · cases e
    · cases e
      have l1 := (kum_needOrdAllocRegs p _ h g1 e1).1
      have l2 := (kum_needOrdAllocRegs q _ _ _ e2).1
      intro x hx; simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · have : g.re + 1 ≤ g1.re := l1; omega
      · exact Nat.lt_of_lt_of_le (needOrdAllocRegs_lt p e1 x hx) l2
      · exact needOrdAllocRegs_lt q e2 x hx

/-- **`+re` keeps a fact of the blocks and `drop`** (track C9e), over a lift. -/
theorem kurs_reK {σ : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} {C : ∀ α : Type, CM Map α → Prop} {Sk : Prop} {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (hl : KULift π lf D Xq) (Ki : KUStepsI S Map π lf J C Sk) (hb : C Nat re) {F : Comp.Gen Map → Prop}
    (hF : ∀ g : Comp.Gen Map, F g → F { g with re := g.re + 1 }) (ri : List Nat) :
    kurT π J (fun s => F (π s)) ri (lf re) (fun _ s => F (π s)) (fun r => ri ++ [r]) D Xq :=
  Ki.lift hl hb (kur_post (Dx.re' ri) fun g x g' h e _ => by rw [re_apply] at e; cases e; exact hF g h)

/-- The registers counted where `forlTestO`'s block is emitted: `%3`'s fresh register after the others. -/
def forlRi (reg : Option Nat) (ri : List Nat) (r' : Nat) : List Nat :=
  match reg with
  | Option.none => ri ++ [r']
  | some _ => ri

/-- **`forlTestO` from its three steps** (track CU1): `+forl` (the collapsed register `r` counted, from `I0` to `I1`),
the fresh register of `%3` (`I1` kept), the test's block on the two constant blocks, which pass nothing (`LabNil`), with
the test's register counted (`forlRi`), from `I1` to `J`.  The count is the three steps'; a family that proves the
composite as one step gives `KeepI` of it (`KUStepsG.forlK`), one that follows the three steps gives them here
(`keepI_forlTestO`). -/
theorem kur_forlTestO {σ : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) (St : KUSteps S Map D) (r o : Nat)
    (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (ri : List Nat) {P : σ → Prop} {I0 I1 : σ → Prop}
    {J : Nat × Nat → σ → Prop}
    (hf : KeepI π I0 P [r] (lf (Comp.forl r o : CM Map (Nat × Nat))) noD (fun _ => []) (fun _ => I1))
    (hre : reg = Option.none → KeepI π I1 (fun _ => True) [] (lf (re : CM Map Nat)) noD (fun _ => []) (fun _ => I1))
    (he : ∀ (x : Nat × Nat) (r' : Nat), (∀ q, reg = some q → r' = q) →
      KeepI π I1 (fun s => LabNil x.1 (π s) ∧ LabNil x.2 (π s)) (forlRi reg ri r')
        (lf (emit ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩ : CM Map Nat)) noD (fun _ => []) (fun oc => J (r', oc))) :
    kurT π I0 P (r :: ri) (forlTestO lf r o reg tst) (fun x _ => ∀ q, reg = some q → x.1 = q)
      (fun x => forlRi reg ri x.1) D Xq J := by
  unfold forlTestO
  refine kur_bind (R := fun x s => LabNil x.1 (π s) ∧ LabNil x.2 (π s)) (r1 := fun _ => ri) (J₁ := fun _ => I1)
    (kur_conseq (kur_frame (kur_addI (kur_conseq (hl (kur_post (P := fun _ => True) (St.forl r o)
      fun _ _ _ _ e _ => labNil_forl e)) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) (keepI_ofNoD hf)) ri (F := fun _ => True) (fun _ _ _ _ => trivial))
    (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun y => by simp) (fun _ y => by simp)) fun x => ?_
  have E : ∀ r', (∀ q, reg = some q → r' = q) →
      kurT π I1 (fun s => LabNil x.1 (π s) ∧ LabNil x.2 (π s)) (forlRi reg ri r')
        (lf (emit ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩ : CM Map Nat) >>= fun oc => pure (r', oc))
        (fun x _ => ∀ q, reg = some q → x.1 = q) (fun x => forlRi reg ri x.1) D Xq J := fun r' hr' =>
    kur_bind (J₁ := fun oc => J (r', oc)) (R := fun _ _ => True) (r1 := fun _ => forlRi reg ri r')
      (kur_addI (kur_conseq (hl (Dx.emit0 _ rfl (forlRi reg ri r'))) (fun _ _ => trivial) (fun _ _ h => h)
        (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) (keepI_ofNoD (he x r' hr')))
      fun oc => kur_pure (fun _ _ => hr') (fun _ => Nat.le_refl _)
  cases reg with
  | none =>
    refine kur_bind (kur_addI (kurs_reK Dx hl (kuStepsI_true (S := S)) NC.re'
      (F := fun g => LabNil x.1 g ∧ LabNil x.2 g) (fun _ h => h) ri) (keepI_ofNoD (keepI_nil (hre rfl)))) fun r' => ?_
    exact E r' (fun _ h => nomatch h)
  | some q =>
    simp only [pure_bind]
    exact E q (fun _ h => Option.some.inj h)

/-- **`KeepI` of `forlTestO` from its three steps** (track CU1): a family that keeps `+forl`, `+re` and the test's
block one by one keeps the composite (the instance `KUStepsG.forl` of such a family). -/
theorem keepI_forlTestO {S : Type} [HoonSet S] {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (hl : KULift π lf noD (fun _ => [])) (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (ri : List Nat)
    {P : σ → Prop} {I0 I1 : σ → Prop} {J : Nat × Nat → σ → Prop}
    (hf : KeepI π I0 P [r] (lf (Comp.forl r o : CM Map (Nat × Nat))) noD (fun _ => []) (fun _ => I1))
    (hre : reg = Option.none → KeepI π I1 (fun _ => True) [] (lf (re : CM Map Nat)) noD (fun _ => []) (fun _ => I1))
    (he : ∀ (x : Nat × Nat) (r' : Nat), (∀ q, reg = some q → r' = q) →
      KeepI π I1 (fun s => LabNil x.1 (π s) ∧ LabNil x.2 (π s)) (forlRi reg ri r')
        (lf (emit ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩ : CM Map Nat)) noD (fun _ => []) (fun oc => J (r', oc))) :
    KeepI π I0 P (r :: ri) (forlTestO lf r o reg tst) noD (fun _ => []) J :=
  kur_keepI (kur_forlTestO (S := S) dAx_noD hl kuSteps r o reg tst ri hf hre he)

/-- **`hforl` of `kuStepsGS_of` from the three steps in their elementary forms** (track CU1): a family that keeps
`+forl` on the top goal (C9c's `hforl`), `+re` at every stack and the block of `tail` (`htail`) keeps `forlTestO`. -/
theorem forlTest_of_parts {Γ : Type} {DI : List (GEl S Γ) → GenSf Map → Prop}
    (hforl : ∀ (r o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      ∀ (s : GenSf Map) x s', ForlAt o th s.g → liftS (Comp.forl r o) s = some (x, s') →
      DI ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re [r] → DI ((CGoalL.next laz th, R, γ) :: Gs) s')
    (hre : ∀ Gs : List (GEl S Γ), KeepI GenSf.g (DI Gs) (fun _ => True) [] (liftS (re : CM Map Nat)))
    (htail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) →
      ∀ (s : GenSf Map) o s', TailJ G b s.g → (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) →
      liftS (emit b : CM Map Nat) s = some (o, s') → DI ((G, R, γ) :: Gs) s →
      DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s')
    (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S)
    (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA th)
    (ht : ∀ q y n, getJmps (tst q y n) = [y, n]) (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map)
    (ho : ForlAt o th s.g) (hq : ∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q < s.g.re)
    (e : forlTestO (fun m => liftS m) r o reg tst s = some (x, s'))
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) (gx : GXl s.g.re [r]) :
    DI ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs) s' := by
  unfold forlTestO at e
  obtain ⟨y, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨r', s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨oc, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have D1 := hforl r o laz th R γ Gs hn s y s1 ho e1 D gx
  obtain ⟨c1, -⟩ := liftS_run e1
  have L1 := labNil_forl c1
  have b1 := (kur_rbP ((kuSteps (S := S) (Map := Map)).forl r o) _ _ _ trivial c1).1
  have M : DI ((CGoalL.next laz th, R, γ) :: Gs) s2 ∧ (LabNil y.1 s2.g ∧ LabNil y.2 s2.g) ∧ s1.g.re ≤ s2.g.re ∧
      (reg = Option.none → r' < s2.g.re) ∧ ∀ q, reg = some q → r' = q := by
    cases reg with
    | none =>
      obtain ⟨c2, -⟩ := liftS_run e2
      rw [re_apply] at c2
      simp only [Option.some.injEq, Prod.mk.injEq] at c2
      obtain ⟨rfl, c2⟩ := c2
      refine ⟨hre _ s1 _ s2 trivial e2 D1 (gxd_of_gxl (by simp [GXl])), ?_, ?_, fun _ => ?_, fun _ h => nomatch h⟩
      · rw [← c2]; exact L1
      · rw [← c2]; exact Nat.le_succ _
      · rw [← c2]; exact Nat.lt_succ_self _
    | some q =>
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨D1, L1, Nat.le_refl _, (fun h => nomatch h), fun _ h => Option.some.inj h⟩
  obtain ⟨D2, L2, b2, hr1, hr2⟩ := M
  refine htail _ (fun _ => lazyReg r') (fun _ => rs) (CGoalL.next laz th) R γ Gs rfl (fun j hj => ?_) s2 oc _
    (tailJ_two (ht _ _ _) L2) (fun _ q hq' => ?_) e3 D2
  · rw [show getJmps (Blob.fin _) = _ from ht _ _ _] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · simp only [tailRegs, lazyReg, flattenNeed, List.mem_append, List.mem_singleton] at hq'
    rcases hq' with rfl | hq'
    · cases reg with
      | none => exact hr1 rfl
      | some q0 =>
        rw [hr2 q0 rfl]
        exact Nat.lt_of_lt_of_le (hq q0 (List.mem_append_left _ (by simp))) (Nat.le_trans b1 b2)
    · exact Nat.lt_of_lt_of_le (hq q (List.mem_append_right _ hq')) (Nat.le_trans b1 b2)

/-- **The field `KUStepsG.forl` from `+forl` alone, `+re` and the block of `tail`** (track CU1): the instance of a
family that keeps the three steps one by one (C9c's `forl`, `same` at `+re`, `KUBinI.tail` at the test's block). -/
theorem keepI_forlTest_tail {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} (hl : KULift π lf noD (fun _ => [])) (r o : Nat) (reg : Option Nat)
    (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ' γ : Γ)
    (Gs : List (GEl S Γ)) (ri : List Nat) (ht : ∀ q y n, getJmps (tst q y n) = [y, n])
    (hf : KeepI π (I ((CGoalL.next laz th, R, γ') :: Gs)) (fun s => ForlAt o th (π s)) [r]
      (lf (Comp.forl r o : CM Map (Nat × Nat))) noD (fun _ => []) (fun _ => I ((CGoalL.next laz th, R, γ) :: Gs)))
    (hre : KeepI π (I ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) [] (lf (re : CM Map Nat)))
    (htl : ∀ (x : Nat × Nat) (r' : Nat) (ri' : List Nat),
      KeepI π (I ((CGoalL.next laz th, R, γ) :: Gs))
        (fun s => TailJ (CGoalL.next laz th) ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩ (π s) ∧
          TailR (fun _ => (lazyReg r' : Sure S)) (fun _ => rs) ri' (π s)) ri'
        (lf (emit ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩ : CM Map Nat)) noD (fun _ => [])
        (fun oc => I ((CGoalL.next (ofSure (lazyReg r')) (jmp0 oc), rs.map ofSure ++ R, γ) :: Gs))) :
    KeepI π (I ((CGoalL.next laz th, R, γ') :: Gs))
      (fun s => ForlAt o th (π s) ∧ ∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q ∈ ri) (r :: ri)
      (forlTestO lf r o reg tst) noD (fun _ => [])
      (fun x => I ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs)) :=
  by
  intro s x s' p e i gx
  refine keepI_forlTestO (S := S) hl r o reg tst ri (P := fun s => ForlAt o th (π s))
    (I1 := I ((CGoalL.next laz th, R, γ) :: Gs))
    (J := fun x => I ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs))
    hf (fun _ => hre) (fun y r' hr' => ?_) s x s' p.1 e i gx
  refine keepI_pre (htl y r' (forlRi reg ri r')) fun _ h => ⟨tailJ_two (ht _ _ _) h, fun _ q hq => ?_⟩
  simp only [tailRegs, lazyReg, flattenNeed, List.mem_append, List.mem_singleton] at hq
  refine Or.inl ?_
  rcases hq with rfl | hq
  · cases reg with
    | none => simp [forlRi]
    | some q0 => rw [hr' q0 rfl]; exact p.2 q0 (List.mem_append_left _ (by simp))
  · have := p.2 q (List.mem_append_right _ hq)
    cases reg <;> simp [forlRi, this]

section G
variable {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} {IG : List (GEl S Γ) → σ → Prop}
  {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop}
  {D : Comp.Gen Map → Nat → Nat} {Xq : σ → List Nat}

/-- **`re` puts its register on the top's ghost** (track CU6, CALC-TAIL): `ohRe` at a law of made registers, the step
as it is at the default.  A site of `tail` takes the registers its block reads this way (`KUStepsG.tailI`). -/
theorem KUStepsG.reMake {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {P : σ → Prop} {ri : List Nat} {Q : Nat → σ → Prop}
    {ro : Nat → List Nat} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}
    (h : kurT π (IG ((G, R, γ) :: Gs)) P ri (lf (re : CM Map Nat)) Q ro D X) :
    kurT π (IG ((G, R, γ) :: Gs)) P ri (lf (re : CM Map Nat)) Q ro D X (fun r => IG ((G, R, ohG Oh γ [r]) :: Gs)) :=
  kur_ohMake (I := IG) (Oh := Oh) (fun r => [r]) h (Kg.ohRe.imp fun h s x s' e i => h G R γ Gs s x s' e i)

/-- `+simple-next` on the top goal, with its count (track G1c). -/
theorem KUStepsG.simpleNextK {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq)
    (goal : CGoalL S) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (lf (simpleNextL goal))
      (fun x s => LG x.goal (π s) ∧ NoA x.th) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) :=
  kur_addI (hl (kur_postE (kur_simpleNextL Dx goal) fun _ _ _ _ e => simpleNextL_ends (goalJ_noA_iff.mp hgj) _ _ _ e))
    (keepI_ofNoD (Kg.simpleNext goal R γ Gs hgj))

/-- `+past-if` on the top goal, with its count (track G1c). -/
theorem KUStepsG.pastIfK {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq)
    (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (hn : NoA nex.th)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT π (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (pastIfL snd nex nom region))
      (fun x s => LL x.laz (π s) ∧ NoA x.th) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) :=
  kur_addI (hl (kur_postE (kur_pastIfL Dx snd nex nom region) fun _ _ _ _ e => pastIfL_ends snd hn nom region _ _ _ e))
    (keepI_ofNoD (Kg.pastIf snd nex nom region R γ Gs hn))

/-- `+lazy-bound` on the top goal, with its count (track G1c). -/
theorem KUStepsG.lazyBoundK {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq)
    (nex : NextL S) (region : List Nat) (hn : NoA nex.th) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT π (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (Comp.lazyBound nex region))
      (fun x s => LL x.laz (π s) ∧ NoA x.th) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) :=
  kur_addI (hl (kur_postE (kur_lazyBound Dx nex region) fun _ _ _ _ e => lazyBound_ends nex region _ _ _ e))
    (keepI_ofNoD (Kg.lazyBound nex region R γ Gs hn))

/-- `+forl`, the test's register and the test's block on the top goal, at a label `ForlAt` (track C9c; track CU1: the
one step `forlTestO`), with its count.  Track CU5 (CALC-COL): from the invariant `ColJ` the collapse left: `forl` at the
default `Cs = false`; at `true` the composite `ColForlAt` (`hcf`) from the collapse's start. -/
theorem KUStepsG.forlK {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) (St : KUSteps S Map D)
    {col : NextL S → StateT σ Option (Option (Nat × Nat))} (hcf : SmSel Cs True (ColForlAt π lf IG col Hh Op D Xq fun R Gs _ => TieD Dl Sm R Gs D)) (r o : Nat)
    (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S))
    (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat) (hn : NoA th)
    (ht : ∀ q y n, BlobOk Hh ⟨[], [], tst q y n⟩ Option.none Op ∧ getJmps (tst q y n) = [y, n])
    (hr : ∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q ∈ ri)
    (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (ColJ Cs π Xq D IG col Ac ⟨laz, th⟩ R γ Gs ri (some (r, o))) (fun s => ForlAt o th (π s)) (r :: ri) (forlTestO lf r o reg tst)
      (fun x _ => ∀ q, reg = some q → x.1 = q) (fun x => forlRi reg ri x.1) D Xq
      (fun x => IG ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs)) := by
  have cnt := kur_forlTestO Dx hl St r o reg tst ri (P := fun s => ForlAt o th (π s)) (I0 := fun _ => True)
    (I1 := fun _ => True) (J := fun _ _ => True) keepI_true (fun _ => keepI_true) (fun _ _ _ => keepI_true)
  cases Cs with
  | false =>
    exact kur_addI cnt (keepI_pre (keepI_ofNoD (Kg.forl r o reg tst rs laz th R γ Gs ri hn ht)) fun _ h => ⟨h, hr⟩)
  | true =>
    intro s x s' p e
    obtain ⟨l, b, c, q, -⟩ := cnt s x s' p e
    exact ⟨l, b, c, q, fun ⟨s0, i0, l0, g0, e0⟩ gx =>
      hcf r o reg tst rs laz th R γ Gs ri hn ht hr s0 s x s' i0 hT l0 g0 e0 p gx e⟩

/-- `%4`'s register and increment block after the collapse are `incO`, then the rest (track CU5). -/
theorem incO_bind {σ β : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (pro o : Nat)
    (f : Nat → Nat → StateT σ Option β) :
    (lf (re : CM Map Nat) >>= fun arg =>
      lf (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat) >>= fun o' => f arg o') =
      (incO lf pro o >>= fun x => f x.1 x.2) := by
  simp only [incO, bind_assoc, pure_bind]

/-- **The count of `incO`** (track CU5): the collapsed register `pro` is defined by the block, the fresh `arg` is out. -/
theorem kur_incO (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) (pro o : Nat) :
    kurT π (fun _ => True) (fun _ => True) [pro] (incO lf pro o) (fun _ _ => True) (fun x => [x.1]) D Xq := by
  unfold incO
  refine kur_bind (hl (Dx.re' [pro])) fun arg => ?_
  refine kur_bind (hl (Dx.emit _ ([pro] ++ [arg]) [arg] fun y => by
    simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega)) fun o' => ?_
  exact kur_pure (fun _ _ => trivial) (fun _ => Nat.le_refl _)

/-- **The case `%cons`** over the goal stack (track G1c): a `%done` goal gets its register's tree at a
fresh block (`tail`); on `%pick` a crash block, then the head's run with the tail's tree riding (`tail`,
`kur_bin`); on `%next` `+split` puts the head on top with the tail riding, `+past`, `swap`, `kur_bin`. -/
theorem kur_consG [OpBase Hh Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rp (addD D F) NoA Xq))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq)) (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (p q : Nomm)
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (consG lf cod rp rq p q goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold consG
  refine kur_bind (J₁ := fun goal' => IG ((goal', R, γ) :: Gs))
    (R := fun (goal' : CGoalL S) s => LG goal' (π s) ∧ GoalJ NoA goal') (r1 := fun goal' => sarG goal') ?_
    fun goal' => kur_preA fun hg' => ?_
  · cases goal with
    | done =>
      refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun r => ?_
      refine kur_bind (Kg.tailK hl (Dx.emit0 _ rfl _) (fun _ => lazyReg r) (fun _ => []) _ R γ Gs [[r]] (by blob_ok)
        (by nc_jmps) (fun _ _ => ⟨tailJ_nil rfl, tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq],
          Or.inl (tailJE_nil rfl)⟩) (Or.inl (by tail_site)))
        fun o => ?_
      refine kur_pure (fun g _ => ⟨lg_ofSure _ _ _, goalJ_jmp0⟩) fun y => ?_
      rw [sarG_next, kur_sarR_reg]; simp
    | next laz th => exact kur_pure (fun g h => ⟨h, hgj⟩) (fun y => Nat.le_refl _)
    | pick z o => exact kur_pure (fun g h => ⟨h, hgj⟩) (fun y => Nat.le_refl _)
  · cases goal' with
    | pick z o =>
      refine kur_bind (Kg.tailK hl (Dx.emit0 _ rfl _) (fun _ => Sure.bunt) (fun _ => [Sure.bunt]) _ R γ Gs [] (by blob_ok)
        (by nc_jmps) (fun _ _ => ⟨tailJ_nil rfl, tailR_ri fun _ q hq => by simp [tailRegs, Sure.bunt, flattenNeed] at hq,
          Or.inl (tailJE_nil rfl)⟩) (Or.inl (by tail_site)))
        fun o => ?_
      refine kur_conseq (kur_bin hl St Fg Kg.toKUBinI noA_jmp0 cod p (fun F R' => hp F R' γ Gs) (fun F R' => hq F R' γ Gs) hpa hqa
        (ofSure Sure.bunt) (ofSure Sure.bunt) (jmp0 o) (noA_jmp0 _) region R hT) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
        (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
      rw [kur_sarR_bunt]; exact kur_cnt0 _ y
    | done => exact kur_fail
    | next laz th =>
      refine kur_bind (kur_addI (hl (kur_splitL St ⟨laz, th⟩)) (keepI_ofNoD (Kg.split ⟨laz, th⟩ R γ Gs hg'.th))) fun a => ?_
      rcases a with ⟨hed, tel, o⟩
      refine kur_bind (kur_frame (Kg.toKUBinI.pastK hl St noA_jmp0 cod ⟨hed, jmp0 o⟩ q region rfl (tel :: R) γ Gs) (sarR tel)
        (F := fun s => LL tel (π s)) (boMono_ll tel)) fun nexh => ?_
      exact kur_conseq (kur_preA fun hj => kur_preI (kur_bin hl St Fg Kg.toKUBinI noA_jmp0 cod p (fun F R' => hp F R' γ Gs)
        (fun F R' => hq F R' γ Gs) hpa hqa tel nexh.laz nexh.th hj region R hT) fun s _ i => Fg.swap s i)
        (fun g h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩)
        (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)

/-- **The case `%3`** over the goal stack (track G1c): the collapse keeps the stack, the cell test's
block puts its register's goal on top (`tail`). -/
theorem kur_n3G [OpBase Hh Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (St : KUSteps S Map D)
    {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ∀ nex R γ Gs E, kurT π (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz ++ E) (col nex)
      (fun x s => (∀ p, x = some p → ForlAt p.2 nex.th (π s)) ∧ (x = Option.none → sarR nex.laz = []))
      (fun x => (x.elim [] fun p => [p.1]) ++ E) D Xq
      (ColJ Cs π Xq D IG col Ac nex R γ Gs E))
    (hcf : SmSel Cs True (ColForlAt π lf IG col Hh Op D Xq fun R Gs _ => TieD Dl Sm R Gs D))
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rp (addD D F) NoA Xq))
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n3G lf col rp goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n3G
  cases goal with
  | pick z o =>
    obtain ⟨hz, ho⟩ := goalJ_pick_iff.mp hgj
    refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun r => ?_
    exact kur_tail hl (KRT.app (hp [] R γ Gs) hT) noA_jmp0 _ (Dx.emit0 _ rfl _) (fun _ => lazyReg r) region (fun _ y => by
      simp only [lazyReg, flattenNeed, List.count_append]; omega)
      (keepI_pre (Kg.tailI _ (fun _ => lazyReg r) (fun _ => []) _ R γ Gs _ [[r]] (by blob_ok) (by nc_jmps) (tailDefs_nil fun _ => rfl)
        (Or.inl (by tail_site))) fun _ _ => ⟨tailJ_goal rfl,
        tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq], Or.inl (tailJE_goal rfl)⟩)
  | done =>
    refine kur_bind (kurs_rb (ro := fun _ => []) ((Kg.same _).lift hl ncrh_doneBlocks
      (kur_post (P := fun _ => True) St.doneBlocks fun _ _ _ _ e _ => endLab_doneBlocks e)) fun _ y => kur_cnt0 _ y) fun a => ?_
    rcases a with ⟨o0, o1⟩
    refine kur_bind (Kg.reMake (kurs_reK Dx hl (Kg.same _) ncrh_re (F := fun g => EndLab o0 g ∧ EndLab o1 g)
      (fun _ h => h) _)) fun r => ?_
    exact kur_tail hl (KRT.app (hp [] R γ Gs) hT) noA_jmp0 _ (Dx.emit0 _ rfl _) (fun _ => lazyReg r) region (fun _ y => by
      simp only [lazyReg, flattenNeed, List.count_append]; omega)
      (keepI_pre (Kg.tailI _ (fun _ => lazyReg r) (fun _ => []) _ R γ Gs _ [[r]] (by blob_ok) (by nc_jmps) (tailDefs_nil fun _ => rfl)
        (Or.inl (by tail_site))) fun _ h => ⟨tailJ_two rfl ⟨h.1.labNil, h.2.labNil⟩,
        tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq], Or.inl (tailJE_two rfl h)⟩)
  | next laz th =>
    refine kur_ite _ (KRT.app (hp [] R γ Gs) hT _ _ hgj) (kur_bind (kur_conseq (hc ⟨laz, th⟩ R γ Gs []) (fun _ h => h) (fun _ _ h => h)
      (fun _ => by rw [List.append_nil]; exact Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun a => kur_preA fun _ => ?_)
    rcases a with _ | ⟨r, o⟩
    · exact kur_fail
    · show kurT π _ _ _ (lf (Comp.forl r o : CM Map (Nat × Nat)) >>= _) _ _ D Xq _
      rw [forlTestO_bind3]
      refine kur_bind (kur_conseq (Kg.forlK Dx hl St hcf r o Option.none Termin.clq [] laz th R γ Gs [] hgj.th
        (fun _ _ _ => ⟨by blob_ok, rfl⟩) (fun _ h => by cases h) hT) (fun _ h => h _ rfl) (fun _ _ h => h)
        (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun x => ?_
      exact kur_conseq (KRT.app (hp [] R γ Gs) hT _ region (goalJ_next (noA_jmp0 _))) (fun g _ => lg_ofSure _ _ _)
        (fun _ _ h => h) (fun y => by
          rw [sarG_next, sarR_ofSure]; simp only [lazyReg, flattenNeed, forlRi, List.count_append]; omega)
        (fun _ _ => Nat.le_refl _)

/-- **The case `%4`** over the goal stack (track G1c): as `%3`, the increment's block puts the
argument's goal on top (`tail`). -/
theorem kur_n4G [OpBase Hh Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ∀ nex R γ Gs E, kurT π (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz ++ E) (col nex)
      (fun x s => (∀ p, x = some p → ForlAt p.2 nex.th (π s)) ∧ (x = Option.none → sarR nex.laz = []))
      (fun x => (x.elim [] fun p => [p.1]) ++ E) D Xq
      (ColJ Cs π Xq D IG col Ac nex R γ Gs E))
    (hci : SmSel Cs True (ColIncAt π lf IG col Hh Op D Xq fun R Gs _ => TieD Dl Sm R Gs D))
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rp (addD D F) NoA Xq))
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n4G lf col rp goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n4G
  cases goal with
  | done =>
    refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun res => ?_
    refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun arg => ?_
    exact kur_tail hl (KRT.app (hp [] R γ Gs) hT) noA_jmp0 _ (Dx.emit _ _ [arg] fun y => by
      simp [blockDefs, aliasDst, sarG]; simp only [List.count_cons, List.count_nil]; omega) (fun _ => lazyReg arg) region
      (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega)
      (keepI_pre (Kg.tailI _ (fun _ => lazyReg arg) (fun _ => []) _ R γ Gs _ [[res], [arg]] (by blob_ok) (by nc_jmps) (tailDefs_nil fun _ => rfl)
        (Or.inl (by tail_site))) fun _ _ => ⟨tailJ_nil rfl,
        tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq], Or.inl (tailJE_nil rfl)⟩)
  | pick z o =>
    obtain ⟨hz, ho⟩ := goalJ_pick_iff.mp hgj
    refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun res => ?_
    refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun arg => ?_
    exact kur_tail hl (KRT.app (hp [] R γ Gs) hT) noA_jmp0 _ (Dx.emit _ _ [arg] fun y => by
      simp [blockDefs, aliasDst, sarG]; simp only [List.count_cons, List.count_nil]; omega) (fun _ => lazyReg arg) region
      (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega)
      (keepI_pre (Kg.tailI _ (fun _ => lazyReg arg) (fun _ => []) _ R γ Gs _ [[res], [arg]] (by blob_ok) (by nc_jmps) (tailDefs_nil fun _ => rfl)
        (Or.inl (by tail_site))) fun _ _ => ⟨tailJ_goal rfl,
        tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq], Or.inl (tailJE_goal rfl)⟩)
  | next laz th =>
    refine kur_bind (kur_conseq (hc ⟨laz, th⟩ R γ Gs []) (fun _ h => h) (fun _ _ h => h)
      (fun _ => by rw [List.append_nil]; exact Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun a => kur_preA fun hA => ?_
    by_cases hx : Cs = true ∧ a.isSome = true
    · -- track CU5 (CALC-COL): the collapse answered a register at `Cs = true`: `incO` from the collapse's start
      obtain ⟨rfl, ha⟩ := hx
      obtain ⟨⟨pro, th'⟩, rfl⟩ := Option.isSome_iff_exists.mp ha
      show kurT π _ _ _ ((pure (pro, th') : StateT σ Option (Nat × Nat)) >>= _) _ _ D Xq _
      simp only [pure_bind]
      rw [incO_bind lf pro th' fun arg o => rp (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region]
      refine kur_bind (J₁ := fun x => IG ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs))
        (R := fun _ _ => True) (r1 := fun x => [x.1]) ?_ fun x => ?_
      · intro s x s' p e
        obtain ⟨l, b, c, -, -⟩ := kur_incO Dx hl pro th' s x s' trivial e
        exact ⟨l, b, c, trivial, fun ⟨s0, i0, l0, g0, e0⟩ gx =>
          hci pro th' laz th R γ Gs hgj.th (fun _ => by blob_ok) s0 s x s' i0 hT l0 (by simpa using g0) e0 (p _ rfl)
            (by simpa using gx) e⟩
      · exact kur_conseq (KRT.app (hp [] R γ Gs) hT _ region (goalJ_next (noA_jmp0 _))) (fun g _ => lg_ofSure _ _ _)
          (fun _ _ h => h) (fun y => by rw [sarG_next, sarR_ofSure]; simp [lazyReg, flattenNeed])
          (fun _ _ => Nat.le_refl _)
    refine kur_preI (I' := IG ((CGoalL.next laz th, R, acG Ac γ a) :: Gs)) ?_ fun s _ i => colJ_old hx i
    -- track CU6 (CALC-TAIL): with no register returned, the result's register `r` and `arg` are made (on the ghost)
    refine kur_bind (J₁ := fun x => IG ((CGoalL.next laz th, R, ohGs Oh (acG Ac γ a) (a.elim [[x.1]] fun _ => [])) :: Gs))
      (R := fun x s => ForlAt x.2 th (π s) ∧ ((∀ p, a = some p → p = x) ∧ (a = Option.none → x.2 = th.there)))
      (r1 := fun x => [x.1]) ?_ fun x => ?_
    · cases a with
      | some x => exact kur_pure (fun _ h => ⟨h x rfl, fun p hp => (Option.some.inj hp).symm, fun h => nomatch h⟩) (fun y => Nat.le_refl _)
      | none =>
        refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun r => ?_
        exact kur_ite _ (kur_pure (fun _ _ => ⟨Or.inl rfl, (fun p hp => nomatch hp), fun _ => rfl⟩) (fun y => by simp)) kur_fail
    · rcases x with ⟨pro, th'⟩
      refine kur_preA fun ha => ?_
      refine kur_bind (Kg.reMake (kurs_reK Dx hl (Kg.same _) ncrh_re (F := fun g => ForlAt th' th g) (fun _ h => h) _))
        fun arg => ?_
      exact kur_tail hl (KRT.app (hp [] R γ Gs) hT) noA_jmp0 _ (Dx.emit _ _ [arg] fun y => by
        simp [blockDefs, aliasDst, sarG]; simp only [List.count_cons, List.count_nil]; omega) (fun _ => lazyReg arg) region
        (fun _ y => by simp only [lazyReg, flattenNeed, List.count_append]; omega)
        (keepI_pre (Kg.incK a arg pro th' _ R γ Gs _ (a.elim [[pro]] fun _ => []) ha.1 (by blob_ok) (fun hcs => hA (by
            cases a with
            | none => rfl
            | some _ => exact absurd ⟨hcs, rfl⟩ hx))
            (fun hn => by subst hn; tail_site)
            (fun hs => by cases a with
              | none => cases hs
              | some _ => rfl)) fun _ h => ⟨tailJ_hop rfl hgj.th h,
          tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq],
          fun hn => tailJE_hop rfl hgj.th (ha.2 hn)⟩)

/-- **The case `%5`** over the goal stack (track G1c): the test's block puts the second operand's goal
on top with the first's riding (`tail`), then `kur_bin`. -/
theorem kur_n5G [OpBase Hh Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ∀ nex R γ Gs E, kurT π (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz ++ E) (col nex)
      (fun x s => (∀ p, x = some p → ForlAt p.2 nex.th (π s)) ∧ (x = Option.none → sarR nex.laz = []))
      (fun x => (x.elim [] fun p => [p.1]) ++ E) D Xq
      (ColJ Cs π Xq D IG col Ac nex R γ Gs E))
    (hcf : SmSel Cs True (ColForlAt π lf IG col Hh Op D Xq fun R Gs _ => TieD Dl Sm R Gs D))
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rp (addD D F) NoA Xq))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq)) (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (p : Nomm)
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n5G lf cod col rp rq p goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n5G
  -- track CU6 (CALC-TAIL): the two operand registers are made (on the ghost `γ2`); the test's block takes them off
  -- (`TL`), or `+forl`'s composite keeps the ghost and they are dropped (`ohOff`)
  refine kur_bind (Kg.reMake (kurs_reK Dx hl (Kg.same _) ncrh_re (F := LG goal)
    (fun _ h => by cases goal <;> exact h) _)) fun rp' => ?_
  refine kur_bind (Kg.reMake (kurs_reK Dx hl (Kg.same _) ncrh_re (F := LG goal)
    (fun _ h => by cases goal <;> exact h) _)) fun rq' => ?_
  have TL : ∀ (G : CGoalL S) (b : Blob) (ri : List Nat) (P : σ → Prop), (Cs = true → sarG G = []) → BlobOk Hh b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
      blockDefs b = [] → (∀ y, ([rq'] ++ [rp']).count y ≤ ri.count y) → (∀ s, P s → TailJ G b (π s) ∧ TailJE G b (π s)) →
      TailSite G b (fun _ => lazyReg rq') (fun _ => [lazyReg rp']) [rp', rq'] →
      kurT π (IG ((G, R, ohGs Oh γ [[rp'], [rq']]) :: Gs)) P ri (lf (emit b : CM Map Nat)) (fun _ _ => True) (fun _ => [rq'] ++ [rp']) D Xq
        (fun o => IG ((CGoalL.next (ofSure (lazyReg rq')) (jmp0 o), ofSure (lazyReg rp') :: R, γ) :: Gs)) :=
    fun G b ri P hg hb hj hd hc hP hs => kur_conseq (kur_addI (kur_conseq ((kuStepsI_true (S := S)).lift hl (NC.emit' hb.par hj)
      (Dx.emit0 b hd ri)) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
      (keepI_ofNoD (Kg.tailI b (fun _ => lazyReg rq') (fun _ => [lazyReg rp']) G R γ Gs ri [[rp'], [rq']] hb hj (tailDefs_nil hg) (Or.inl hs))))
      (fun s p => ⟨(hP s p).1, tailR_ri fun _ q hq => mem_of_count_le hc (by simpa [tailRegs, lazyReg, flattenNeed] using hq),
        Or.inl (hP s p).2⟩)
      (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ y => hc y)
  refine kur_bind (J₁ := fun o => IG ((CGoalL.next (ofSure (lazyReg rq')) (jmp0 o), ofSure (lazyReg rp') :: R, γ) :: Gs))
    (R := fun _ _ => True) (r1 := fun _ => [rq'] ++ [rp']) ?_ fun o => ?_
  · have hc' : ∀ (x : Nat) y, ([rq'] ++ [rp']).count y ≤ (sarG goal ++ [rp'] ++ [rq']).count y := fun _ y => by
      simp only [List.count_append]; omega
    cases goal with
    | pick z o =>
      obtain ⟨hz, ho⟩ := goalJ_pick_iff.mp hgj
      exact TL _ _ _ _ (fun _ => rfl) (by blob_ok) (by nc_jmps) rfl (hc' 0) (fun _ _ => ⟨tailJ_goal rfl, tailJE_goal rfl⟩)
        (by tail_site)
    | done =>
      refine kur_bind (kurs_rb (ro := fun _ => sarG (CGoalL.done : CGoalL S) ++ [rp'] ++ [rq'])
        ((Kg.same _).lift hl ncrh_doneBlocks (kur_post (P := fun _ => True) St.doneBlocks fun _ _ _ _ e _ => endLab_doneBlocks e))
        fun _ _ => Nat.le_refl _) fun a => ?_
      rcases a with ⟨o0, o1⟩
      exact TL _ _ _ _ (fun _ => rfl) (by blob_ok) (by nc_jmps) rfl (hc' 0)
        (fun _ h => ⟨tailJ_two rfl ⟨h.1.labNil, h.2.labNil⟩, tailJE_two rfl h⟩) (by tail_site)
    | next laz th =>
      refine kur_bind (kur_conseq (hc ⟨laz, th⟩ R (ohGs Oh γ [[rp'], [rq']]) Gs ([rp'] ++ [rq']))
        (fun _ h => h) (fun _ _ h => h)
        (fun y => by simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun a => kur_preA fun hA => ?_
      rcases a with _ | ⟨r, o⟩
      · refine kur_preI (I' := IG ((CGoalL.next laz th, R, ohGs Oh γ [[rp'], [rq']]) :: Gs)) ?_ fun s _ i => colJ_none i
        exact kur_ite _ (TL _ _ _ _ (fun _ => hA rfl) (by blob_ok) (by nc_jmps) rfl (fun y => by
          simp only [Option.elim, List.nil_append, List.count_append]; omega)
          (fun _ _ => ⟨tailJ_hop rfl hgj.th (Or.inl rfl), tailJE_hop rfl hgj.th rfl⟩) (by tail_site)) kur_fail
      · show kurT π _ _ _ (lf (Comp.forl r o : CM Map (Nat × Nat)) >>= _) _ _ D Xq _
        rw [forlTestO_bind5]
        refine kur_bind (kur_conseq (Kg.forlK Dx hl St hcf r o (some rq') (Termin.eqq rp') [lazyReg rp'] laz th R (ohGs Oh γ [[rp'], [rq']]) Gs
          ([rp'] ++ [rq']) hgj.th (fun _ _ _ => ⟨by blob_ok, rfl⟩) (fun q hq => by
            simp [lazyReg, flattenNeed] at hq; rcases hq with rfl | rfl <;> simp) hT) (fun _ h => h _ rfl) (fun _ _ h => h)
          (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun x => ?_
        refine kur_pure (fun _ _ => trivial) (fun y => by simp only [forlRi, List.count_append]; omega) fun _ hx i => ?_
        rw [← hx rq' rfl]; exact Kg.ohOffI (Kg.ohOffI i)
  · refine kur_conseq (kur_bin hl St Fg Kg.toKUBinI noA_jmp0 cod p (fun F R' => hp F R' γ Gs) (fun F R' => hq F R' γ Gs) hpa hqa
      (ofSure (lazyReg rq')) (ofSure (lazyReg rp')) (jmp0 o) (noA_jmp0 _) region R hT) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
      (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
    rw [kur_sarR_reg, kur_sarR_reg]; exact Nat.le_refl _

/-- **The goal of a `%6` at a goal with no register, parked** (track DF2, CALC-DF): pushed twice by `GFam.dup0` with no
top predicate, by `KUStepsG.park` (the parked element marked) under one. -/
theorem kg_park {Γ σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {IG : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool}
    {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)}
    {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)} {Ns : Bool}
    {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)}
    (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr Ok Ns Pm Tp Fk Cs Oh Rj Te Dl Mg)
    {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ) (hG : ∀ laz th, G ≠ CGoalL.next laz th)
    (i : IG ((G, R, γ) :: Gs) s) : IG ((G, [], γ) :: (G, [], γ) :: (G, R, pkG Tp Pm γ) :: Gs) s := by
  cases Tp with
  | none => exact Fg.dup0 s hG (Fg.dup0 s hG i)
  | some p => exact Kg.park s hG i

/-- **The case `%6` for a goal with no register** (`%pick`, `%done`): both branches from the goal,
their results under one fork at two fresh hops, `+past`, the test for `%pick`, the tail `fin`.  Track
G1c: over the goal stack: the goal is pushed twice with no rider (`dup0`), branch 1 runs on top, branch 0
over its result (`perm`), the first hop retargets branch 0's tree (`hop`), the second joins the two
under the `%pick` goal of the hops with the goal's riders (`join`), `+past` of the rider, the test,
`fin` from the test's result with the fork tree riding. -/
theorem kur_n6G [OpBase Hh Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (Ss : KUStepsS S Map D) (cod : Bell → Option Bool)
    {fin : NextL S → Lazy S → StateT σ Option (NextL S)}
    (hfin : ∀ nexCond lazy R γ Gs, NoA nexCond.th → TieD Dl Sm R Gs D → kurT π (IG ((nexCond.goal, lazy :: R, γ) :: Gs))
      (fun s => LL nexCond.laz (π s) ∧ LL lazy (π s)) (sarR nexCond.laz ++ sarR lazy)
      (fin nexCond lazy) (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)))
    {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rp (addD D F) NoA Xq))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq)) (hr : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rr (addD D F) NoA Xq))
    (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (hra : RunJ NoA rr) (p : Nomm) (goal : CGoalL S)
    (hg : sarG goal = []) (hgn : ∀ laz th, goal ≠ CGoalL.next laz th) (region : List Nat) (hgj : GoalJ NoA goal)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hrj : ∀ sp nex1 s4 nex0 s, rr goal region sp = some (nex1, s4) → rq goal region s4 = some (nex0, s) →
      Rj goal sp nex1 s4 nex0 s)
    (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n6G lf cod fin rp rq rr p goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n6G
  -- branch 1 from the goal pushed twice (`dup0`), from a fresh ghost `γ1` (`kur_reset`)
  -- track CU1: the top predicate of `γ` (the arm's ghost) and of `γ1` (branch 1's) ride to `perm` and to `hopJoin`
  -- track CU5 (CALC-JOIN), track CU6 (CALC-JOIN2): the state of the park `sp` (branch 1's start), the family there
  -- before the park and at branch 1's start, and the two branch runs ride to `hopJoin` (`kur_past`)
  refine kur_preI (I' := fun s => IG ((goal, [], γ) :: (goal, [], γ) :: (goal, R, pkG Tp Pm γ) :: Gs) s ∧ TpSel Tp γ ∧
      IG ((goal, R, γ) :: Gs) s) ?_
    fun s _ i => ⟨kg_park Fg Kg s hgn i, Fg.top s i, i⟩
  refine kur_resetA (Rk := fun _ _ => True) (C := fun _ => True) (fun s i => (Fg.reset s i).imp fun _ h => ⟨h, trivial⟩)
    (fun _ _ _ _ => trivial) ⟨γ, trivial⟩ fun γ1 _ => ?_
  refine kur_bindE (kur_past _ (kur_conseq (kur_frame (KRT.app (hr [] [] γ1 ((goal, [], γ) :: (goal, R, pkG Tp Pm γ) :: Gs)) (hT.le fun g y => by tie_arith [hg]) goal region hgj) []
    (F := fun s => LG goal (π s)) (boMono_lg goal))
    (fun s h => ⟨h, h⟩) (fun _ _ h => h) (fun y => by simp) (fun _ _ => Nat.le_refl _)))
    (hra.ends region hgj) fun nex1 hn1 => ?_
  -- what rides from branch 1's run: its start `sp` with the family there, its equation, `bo` and `re`
  let B1 : σ → Prop := fun s4 => ∃ sp, (TpSel Tp γ ∧ IG ((goal, R, γ) :: Gs) sp) ∧
    IG ((goal, [], γ1) :: (goal, [], γ) :: (goal, R, pkG Tp Pm γ) :: Gs) sp ∧ rr goal region sp = some (nex1, s4) ∧
    (π sp).bo ≤ (π s4).bo ∧ (π sp).re ≤ (π s4).re
  -- branch 0 on top (`perm`), from a fresh ghost `γ0`; `join` reads both
  refine kur_preI (I' := fun s => IG ((goal, [], γ) :: (nex1.goal, [], γ1) :: (goal, R, pkG Tp Pm γ) :: Gs) s ∧
      (TpSel Tp γ1 ∧ TpSel Tp γ) ∧ B1 s) ?_
    fun s _ i => let ⟨sp, h, i1, r⟩ := i.2
      ⟨Fg.permTop s (List.Perm.swap (goal, [], γ) (nex1.goal, [], γ1) ((goal, R, pkG Tp Pm γ) :: Gs)) h.1 i.1,
        ⟨Fg.top sp i1, h.1⟩, sp, h, i1, r⟩
  refine kur_resetA (Rk := fun _ _ => True) (C := fun _ => True) (fun s i => (Fg.reset s i).imp fun _ h => ⟨h, trivial⟩)
    (fun _ _ _ _ => trivial) ⟨γ, trivial⟩ fun γ0 _ => ?_
  refine kur_bindE (kur_past _ (kur_conseq (kur_frameX (KRT.app (hq (sarR nex1.laz) [] γ0 ((nex1.goal, [], γ1) :: (goal, R, pkG Tp Pm γ) :: Gs)) (hT.le fun g y => by tie_arith [hg]) goal region hgj)
    (sarR nex1.laz) (fun _ => Nat.le_refl _) (F := fun s => LL nex1.laz (π s)) fun g g' _ => boMono_ll _ g g') (fun s h => ⟨h.2, h.1⟩) (fun _ _ h => h) (fun y => by rw [hg]; simp)
    (fun _ _ => Nat.le_refl _))) (hqa.ends region hgj) fun nex0 hn0 => ?_
  have F01 : BoMono π fun s => LL nex0.laz (π s) ∧ LL nex1.laz (π s) :=
    fun s s' k h => ⟨boMono_ll _ s s' k h.1, boMono_ll _ s s' k h.2⟩
  -- branch 0's hop and the join as one step (`hopJoin`): the state before the hop rides to the join
  refine kur_bind (kur_emitF Dx hl F01 _ _ rfl
    (J' := fun y s1 => ∃ s0, IG ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (goal, R, pkG Tp Pm γ) :: Gs) s0 ∧
      lf (emit (⟨[], [], Termin.hop nex0.th⟩ : Blob) : CM Map Nat) s0 = some (y, s1) ∧
      ∃ s4, ((TpSel Tp γ1 ∧ TpSel Tp γ) ∧ B1 s4) ∧
        IG ((goal, [], γ0) :: (nex1.goal, [], γ1) :: (goal, R, pkG Tp Pm γ) :: Gs) s4 ∧
        rq goal region s4 = some (nex0, s0) ∧ (π s4).bo ≤ (π s0).bo ∧ (π s4).re ≤ (π s0).re)
    (fun s x s' _ e i _ => ⟨s, i.1, e, i.2⟩)) fun yes => ?_
  refine kur_bind (kur_emitF Dx hl (F := fun s => yes < (π s).bo ∧ (LL nex0.laz (π s) ∧ LL nex1.laz (π s)))
    (fun s s' k h => ⟨Nat.lt_of_lt_of_le h.1 k, F01 s s' k h.2⟩) _ _ rfl
    (fun s1 n s' _ e i _ => by
      obtain ⟨s0, i0, e0, s4, ⟨⟨t1, t⟩, sp, ⟨_, ip⟩, ip1, e1, b1, r1⟩, i4, e4, b4, r4⟩ := i
      exact ((Kg.hopJoin _ _ nex0.laz nex1.laz nex0.th nex1.th goal γ0 γ1 R γ Gs (by blob_ok) (by nc_jmps) rfl (by blob_ok) (by nc_jmps) rfl
        (fun _ => hg) hgn rfl rfl s0 yes s1 n s' e0 e
        (TpOn.of ⟨sp, ip, ip1, Nat.le_trans b1 b4, Nat.le_trans r1 r4, s4, nex1, nex0, hrj sp nex1 s4 nex0 s0 e1 e4,
          rfl, rfl, i4⟩) i0).app t1).app t)) fun nuh => ?_
  have F3 : BoMono π fun s => nuh < (π s).bo ∧ (yes < (π s).bo ∧ (LL nex0.laz (π s) ∧ LL nex1.laz (π s))) :=
    fun s s' k h => ⟨Nat.lt_of_lt_of_le h.1 k, Nat.lt_of_lt_of_le h.2.1 k, F01 s s' k h.2.2⟩
  refine kur_bind (kurs_rbF F3 (rbs_liftS hl (Kg.same _) (ncrh_setTag _ _) (Dx.setTag _ _)) _) fun _ => ?_
  refine kur_bind (kurs_rbF F3 (rbs_liftS hl (Kg.same _) (ncrh_setTag _ _) (Dx.setTag _ _)) _) fun _ => ?_
  refine kur_ite _ kur_fail (kur_ite _ kur_fail ?_)
  refine kur_bind (kur_conseq (kur_addI ((kuStepsI_true (S := S)).lift hl (NC.liftO' _)
      (kur_pastFork Ss cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
      (keepI_ofNoD (keepI_nil (Kg.pastFork cod _ p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) R γ Gs))))
    (fun s h => ll_fork1 h.2.1 h.1 h.2.2.1 h.2.2.2) (fun _ _ h => h)
    (fun y => by rw [sarR_fork1]; exact Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun lazy => ?_
  refine kur_bindE (kur_conseq (kur_frameX (KRT.app (hp (sarR lazy) (lazy :: R) γ Gs) (hT.le fun g y => by tie_arith) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region goalJ_pick0)
    (sarR lazy) (fun _ => Nat.le_refl _) (F := fun s => LL lazy (π s)) fun g g' _ => boMono_ll _ g g') (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (fun y => by simp [sarG]) (fun _ _ => Nat.le_refl _)) (hpa.ends region goalJ_pick0) fun nexCond hc => ?_
  exact hfin nexCond lazy R γ Gs hc hT

/-- **The case `%10`** over the goal stack (track G1c): `+simple-next`, `+into` puts the replaced part on
top with the rest riding, `+past`, `swap`, `kur_bin`. -/
theorem kur_n10G (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {rv rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hv : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rv (addD D F) NoA Xq))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq)) (hva : RunJ NoA rv) (hqa : RunJ NoA rq) (a : Nat) (v q : Nomm)
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n10G lf cod rv rq a v q goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n10G
  refine kur_bind (Kg.simpleNextK Dx hl goal hgj R γ Gs) fun next => kur_preA fun hn => ?_
  refine kur_bind (kur_addI (hl (kur_intoL St next a)) (keepI_ofNoD (Kg.into next a R γ Gs hn))) fun x => ?_
  rcases x with ⟨don, rec, o⟩
  refine kur_bind (kur_conseq (kur_frame ((Kg.toKUBinI.pastK hl St noA_jmp0 cod ⟨rec, jmp0 o⟩ v region rfl (don :: R) γ Gs))
    (sarR don) (F := fun s => LL don (π s)) (boMono_ll _)) (fun g h => ⟨h.2, h.1⟩) (fun _ _ h => h)
    (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun nexR => ?_
  exact kur_conseq (kur_preA fun hj => kur_preI (kur_bin hl St Fg Kg.toKUBinI noA_jmp0 cod q (fun F R' => hq F R' γ Gs)
    (fun F R' => hv F R' γ Gs) hqa hva don nexR.laz nexR.th hj region R hT) fun s _ i => Fg.swap s i)
    (fun g h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩)
    (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)

/-- **The static hint** over the goal stack (track G1c): the hint's hops retarget the top's tree. -/
theorem kur_n11sG [OpBase true Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck true Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (snd : Nomm → NeedOrd → Bool)
    {rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq))
    (hqa : RunJ NoA rq) (tag : Nat) (q : Nomm) (body : Noun) (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n11sG lf snd rq tag q body goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n11sG
  refine kur_ite _ (KRT.app (hq [] R γ Gs) hT goal region hgj) ?_
  refine kur_bind (Kg.simpleNextK Dx hl goal hgj R γ Gs) fun nex => kur_preA fun hn => ?_
  refine kur_bind (Kg.pastIfK Dx hl snd nex q region hn R γ Gs) fun nex' => kur_preA fun hn' => ?_
  refine kur_bind (kur_emitF Dx hl (boMono_ll nex'.laz) _ _ rfl (keepI_pre (Kg.hop _ nex'.laz nex'.th R γ Gs (by blob_ok) (by nc_jmps) rfl)
      fun _ h => okSel_hopFree (fun op hop => by rw [List.mem_singleton.mp hop]; exact ⟨rfl, rfl⟩) h))
    fun epil => ?_
  refine kur_bindE (kur_conseq (KRT.app (hq [] R γ Gs) hT (CGoalL.next nex'.laz (jmp0 epil)) region goalJ_jmp0) (fun s h => h.2)
    (fun _ _ h => h) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) (hqa.ends region goalJ_jmp0) fun nexFol hf => ?_
  refine kur_bind (Kg.lazyBoundK Dx hl nexFol region hf R γ Gs) fun nexFol2 => kur_preA fun hf2 => ?_
  refine kur_bind (kur_emitF Dx hl (boMono_ll nexFol2.laz) _ _ rfl
    (keepI_pre (Kg.hop _ nexFol2.laz nexFol2.th R γ Gs (by blob_ok) (by nc_jmps) rfl)
      fun _ h => okSel_hopFree (fun op hop => by rw [List.mem_singleton.mp hop]; exact ⟨rfl, rfl⟩) h)) fun prol => ?_
  exact kur_pure (fun s h => h.2) (fun y => Nat.le_refl _)

/-- **The dynamic hint** over the goal stack (track G1c): the hint's hops retarget the top's tree; the
toke's run with the formula's tree riding (`shelve`; at the prologue `tail`), `+copy`. -/
theorem kur_n11dG [OpBase true Op] [HintOk Op Hg] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck true Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (St : KUSteps S Map D) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    {rh rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hh : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rh (addD D F) NoA Xq))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq)) (hha : RunJ NoA rh) (hqa : RunJ NoA rq) (tag : Nat)
    (h q : Nomm) (body : Noun) (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial)
    (hte : Hg = none → Te := by first | exact fun _ => trivial | exact fun h => Or.inr (Or.inl h)) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n11dG lf cod snd rh rq tag h q body goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n11dG
  refine kur_ite _ ?_ ?_
  · refine kur_bindE (KRT.app (hq [] R γ Gs) hT goal region hgj) (hqa.ends region hgj) fun nexFol hf => ?_
    refine kur_ite _ (kur_pure (fun s h => h) (fun y => Nat.le_refl _)) ?_
    refine kur_bind ((Kg.toKUBinI.pastK hl St noA_jmp0 cod nexFol h region hf R γ Gs)) fun nexFol' => kur_preA fun hf' => ?_
    refine kur_bindE (kur_preI (kur_conseq (kur_frameX (KRT.app (hh (sarR nexFol'.laz) (nexFol'.laz :: R) γ Gs) (hT.le fun g y => by tie_arith)
      (CGoalL.next (ofSure Sure.bunt) nexFol'.th) region (goalJ_next hf')) (sarR nexFol'.laz) (fun _ => Nat.le_refl _)
      (F := fun s => LL nexFol'.laz (π s)) fun g g' _ => boMono_ll _ g g')
      (fun s h => ⟨lg_ofSure _ _ _, h⟩) (fun _ _ h => h) (fun y => by rw [sarG_next, kur_sarR_bunt]; simp)
      (fun _ _ => Nat.le_refl _)) fun s _ i => Fg.shelve s i) (hha.ends region (goalJ_next hf')) fun nexToke ht => ?_
    exact (Kg.toKUBinI.copyK hl St nexToke nexFol'.laz ht R γ Gs)
  · refine kur_bind (Kg.simpleNextK Dx hl goal hgj R γ Gs) fun nex => kur_preA fun hn => ?_
    refine kur_bind (Kg.pastIfK Dx hl snd nex q region hn R γ Gs) fun nex' => kur_preA fun hn' => ?_
    -- track CU5 (CALC-HOP): `re` puts `toke` on the top's ghost (`ohRe`), the epilogue takes it off (`epilO`)
    refine kur_bind (kur_ohMake (I := IG) (Oh := Oh) (fun toke => [toke]) (kurs_kuF hl (Kg.same _) (boMono_ll nex'.laz) ncrh_re (Dx.re' _))
      (Kg.ohRe.imp fun h s x s' e i => h _ R γ Gs s x s' e i)) fun toke => ?_
    refine kur_bind (kur_emitF Dx hl (boMono_ll nex'.laz) _ _ rfl (Kg.epilI (Pole.hde tag toke body) [toke] nex'.laz nex'.th R γ Gs trivial hn'
      rfl (fun z hz => by simpa [OpsRF, aliasReads, aliasDst, Opt.poleRegs] using hz)
      fun e => (HintOk.blob e (op := Pole.hde tag toke body) trivial _).1)) fun epil => ?_
    refine kur_bindE (kur_conseq (kur_frameX (KRT.app (hq [toke] R (hgG Hg γ (Pole.hde tag toke body)) Gs) (hT.le fun g y => by tie_arith) (CGoalL.next nex'.laz (jmp0 epil)) region goalJ_jmp0) [toke]
      (fun _ => Nat.le_refl _) (F := fun _ => True) (fun _ _ _ _ _ => trivial)) (fun s h => ⟨h.2, trivial⟩) (fun _ _ h => h.1)
      (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) (hqa.ends region goalJ_jmp0) fun nexFol1 hf1 => ?_
    refine kur_bind (kur_conseq (kur_frame (Kg.lazyBoundK Dx hl nexFol1 region hf1 R (hgG Hg γ (Pole.hde tag toke body)) Gs) [toke]
      (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1)
      (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nexFol2 => kur_preA fun hf2 => ?_
    refine kur_bind (kur_preI (kur_addI (kurs_kuF hl (kuStepsI_true (S := S)) (boMono_ll nexFol2.laz)
      (NC.emit' rfl (by nc_jmps)) (Dx.emit0 _ rfl _)) (keepI_ofNoD (keepI_pre (Kg.prolI (Pole.hde tag toke body) nexFol2.th (fun _ => lazyReg toke)
        (CGoalL.next (ofSure Sure.bunt) nexFol2.th) (nexFol2.laz :: R) γ Gs _ trivial hf2
        (fun e => (HintOk.blob e (op := Pole.hde tag toke body) trivial _).2) (fun _ => kur_sarR_bunt) hte) fun _ _ => ⟨tailJ_goal rfl,
          tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; simp [hq]⟩)))
      fun s _ i => Fg.shelve s i) fun prol => ?_
    refine kur_bindE (kur_conseq (kur_frameX (KRT.app (hh (sarR nexFol2.laz) (nexFol2.laz :: R) γ Gs) (hT.le fun g y => by tie_arith) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol))
      region goalJ_jmp0) (sarR nexFol2.laz) (fun _ => Nat.le_refl _) (F := fun s => LL nexFol2.laz (π s))
      fun g g' _ => boMono_ll _ g g') (fun s h => ⟨lg_ofSure _ _ _, h⟩)
      (fun _ _ h => h) (fun y => by rw [sarG_next, kur_sarR_reg]; simp only [List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) (hha.ends region goalJ_jmp0) fun nexToke ht => ?_
    exact (Kg.toKUBinI.copyK hl St nexToke nexFol2.laz ht R γ Gs)

/-- **The case `%12`** over the goal stack (track G1c): `+simple-next`, `+kerf` (`hkf`: the kerned
register's goal on top), the spy's block puts the path's goal on top with the reference's riding
(`tail`), `kur_bin`. -/
theorem kur_n12G [OpBase Hh Op] (Dx : DAx (Map := Map) D) (hl : KULift π lf D Xq) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf IG Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {kf : NextL S → StateT σ Option (Nat × Nat)}
    (hkf : ∀ nex R γ Gs, NoA nex.th → TieD Dl Sm R Gs D → kurT π (IG ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (kf nex)
      (fun _ _ => True) (fun x => [x.2]) D Xq
      (fun x => IG ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)))
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rp (addD D F) NoA Xq))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) π IG R γ Gs rq (addD D F) NoA Xq)) (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (p : Nomm)
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT π (IG ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (n12G lf cod kf rp rq p goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D Xq (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold n12G
  refine kur_bind (Kg.simpleNextK Dx hl goal hgj R γ Gs) fun nex => kur_preA fun hn => ?_
  refine kur_bind (kur_conseq (hkf nex R γ Gs hn hT) (fun _ h => h) (fun _ _ h => h) (fun y => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) fun x => ?_
  rcases x with ⟨out, pro⟩
  refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun rPath => ?_
  refine kur_bind (Kg.reMake (kurs_ku hl (Kg.same _) ncrh_re (Dx.re' _))) fun rRef => ?_
  refine kur_bind (Kg.tailK hl (ro := [rPath] ++ [rRef])
    (Dx.emit _ _ _ fun y => by
      simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega)
    (fun _ => lazyReg rPath) (fun _ => [lazyReg rRef]) _ R γ Gs [[rPath], [rRef]] (by blob_ok) (by nc_jmps) (fun _ _ => ⟨tailJ_goal rfl,
      tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; rcases hq with rfl | rfl <;> simp,
      Or.inl (tailJE_goal rfl)⟩) (Or.inl (by tail_site))
    (hd := fun _ q hq => by simpa [sarG, sarR_ofSure, flattenNeed, blockDefs, aliasDst] using hq)) fun oSpy => ?_
  refine kur_conseq (kur_bin hl St Fg Kg.toKUBinI noA_jmp0 cod p (fun F R' => hp F R' γ Gs) (fun F R' => hq F R' γ Gs) hpa hqa
    (ofSure (lazyReg rPath)) (ofSure (lazyReg rRef)) (jmp0 oSpy) (noA_jmp0 _) region R hT)
    (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
  rw [kur_sarR_reg, kur_sarR_reg]; simp only [List.count_append]; omega

end G

/-! ## The soft run's own cases -/

theorem rb_simpleNextL (goal : CGoalL S) : RB (Map := Map) (simpleNextL goal) := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact rb_pure _
  | done => exact rb_bind rb_re fun _ => rb_bind (rb_emit _) fun _ => rb_pure _
  | pick z o => exact rb_bind rb_re fun _ => rb_bind (rb_emit _) fun _ => rb_pure _

/-- **The steps over a stack at a constant family** (track G1; G1c: every field): each field of
`KUStepsGS` at `fun _ => I` is a field of `KUStepsIS` (the steps that change the top are neutral at a
constant family), of `KUForkI` (`+fork`, `+fork-sure`, `+sect`), or the soft step's own lemma
(`kurs_lazyShutS`, `kurs_kerfS`, `kurs_softBond`, `kurs_medeLS`); the laws hold by `id`. -/
theorem KUStepsIS.toG {Γ : Type} (Ki : KUStepsIS S Map I Rq) (Kf : KUForkI S Map GenSf.g (fun m => liftS m) I) :
    KUStepsGS (Γ := Γ) S Map (fun _ => I) Rq where
  toKUBinI := Ki.bin (kuSteps (S := S) (Map := Map))
  same _ := Ki.toKUStepsI.weak (fun _ _ h => (NCRh.ncr h).1) False.elim
  sameS _ := Ki.weak (fun _ _ h => (NCRh.ncr h).1) False.elim
  forl r o reg tst rs laz th _ _ _ ri hn ht := keepI_forlTestO (S := S) (kuLift_liftS (Rq := fun _ => [])) r o reg tst ri
    (fun s x s' _ e i gx => Ki.forl trivial r o s x s' trivial e i gx)
    (fun _ => Ki.neutral (P := fun _ => True) NC.re' fun g x g' _ e => rb_re g x g' e)
    (fun x r' _ => Ki.neutral (P := fun g => LabNil x.1 g ∧ LabNil x.2 g) (NC.emit' rfl (fun j hj => by
      rw [show getJmps (Blob.fin ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩) = _ from (ht _ _ _).2] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl)) fun g x g' _ e => rb_emit _ g x g' e)
  collapse nex _ _ _ := keepI_pre (kur_keepI (kurs_collapseLazyAtomLS0 Ki nex)) fun _ _ => trivial
  split nex _ _ _ hj := Ki.neutral (nc_splitL nex hj) (kur_rbP (kur_splitL kuSteps nex))
  into nex axe _ _ _ hj := Ki.neutral (nc_intoL nex axe hj) (kur_rbP (kur_intoL kuSteps nex axe))
  simpleNext goal _ _ _ hg := Ki.neutral (nc_simpleNextL goal hg) (kur_rbP (kur_simpleNextL dAx_noD goal))
  pastIf snd nex nom region _ _ _ hj := Ki.neutral (nc_pastIfL snd nex nom region hj)
    (kur_rbP (kur_pastIfL dAx_noD snd nex nom region))
  lazyBound nex region _ _ _ hj := Ki.neutral (nc_lazyBound nex region hj) (kur_rbP (kur_lazyBound dAx_noD nex region))
  copyAll nex bys _ _ _ hj := Ki.neutral (nc_copyAll bys nex hj) (kur_rbP (kur_copyAll kuSteps bys nex))
  leaf env sup nm goal region _ _ _ hn hg := by
    rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
    · exact Ki.neutral (nc_runLC_n0 env sup ax goal region hg) (kur_rbP (kur_runN0 dAx_noD env sup ax goal region))
    · exact Ki.neutral (nc_runLC_n1 env sup k goal region hk) (kur_rbP (kur_runN1 dAx_noD kuSteps env sup k goal region))
  hop b _ _ _ _ _ hb hj _ := Ki.neutral (P := fun _ => True) (NC.emit' hb hj) fun g x g' _ e => rb_emit b g x g' e
  fork nex rc _ _ _ := Kf.fork nex rc
  forkSure laz th _ _ _ _ _ := fun s x s' _ e i gx => by
    unfold forkSureO at e
    obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
    obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
    obtain ⟨p, s3, e3, e⟩ := stateT_bind_some e
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have ro : ∀ {s s' : GenSf Map} {o : Nat}, liftS (oo : CM Map Nat) s = some (o, s') → s'.g.re = s.g.re := fun e => by
      unfold liftS at e
      obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
      cases h'; cases e'; rfl
    have gl := gxl_of_gxd gx
    have i1 := Ki.neutral (P := fun _ => True) (ri := []) NC.oo' (fun g x g' _ e => rb_oo g x g' e) s o0 s1 trivial e1 i
      (gxd_of_gxl (by simp [GXl]))
    have i2 := Ki.neutral (P := fun _ => True) (ri := []) NC.oo' (fun g x g' _ e => rb_oo g x g' e) s1 o1 s2 trivial e2 i1
      (gxd_of_gxl (by simp [GXl]))
    exact Kf.forkSure laz.sure th.there o0 o1 s2 p s3 trivial e3 i2 (gxd_of_gxl (by rw [ro e2, ro e1]; exact gl))
  sect _ _ nex0 nex1 _ _ th0 th1 rb cb cw _ _ _ _ _ _ _ _ _ := fun s x s' _ e i gx =>
    Kf.sect nex0 nex1 th0.there th1.there rb cb cw s x s' trivial e i gx
  hopJoin b0 b _ _ _ _ _ _ _ _ _ _ hb0 hj0 _ hb hj _ _ _ _ _ s y s1 n s' e0 e _ i :=
    Ki.neutral (P := fun _ => True) (ri := []) (NC.emit' hb hj) (fun g x g' _ e => rb_emit b g x g' e) s1 n s' trivial e
      (Ki.neutral (P := fun _ => True) (ri := []) (NC.emit' hb0 hj0) (fun g x g' _ e => rb_emit b0 g x g' e) s y s1 trivial e0 i
        (gxd_of_gxl (by simp [GXl]))) (gxd_of_gxl (by simp [GXl]))
  pastFork cod laz nom _ _ _ _ := Ki.neutral (P := fun _ => True) (ri := []) (NC.liftO' (pastFork cod laz nom))
    fun g x g' _ e => rb_liftO _ g x g' e
  lazyShut o laz _ _ _ _ := keepI_pre (kur_keepI (kurs_lazyShutS Ki dAx_noD o laz)) fun _ h => h.1
  kerf nex _ _ _ hj := kur_keepI (kurs_kerfS Ki dAx_noD nex hj)
  softBond nex region _ _ _ hj := keepI_pre (kur_keepI (kurs_softBond Ki dAx_noD nex region hj)) fun _ _ => trivial
  meanBond prol b subNed t aux region _ _ _ := kur_keepI (kurs_meanBondS Ki dAx_noD prol b subNed t aux region)
  mede th som laz _ _ _ hj := kur_keepI (kurs_medeLS Ki dAx_noD th som laz hj)
  rst {_ _ γ _} _ h := ⟨γ, h, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩
  leap _ _ _ _ _ _ _ _ _ _ _ i := i
  drop _ _ _ _ _ _ _ i := i

section GS
variable {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)}

/-- `+kerf` of the soft run on the top goal, with its count (track G1c): the kerned register's goal at
the kerf's hop on top. -/
theorem KUStepsGS.kerfK (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {P : GenSf Map → Prop} (nex : NextL S) (hj : NoA nex.th) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hP : ∀ s, P s → LL nex.laz s.g) (hT : TieD Dl Sm R Gs D := by exact trivial)
    (hq : ∀ q, Ms = some q → ∀ s, P s → q s := by exact fun q e s _ => MsOk.all q e s) :
    kurT GenSf.g (IG ((nex.goal, R, γ) :: Gs)) P (sarR nex.laz) (kerfS (Map := Map) nex) (fun _ _ => True) (fun x => [x.2]) D
      (softX Rq) (fun x => IG ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)) :=
  kur_addI (kur_conseq (kurs_kerfS (kuStepsIS_true (Kg.sameS []).pot) Dx (P := fun s => LL nex.laz s.g) nex hj)
      (fun s h => hP s h) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
    ((Kg.kerf nex R γ Gs hj).keepP hT hP hq)

/-- `+soft-bond` of the top goal's tree, with its count (track G1c). -/
theorem KUStepsGS.softBondK (Kg : KUStepsGS S Map IG Rq Ck Hr Rk false Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (nex : NextL S) (region : List Nat) (hj : NoA nex.th) (hs : Nr = true → nex.laz = ofSure nex.laz.sure)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT GenSf.g (IG ((nex.goal, R, γ) :: Gs)) (fun _ => True) (sarR nex.laz) (Comp.softBond (Map := Map) nex region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) :=
  kur_addI (kurs_softBond (kuStepsIS_true (Kg.sameS []).pot) Dx nex region hj) (keepI_ofNoD (keepI_pre (Kg.softBond nex region R γ Gs hj) fun _ _ => ⟨trivial, hs⟩))

/-- `%mean`'s prologue bond of the top goal's tree, with its count (track C9f). -/
theorem KUStepsGS.meanBondK (Kg : KUStepsGS S Map IG Rq Ck Hr Rk (Pd := Pd) (Sm := Sm)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) :
    kurT GenSf.g (IG ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs)) (fun _ => True)
      (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) :=
  kur_addI (kurs_meanBondS (kuStepsIS_true (Kg.sameS []).pot) Dx prol b subNed t aux region)
    (keepI_ofNoD (Kg.meanBond prol b subNed t aux region R γ Gs))

/-- **A triple of a step pointwise equal to another** (track C9o). -/
theorem kur_congr {σ α : Type} {π : σ → Comp.Gen Map} {J : σ → Prop} {P : σ → Prop} {ri : List Nat}
    {m m' : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}
    {J' : α → σ → Prop} (h : kurT π J P ri m' Q ro D X J') (e : ∀ s, P s → m s = m' s) : kurT π J P ri m Q ro D X J' :=
  fun s x s' p e' => h s x s' p (by rw [← e s p]; exact e')

/-- **`kur_bindE` across a reassociated bind** (track C9o): the first two steps as one. -/
theorem kur_bindEA {σ α β δ : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {J : σ → Prop}
    {D : Comp.Gen Map → Nat → Nat} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {f : α → StateT σ Option β}
    {R : β → σ → Prop} {r1 : β → List Nat} {g : β → StateT σ Option δ} {Q : δ → σ → Prop} {ro : δ → List Nat}
    {E : β → Prop} {J₁ : β → σ → Prop} {J₂ : δ → σ → Prop} (hm : kurT π J P ri (m >>= f) R r1 D Xq J₁)
    (he : Ends E (m >>= f)) (hg : ∀ b, E b → kurT π (J₁ b) (R b) (r1 b) (g b) Q ro D Xq J₂) :
    kurT π J P ri (m >>= fun a => f a >>= g) Q ro D Xq J₂ := by
  rw [show (m >>= fun a => f a >>= g) = (m >>= f) >>= g from (bind_assoc m f g).symm]
  exact kur_bindE hm he hg

/-- **`tailBondS` with an entry is `+soft-new` then `+soft-bond`** (track C9o): the block is soft after
`+soft-new` at it. -/
theorem tailBondS_some (b : Blob) (e : SoftCall) (sur : Sure S) (region : List Nat) (s : GenSf Map) :
    tailBondS (Map := Map) b (some e) sur region s = (liftS (emit b : CM Map Nat) >>= fun o =>
      softNew o e.kin e.b e.rin e.ned e.sur e.pro e.out e.aux >>= fun _ =>
        softBond (⟨ofSure sur, jmp0 o⟩ : NextL S) region) s := by
  simp only [tailBondS, bind, StateT.bind]
  rcases liftS (emit b : CM Map Nat) s with _ | ⟨o, s1⟩
  · rfl
  · simp [softNew, withSoft, GenSf.isSoft, HoonMap.get_put]

/-- **The direct call's block, its `+soft-new` when `sof`, then the bond** is `tailBondS` (track C9o). -/
theorem tailBondS_ite (b : Blob) (sof : Bool) (kin : Nat) (bl : Bell) (rin : Option Noun) (ned : Need) (sr : NeedOrd)
    (pro out : Nat) (sur : Sure S) (region : List Nat) (s : GenSf Map) :
    ((liftS (emit b : CM Map Nat) >>= fun o => if sof then (softNew o kin bl rin ned sr pro out >>= fun _ => pure o)
      else pure o) >>= fun cb => withSoft fun sf => if sf cb then softBond (⟨ofSure sur, jmp0 cb⟩ : NextL S) region
        else pure ⟨ofSure sur, jmp0 cb⟩) s =
    tailBondS (Map := Map) b (if sof then some ⟨kin, bl, rin, ned, sr, 0, 0, 0, pro, out, Option.none, []⟩ else Option.none)
      sur region s := by
  cases sof <;> rfl

theorem newFit_ite {b : Blob} {e : SoftCall} (sof : Bool) (h : NewFit b (some e)) :
    NewFit b (if sof then some e else Option.none) := by
  cases sof
  · exact trivial
  · exact h

/-- `NewSur` of the direct call's entry (kind 0 or 1: not `%mean`'s). -/
theorem newSur_ite {e : SoftCall} (sof : Bool) (h : e.kin ≠ 2) (sur : Sure S) :
    NewSur (if sof then some e else Option.none) sur := by
  intro e' he hk
  cases sof <;> simp only [Bool.false_eq_true, if_false, if_true, Option.mem_def, reduceCtorEq] at he
  cases he; exact absurd hk h

theorem newLab_ite {e : SoftCall} (sof : Bool) (h : e.aux = Option.none) (g : Comp.Gen Map) :
    NewLab (if sof then some e else Option.none) g := by
  intro e' he a body ha
  cases sof <;> simp only [Bool.false_eq_true, if_false, if_true, Option.mem_def, reduceCtorEq] at he
  cases he; rw [h] at ha; cases ha

/-- **The combined call step** (track C9o, `tailBondS`), with its count: a block (its count `hE`, as
`KUBinI.tailK`), `+soft-new` of its entry, `+soft-bond` of the sure goal there when the block is soft.  At
`Nw = false` composed of `tail`, `sameS.new` and `softBond`; at `true` the field `tailBond`, with the count of
the constant family (`KUStepsIS.toG` of `kuStepsIS_true`).  Track C9p: a rider `A` on the invariant before the
step (dropped after it) gives the field's history (`hH`, read only at `Nw = true`). -/
theorem KUStepsGS.tailBondK (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat}
    (Dx : DAx (Map := Map) D) {ri ro : List Nat} {b : Blob}
    (hE : kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ro) D)
    (c : Option SoftCall) (sur : Sure S) (region : List Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hb : BlobOk Hh b c Op) (hj : ∀ j ∈ getJmps b.fin, NoA j) (hc : NewFit b c) (hs : NewSur c sur)
    {P A : GenSf Map → Prop}
    (hP : ∀ s, P s → TailJ G b s.g ∧ NewLab c s.g) (hH : ∀ s, P s → A s → Hr → EpilHist IG Rk c s)
    (hd : Cs = true → ∀ q ∈ sarG G, q ∈ blockDefs b) :
    kurT GenSf.g (fun s => IG ((G, R, γ) :: Gs) s ∧ A s) P (ri ++ sarR (ofSure sur)) (tailBondS (Map := Map) b c sur region)
      (fun x s => LG x.goal s.g) (fun x => ro ++ sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  have off : ∀ {IG' : List (GEl S Γ) → GenSf Map → Prop} {Ck' : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
      {Hr' : Prop} {Rk' : SixRunK S Map} {Hh' : Bool} {Pd' : Option (Γ → Nat → Γ)} {Sm' : Bool} {Op' : Option (Pole → Prop)} {Hg' : Option (Γ → Pole → Γ)}
      {Ac' : Option (Γ → Nat → Γ)} {Nr' : Bool} {Dl' : Option (Comp.Gen Map → Nat → Nat)} {Ns' : Bool} {Pm' : Option (Γ → Γ)} {Tp' : Option (Γ → Prop)} {Fk' : Bool} {Cs' : Bool} {Oh' : Option (Γ → List Nat → Γ)} {Ms' : Option (GenSf Map → Prop)}, KUStepsGS S Map IG' Rq Ck' Hr' Rk' false Hh' Pd' Sm' Op' Hg' Ac' Nr' Dl' (Ns := Ns') (Pm := Pm') (Tp := Tp') (Fk := Fk') (Cs := Cs') (Oh := Oh') (Ms := Ms') → BlobOk Hh' b Option.none Op' →
      (Cs' = true → ∀ q ∈ sarG G, q ∈ blockDefs b) →
      kurT GenSf.g (IG' ((G, R, γ) :: Gs)) P (ri ++ sarR (ofSure sur)) (tailBondS (Map := Map) b c sur region)
        (fun x s => LG x.goal s.g) (fun x => ro ++ sarR x.laz) D (softX Rq) (fun x => IG' ((x.goal, R, γ) :: Gs)) := by
    intro IG' Ck' Hr' Rk' Hh' Pd' Sm' Op' Hg' Ac' Nr' Dl' Ns' Pm' Tp' Fk' Cs' Oh' Ms' Kg' hb' hd'
    unfold tailBondS
    refine kur_bind (R := fun _ _ => True) (r1 := fun _ => ro ++ sarR (ofSure sur))
      (J₁ := fun o => IG' ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs))
      (Kg'.toKUStepsG.tailK kuLift_liftS (kur_conseq (kur_frame hE (sarR (ofSure sur)) (F := fun _ => True)
        fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ => Nat.le_refl _)
        (fun _ _ => Nat.le_refl _)) (fun _ => sur) (fun _ => []) G R γ Gs [] hb' hj
        (fun s h => ⟨(hP s h).1, tailR_ri fun _ q hq => List.mem_append_right _ (by
          rw [sarR_ofSure]; simpa [tailRegs] using hq), Or.inr (Or.inr (Or.inr rfl))⟩) (Or.inr (Or.inr (Or.inr rfl))) hd') fun o => ?_
    refine kur_bind (R := fun _ _ => True) (r1 := fun _ => ro ++ sarR (ofSure sur))
      (J₁ := fun _ => IG' ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs)) ?_ fun _ => ?_
    · rcases c with _ | e
      · exact kur_pure (fun _ _ => trivial) (fun _ => Nat.le_refl _)
      · exact kur_conseq (kur_frame (rbs_softNew (Kg'.sameS _) o e.kin e.b e.rin e.ned e.sur e.pro e.out e.aux)
          (ro ++ sarR (ofSure sur)) (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩)
          (fun _ _ _ => trivial) (fun y => by simp) (fun _ y => by simp)
    · refine kurs_withSoft fun sf => kur_ite _ ?_ (kur_pure (fun _ _ => lg_ofSure _ _ _) fun y => by simp)
      exact kur_conseq (kur_frame (Kg'.softBondK Dx ⟨ofSure sur, jmp0 o⟩ region rfl (fun _ => rfl) R γ Gs) ro (F := fun _ => True)
        fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1)
        (fun y => by simp only [List.count_append]; omega) (fun _ y => by simp only [List.count_append]; omega)
  cases Nw
  · exact kur_preI (off Kg hb.none hd) fun _ _ i => i.1
  · exact kur_addI (kur_dropI (off (KUStepsIS.toG (Γ := Γ) (kuStepsIS_true (Kg.sameS []).pot) kuForkI_true) hb.par nofun))
      (keepI_ofNoD fun s x s' p e i gx => Kg.tailBond b c sur region ri G R γ Gs hb hj hc hs s x s'
        ⟨(hP s p).1, (hP s p).2, hH s p i.2⟩ e i.1 gx)


/-- **The hint pair's prologue as `tailBond`'s combined step** (track C10, `%mean`'s prologue when the trap's argument
is a soft call): `prolBond` at a ghost law (from the moved ghost to the caller's), `tailBondK` at the default; the
count from the constant family's `tailBondK`. -/
theorem KUStepsGS.prolBondK [HintOk Op Hg] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat}
    (Dx : DAx (Map := Map) D) {ri ro : List Nat} (op : Pole) (t : Jmp)
    (hE : kurT id (fun _ => True) (fun _ => True) ri (emit ⟨[], [hintPush op], Termin.hop t⟩ : CM Map Nat) (fun _ _ => True)
      (fun _ => ro) D)
    (c : Option SoftCall) (sur : Sure S) (region : List Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (he : HintEpil op) (hn : NoA t) (hc : NewFit ⟨[], [hintPush op], Termin.hop t⟩ c)
    (hs : NewSur c sur) {P A : GenSf Map → Prop}
    (hP : ∀ s, P s → TailJ G ⟨[], [hintPush op], Termin.hop t⟩ s.g ∧ NewLab c s.g)
    (hH : ∀ s, P s → A s → Hr → EpilHist IG Rk c s) (hg : Cs = true → sarG G = []) :
    kurT GenSf.g (fun s => IG ((G, R, hgG Hg γ op) :: Gs) s ∧ A s) P (ri ++ sarR (ofSure sur))
      (tailBondS (Map := Map) ⟨[], [hintPush op], Termin.hop t⟩ c sur region)
      (fun x s => LG x.goal s.g) (fun x => ro ++ sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  have hj : ∀ j ∈ getJmps (Termin.hop t), NoA j := fun j hj => by
    simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hn
  cases Hg with
  | none => exact Kg.tailBondK Dx hE c sur region G R γ Gs (HintOk.blob (Hg := (Option.none : Option (Γ → Pole → Γ))) rfl he _ c).2 hj hc hs hP hH (tailDefs_nil hg)
  | some h =>
    exact kur_addI (kur_dropI ((KUStepsIS.toG (Γ := Γ) (kuStepsIS_true (Kg.sameS []).pot) kuForkI_true).tailBondK Dx hE c sur
        region G R γ Gs rfl hj hc hs (A := fun _ => True) hP (fun _ _ _ h => h.elim) nofun))
      (keepI_ofNoD fun s x s' p e i gx => Kg.prolBond op t c sur region ri G R γ Gs he hn hc hs s x s'
        ⟨(hP s p).1, (hP s p).2, hH s p i.2⟩ e i.1 gx)
/-- **The argument of a soft call and the rest of the call**: the callee's need on fresh registers
(`+need-ord-alloc-regs`), the call's block (`cbm`, which only grows `re` and `bo`: the goal's tree is
consumed by `+kerf`), the argument under a new bond when the block is soft (`+soft-bond`), the
formula's run, `+past`, the subject's run, `+copy`.  Track G1c: over the goal stack: the call's block
puts the argument's goal on top (`hcb`), `+soft-bond` replaces it, the argument's tree rides on the
formula's run (`shelve`), `kum_bin`. -/
theorem kurs_callArg {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp)
    (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (cod : Bell → Option Bool) {rp rq : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) GenSf.g IG R γ Gs rp (addD D F) NoA (softX Rq)))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) GenSf.g IG R γ Gs rq (addD D F) NoA (softX Rq))) (hpa : RunJ NoA rp)
    (hqa : RunJ NoA rq) (p q : Nomm) (bNed : NeedOrd)
    (cbm : Need → CMS Map Nat) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (region : List Nat)
    (hcb : ∀ subNed, kurT GenSf.g (IG ((goal, R, γ) :: Gs)) (fun s => LG goal s.g ∧ ∀ q ∈ flattenNeed subNed, q < s.g.re)
      (sarG goal ++ flattenNeed subNed) (cbm subNed >>= fun cb => withSoft fun sf => if sf cb then
        softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : NextL S) region
        else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩) (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq)
      (fun x => IG ((x.goal, R, γ) :: Gs))) (hT : TieD Dl Sm R Gs D) :
    kurT GenSf.g (IG ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal) (do
      let subNed ← liftS (needOrdAllocRegs bNed)
      let callBlock ← cbm subNed
      let nexArg ← withSoft fun sf => if sf callBlock then
        softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL S) region
        else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
      let nexFol ← liftS (pastL cod nexFol p region)
      let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
      liftS (copyL nexSub nexFol.laz)) (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq)
      (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  refine kur_bind (kur_conseq (Q' := fun x s => LG goal s.g ∧ ∀ q ∈ flattenNeed x, q < s.g.re)
    (kur_frame ((Kg.same _).lift kuLift_liftS (ncrh_needOrdAllocRegs bNed)
    (kur_post (P := fun _ => True) (kus_needOrdAllocRegs Dx bNed) fun _ _ _ _ e _ => needOrdAllocRegs_lt bNed e)) (sarG goal)
    (F := fun s => LG goal s.g) (boMono_lg goal)) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => ⟨h.2, h.1⟩)
    (fun y => by simp) (fun _ _ => Nat.le_refl _)) fun subNed => ?_
  refine kur_bindEA (J₁ := fun x => IG ((x.goal, R, γ) :: Gs)) (E := fun x : NextL S => NoA x.th)
    (kur_conseq (hcb subNed) (fun _ h => h) (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega)
      (fun _ _ => Nat.le_refl _))
    (Ends.bind' fun _ => Ends.withSoft fun sf => Ends.ite' _ (softBond_noA _ _) (Ends.pure' rfl)) fun nexArg ha => ?_
  exact kur_conseq (kur_preI (kum_bin (R := R) kuLift_liftS St Fg Kg.toKUBinI noA_jmp0 cod p (fun F R' => hp F R' γ Gs) hpa
      nexArg.laz (kum_fol (KRT.app (hq (sarR nexArg.laz) (nexArg.laz :: R) γ Gs) (hT.le fun g y => by tie_arith)) hqa q nexArg.th ha region) region hT) fun s _ i => Fg.shelve s i)
      (fun s h => ⟨trivial, h⟩) (fun _ _ h => h) (fun y => by simp) (fun _ _ => Nat.le_refl _)

/-- **A call's block from the goal** (`+simple-next`, `+kerf`, then the call's block): the goal's tree
is counted in and consumed.  Track G1c: over the goal stack, the block's step `k` from the kerned
register's goal on top. -/
theorem kurs_kerfBlockS [OpBase Hh Op] [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (goal : CGoalL S) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) {β : Type} (k : Nat × Nat → CMS Map β)
    {Q : β → GenSf Map → Prop} {ro : β → List Nat} (extra : List Nat)
    {J : β → GenSf Map → Prop} {F : GenSf Map → Prop} (hF : ∀ s s' : GenSf Map, s.g.re ≤ s'.g.re → s.g.bo ≤ s'.g.bo → F s → F s')
    (hk : ∀ x, kurT GenSf.g (IG ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)) F
      ([x.2] ++ extra) (k x) Q ro D (softX Rq) J) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT GenSf.g (IG ((goal, R, γ) :: Gs)) (fun s => LG goal s.g ∧ F s) (sarG goal ++ extra)
      (do let nex ← liftS (simpleNextL goal); let x ← kerfS (Map := Map) nex; k x) Q ro D (softX Rq) J :=
  kur_bind (kur_conseq (kur_frameG (Kg.simpleNextK Dx kuLift_liftS goal hgj R γ Gs) extra hF) (fun _ h => h)
    (fun _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nex => kur_preA fun hn =>
    kur_bind (kur_frameG (Kg.kerfK Dx (P := fun s => LG nex.goal s.g) nex hn R γ Gs (fun _ h => h) hT) extra hF) fun x =>
      kur_conseq (hk x) (fun _ h => h.2) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

/-- The memo-keyed call's block (track G1c: over the goal stack; the block puts the goal of `sur` on top).
Track C9o: with the bond of the argument when the block is soft (`withSoft`), as `tailBondS` with no entry. -/
theorem kurs_keyBlockS [OpBase Hh Op] [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (b : Bell)
    (k : Noun) (subV : List Nat) (goal : CGoalL S) (hgj : GoalJ NoA goal) (sur : Sure S) (region : List Nat) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT GenSf.g (IG ((goal, R, γ) :: Gs)) (fun s => LG goal s.g ∧ ∀ q ∈ flattenNeed sur.ned, q < s.g.re)
      (sarG goal ++ flattenNeed sur.ned)
      (keyBlockS (Map := Map) b k subV goal >>= fun cb => withSoft fun sf => if sf cb then
        softBond (⟨ofSure sur, jmp0 cb⟩ : NextL S) region else pure ⟨ofSure sur, jmp0 cb⟩)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold keyBlockS
  simp only [bind_assoc]
  refine kurs_kerfBlockS Kg Dx goal hgj R γ Gs _ (flattenNeed sur.ned) (F := fun s => ∀ q ∈ flattenNeed sur.ned, q < s.g.re)
    (fun _ _ hr _ h q hq => Nat.lt_of_lt_of_le (h q hq) hr) (hT := hT) fun x => ?_
  rcases x with ⟨out, pro⟩
  refine kur_congr (m' := tailBondS (Map := Map) ⟨[], [callOp b (some k) Option.none subV pro], Termin.hop (jmp0 out)⟩
    Option.none sur region) ?_ fun _ _ => rfl
  exact kur_conseq (kur_preI (Kg.tailBondK Dx (Dx.emit _ [pro] [] fun y => by simp [blockDefs, aliasDst_callOp]) Option.none sur
      region _ R γ Gs (by exact blobOk_one (trOp_callOp _ _ _ _ _) (fun _ he => by cases he)) (by nc_jmps) trivial (fun _ he => by cases he) (A := fun _ => True)
      (fun _ _ => ⟨tailJ_goal rfl, fun _ he => by cases he⟩)
      (fun s _ _ _ => epilHist_none (fun _ he => by cases he) s)
      (fun _ q hq => by simpa [sarG, sarR_ofSure, flattenNeed, blockDefs, aliasDst_callOp] using hq)) fun _ _ i => ⟨i, trivial⟩)
    (fun _ _ => trivial) (fun _ _ h => h) (fun y => by rw [sarR_ofSure]; exact Nat.le_refl _) (fun _ y => by simp)

/-- The terminator of a call with no key passes no jump (`+jump-op` of the ring). -/
theorem getJmps_jumpOpR (b : Bell) (rin : Option Noun) (pes : Option Nat) (subV : List Nat) :
    getJmps (jumpOpR b rin pes subV) = [] := by
  unfold jumpOpR; split <;> rfl

/-- **The case `%2` of the soft run** (`callLS`): the indirect call, the drop path, the direct call
with no key (its block from the goal, `+soft-new`), the memo-keyed call (`keyBlockS`).  Track G1c: over
the goal stack; on the drop path the goal's tree, which needs nothing, is dropped (`drop`) and rides as
`bunt` on the formula's run (`shelve`). -/
theorem kurs_callLS [OpBase Hh Op] {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp)
    [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (env : CallEnv) {rp rq : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) GenSf.g IG R γ Gs rp (addD D F) NoA (softX Rq)))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) GenSf.g IG R γ Gs rq (addD D F) NoA (softX Rq))) (hpa : RunJ NoA rp)
    (hqa : RunJ NoA rq) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT GenSf.g (IG ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal) (callLS env rp rq p q info sup goal region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold callLS
  rcases info with _ | ⟨b, key⟩
  · dsimp only
    refine kur_bind (Kg.simpleNextK Dx kuLift_liftS goal hgj R γ Gs) fun nex => kur_preA fun hn => ?_
    refine kur_bind (Kg.kerfK Dx nex hn R γ Gs (fun _ h => h) hT) fun a => ?_
    rcases a with ⟨out, pro⟩
    refine kur_bind (Kg.toKUStepsG.reMake (kurs_ku kuLift_liftS (Kg.same _) ncrh_re (Dx.re' _))) fun rSub => ?_
    refine kur_bind (Kg.toKUStepsG.reMake (kurs_ku kuLift_liftS (Kg.same _) ncrh_re (Dx.re' _))) fun rFol => ?_
    refine kur_bind (Kg.toKUStepsG.tailK kuLift_liftS (ro := [rSub] ++ [rFol]) (Dx.emit _ _ _ fun y => by
        simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega)
      (fun _ => lazyReg rFol) (fun _ => [lazyReg rSub]) _ R γ Gs [[rSub], [rFol]] (by blob_ok) (by nc_jmps) (fun _ _ => ⟨tailJ_goal rfl,
        tailR_ri fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; rcases hq with rfl | rfl <;> simp,
        Or.inl (tailJE_goal rfl)⟩) (Or.inl (by tail_site))
      (hd := fun _ q hq => by simpa [sarG, sarR_ofSure, flattenNeed, blockDefs, aliasDst] using hq)) fun o => ?_
    refine kur_conseq (kur_bin kuLift_liftS St Fg Kg.toKUBinI noA_jmp0 env.cod p (fun F R' => hp F R' γ Gs) (fun F R' => hq F R' γ Gs)
      hpa hqa (ofSure (lazyReg rFol)) (ofSure (lazyReg rSub)) (jmp0 o) (noA_jmp0 _) region R hT)
      (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
    rw [kur_sarR_reg, kur_sarR_reg]; simp only [List.count_append]; omega
  · dsimp only
    split
    · rename_i th hd
      cases goal with
      | next laz th0 =>
        dsimp only at hd
        split at hd
        · rename_i hb
          have e := Option.some.inj hd
          subst e
          have hne : noneEquivalentL laz = true := ((Bool.and_eq_true _ _).mp hb).2
          exact kur_conseq (kur_preI (kum_bin (R := R) kuLift_liftS St Fg Kg.toKUBinI noA_jmp0 env.cod p
            (fun F R' => hp F R' γ Gs) hpa (ofSure Sure.bunt) (kum_fol (KRT.app (hq (sarR (ofSure Sure.bunt)) (ofSure Sure.bunt :: R) γ Gs) (hT.le fun g y => by tie_arith)) hqa q th0 hgj.th region) region hT)
            fun s _ i => Fg.shelve s (Kg.drop laz th0 R γ Gs s hne i))
            (fun g _ => ⟨trivial, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => by rw [kur_sarR_bunt]; simp)
            (fun _ _ => Nat.le_refl _)
        · cases hd
      | pick _ _ => cases hd
      | done => cases hd
    · split
      · refine kurs_callArg Dx St Fg Kg env.cod hp hq hpa hqa p q _ _ goal R γ Gs region (fun subNed => ?_) hT
        split
        · refine kur_congr ?_ fun s _ => tailBondS_ite _ _ _ _ _ _ _ _ _ _ _ s
          exact kur_conseq (kur_preI (Kg.tailBondK Dx (Dx.emit0 _ rfl []) _ _ region _ R γ Gs (by exact blobOk_base rfl (by simp [trOp]) (kin_ite _ (by simp)))
              (by intro j hj; simp [getJmps_jumpOpR] at hj) (newFit_ite _ (Or.inr (Or.inl rfl)))
              (newSur_ite _ (by simp) _) (A := fun _ => True)
              (fun _ _ => ⟨tailJ_nil (getJmps_jumpOpR _ _ _ _), newLab_ite _ rfl _⟩)
              (fun s _ _ _ => epilHist_none (fun _ he => by split at he <;> cases he <;> rfl) s)
              (tailDefs_nil fun _ => rfl)) fun _ _ i => ⟨i, trivial⟩)
            (fun _ _ => trivial) (fun _ _ h => h) (fun y => by rw [sarR_ofSure]; simp) (fun _ y => by simp)
        · simp only [bind_assoc]
          refine kurs_kerfBlockS Kg Dx goal hgj R γ Gs _ (flattenNeed subNed)
            (F := fun s => ∀ q ∈ flattenNeed subNed, q < s.g.re) (fun _ _ hr _ h q hq => Nat.lt_of_lt_of_le (h q hq) hr)
            (hT := hT) fun x => ?_
          rcases x with ⟨out, pro⟩
          refine kur_congr ?_ fun s _ => tailBondS_ite _ _ _ _ _ _ _ _ _ _ _ s
          exact kur_conseq (kur_preI (Kg.tailBondK Dx (Dx.emit _ [pro] [] fun y => by simp [blockDefs, aliasDst_callOpR]) _ _ region
              _ R γ Gs (by exact blobOk_one (trOp_callOpR _ _ _ _ _ _) (kin_ite _ (by simp))) (by nc_jmps) (newFit_ite _ (Or.inl ⟨rfl, rfl⟩)) (newSur_ite _ (by simp) _) (A := fun _ => True)
              (fun _ _ => ⟨tailJ_goal rfl, newLab_ite _ rfl _⟩)
              (fun s _ _ _ => epilHist_none (fun _ he => by split at he <;> cases he <;> rfl) s)
              (fun _ q hq => by simpa [sarG, sarR_ofSure, flattenNeed, blockDefs, aliasDst_callOpR] using hq)) fun _ _ i => ⟨i, trivial⟩)
            (fun _ _ => trivial) (fun _ _ h => h) (fun y => by rw [sarR_ofSure]; exact Nat.le_refl _) (fun _ y => by simp)
      · split
        · exact kurs_callArg Dx St Fg Kg env.cod hp hq hpa hqa p q _ _ goal R γ Gs region
            (fun subNed => kurs_keyBlockS Kg Dx _ _ _ _ hgj ⟨subNed, HoonSet.empty⟩ region R γ Gs hT) hT
        · exact kur_fail
      · exact kur_fail

/-- **The case `%mean` of the soft run** (`meanS`): the trap arm's need on fresh registers, the hint's
blocks around the formula's run (`+past-if`, `+lazy-bound`), the argument (with `+soft-new` and
`+soft-bond` where the formula does not make the need), the trap's run, `+copy`.  Track G1c: over the
goal stack: the hint's first hop retargets the top's tree; at the prologue the formula's tree rides
(`shelve`) on the argument's goal (`tail`), `+soft-bond` replaces it, the trap runs, `+copy`. -/
theorem kurs_meanS [OpBase true Op] [HintOk Op Hg] {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D)
    {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl Tp) (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (region : List Nat)
    {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) GenSf.g IG R γ Gs rp (addD D F) NoA (softX Rq)))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) GenSf.g IG R γ Gs rq (addD D F) NoA (softX Rq))) (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (p : Nomm)
    (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (goal : CGoalL S) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ))
    (hmr : Hr → ∃ (env' : CallEnv) (snd' : Nomm → NeedOrd → Bool) (sup' : Option Nomm), rq = Rk env' snd' sup' q := by
      exact fun _ => ⟨_, _, _, rfl⟩) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT GenSf.g (IG ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal) (meanS env snd region rp rq p b q body k goal)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold meanS
  dsimp only
  split
  · exact kur_fail
  · rename_i bNed _
    have triv : BoMono (Map := Map) GenSf.g fun _ => True := fun _ _ _ _ => trivial
    -- track CU5 (CALC-HOP): the sub-need's registers go on the top's ghost (`ohNeed`), the epilogue takes them off
    refine kur_bind (kur_ohMake (I := IG) (Oh := Oh) (fun subNed => flattenNeed subNed) (kurs_kuF kuLift_liftS (Kg.same _) (boMono_lg goal) (ncrh_needOrdAllocRegs bNed)
      (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx bNed) (sarG goal)
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp) (fun _ _ => Nat.le_refl _)))
      (Kg.ohNeed.imp fun h s x s' e i => h bNed goal R γ Gs s x s' e i)) fun subNed => ?_
    refine kur_bind (kur_conseq (kur_frame (Kg.simpleNextK Dx kuLift_liftS goal hgj R (ohG Oh γ (flattenNeed subNed)) Gs) (flattenNeed subNed) triv)
      (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun y => by simp only [List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun nex => kur_preA fun hn => ?_
    refine kur_bind (kur_conseq (kur_frame (Kg.pastIfK Dx kuLift_liftS snd nex q region hn R (ohG Oh γ (flattenNeed subNed)) Gs) (flattenNeed subNed) triv)
      (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
      fun nex' => kur_preA fun hn' => ?_
    -- track C9p: the state before the epilogue's emit pinned, the run since riding (`EpilHist` at the prologue)
    refine kur_pinI fun s0 => ?_
    refine kur_bind (kur_ride _ _ (kur_emitF Dx kuLift_liftS (boMono_ll nex'.laz) _ _ (by cases meanKonst env b k <;> rfl)
      (Kg.epilI _ (flattenNeed subNed) nex'.laz nex'.th R γ Gs (by cases meanKonst env b k <;> exact trivial) hn'
        (by cases meanKonst env b k <;> rfl)
        (by cases meanKonst env b k <;> exact fun z hz => by simpa [OpsRF, aliasReads, aliasDst, Opt.poleRegs] using hz)
        fun e => (HintOk.blob e (by cases meanKonst env b k <;> exact trivial) _).1))) fun epil => ?_
    have hEF : BoMono (Map := Map) GenSf.g fun s => epil < s.g.bo := fun _ _ k h => Nat.lt_of_lt_of_le h k
    refine kur_bindE (kur_ride _ _ (kur_conseq (kur_frameX (KRT.app (hq (flattenNeed subNed) R (hgG Hg γ _) Gs) (hT.le fun g y => by tie_arith) (CGoalL.next nex'.laz (jmp0 epil)) region
      goalJ_jmp0) (flattenNeed subNed) (fun _ => Nat.le_refl _) fun g g' _ => hEF g g') (fun s h => ⟨h.2, h.1⟩) (fun _ _ h => h) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)))
      (hqa.ends region goalJ_jmp0) fun nexFol1 hf1 => ?_
    refine kur_bind (kur_ride _ _ (kur_conseq (Q' := fun x s => (LL x.laz s.g ∧ epil < s.g.bo) ∧ NoA x.th)
      (kur_frame (Kg.lazyBoundK Dx kuLift_liftS nexFol1 region hf1 R (hgG Hg γ _) Gs) (flattenNeed subNed) hEF)
      (fun s h => h) (fun _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)))
      fun nexFol2 => kur_preA fun hf2 => ?_
    -- the prologue: its block alone when the formula makes the need, else the combined step (track C9o)
    refine kur_bindEA (J₁ := fun x => IG ((x.goal, nexFol2.laz :: R, γ) :: Gs)) (E := fun x : NextL S => NoA x.th)
      (R := fun x s => LG x.goal s.g ∧ LL nexFol2.laz s.g) (r1 := fun x => sarR x.laz ++ sarR nexFol2.laz) ?_
      (Ends.bind' fun _ => Ends.ite' _ (Ends.pure' rfl) (Ends.bind' fun _ => softBond_noA _ _)) fun nexArg ha => ?_
    · refine kur_preIA (I' := IG ((CGoalL.next (ofSure Sure.bunt) nexFol2.th, nexFol2.laz :: R, hgG Hg γ _) :: Gs)) ?_
        fun s _ _ i => Fg.shelve s i
      cases hs : snd p bNed
      · -- track C11: the prologue's op is the epilogue's pushed (`hintPush`) once the constant is known
        cases meanKonst env b k
        all_goals
          refine kur_congr ?_ fun s _ => (tailBondS_some _ ⟨2, b, Option.none, subNed, NeedOrd.none, 0, 0, 0, 0,
            nexFol2.th.there, some (epil, body), []⟩ _ region s).symm
          refine kur_conseq (kur_frame (Kg.prolBondK Dx _ nexFol2.th (Dx.emit0 _ (by rfl) (sarR nexFol2.laz)) _ _
              region _ _ γ Gs (by exact trivial) hf2 ?_ (fun e he _ => by cases he; rfl) (P := fun s => epil < s.g.bo) ?_ ?_
              (fun _ => by exact kur_sarR_bunt)) []
              (boMono_ll nexFol2.laz))
            (fun _ h => ⟨h.2, h.1⟩) (fun _ _ h => h)
            (fun y => by rw [sarR_ofSure]; simp only [List.count_append, List.count_nil]; omega)
            (fun _ y => by simp only [List.count_append, List.count_nil]; omega)
          · exact Or.inr (Or.inr ⟨rfl, _, rfl, rfl⟩)
          · exact fun s h => ⟨tailJ_goal rfl, fun e he a body' ha => by cases he; cases ha; exact h⟩
          · intro s _ a hr e he a' body' ha'
            cases he; cases ha'
            obtain ⟨⟨i0, -⟩, s2, ⟨s1, ⟨s0', rfl, e0, -⟩, e1, -⟩, e2, -⟩ := a
            obtain ⟨env', snd', sup', rfl⟩ := hmr hr
            exact ⟨nex'.laz, nex'.th, R, _, Gs, s0', s1, s2, _, env', snd', sup', q, region, nexFol1, nexFol2, i0, hn', e0, e1, e2⟩
      · refine kur_preI (I' := IG ((CGoalL.next (ofSure Sure.bunt) nexFol2.th, nexFol2.laz :: R, hgG Hg γ _) :: Gs)) ?_
          fun _ _ i => i.1
        cases meanKonst env b k
        all_goals
          refine kur_bind (kur_conseq (kur_addI (kurs_kuF kuLift_liftS (kuStepsI_true (S := S)) (boMono_ll nexFol2.laz)
            (NC.emit' rfl (by nc_jmps)) (Dx.emit0 _ (by rfl) _))
            (keepI_ofNoD (keepI_pre (Kg.prolI _ nexFol2.th (fun _ => ⟨subNed, HoonSet.empty⟩)
              (CGoalL.next (ofSure Sure.bunt) nexFol2.th) (nexFol2.laz :: R) γ Gs _ (by exact trivial) hf2
              (fun e => (HintOk.blob e (by exact trivial) _).2) (fun _ => kur_sarR_bunt) (fun h => Or.inr (Or.inl h))) fun _ _ => ⟨tailJ_goal rfl,
                tailR_ri fun _ q hq => by simp [tailRegs] at hq; simp [hq]⟩))) (fun _ h => h.1) (fun _ _ h => h)
            (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun prol => ?_
          exact kur_pure (fun s h => ⟨lg_ofSure _ _ _, h⟩) fun y => by
            show (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S)) ++ sarR nexFol2.laz).count y ≤ _
            rw [sarR_ofSure]; simp only [List.count_append]; omega
    · refine kur_bindE (kur_frameX (KRT.app (hp (sarR nexFol2.laz) (nexFol2.laz :: R) γ Gs) (hT.le fun g y => by tie_arith) (CGoalL.next nexArg.laz nexArg.th) region
        (goalJ_next ha)) (sarR nexFol2.laz) (fun _ => Nat.le_refl _) (F := fun s => LL nexFol2.laz s.g)
        fun g g' _ => boMono_ll _ g g') (hpa.ends region (goalJ_next ha)) fun nexTrap ht => ?_
      exact (Kg.toKUBinI.copyK kuLift_liftS St nexTrap nexFol2.laz ht R γ Gs)

end GS

/-! ## The induction -/

/-- `RunJ NoA` of every soft run (`runLCS2_args`). -/
theorem runJ_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (sup : Option Nomm) :
    RunJ NoA (runLCS2 (S := S) (Map := Map) env snd sup nm) :=
  runJ_noA (runLCS2_args env snd nm sup)

/-- The sub-nomms the run recurs on (track C9u). -/
def nommKids : Nomm → List Nomm
  | Nomm.cons p q => [p, q]
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q _ => [p, q]
  | Nomm.n3 p => [p]
  | Nomm.n4 p => [p]
  | Nomm.n5 p q => [p, q]
  | Nomm.n6 p q r => [p, q, r]
  | Nomm.n7 p q => [p, q]
  | Nomm.n10 _ v q => [v, q]
  | Nomm.n11s _ q _ => [q]
  | Nomm.n11d _ h q _ => [h, q]
  | Nomm.n12 p q => [p, q]
  | Nomm.mean p _ q _ _ => [p, q]

/-- **A nomm class for the run at the hint switch `Hh`** (track C9u, C9t 7.2): closed under the sub-nomms
(`kids`), and at `Hh = false` hint-free (`hint`: `noHint`, no `%11`, `%12`, `%mean`), so that the hint cases,
whose blocks carry trace-hint ops, do not arise.  `cnOK_true`: every nomm, at the default `Hh = true`. -/
structure CnOK (Cn : Nomm → Prop) (Hh : Bool) : Prop where
  kids : ∀ nm, Cn nm → ∀ k ∈ nommKids nm, Cn k
  hint : Hh = false → ∀ nm, Cn nm → nm.noHint = true

theorem cnOK_true : CnOK (fun _ => True) true :=
  ⟨fun _ _ _ _ => trivial, fun h => by cases h⟩

/-- `noHint` is the class of `SoftNoTr` (track C9u): closed under the sub-nomms, hint-free. -/
theorem cnOK_noHint {Hh : Bool} : CnOK (fun nm => nm.noHint = true) Hh := by
  refine ⟨fun nm h k hk => ?_, fun _ _ h => h⟩
  cases nm <;> simp only [nommKids, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    simp only [Nomm.noHint, Bool.and_eq_true, reduceCtorEq] at h <;> grind

theorem CnOK.sub {Cn : Nomm → Prop} {Hh : Bool} (hk : CnOK Cn Hh) {nm k : Nomm} (hc : Cn nm) (h : k ∈ nommKids nm) :
    Cn k :=
  hk.kids nm hc k h

/-- A nomm with a hint in a class `CnOK Cn Hh` puts the switch at `true`. -/
theorem CnOK.hh {Cn : Nomm → Prop} {Hh : Bool} (hk : CnOK Cn Hh) {nm : Nomm} (hc : Cn nm) (hn : nm.noHint = false) :
    Hh = true := by
  cases Hh
  · rw [hk.hint rfl nm hc] at hn; cases hn
  · rfl

/-- The steps at the switch `true` (the default), from the steps at a switch known to be `true`. -/
theorem KUStepsGS.hhTrue {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)}
    (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (h : Hh = true) : KUStepsGS S Map IG Rq Ck Hr Rk Nw true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms) := by
  subst h; exact Kg

/-- `OpBase` at a switch known to be `true` (track C11: the hint cases of `kurs_runCn`, `CnOK.hh`). -/
theorem OpBase.ofEq {Hh : Bool} {Op : Option (Pole → Prop)} (e : Hh = true) [h : OpBase Hh Op] : OpBase true Op := e ▸ h

/-- **Every run of `runLCS2` from an `LG` goal whose jumps pass nothing returns an `LG` result, grows
`re` and `bo`, has the count from the goal's tree to the result's, and keeps `I`** (from `KUSteps`,
`KUStepsS` and `KUStepsIS`; track O45: `kurR` at the jump class `NoA`, so that `I` is kept by the
neutral class `NC`).  Track G1c: over the goal stack: `IG` indexed by the stack of goals with riders,
kept by every step of `KUStepsGS` and the laws `GFam`, from `(goal, R, γ) :: Gs` to `(x.goal, R, γ) :: Gs`;
the run at a state invariant is the call at `KUStepsIS.toG`, `gFam_const` and `R = Gs = []`, `γ = ()`.
Track G1d: every element carries a ghost `γ : Γ`; every sub-run is taken in a frame (`kurRG_frame`: its
ghost chosen at its start by `GFam.enter`, the caller's back at its end by `GFam.leave`), and `%6`'s
branches start from a fresh ghost (`GFam.reset`), which `+sect` and `join` read.  Track C9u: over a nomm class `Cn`
(`CnOK Cn Hh`) at the hint switch `Hh`; the hint cases cast the steps to `Hh = true` (`CnOK.hh`, `KUStepsGS.hhTrue`);
`kurs_run` is the instance at every nomm.  Track C9x (C9w 7.2's plan): at every measure `addD (Df K) F` of
registers `F` held outside; every sub-run is framed by `kur_frameX` at the registers its caller holds (`E :=
extra`: the riders, the trees of the elements below, `rCond`, the leap's riders), so its `I` clauses read the whole
stack's registers (`gxd_addD`); the steps lift to the shifted measure (`DAx.addD`, `KUSteps.addD`, `KUStepsS.addD`,
`DFam.addD`).  Track C9y: at every switch `Sm` of the family's steps, under the stack tie `TieD Dl Sm R Gs (addD (Df K) F)`
(`True` at `false`): every sub-run is taken by `kurRG_sub` and every push proves its stack's tie, so at `Sm = true` the
measure at `+sect` counts the whole stack (`KUStepsGS.sectK`, `gxd_tieD`). -/
theorem kurs_runCn {Γ : Type} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) (Dx : ∀ K, DAx (Map := Map) (Df K))
    (St : ∀ K, KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) {IG : List (GEl S Γ) → GenSf Map → Prop}
    {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Cn : Nomm → Prop} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [OpBase Hh Op] [HintOk Op Hg] [DLo Dl Df]
    (hk : CnOK Cn Hh) [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr runLCS2 Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (K : Nat → Bool) (nm : Nomm) (sup : Option Nomm), Cn nm → ∀ (F : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), TieD Dl Sm R Gs (addD (Df K) F) →
      kurRG (Map := Map) GenSf.g IG R γ Gs (runLCS2 (S := S) env snd sup nm) (addD (Df K) F) NoA (softX Rq)
  | K, Nomm.cons p q, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_consG]
    exact kur_consG ((Dx K).addD F) kuLift_liftS Fg Kg.toKUStepsG ((St K).addD F) env.cod (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup) (runJ_runLCS2 env snd q sup) p q goal region
      hgj R γ Gs hT
  | K, Nomm.n0 ax, sup, hc, F, R, γ, Gs, hT, goal, region, hgj =>
    kur_addI ((kuStepsI_true (S := S)).lift kuLift_liftS (nc_runLC_n0 env sup ax goal region hgj)
      (kur_runN0 ((Dx K).addD F) env sup ax goal region))
      ((Kg.leaf env sup (Nomm.n0 ax) goal region R γ Gs (Or.inl ⟨ax, rfl⟩) hgj).keepG hT (fun _ p => p)
        fun q e s _ => MsOk.all q e s)
  | K, Nomm.n1 k, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    cases goal with
    | next laz th =>
      refine kur_bind (kur_conseq (kur_addI (kurs_medeLS (kuStepsIS_true (Kg.sameS []).pot) ((Dx K).addD F) th k laz hgj.th)
        ((Kg.mede th k laz R γ Gs hgj.th).keep hT)) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
        (fun _ _ => Nat.le_refl _)) fun o => ?_
      exact kur_pure (fun _ _ => lg_ofSure _ _ _) fun y => by rw [kur_sarR_bunt]; exact Nat.le_refl _
    | pick z o =>
      exact kur_addI ((kuStepsI_true (S := S)).lift kuLift_liftS
        (nc_runLC_n1 env sup k _ region fun _ _ h => by cases h) (kur_runN1 ((Dx K).addD F) ((St K).addD F) env sup k _ region))
        ((Kg.leaf env sup (Nomm.n1 k) (CGoalL.pick z o) region R γ Gs
          (Or.inr ⟨k, rfl, fun _ _ h => by cases h⟩) hgj).keepG hT (fun _ p => p) fun q e s _ => MsOk.all q e s)
    | done =>
      exact kur_addI ((kuStepsI_true (S := S)).lift kuLift_liftS
        (nc_runLC_n1 env sup k _ region fun _ _ h => by cases h) (kur_runN1 ((Dx K).addD F) ((St K).addD F) env sup k _ region))
        ((Kg.leaf env sup (Nomm.n1 k) CGoalL.done region R γ Gs
          (Or.inr ⟨k, rfl, fun _ _ h => by cases h⟩) hgj).keepG hT (fun _ p => p) fun q e s _ => MsOk.all q e s)
  | K, Nomm.n3 p, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n3G]
    exact kur_n3G ((Dx K).addD F) kuLift_liftS Kg.toKUStepsG ((St K).addD F) (fun nex R' γ' Gs' E => Kg.collapseK ((Dx K).addD F) nex R' γ' Gs' E) (Kg.colForlK _)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F) goal region hgj R γ Gs hT
  | K, Nomm.n4 p, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n4G]
    exact kur_n4G ((Dx K).addD F) kuLift_liftS Kg.toKUStepsG (fun nex R' γ' Gs' E => Kg.collapseK ((Dx K).addD F) nex R' γ' Gs' E) (Kg.colIncK _)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F) goal region hgj R γ Gs hT
  | K, Nomm.n5 p q, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n5G]
    exact kur_n5G ((Dx K).addD F) kuLift_liftS Fg Kg.toKUStepsG ((St K).addD F) env.cod (fun nex R' γ' Gs' E => Kg.collapseK ((Dx K).addD F) nex R' γ' Gs' E) (Kg.colForlK _)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F) (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup)
      (runJ_runLCS2 env snd q sup) p goal region hgj R γ Gs hT
  | K, Nomm.n6 p q r, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    cases goal with
    | next laz th =>
      exact kurs_sixNext (Fm.addD F) ((Dx K).addD F) ((St K).addD F) (fun K => (Ss K).addD F) Fg Kg env.cod snd (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F)
        (fun K' => kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K' q sup (hk.sub hc (by simp [nommKids]))) F) (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K r sup (hk.sub hc (by simp [nommKids]))) F)
        (runJ_runLCS2 env snd p sup) p q r 3 laz th region hgj.th R γ Gs (fun _ => ⟨env, snd, sup, q, r, rfl, rfl⟩) hT
    | pick z o =>
      rw [runLCS2_eq_n6G env snd sup region p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G ((Dx K).addD F) kuLift_liftS Fg Kg.toKUStepsG ((Ss K).addD F) env.cod
        (fun nexCond lazy R' γ' Gs' hj hT' => kurs_finS ((Dx K).addD F) ((St K).addD F) Kg nexCond lazy hj R' γ' Gs' hT')
        (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F) (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F)
        (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K r sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup) (runJ_runLCS2 env snd q sup)
        (runJ_runLCS2 env snd r sup) p _ rfl (fun _ _ h => by cases h) region hgj R γ Gs
        (fun _ _ _ _ _ e1 e0 => ⟨env, snd, sup, q, r, region, e1, e0⟩) hT
    | done =>
      rw [runLCS2_eq_n6G env snd sup region p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G ((Dx K).addD F) kuLift_liftS Fg Kg.toKUStepsG ((Ss K).addD F) env.cod
        (fun nexCond lazy R' γ' Gs' hj hT' => kurs_finS ((Dx K).addD F) ((St K).addD F) Kg nexCond lazy hj R' γ' Gs' hT')
        (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F) (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F)
        (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K r sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup) (runJ_runLCS2 env snd q sup)
        (runJ_runLCS2 env snd r sup) p _ rfl (fun _ _ h => by cases h) region hgj R γ Gs
        (fun _ _ _ _ _ e1 e0 => ⟨env, snd, sup, q, r, region, e1, e0⟩) hT
  | K, Nomm.n7 p q, sup, hc, F, R, γ, Gs, hT, goal, region, hgj =>
    kur_bindE (kurRG_frame Fg R γ Gs (fun γ' => kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q (some p) (hk.sub hc (by simp [nommKids])) F R γ' _
      (hT.le fun g y => by tie_arith)) goal region hgj)
      ((runJ_runLCS2 env snd q (some p)).ends region hgj)
      fun nex hn => kur_conseq (kurRG_frame Fg R γ Gs (fun γ' => kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids])) F R γ' _
        (hT.le fun g y => by tie_arith)) nex.goal region (goalJ_next hn))
        (fun _ h => h) (fun _ _ h => h) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  | K, Nomm.n10 a v q, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n10G]
    exact kur_n10G ((Dx K).addD F) kuLift_liftS Fg Kg.toKUStepsG ((St K).addD F) env.cod (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K v sup (hk.sub hc (by simp [nommKids]))) F)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd v sup) (runJ_runLCS2 env snd q sup) a v q goal
      region hgj R γ Gs hT
  | K, Nomm.n2 p q info, sup, hc, F, R, γ, Gs, hT, goal, region, hgj =>
    kurs_callLS ((Dx K).addD F) ((St K).addD F) Fg Kg env (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup) (runJ_runLCS2 env snd q sup) p q info sup
      goal region hgj R γ Gs hT
  | K, Nomm.n11s tag q body, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n11sG]
    haveI := OpBase.ofEq (Op := Op) (hk.hh hc rfl)
    exact kur_n11sG ((Dx K).addD F) kuLift_liftS (Kg.hhTrue (hk.hh hc rfl)).toKUStepsG snd (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F)
      (runJ_runLCS2 env snd q sup) tag q body goal region hgj R γ Gs hT
  | K, Nomm.n11d tag h q body, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n11dG]
    haveI := OpBase.ofEq (Op := Op) (hk.hh hc rfl)
    exact kur_n11dG ((Dx K).addD F) kuLift_liftS Fg (Kg.hhTrue (hk.hh hc rfl)).toKUStepsG ((St K).addD F) env.cod snd (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K h sup (hk.sub hc (by simp [nommKids]))) F)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd h sup) (runJ_runLCS2 env snd q sup) tag h q body
      goal region hgj R γ Gs hT
  | K, Nomm.mean p b q body k, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_meanS]
    haveI := OpBase.ofEq (Op := Op) (hk.hh hc rfl)
    exact kurs_meanS ((Dx K).addD F) ((St K).addD F) Fg (Kg.hhTrue (hk.hh hc rfl)) env snd region (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup) (runJ_runLCS2 env snd q sup) p b q body k
      goal hgj R γ Gs (hT := hT)
  | K, Nomm.n12 p q, sup, hc, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCS2_eq_n12G]
    exact kur_n12G ((Dx K).addD F) kuLift_liftS Fg Kg.toKUStepsG ((St K).addD F) env.cod
      (fun nex R' γ' Gs' hn hT' => Kg.kerfK ((Dx K).addD F) nex hn R' γ' Gs' (fun _ h => h) hT') (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K p sup (hk.sub hc (by simp [nommKids]))) F)
      (kurRG_sub Fg (kurs_runCn Fm Dx St Ss Fg hk Kg env snd K q sup (hk.sub hc (by simp [nommKids]))) F) (runJ_runLCS2 env snd p sup) (runJ_runLCS2 env snd q sup) p goal region
      hgj R γ Gs hT

/-- **The run over every nomm at the default switch** (`kurs_runCn` at `cnOK_true`): the statement before track
C9u, kept because 17 files call it (several of other tracks running now); a new caller over a nomm class or at
`Hh = false` calls `kurs_runCn`. -/
theorem kurs_run {Γ : Type} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) (Dx : ∀ K, DAx (Map := Map) (Df K))
    (St : ∀ K, KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) {IG : List (GEl S Γ) → GenSf Map → Prop}
    {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Pd : Option (Γ → Nat → Γ)}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [OpBase true Op] [HintOk Op Hg] [DLo Dl Df]
    [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr runLCS2 Nw true Pd false Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (K : Nat → Bool) (nm : Nomm) (sup : Option Nomm) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      kurRG (Map := Map) GenSf.g IG R γ Gs (runLCS2 (S := S) env snd sup nm) (Df K) NoA (softX Rq) :=
  fun K nm sup R γ Gs => kurs_runCn Fm Dx St Ss Fg cnOK_true Kg env snd K nm sup trivial [] R γ Gs trivial

#check @rb_pastIfL
#check @sarR_pastIf
#check @labUniq_pastIf
#check @kur_pastIfL
#check @kur_emitF
#check @kur_lazyBound
#check @sarR_fork1
#check @kur_consG
#check @kur_n3G
#check @kur_n4G
#check @kur_n5G
#check @kur_n6G
#check @kur_n10G
#check @kur_n11sG
#check @kur_n11dG
#check @kur_n12G
#check @rb_simpleNextL
#check @kurs_callArg
#check @kurs_keyBlockS
#check @kurs_kerfBlockS
#check @kurs_callLS
#check @kurs_meanS
#check @runJ_runLCS2
#check @kurs_run
#check @KUStepsIS.toG
#check @KUStepsG.simpleNextK
#check @KUStepsG.pastIfK
#check @KUStepsG.lazyBoundK
#check @KUStepsGS.kerfK
#check @KUStepsGS.softBondK
#check @getJmps_jumpOpR
#check @nc_needOrdAllocRegs
#print axioms nc_needOrdAllocRegs
#check @nc_runLC_n0
#check @nc_runLC_n1
#print axioms kurs_run
#check @kurs_runCn
#check @CnOK
#check @cnOK_true
#check @cnOK_noHint
#check @CnOK.hh
#check @KUStepsGS.hhTrue
#check @ncrh_needOrdAllocRegs
#check @blobOk_one
#check @kin_ite
#check @OpBase.ofEq
#print axioms kurs_runCn
#print axioms kurs_meanS
#print axioms cnOK_noHint
#print axioms KUStepsIS.toG

#check @kurs_collapseLazyAtomLS
#check @KUStepsGS.colForlK
#check @KUStepsGS.colIncK
#check @incO_bind
#check @kur_incO
#check @aliasDst_callOpR
#check @forlRi
#check @kur_forlTestO
#check @keepI_forlTestO
#check @forlTest_of_parts
#check @keepI_forlTest_tail
#print axioms kurs_collapseLazyAtomLS

end Raw
end SkaModel
end Formalization
