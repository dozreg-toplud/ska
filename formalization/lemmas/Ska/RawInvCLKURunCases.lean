import lemmas.Ska.RawInvCLKURunS
import lemmas.Ska.RawInvCLKIMidU

/-!
# The count through every case of the soft run (track O22)

README Gaps 14, `GX` through `runLCS2` (O19 section 7.1, O21 section 7).  The count of `kurT` case
by case on the texts of `RawStCases.lean` (`consG`, `n3G`, ..., written once over a lift `lf` with
`KULift π lf`), so each case is proved once for every monad that has the texts; then the soft run's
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
  refine kur_qOf (Q' := fun _ _ => True) ?_ (ri' := sarR nex.laz) (ro' := fun x => sarR x.laz) (D' := noD) ?_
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

/-- **`+emit` over a lift**: its label is below the new `bo`, and a `BoMono` fact is kept. -/
theorem kur_emitF {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) {F : σ → Prop}
    (hF : BoMono π F) (ri : List Nat) (b : Blob) (hb : blockDefs b = []) :
    kurT π J F ri (lf (emit b)) (fun o s => o < (π s).bo ∧ F s) (fun _ => ri) D :=
  kur_conseq (kur_frame ((Ki.lift hl (np_emit (List.append_eq_nil_iff.mp hb).1) (kur_emit Dx ri b hb))) [] (F := F) hF)
    (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (fun y => by simp) (fun _ y => by simp)

/-- **`+lazy-bound`**: the lazy under one new bond. -/
theorem kur_lazyBound {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL nex.laz g) (sarR nex.laz) (lazyBound nex region)
      (fun x g => LL x.laz g) (fun x => sarR x.laz) D := by
  unfold lazyBound
  refine kur_bind (kur_emitF Dx kuLift_id (kuStepsI_true (S := S)) (boMono_ll (π := id) nex.laz) _ _ rfl) fun o => ?_
  refine kur_bind (kurs_rbF (π := id) (F := fun g => o < g.bo ∧ LL nex.laz g)
    (fun g g' k h => ⟨Nat.lt_of_lt_of_le h.1 k, kur_ll_up _ _ k h.2⟩)
    (rbs_liftS kuLift_id (kuStepsI_true (S := S)) (np_qm (QM.setTag' _ _)) (Dx.setTag _ _)) _) fun _ => ?_
  refine kur_ite _ (kur_pure (fun g h => ll_bond1 h.1 h.2) fun y => ?_) kur_fail
  show (sarR (mk Sure.bunt [] [(o, nex.laz)])).count y ≤ _
  rw [sarR_bond1]; exact Nat.le_refl _

theorem sarR_fork1 (y n : Nat) (l0 l1 : Lazy S) :
    sarR (mk Sure.bunt [((y, l0), (n, l1))] []) = sarR l0 ++ sarR l1 := by
  rw [sarR_mk, regsL_fork_cons]
  simp [Sure.bunt, flattenNeed, bondEntries, forkEntries, regsL]

/-! ## The invariant's steps (track O26) -/

theorem KUStepsI.emitK {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} (Ki : KUStepsI S Map π lf J) (b : Blob) (hb : b.par = []) :
    KeepI π J (fun _ => True) [] (lf (emit (Map := Map) b)) :=
  Ki.neutral (P := fun _ => True) (np_emit hb) fun g x g' _ e => rb_emit b g x g' e

/-- **`+forl`** with `I`: its join's parameter `r` is counted in. -/
theorem KUStepsI.forlK {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {J : σ → Prop} (Ki : KUStepsI S Map π lf J) {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D) (St : KUSteps S Map D) (r o : Nat) :
    kurT π J (fun _ => True) [r] (lf (Comp.forl r o)) (fun _ _ => True) (fun _ => []) D :=
  kur_addI (hl (St.forl r o)) (keepI_ofNoD (Ki.forl r o))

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

theorem np_runLC_n0 (env : CallEnv) (sup : Option Nomm) (ax : Nat) (goal : CGoalL S) (region : List Nat) :
    NP (Map := Map) (runLC env sup (Nomm.n0 ax) goal region) := fun _ h0 => by
  unfold runLC
  refine BTrip.ite' _ (bt_bombL (np_h0 h0) _) (BTrip.bind' (bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) fun nex => BTrip.ite' _ BTrip.pure' ?_)
  split <;> first | exact BTrip.pure' | exact BTrip.fail

theorem np_runLC_n1 (env : CallEnv) (sup : Option Nomm) (k : Noun) (goal : CGoalL S) (region : List Nat)
    (hg : ∀ laz th, goal ≠ CGoalL.next laz th) : NP (Map := Map) (runLC env sup (Nomm.n1 k) goal region) := fun _ h0 => by
  unfold runLC
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | done => exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun _ => BTrip.bind' (BTrip.emit' (h0 _)) fun _ =>
      BTrip.pure'
  | pick z o => exact BTrip.ite' _ BTrip.pure' (BTrip.ite' _ BTrip.pure' (bt_bombL (np_h0 h0) _))

/-- A fact that every growth of `re` keeps rides along a step that grows `re` (over any projection). -/
theorem kurs_rbRe {σ α : Type} {π : σ → Comp.Gen Map} {J : σ → Prop} {F : σ → Prop}
    (hF : ∀ s s' : σ, (π s).re ≤ (π s').re → F s → F s') {m : StateT σ Option α}
    (h : kurT π J (fun _ => True) [] m (fun _ _ => True) (fun _ => [])) (ri : List Nat) :
    kurT π J F ri m (fun _ s => F s) (fun _ => ri) := by
  intro s x s' p e
  obtain ⟨l, b, -, -, i⟩ := h s x s' trivial e
  exact ⟨l, b, cnt_noD fun y => Nat.le_add_right _ _, hF s s' l p, fun a _ => i a (gxd_of_gxl (gxl_nil _))⟩

/-- **The register of `+collapse-lazy-atom`** (soft run) is a register of the tree or fresh: counted
from the tree (so `+forl` gets its join's parameter distinct and below `re` from `GX`), at every measure
(track O37: the count at `D` is `kurs_collapseLazyAtomLSD`, which passes the root's register through the
root gate; `I` is kept as at `noD`, `kurs_collapseLazyAtomLS0`). -/
theorem kurs_collapseLazyAtomLS (Ki : KUStepsIS S Map I) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) :
    kurT GenSf.g I (fun _ => True) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex) (fun _ _ => True)
      (fun x => x.elim [] fun p => [p.1]) D :=
  kur_addI (kurs_collapseLazyAtomLSD Dx nex) (keepI_ofNoD (kur_keepI (kurs_collapseLazyAtomLS0 Ki nex)))

theorem aliasDst_callOpR (b : Bell) (rin key : Option Noun) (pes : Option Nat) (v : List Nat) (pro : Nat) :
    aliasDst (callOpR b rin key pes v pro) = some pro := by
  unfold callOpR
  rcases key with _ | (a | ⟨h, t⟩) <;> rcases pes with _ | s <;> try rfl
  all_goals rcases rin with _ | u <;> rfl

section G
variable {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} {J : σ → Prop} {D : Comp.Gen Map → Nat → Nat}

theorem kur_consG (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : kurR (Map := Map) π J rp D)
    (hq : kurR (Map := Map) π J rq D) (p q : Nomm) (goal : CGoalL S) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (consG lf cod rp rq p q goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold consG
  refine kur_bind (R := fun (goal' : CGoalL S) s => LG goal' (π s)) (r1 := fun goal' => sarG goal') ?_
    fun goal' => ?_
  · cases goal with
    | done =>
      refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun r => ?_
      refine kur_bind (kurs_ku hl Ki (np_emit rfl) (Dx.emit0 _ rfl _)) fun o => ?_
      refine kur_pure (fun g _ => lg_ofSure _ _ _) fun y => ?_
      rw [sarG_next, kur_sarR_reg]; simp
    | next laz th => exact kur_pure (fun g h => h) (fun y => Nat.le_refl _)
    | pick z o => exact kur_pure (fun g h => h) (fun y => Nat.le_refl _)
  · cases goal' with
    | pick z o =>
      refine kur_bind (kurs_ku hl Ki (np_emit rfl) (Dx.emit0 _ rfl _)) fun o => ?_
      refine kur_conseq (kur_bin hl St (Ki.bin St) (fun _ => trivial) cod p hp hq (runJ_true _) (runJ_true _) _ _ _ trivial region) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
        (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
      rw [kur_sarR_bunt]; exact kur_cnt0 _ y
    | done => exact kur_fail
    | next laz th =>
      refine kur_bind ((Ki.lift hl (fun _ h0 => bt_splitL (np_h0 h0) _ trivial) (kur_splitL St ⟨laz, th⟩))) fun a => ?_
      rcases a with ⟨hed, tel, o⟩
      refine kur_bind (kur_frame (((Ki.bin St).pastK hl St (fun _ => trivial) cod ⟨hed, jmp0 o⟩ q region trivial)) (sarR tel)
        (F := fun s => LL tel (π s)) (boMono_ll tel)) fun nexh => ?_
      exact kur_conseq (kur_bin hl St (Ki.bin St) (fun _ => trivial) cod p hp hq (runJ_true _) (runJ_true _) tel nexh.laz nexh.th trivial region) (fun g h => ⟨h.2, h.1.1⟩)
        (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)

theorem kur_n3G (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (St : KUSteps S Map D) {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ∀ nex, kurT π J (fun _ => True) (sarR nex.laz) (col nex) (fun _ _ => True) (fun x => x.elim [] fun p => [p.1]) D)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : kurR (Map := Map) π J rp D) (goal : CGoalL S)
    (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n3G lf col rp goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n3G
  cases goal with
  | pick z o =>
    refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun r => ?_
    exact kur_tail hl hp (fun _ => trivial) _ (Dx.emit0 _ rfl _) (fun _ => lazyReg r) region (fun _ y => by
      simp only [lazyReg, flattenNeed, List.count_append]; omega) (Ki.emitK _ rfl)
  | done =>
    refine kur_bind (kurs_rb (ro := fun _ => []) (rbs_liftS hl Ki (fun _ h0 => bt_doneBlocks (np_h0 h0)) St.doneBlocks) fun _ y => kur_cnt0 _ y) fun a => ?_
    rcases a with ⟨o0, o1⟩
    refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun r => ?_
    exact kur_tail hl hp (fun _ => trivial) _ (Dx.emit0 _ rfl _) (fun _ => lazyReg r) region (fun _ y => by
      simp only [lazyReg, flattenNeed, List.count_append]; omega) (Ki.emitK _ rfl)
  | next laz th =>
    refine kur_ite _ (hp _ _ (goalJ_true _)) (kur_bind (kur_conseq (hc ⟨laz, th⟩) (fun _ _ => trivial) (fun _ _ h => h)
      (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun a => ?_)
    rcases a with _ | ⟨r, o⟩
    · exact kur_fail
    · refine kur_bind (Ki.forlK hl St r o) fun x => ?_
      rcases x with ⟨z, o'⟩
      refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun r' => ?_
      exact kur_tail hl hp (fun _ => trivial) _ (Dx.emit0 _ rfl _) (fun _ => lazyReg r') region (fun _ y => by
        simp only [lazyReg, flattenNeed, List.count_append]; omega) (Ki.emitK _ rfl)

theorem kur_n4G (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ∀ nex, kurT π J (fun _ => True) (sarR nex.laz) (col nex) (fun _ _ => True) (fun x => x.elim [] fun p => [p.1]) D)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : kurR (Map := Map) π J rp D) (goal : CGoalL S)
    (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n4G lf col rp goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n4G
  cases goal with
  | done =>
    refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun _ => ?_
    refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun arg => ?_
    exact kur_tail hl hp (fun _ => trivial) _ (Dx.emit _ _ [arg] fun y => by
      simp [blockDefs, aliasDst, sarG]; simp only [List.count_cons, List.count_nil]; omega) (fun _ => lazyReg arg) region (fun _ y => by
      simp only [lazyReg, flattenNeed, List.count_append]; omega) (Ki.emitK _ rfl)
  | pick z o =>
    refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun _ => ?_
    refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun arg => ?_
    exact kur_tail hl hp (fun _ => trivial) _ (Dx.emit _ _ [arg] fun y => by
      simp [blockDefs, aliasDst, sarG]; simp only [List.count_cons, List.count_nil]; omega) (fun _ => lazyReg arg) region (fun _ y => by
      simp only [lazyReg, flattenNeed, List.count_append]; omega) (Ki.emitK _ rfl)
  | next laz th =>
    refine kur_bind (kur_conseq (hc ⟨laz, th⟩) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun a => ?_
    refine kur_bind (R := fun _ _ => True) (r1 := fun x => [x.1]) ?_ fun x => ?_
    · cases a with
      | some x => exact kur_pure (fun _ _ => trivial) (fun y => Nat.le_refl _)
      | none =>
        refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun r => ?_
        exact kur_ite _ (kur_pure (fun _ _ => trivial) (fun y => by simp)) kur_fail
    · rcases x with ⟨pro, th'⟩
      refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun arg => ?_
      exact kur_tail hl hp (fun _ => trivial) _ (Dx.emit _ _ [arg] fun y => by
      simp [blockDefs, aliasDst, sarG]; simp only [List.count_cons, List.count_nil]; omega) (fun _ => lazyReg arg) region (fun _ y => by
        simp only [lazyReg, flattenNeed, List.count_append]; omega) (Ki.emitK _ rfl)

theorem kur_n5G (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ∀ nex, kurT π J (fun _ => True) (sarR nex.laz) (col nex) (fun _ _ => True) (fun x => x.elim [] fun p => [p.1]) D)
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : kurR (Map := Map) π J rp D)
    (hq : kurR (Map := Map) π J rq D) (p : Nomm) (goal : CGoalL S) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n5G lf cod col rp rq p goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n5G
  refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun rp' => ?_
  refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun rq' => ?_
  refine kur_bind (R := fun _ _ => True) (r1 := fun _ => [rq'] ++ [rp']) ?_ fun o => ?_
  · have hc' : ∀ (x : Nat) y, ([rq'] ++ [rp']).count y ≤ (sarG goal ++ [rp'] ++ [rq']).count y := fun _ y => by
      simp only [List.count_append]; omega
    cases goal with
    | pick z o => exact kurs_rb (rbs_liftS hl Ki (np_emit rfl) (Dx.emit0 _ rfl [])) hc'
    | done =>
      refine kur_bind (kurs_rb (ro := fun _ => sarG (CGoalL.done : CGoalL S) ++ [rp'] ++ [rq'])
        (rbs_liftS hl Ki (fun _ h0 => bt_doneBlocks (np_h0 h0)) St.doneBlocks) fun _ _ => Nat.le_refl _) fun a => ?_
      rcases a with ⟨o0, o1⟩
      exact kurs_rb (rbs_liftS hl Ki (np_emit rfl) (Dx.emit0 _ rfl [])) hc'
    | next laz th =>
      refine kur_bind (kur_conseq (Q' := fun _ _ => True) (kur_frame (hc ⟨laz, th⟩) ([rp'] ++ [rq'])
        (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
        (fun y => by simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun a => ?_
      rcases a with _ | ⟨r, o⟩
      · exact kur_ite _ (kurs_rb (rbs_liftS hl Ki (np_emit rfl) (Dx.emit0 _ rfl [])) fun _ y => by
          simp only [Option.elim, List.nil_append, List.count_append]; omega) kur_fail
      · refine kur_bind (kur_conseq (Q' := fun _ _ => True) (kur_frame (Ki.forlK hl St r o) ([rp'] ++ [rq'])
          (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
          (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun x => ?_
        rcases x with ⟨z, o'⟩
        exact kurs_rb (rbs_liftS hl Ki (np_emit rfl) (Dx.emit0 _ rfl [])) fun _ y => by simp only [Option.elim, List.nil_append, List.count_append]; omega
  · refine kur_conseq (kur_bin hl St (Ki.bin St) (fun _ => trivial) cod p hp hq (runJ_true _) (runJ_true _) _ _ _ trivial region) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
      (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
    rw [kur_sarR_reg, kur_sarR_reg]; exact Nat.le_refl _

/-- **The case `%6` for a goal with no register** (`%pick`, `%done`): both branches from the goal,
their results under one fork at two fresh hops, `+past`, the test for `%pick`, the tail `fin`. -/
theorem kur_n6G (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (Ss : KUStepsS S Map D) (cod : Bell → Option Bool)
    {fin : NextL S → Lazy S → StateT σ Option (NextL S)}
    (hfin : ∀ nexCond lazy, kurT π J (fun s => LL nexCond.laz (π s) ∧ LL lazy (π s)) (sarR nexCond.laz ++ sarR lazy)
      (fin nexCond lazy) (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D)
    {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : kurR (Map := Map) π J rp D)
    (hq : kurR (Map := Map) π J rq D) (hr : kurR (Map := Map) π J rr D) (p : Nomm) (goal : CGoalL S)
    (hg : sarG goal = []) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n6G lf cod fin rp rq rr p goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n6G
  refine kur_bind (kur_conseq (kur_frame (hr goal region (goalJ_true _)) [] (F := fun s => LG goal (π s)) (boMono_lg goal))
    (fun s h => ⟨h, h⟩) (fun _ _ h => h) (fun y => by simp) (fun _ _ => Nat.le_refl _)) fun nex1 => ?_
  refine kur_bind (kur_conseq (kur_frame (hq goal region (goalJ_true _)) (sarR nex1.laz) (F := fun s => LL nex1.laz (π s))
    (boMono_ll _)) (fun s h => ⟨h.2, h.1⟩) (fun _ _ h => h) (fun y => by rw [hg]; simp)
    (fun _ _ => Nat.le_refl _)) fun nex0 => ?_
  have F01 : BoMono π fun s => LL nex0.laz (π s) ∧ LL nex1.laz (π s) :=
    fun s s' k h => ⟨boMono_ll _ s s' k h.1, boMono_ll _ s s' k h.2⟩
  refine kur_bind (kur_emitF Dx hl Ki F01 _ _ rfl) fun yes => ?_
  refine kur_bind (kur_emitF Dx hl Ki (F := fun s => yes < (π s).bo ∧ (LL nex0.laz (π s) ∧ LL nex1.laz (π s)))
    (fun s s' k h => ⟨Nat.lt_of_lt_of_le h.1 k, F01 s s' k h.2⟩) _ _ rfl) fun nuh => ?_
  have F3 : BoMono π fun s => nuh < (π s).bo ∧ (yes < (π s).bo ∧ (LL nex0.laz (π s) ∧ LL nex1.laz (π s))) :=
    fun s s' k h => ⟨Nat.lt_of_lt_of_le h.1 k, Nat.lt_of_lt_of_le h.2.1 k, F01 s s' k h.2.2⟩
  refine kur_bind (kurs_rbF F3 (rbs_liftS hl Ki (np_qm (QM.setTag' _ _)) (Dx.setTag _ _)) _) fun _ => ?_
  refine kur_bind (kurs_rbF F3 (rbs_liftS hl Ki (np_qm (QM.setTag' _ _)) (Dx.setTag _ _)) _) fun _ => ?_
  refine kur_ite _ kur_fail (kur_ite _ kur_fail ?_)
  refine kur_bind (kur_conseq (Ki.lift hl (np_qm (QM.liftO' _)) (kur_pastFork Ss cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
    (fun s h => ll_fork1 h.2.1 h.1 h.2.2.1 h.2.2.2) (fun _ _ h => h)
    (fun y => by rw [sarR_fork1]; exact Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun lazy => ?_
  refine kur_bind (kur_conseq (kur_frame (hp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region (goalJ_true _)) (sarR lazy)
    (F := fun s => LL lazy (π s)) (boMono_ll _)) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (fun y => by simp [sarG]) (fun _ _ => Nat.le_refl _)) fun nexCond => ?_
  exact hfin nexCond lazy

theorem kur_n10G (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {rv rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hv : kurR (Map := Map) π J rv D)
    (hq : kurR (Map := Map) π J rq D) (a : Nat) (v q : Nomm) (goal : CGoalL S) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n10G lf cod rv rq a v q goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n10G
  refine kur_bind ((Ki.lift hl (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal))) fun next => ?_
  refine kur_bind ((Ki.lift hl (fun _ h0 => bt_intoL (np_h0 h0) _ _ trivial) (kur_intoL St next a))) fun x => ?_
  rcases x with ⟨don, rec, o⟩
  refine kur_bind (kur_conseq (kur_frame (((Ki.bin St).pastK hl St (fun _ => trivial) cod ⟨rec, jmp0 o⟩ v region trivial)) (sarR don)
    (F := fun s => LL don (π s)) (boMono_ll _)) (fun g h => ⟨h.2, h.1⟩) (fun _ _ h => h)
    (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun nexR => ?_
  exact kur_conseq (kur_bin hl St (Ki.bin St) (fun _ => trivial) cod q hq hv (runJ_true _) (runJ_true _) don nexR.laz nexR.th trivial region) (fun g h => ⟨h.2, h.1.1⟩)
    (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)

theorem kur_n11sG (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (snd : Nomm → NeedOrd → Bool)
    {rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hq : kurR (Map := Map) π J rq D) (tag : Nat) (q : Nomm)
    (body : Noun) (goal : CGoalL S) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n11sG lf snd rq tag q body goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n11sG
  refine kur_ite _ (hq goal region (goalJ_true _)) ?_
  refine kur_bind ((Ki.lift hl (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal))) fun nex => ?_
  refine kur_bind ((Ki.lift hl (fun _ h0 => bt_pastIfL (np_h0 h0) _ _ _ _ trivial) (kur_pastIfL Dx snd nex q region))) fun nex' => ?_
  refine kur_bind (kur_emitF Dx hl Ki (boMono_ll nex'.laz) _ _ rfl) fun epil => ?_
  refine kur_bind (kur_conseq (hq (CGoalL.next nex'.laz (jmp0 epil)) region (goalJ_true _)) (fun s h => h.2) (fun _ _ h => h)
    (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nexFol => ?_
  refine kur_bind ((Ki.lift hl (fun _ h0 => bt_lazyBound (np_h0 h0) _ _ trivial) (kur_lazyBound Dx nexFol region))) fun nexFol2 => ?_
  refine kur_bind (kurs_kuF hl Ki (boMono_ll nexFol2.laz) (np_emit rfl) (Dx.emit0 _ rfl _)) fun prol => ?_
  exact kur_pure (fun s h => h) (fun y => Nat.le_refl _)

theorem kur_n11dG (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (St : KUSteps S Map D) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    {rh rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hh : kurR (Map := Map) π J rh D)
    (hq : kurR (Map := Map) π J rq D) (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL S) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n11dG lf cod snd rh rq tag h q body goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n11dG
  refine kur_ite _ ?_ ?_
  · refine kur_bind (hq goal region (goalJ_true _)) fun nexFol => ?_
    refine kur_ite _ (kur_pure (fun s h => h) (fun y => Nat.le_refl _)) ?_
    refine kur_bind (((Ki.bin St).pastK hl St (fun _ => trivial) cod nexFol h region trivial)) fun nexFol' => ?_
    refine kur_bind (kur_conseq (kur_frame (hh (CGoalL.next (ofSure Sure.bunt) nexFol'.th) region (goalJ_true _))
      (sarR nexFol'.laz) (F := fun s => LL nexFol'.laz (π s)) (boMono_ll _)) (fun s h => ⟨lg_ofSure _ _ _, h.1⟩)
      (fun _ _ h => h) (fun y => by rw [sarG_next, kur_sarR_bunt]; simp) (fun _ _ => Nat.le_refl _)) fun nexToke => ?_
    exact ((Ki.bin St).copyK hl St nexToke nexFol'.laz trivial)
  · refine kur_bind ((Ki.lift hl (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal))) fun nex => ?_
    refine kur_bind ((Ki.lift hl (fun _ h0 => bt_pastIfL (np_h0 h0) _ _ _ _ trivial) (kur_pastIfL Dx snd nex q region))) fun nex' => ?_
    refine kur_bind (kurs_kuF hl Ki (boMono_ll nex'.laz) (np_qm QM.re') (Dx.re' _)) fun toke => ?_
    refine kur_bind (kur_emitF Dx hl Ki (boMono_ll nex'.laz) _ _ rfl) fun epil => ?_
    refine kur_bind (kur_conseq (kur_frame (hq (CGoalL.next nex'.laz (jmp0 epil)) region (goalJ_true _)) [toke]
      (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun s h => ⟨h.2, trivial⟩) (fun _ _ h => h.1)
      (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nexFol1 => ?_
    refine kur_bind (kur_conseq (kur_frame ((Ki.lift hl (fun _ h0 => bt_lazyBound (np_h0 h0) _ _ trivial) (kur_lazyBound Dx nexFol1 region))) [toke]
      (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1)
      (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nexFol2 => ?_
    refine kur_bind (kurs_kuF hl Ki (boMono_ll nexFol2.laz) (np_emit rfl) (Dx.emit0 _ rfl _)) fun prol => ?_
    refine kur_bind (kur_conseq (kur_frame (hh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region (goalJ_true _))
      (sarR nexFol2.laz) (F := fun s => LL nexFol2.laz (π s)) (boMono_ll _)) (fun s h => ⟨lg_ofSure _ _ _, h⟩)
      (fun _ _ h => h) (fun y => by rw [sarG_next, kur_sarR_reg]; simp only [List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun nexToke => ?_
    exact ((Ki.bin St).copyK hl St nexToke nexFol2.laz trivial)

theorem kur_n12G (Dx : DAx (Map := Map) D) (hl : KULift π lf D) (Ki : KUStepsI S Map π lf J) (St : KUSteps S Map D) (cod : Bell → Option Bool)
    {kf : NextL S → StateT σ Option (Nat × Nat)}
    (hkf : ∀ nex, kurT π J (fun _ => True) (sarR nex.laz) (kf nex) (fun _ _ => True) (fun x => [x.2]) D)
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : kurR (Map := Map) π J rp D)
    (hq : kurR (Map := Map) π J rq D) (p : Nomm) (goal : CGoalL S) (region : List Nat) :
    kurT π J (fun s => LG goal (π s)) (sarG goal) (n12G lf cod kf rp rq p goal region)
      (fun x s => LG x.goal (π s)) (fun x => sarR x.laz) D := by
  unfold n12G
  refine kur_bind ((Ki.lift hl (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal))) fun nex => ?_
  refine kur_bind (kur_conseq (hkf nex) (fun _ _ => trivial) (fun _ _ h => h) (fun y => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) fun x => ?_
  rcases x with ⟨out, pro⟩
  refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun rPath => ?_
  refine kur_bind (kurs_ku hl Ki (np_qm QM.re') (Dx.re' _)) fun rRef => ?_
  refine kur_bind (kurs_ku hl Ki (ro := fun _ => [rPath] ++ [rRef]) (np_emit rfl)
    (Dx.emit _ _ _ fun y => by
      simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega)) fun oSpy => ?_
  refine kur_conseq (kur_bin hl St (Ki.bin St) (fun _ => trivial) cod p hp hq (runJ_true _) (runJ_true _) _ _ _ trivial region) (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩)
    (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
  rw [kur_sarR_reg, kur_sarR_reg]; simp only [List.count_append]; omega

end G

/-! ## The soft run's own cases -/

theorem rb_simpleNextL (goal : CGoalL S) : RB (Map := Map) (simpleNextL goal) := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact rb_pure _
  | done => exact rb_bind rb_re fun _ => rb_bind (rb_emit _) fun _ => rb_pure _
  | pick z o => exact rb_bind rb_re fun _ => rb_bind (rb_emit _) fun _ => rb_pure _

/-- **The argument of a soft call and the rest of the call**: the callee's need on fresh registers
(`+need-ord-alloc-regs`), the call's block (`cbm`, which only grows `re` and `bo`: the goal's tree is
consumed by `+kerf`), the argument under a new bond when the block is soft (`+soft-bond`), the
formula's run, `+past`, the subject's run, `+copy`. -/
theorem kurs_callArg {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (Ki : KUStepsIS S Map I) (cod : Bell → Option Bool) {rp rq : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : kurR (Map := Map) GenSf.g I rp D) (hq : kurR (Map := Map) GenSf.g I rq D) (p q : Nomm) (bNed : NeedOrd)
    (cbm : Need → CMS Map Nat) (goal : CGoalL S)
    (hcb : ∀ subNed, kurT GenSf.g I (fun s => LG goal s.g) (sarG goal) (cbm subNed) (fun _ _ => True) (fun _ => []) D)
    (region : List Nat) :
    kurT GenSf.g I (fun s => LG goal s.g) (sarG goal) (do
      let subNed ← liftS (needOrdAllocRegs bNed)
      let callBlock ← cbm subNed
      let nexArg ← withSoft fun sf => if sf callBlock then
        softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL S) region
        else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
      let nexFol ← liftS (pastL cod nexFol p region)
      let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
      liftS (copyL nexSub nexFol.laz)) (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D := by
  refine kur_bind (kurs_kuF kuLift_liftS Ki.toKUStepsI (boMono_lg goal) (np_qm (qm_needOrdAllocRegs bNed)) (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx bNed) (sarG goal)
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp) (fun _ _ => Nat.le_refl _))) fun subNed => ?_
  refine kur_bind (kur_conseq (kur_frame (hcb subNed) (flattenNeed subNed) (F := fun _ => True) (fun _ _ _ _ => trivial))
    (fun s h => ⟨h, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)) fun callBlock => ?_
  refine kur_bind (kurs_withSoft fun sf => kur_ite _ (kur_conseq (kurs_softBond Ki Dx _ region) (fun _ _ => trivial)
    (fun _ _ h => h) (fun y => by rw [sarR_ofSure]; simp) (fun _ _ => Nat.le_refl _))
    (kur_pure (fun _ _ => lg_ofSure _ _ _) fun y => ?_)) fun nexArg => ?_
  · show (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))).count y ≤ _
    rw [sarR_ofSure]; simp
  · exact kur_conseq (kum_bin kuLift_liftS St (Ki.bin St) (fun _ => trivial) cod p hp (runJ_true _) (kum_fol hq (runJ_true _) q nexArg.th trivial region) nexArg.laz region)
      (fun s h => ⟨trivial, h⟩) (fun _ _ h => h) (fun y => by simp) (fun _ _ => Nat.le_refl _)

/-- **A call's block from the goal** (`+simple-next`, `+kerf`, then the call's block): the goal's tree
is counted in and consumed. -/
theorem kurs_kerfBlockS (Ki : KUStepsIS S Map I) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (goal : CGoalL S) {β : Type} (k : Nat × Nat → CMS Map β)
    (hk : ∀ x, kurT GenSf.g I (fun _ => True) [x.2] (k x) (fun _ _ => True) (fun _ => []) D) :
    kurT GenSf.g I (fun s => LG goal s.g) (sarG goal)
      (do let nex ← liftS (simpleNextL goal); let x ← kerfS (Map := Map) nex; k x) (fun _ _ => True) (fun _ => []) D :=
  kur_bind (Ki.lift kuLift_liftS (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal)) fun nex =>
    kur_bind (kurs_kerfS Ki Dx nex) fun x => kur_conseq (hk x) (fun _ _ => trivial) (fun _ _ h => h)
      (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

theorem kurs_keyBlockS (Ki : KUStepsIS S Map I) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (b : Bell) (k : Noun) (subV : List Nat) (goal : CGoalL S) :
    kurT GenSf.g I (fun s => LG goal s.g) (sarG goal) (keyBlockS (Map := Map) b k subV goal) (fun _ _ => True)
      (fun _ => []) D := by
  unfold keyBlockS
  exact kurs_kerfBlockS Ki Dx goal _ fun x => by
    rcases x with ⟨out, pro⟩
    exact kurs_ku kuLift_liftS Ki.toKUStepsI (np_emit rfl) (Dx.emit _ _ [] fun y => by simp [blockDefs, aliasDst_callOp])

/-- **The case `%2` of the soft run** (`callLS`): the indirect call, the drop path, the direct call
with no key (its block from the goal, `+soft-new`), the memo-keyed call (`keyBlockS`). -/
theorem kurs_callLS {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (Ki : KUStepsIS S Map I) (env : CallEnv) {rp rq : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : kurR (Map := Map) GenSf.g I rp D) (hq : kurR (Map := Map) GenSf.g I rq D) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    kurT GenSf.g I (fun s => LG goal s.g) (sarG goal) (callLS env rp rq p q info sup goal region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D := by
  unfold callLS
  rcases info with _ | ⟨b, key⟩
  · dsimp only
    refine kur_bind ((Ki.lift kuLift_liftS (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal))) fun nex => ?_
    refine kur_bind (kur_conseq (kurs_kerfS Ki Dx (P := fun _ => True) nex) (fun _ _ => trivial) (fun _ _ h => h)
      (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun a => ?_
    rcases a with ⟨out, pro⟩
    refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (np_qm QM.re') (Dx.re' _)) fun rSub => ?_
    refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (np_qm QM.re') (Dx.re' _)) fun rFol => ?_
    refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (ro := fun _ => [rSub] ++ [rFol]) (np_emit rfl)
      (Dx.emit _ _ _ fun y => by
        simp [blockDefs, aliasDst]; simp only [List.count_cons, List.count_nil]; omega)) fun o => ?_
    refine kur_conseq (kur_bin kuLift_liftS St (Ki.bin St) (fun _ => trivial) env.cod p hp hq (runJ_true _) (runJ_true _) _ _ _ trivial region)
      (fun g _ => ⟨ll_ofSure _ _, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => ?_) (fun _ _ => Nat.le_refl _)
    rw [kur_sarR_reg, kur_sarR_reg]; simp only [List.count_append]; omega
  · dsimp only
    split
    · rename_i th _
      exact kur_conseq (kum_bin kuLift_liftS St (Ki.bin St) (fun _ => trivial) env.cod p hp (runJ_true _) (kum_fol hq (runJ_true _) q th trivial region) (ofSure Sure.bunt) region)
        (fun g _ => ⟨trivial, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => by rw [kur_sarR_bunt]; simp)
        (fun _ _ => Nat.le_refl _)
    · split
      · refine kurs_callArg Dx St Ki env.cod hp hq p q _ _ goal (fun subNed => ?_) region
        split
        · exact kurs_rb (rbs_bind (rbs_liftS kuLift_liftS Ki.toKUStepsI (np_emit rfl) (Dx.emit0 _ rfl [])) fun o =>
            rbs_ite _ (rbs_bind (rbs_softNew Ki _ _ _ _ _ _ _ _ _) fun _ => rbs_pure _) (rbs_pure _)) fun _ y => kur_cnt0 _ y
        · exact kurs_kerfBlockS Ki Dx goal _ fun x => by
            rcases x with ⟨out, pro⟩
            exact kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (np_emit rfl) (Dx.emit _ [pro] [] fun y => by
              simp [blockDefs, aliasDst_callOpR])) fun o => kurs_rb (rbs_ite _ (rbs_bind (rbs_softNew Ki _ _ _ _ _ _ _ _ _)
                fun _ => rbs_pure _) (rbs_pure _)) fun _ y => kur_cnt0 _ y
      · split
        · exact kurs_callArg Dx St Ki env.cod hp hq p q _ _ goal (fun subNed => kurs_keyBlockS Ki Dx _ _ _ _) region
        · exact kur_fail
      · exact kur_fail

/-- **The case `%mean` of the soft run** (`meanS`): the trap arm's need on fresh registers, the hint's
blocks around the formula's run (`+past-if`, `+lazy-bound`), the argument (with `+soft-new` and
`+soft-bond` where the formula does not make the need), the trap's run, `+copy`. -/
theorem kurs_meanS {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (Ki : KUStepsIS S Map I) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (region : List Nat)
    {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} (hp : kurR (Map := Map) GenSf.g I rp D)
    (hq : kurR (Map := Map) GenSf.g I rq D) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun)
    (goal : CGoalL S) :
    kurT GenSf.g I (fun s => LG goal s.g) (sarG goal) (meanS env snd region rp rq p b q body k goal)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D := by
  unfold meanS
  dsimp only
  split
  · exact kur_fail
  · rename_i bNed _
    have triv : BoMono (Map := Map) GenSf.g fun _ => True := fun _ _ _ _ => trivial
    refine kur_bind (kurs_kuF kuLift_liftS Ki.toKUStepsI (boMono_lg goal) (np_qm (qm_needOrdAllocRegs bNed)) (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx bNed) (sarG goal)
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp) (fun _ _ => Nat.le_refl _))) fun subNed => ?_
    refine kur_bind (kur_conseq (kur_frame ((Ki.lift kuLift_liftS (fun _ h0 => bt_simpleNextL (np_h0 h0) _ (goalJ_true _)) (kur_simpleNextL Dx goal))) (flattenNeed subNed) triv)
      (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun y => by simp only [List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun nex => ?_
    refine kur_bind (kur_conseq (kur_frame ((Ki.lift kuLift_liftS (fun _ h0 => bt_pastIfL (np_h0 h0) _ _ _ _ trivial) (kur_pastIfL Dx snd nex q region))) (flattenNeed subNed) triv)
      (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nex' => ?_
    refine kur_bind (kur_emitF Dx kuLift_liftS Ki.toKUStepsI (boMono_ll nex'.laz) _ _ (by cases meanKonst env b k <;> rfl)) fun epil => ?_
    refine kur_bind (kur_conseq (kur_frame (hq (CGoalL.next nex'.laz (jmp0 epil)) region (goalJ_true _)) (flattenNeed subNed) triv)
      (fun s h => ⟨h.2, trivial⟩) (fun _ _ h => h.1) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
      fun nexFol1 => ?_
    refine kur_bind (kur_conseq (kur_frame ((Ki.lift kuLift_liftS (fun _ h0 => bt_lazyBound (np_h0 h0) _ _ trivial) (kur_lazyBound Dx nexFol1 region))) (flattenNeed subNed) triv)
      (fun s h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
      fun nexFol2 => ?_
    refine kur_bind (kurs_kuF kuLift_liftS Ki.toKUStepsI (boMono_ll nexFol2.laz) (np_emit rfl)
      (Dx.emit0 _ (by cases meanKonst env b k <;> rfl) _)) fun prol => ?_
    refine kur_bind (R := fun x s => LG x.goal s.g ∧ LL nexFol2.laz s.g)
      (r1 := fun x => sarR x.laz ++ sarR nexFol2.laz) ?_ fun nexArg => ?_
    · refine kur_ite _ (kur_pure (fun s h => ⟨lg_ofSure _ _ _, h⟩) fun y => ?_) ?_
      · show (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S)) ++ sarR nexFol2.laz).count y ≤ _
        rw [sarR_ofSure]; simp only [List.count_append]; omega
      · refine kur_bind (kurs_rbF (boMono_ll nexFol2.laz) (rbs_softNew Ki _ _ _ _ _ _ _ _ _) _) fun _ => ?_
        exact kur_conseq (kur_frame (kurs_softBond Ki Dx _ region) (sarR nexFol2.laz) (boMono_ll _))
          (fun s h => ⟨trivial, h⟩) (fun _ _ h => h)
          (fun y => by rw [sarR_ofSure]; simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)
    · refine kur_bind (kur_frame (hp (CGoalL.next nexArg.laz nexArg.th) region (goalJ_true _)) (sarR nexFol2.laz)
        (boMono_ll _)) fun nexTrap => ?_
      exact ((Ki.bin St).copyK kuLift_liftS St nexTrap nexFol2.laz trivial)

/-! ## The induction -/

/-- **Every run of `runLCS2` from an `LG` goal returns an `LG` result, grows `re` and `bo`, and has
the count from the goal's tree to the result's** (from `KUSteps` and `KUStepsS`). -/
theorem kurs_run {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (Ss : KUStepsS S Map D) (Ki : KUStepsIS S Map I) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), kurR (Map := Map) GenSf.g I (runLCS2 (S := S) env snd sup nm) D
  | Nomm.cons p q, sup, goal, region, _ => by
    rw [runLCS2_eq_consG]
    exact kur_consG Dx kuLift_liftS Ki.toKUStepsI St env.cod (kurs_run Dx St Ss Ki env snd p sup) (kurs_run Dx St Ss Ki env snd q sup) p q goal
      region
  | Nomm.n0 ax, sup, goal, region, _ => (Ki.lift kuLift_liftS (np_runLC_n0 env sup ax goal region)
    (kur_runN0 Dx env sup ax goal region))
  | Nomm.n1 k, sup, goal, region, _ => by
    cases goal with
    | next laz th =>
      refine kur_bind (kur_conseq (kurs_medeLS Ki Dx th k laz) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
        (fun _ _ => Nat.le_refl _)) fun o => ?_
      exact kur_pure (fun _ _ => lg_ofSure _ _ _) fun y => by rw [kur_sarR_bunt]; exact Nat.le_refl _
    | pick z o => exact (Ki.lift kuLift_liftS (np_runLC_n1 env sup k _ region fun _ _ h => by cases h)
      (kur_runN1 Dx St env sup k _ region))
    | done => exact (Ki.lift kuLift_liftS (np_runLC_n1 env sup k _ region fun _ _ h => by cases h)
      (kur_runN1 Dx St env sup k _ region))
  | Nomm.n3 p, sup, goal, region, _ => by
    rw [runLCS2_eq_n3G]
    exact kur_n3G Dx kuLift_liftS Ki.toKUStepsI St (kurs_collapseLazyAtomLS Ki Dx) (kurs_run Dx St Ss Ki env snd p sup) goal region
  | Nomm.n4 p, sup, goal, region, _ => by
    rw [runLCS2_eq_n4G]
    exact kur_n4G Dx kuLift_liftS Ki.toKUStepsI (kurs_collapseLazyAtomLS Ki Dx) (kurs_run Dx St Ss Ki env snd p sup) goal region
  | Nomm.n5 p q, sup, goal, region, _ => by
    rw [runLCS2_eq_n5G]
    exact kur_n5G Dx kuLift_liftS Ki.toKUStepsI St env.cod (kurs_collapseLazyAtomLS Ki Dx) (kurs_run Dx St Ss Ki env snd p sup)
      (kurs_run Dx St Ss Ki env snd q sup) p goal region
  | Nomm.n6 p q r, sup, goal, region, _ => by
    cases goal with
    | next laz th =>
      exact kurs_sixNext Dx St Ss Ki env.cod snd (kurs_run Dx St Ss Ki env snd p sup) (kurs_run Dx St Ss Ki env snd q sup)
        (kurs_run Dx St Ss Ki env snd r sup) p q r 3 laz th region
    | pick z o =>
      rw [runLCS2_eq_n6G env snd sup region p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G Dx kuLift_liftS Ki.toKUStepsI Ss env.cod (kurs_finS Dx St Ki) (kurs_run Dx St Ss Ki env snd p sup)
        (kurs_run Dx St Ss Ki env snd q sup) (kurs_run Dx St Ss Ki env snd r sup) p _ rfl region
    | done =>
      rw [runLCS2_eq_n6G env snd sup region p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G Dx kuLift_liftS Ki.toKUStepsI Ss env.cod (kurs_finS Dx St Ki) (kurs_run Dx St Ss Ki env snd p sup)
        (kurs_run Dx St Ss Ki env snd q sup) (kurs_run Dx St Ss Ki env snd r sup) p _ rfl region
  | Nomm.n7 p q, sup, goal, region, _ =>
    kur_bind (kurs_run Dx St Ss Ki env snd q (some p) goal region (goalJ_true _)) fun nex =>
      kur_conseq (kurs_run Dx St Ss Ki env snd p sup nex.goal region (goalJ_true _)) (fun _ h => h) (fun _ _ h => h)
        (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  | Nomm.n10 a v q, sup, goal, region, _ => by
    rw [runLCS2_eq_n10G]
    exact kur_n10G Dx kuLift_liftS Ki.toKUStepsI St env.cod (kurs_run Dx St Ss Ki env snd v sup) (kurs_run Dx St Ss Ki env snd q sup) a v q goal
      region
  | Nomm.n2 p q info, sup, goal, region, _ =>
    kurs_callLS Dx St Ki env (kurs_run Dx St Ss Ki env snd p sup) (kurs_run Dx St Ss Ki env snd q sup) p q info sup goal region
  | Nomm.n11s tag q body, sup, goal, region, _ => by
    rw [runLCS2_eq_n11sG]
    exact kur_n11sG Dx kuLift_liftS Ki.toKUStepsI snd (kurs_run Dx St Ss Ki env snd q sup) tag q body goal region
  | Nomm.n11d tag h q body, sup, goal, region, _ => by
    rw [runLCS2_eq_n11dG]
    exact kur_n11dG Dx kuLift_liftS Ki.toKUStepsI St env.cod snd (kurs_run Dx St Ss Ki env snd h sup) (kurs_run Dx St Ss Ki env snd q sup) tag h q
      body goal region
  | Nomm.mean p b q body k, sup, goal, region, _ => by
    rw [runLCS2_eq_meanS]
    exact kurs_meanS Dx St Ki env snd region (kurs_run Dx St Ss Ki env snd p sup) (kurs_run Dx St Ss Ki env snd q sup) p b q body k goal
  | Nomm.n12 p q, sup, goal, region, _ => by
    rw [runLCS2_eq_n12G]
    exact kur_n12G Dx kuLift_liftS Ki.toKUStepsI St env.cod (fun nex => kurs_kerfS Ki Dx nex) (kurs_run Dx St Ss Ki env snd p sup)
      (kurs_run Dx St Ss Ki env snd q sup) p goal region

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
#check @kurs_run
#print axioms kurs_run

#check @kurs_collapseLazyAtomLS
#check @aliasDst_callOpR
#print axioms kurs_collapseLazyAtomLS

end Raw
end SkaModel
end Formalization
