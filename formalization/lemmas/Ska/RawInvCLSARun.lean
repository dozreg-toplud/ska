import lemmas.Ska.RawInvCLSARunSteps
import lemmas.Ska.RawInvCLTopN

/-!
# Single assignment with calls: the induction on `PlainN`

README Gaps 14 (b), track D.  `HRS rp`: `HRL` (`Fresh` goals with the label
clause `LG`, `RawInvCLLab.lean`) with the linear count of definitions of
`RawInvCLSARunBase.lean`: each step of the `HT` skeleton with its count
(`hcl_*`); the walks' counts are the fields of `SarSteps`.

* `hcl_simpleNextL`, `hcl_bombL`, `hcl_splitL`, `hcl_intoL`, `hcl_pastL`,
  `hcl_copyL`, `hcl_tail`, `hcl_bin` (run q, `+past`, run p, `+copy`),
  `hcl_callL`.
* `SarStepsW` (the fields of `SarSteps` still open: `+split`, `+into`,
  `+copy`, `+collapse-lazy-atom`, `+kerf`; `+mede` and `+from` are proved in
  `RawInvCLSARunSteps.lean`), `sarSteps_of`.
* The induction is `sarRunMb` (`RawInvCLSARunD.lean`, over `mono`);
  `sarRun_plainOf` (`runLC` on `PlainN`) and the top on `PlainN` are its
  instance at `mono` false (`RawInvCLSARunN.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-- **`HRL` with the count of definitions.** -/
abbrev HRS (rp : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ goal region, HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal) (rp goal region)
    (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz)

theorem sar_comm (a b : List Nat) (y : Nat) : (a ++ b).count y ≤ (b ++ a).count y := by
  simp only [List.count_append]; omega

/-! ## The steps with counts -/

theorem hcl_simpleNextL (goal : CGoalL S) :
    HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal) (simpleNextL goal : CM Map (NextL S))
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) :=
  HC.ofC (htl_simpleNextL goal) (fun _ h => sarGA_of h.1) (sc_simpleNextL goal)

theorem hcl_bombL {P : Comp.Gen Map → Prop} (ri : List Nat) (miss : Option Nat) :
    HC P ri (bombL miss : CM Map (NextL S)) (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) :=
  HC.of (htl_bombL miss) (sc_bombL ri miss)

theorem hcl_splitL (St : SarSteps S Map) (nex : NextL S) :
    HC (fun g => Fresh g nex.th ∧ LL nex.laz g) (sarR nex.laz) (splitL nex : CM Map (Lazy S × Lazy S × Nat))
      (fun x g => Fresh g (jmp0 x.2.2) ∧ (LL x.1 g ∧ LL x.2.1 g)) (fun x => sarR x.1 ++ sarR x.2.1) :=
  HC.ofC (htl_splitL labSteps nex) (fun _ h => fresh_args h.1) (St.split nex)

theorem hcl_intoL (St : SarSteps S Map) (nex : NextL S) (axe : Nat) :
    HC (fun g => Fresh g nex.th ∧ LL nex.laz g) (sarR nex.laz) (intoL nex axe : CM Map (Lazy S × Lazy S × Nat))
      (fun x g => Fresh g (jmp0 x.2.2) ∧ (LL x.1 g ∧ LL x.2.1 g)) (fun x => sarR x.1 ++ sarR x.2.1) :=
  HC.ofC (htl_intoL labSteps nex axe) (fun _ h => fresh_args h.1) (St.into nex axe)

theorem hcl_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    HC (fun g => Fresh g nex.th ∧ LL nex.laz g) (sarR nex.laz) (pastL cod nex nom region : CM Map (NextL S))
      (fun x g => Fresh g x.th ∧ LL x.laz g) (fun x => sarR x.laz) :=
  HC.ofC (htl_pastL labSteps cod nex nom region) (fun _ h => fresh_args h.1) (sc_pastL cod nex nom region)

theorem hcl_copyL (St : SarSteps S Map) (first : NextL S) (second : Lazy S) :
    HC (fun g => Fresh g first.th ∧ (LL first.laz g ∧ LL second g)) (sarR first.laz ++ sarR second)
      (copyL first second : CM Map (NextL S)) (fun x g => Fresh g x.th ∧ LL x.laz g) (fun x => sarR x.laz) :=
  HC.ofC (C := first.th.args = [] ∧ LabUniq first.laz ∧ LabUniq second) (htl_copyL labSteps first second)
    (fun _ h => ⟨fresh_args h.1, h.2.1.1, h.2.2.1⟩)
    fun c => St.copy first second c.1 c.2.1 c.2.2

/-- A run for an `ofSure` goal at a block just emitted. -/
theorem hcl_tail {P : Comp.Gen Map → Prop} {rp : CGoalL S → List Nat → CM Map (NextL S)}
    (h : HRS (Map := Map) rp) {b : Blob} (hpar : b.par = []) (hb : ∀ g, P g → ∀ j ∈ finJumps b.fin, Fresh g j)
    (hP : Stab P) (htr : ∀ op ∈ b.body, trOp op = false) (s : Sure S) (region : List Nat) {ri : List Nat}
    (hc : ∀ y, (blockDefs b).count y + (flattenNeed s.ned).count y ≤ ri.count y) :
    HC P ri (do let o ← emit b; rp (CGoalL.next (ofSure s) (jmp0 o)) region : CM Map (NextL S))
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) :=
  HC.bind' (hc_emit (ro := flattenNeed s.ned) hpar hb hP htr hc) fun _ =>
    HC.conseq (h _ _) (fun _ h => ⟨h.2, lg_ofSure _ _ _⟩) (fun _ _ h => h)
      (fun y => Nat.le_of_eq (by rw [sarG_next, sarR_ofSure])) (fun _ _ => Nat.le_refl _)

/-- **The tail of the binary cases**: run `q` for `lq`, `+past`, run `p` for
`lp`, `+copy`. -/
theorem hcl_bin (St : SarSteps S Map) (cod : Bell → Option Bool) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (p : Nomm) (hp : HRS (Map := Map) rp) (hq : HRS (Map := Map) rq) (lq lp : Lazy S) (th : Jmp)
    (region : List Nat) :
    HC (fun g => Fresh g th ∧ LL lq g ∧ LL lp g) (sarR lq ++ sarR lp) (do
      let nex2 ← rq (CGoalL.next lq th) region
      let nex2 ← pastL cod nex2 p region
      let nex1 ← rp (CGoalL.next lp nex2.th) region
      copyL nex1 nex2.laz : CM Map (NextL S)) (fun nex g => Fresh g nex.th ∧ LG nex.goal g)
      (fun nex => sarR nex.laz) := by
  refine HC.bind' (HC.weak (HC.frame (hq (CGoalL.next lq th) region) (stab_ll lp) (sarR lp))
    fun g h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) fun nex2 => ?_
  refine HC.bind' (HC.weak (HC.frame (hcl_pastL cod nex2 p region) (stab_ll lp) (sarR lp))
    fun g h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩) fun nex2' => ?_
  refine HC.bind' (HC.conseq (HC.frame (hp (CGoalL.next lp nex2'.th) region) (stab_ll nex2'.laz) (sarR nex2'.laz))
    (fun g h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ _ h => h) (sar_comm _ _) (fun _ _ => Nat.le_refl _)) fun nex1 => ?_
  exact HC.conseq (hcl_copyL St nex1 nex2'.laz) (fun g h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h => h)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

/-- **The indirect call.** -/
theorem hcl_callL (St : SarSteps S Map) (env : CallEnv) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (p q : Nomm) (sup : Option Nomm) (hp : HRS (Map := Map) rp) (hq : HRS (Map := Map) rq) (goal : CGoalL S)
    (region : List Nat) :
    HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal)
      (callL env rp rq p q Option.none sup goal region : CM Map (NextL S))
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) := by
  unfold callL
  refine HC.bind' (hcl_simpleNextL goal) fun nex => ?_
  refine HC.bind' (HC.ofC (HT.weak (ht_kerf nex) fun _ h => h.1) (fun _ h => fresh_args h.1) (St.kerf nex))
    fun a => ?_
  rcases a with ⟨out, pro⟩
  refine HC.bind' (HC.of (ht_qf QM.re' _) (sc_re _)) fun rSub => HC.bind' (HC.of (ht_qf QM.re' _) (sc_re _))
    fun rFol => HC.bind' (hc_emit (ro := [rFol, rSub]) rfl (js_hop fun g h => h) (stab_fresh _) (by simp [trOp])
      (cnt_perm_le (List.Perm.cons _ (List.Perm.swap _ _ _)))) fun o => ?_
  exact HC.conseq (hcl_bin St env.cod p hp hq _ _ _ _) (fun g h => ⟨h.2, ll_ofSure _ _, ll_ofSure _ _⟩)
      (fun _ _ h => h) (fun y => by simp [sarR_ofSure, lazyReg, flattenNeed]) (fun _ _ => Nat.le_refl _)

/-! ## The induction -/

/-! ## With the proved fields -/

/-- **The fields of `SarSteps` still open.** -/
structure SarStepsW (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] [MapKeys Map] :
    Prop where
  split : ∀ (nex : NextL S), nex.th.args = [] →
    SCR (Map := Map) (sarR nex.laz) (splitL nex) (fun x => sarR x.1 ++ sarR x.2.1)
  into : ∀ (nex : NextL S) (axe : Nat), nex.th.args = [] →
    SCR (Map := Map) (sarR nex.laz) (intoL nex axe) (fun x => sarR x.1 ++ sarR x.2.1)
  copy : ∀ (first : NextL S) (second : Lazy S), first.th.args = [] → LabUniq first.laz → LabUniq second →
    SCR (Map := Map) (sarR first.laz ++ sarR second) (copyL first second) (fun x => sarR x.laz)
  collapse : ∀ (nex : NextL S), SCR (Map := Map) (sarR nex.laz) (collapseLazyAtomL nex)
    (fun a => match a with | some x => [x.1] | Option.none => [])
  kerf : ∀ (nex : NextL S), nex.th.args = [] → SCR (Map := Map) (sarR nex.laz) (kerf nex) (fun x => [x.2])

theorem sarSteps_of (W : SarStepsW S Map) : SarSteps S Map :=
  ⟨W.split, W.into, W.copy, fun th k laz ha => sar_mede th k laz (sarSt_emitHop ha), W.collapse, W.kerf, sar_fromL_field⟩

end Raw
end SkaModel
end Formalization
