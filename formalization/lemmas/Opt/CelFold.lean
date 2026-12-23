import lemmas.Total.SoftRum
import lemmas.Opt.CelCutStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell guard through the fold of `+soft-done` (track OPT, run one; (CEL))

The fold of `+soft-done` over the open calls keeps the local form of the cell guard on the view through `unproxy`
when every `softEmit` keeps it.  The step is a theorem at the calls without a recorded request
(`softStep_noreq_cel`) and without a try (`softStep_notry_cel`); the calls WITH tries are the one piece left.

* `SoftStepCelTries` (NAMED, ours, NOT proved): one `softEmit` of an open call with tries keeps `CelLocal`, under
  the hypotheses of the totality track's step with tries (`SoftStepTriesK`, without the kind).
* `softStep_cel : SoftStepCelTries → ..`: every `softEmit` keeps `CelLocal`.
* **`softDoneL_cel`**: the fold, by the induction of the totality track's `softDoneL_mid` (`SoftFold.lean`) with
  one more invariant.
* **`celDone_of_step : SoftPre → SoftStepCelTries → ..`**: `+soft-done` of a member (the statement of `SoftMid`
  with `CelLocal` in the place of `MidN`): from `s3` (behind `+coerce-lazy`) to `g3`, at any entry block.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **One `softEmit` of an open call with tries keeps the cell guard** (NAMED, NOT proved): the emitters there are
`+soft-walk-emit` and `+mono-try-call`, whose blocks with a `%hed` / `%tal` are entered by the yes edge of a
`%clq` of the register. -/
def SoftStepCelTries : Prop :=
  ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (ent : Nat) (giv : List Nat) (o : Nat) (e : SoftCall)
    (g' : Comp.Gen TM),
    AllOK need s → (∀ l, HoonMap.get s.sofp l = none) → HoonMap.get s.soft o = some e → e.req ≠ [] →
    HasTries s e →
    TermL s.g.blocks s.g.bo → (∀ x e', HoonMap.get s.soft x = some e' → StartOK s x e' (jmp0 ent)) →
    MidN s.g ent giv (reqOps s.soft) → softEmit o e s.g = some ((), g') →
    ∀ entC, CelLocal (renView s.g.blocks (unproxy s.g.cond)) entC →
      CelLocal (renView g'.blocks (unproxy g'.cond)) entC

/-- **Every `softEmit` keeps the cell guard**, when those with tries do. -/
theorem softStep_cel (hT : SoftStepCelTries) (need : Bell → Option NeedOrd) (s : GenSf TM) (ent : Nat)
    (giv : List Nat) (o : Nat) (e : SoftCall) (g' : Comp.Gen TM)
    (hA : AllOK need s) (hl : ∀ l, HoonMap.get s.sofp l = none) (he : HoonMap.get s.soft o = some e)
    (hterm : TermL s.g.blocks s.g.bo)
    (hst : ∀ x e', HoonMap.get s.soft x = some e' → StartOK s x e' (jmp0 ent))
    (hM : MidN s.g ent giv (reqOps s.soft)) (hE : softEmit o e s.g = some ((), g')) (entC : Nat)
    (hL : CelLocal (renView s.g.blocks (unproxy s.g.cond)) entC) :
    CelLocal (renView g'.blocks (unproxy g'.cond)) entC := by
  by_cases hr : e.req = []
  · exact softStep_noreq_cel hr hE hL
  · by_cases ht : HasTries s e
    · exact hT need s ent giv o e g' hA hl he hr ht hterm hst hM hE entC hL
    · refine softStep_notry_cel hA he hr (fun axs opsC topsC g1 hax hc => ?_) hM hE hL
      cases hn : softTriesP topsC with
      | nil => rfl
      | cons t ts => exact absurd ⟨axs, opsC, topsC, g1, hax, hc, by rw [hn]; exact List.cons_ne_nil _ _⟩ ht

/-- **The fold of `+soft-done` keeps the cell guard**, when the steps with tries do. -/
theorem softDoneL_cel (hT : SoftStepCelTries) {need : Bell → Option NeedOrd} (ent : Nat) (giv : List Nat)
    (entC : Nat) :
    ∀ (l : List (Nat × SoftCall)) (s : GenSf TM) (gF : Comp.Gen TM),
    AllOK need s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → TermL s.g.blocks s.g.bo →
    (∀ x ∈ l, SoftEnt False s.g (fun _ => 0) x.2) →
    (∀ x e, HoonMap.get s.soft x = some e → StartOK s x e (jmp0 ent)) → MidN s.g ent giv (reqOps s.soft) →
    CelLocal (renView s.g.blocks (unproxy s.g.cond)) entC →
    softDoneL softEmit l s.g = some ((), gF) → CelLocal (renView gF.blocks (unproxy gF.cond)) entC := by
  have hS : SoftStepN := softStepN_of_tries softStepTries01 softStepTries2
  intro l
  induction l with
  | nil =>
    intro s gF hA _ _ hmem _ _ _ hM hL hD
    have hD' : some ((), s.g) = some ((), gF) := hD
    cases hD'
    exact hL
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s gF hA hnl hnd hmem hl hSE hst hM hL hD
    have hD' : (softEmit o e >>= fun _ => softDoneL softEmit rest) s.g = some ((), gF) := hD
    obtain ⟨⟨⟩, g1, e1, e2⟩ := bindC_some hD'
    have he := (hmem o e).2 List.mem_cons_self
    have hA1 : AllOK need (hyb s o g1) := allOK_hyb hA hnl he e1
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨B1, r1, I1⟩ := softEmit_inv (rk := False) (Q := fun _ => True) (r := fun _ => 0) e1 hM.live hl
      (fun h => h.elim) (hSE (o, e) List.mem_cons_self) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
      (fun _ _ => trivial) (fun _ => trivial)
    obtain ⟨π, hW⟩ := softEmit_wok hA.sok he e1
    have H : HStep need s o e π g1 := ⟨hA, he, hnl, hW⟩
    have hlt : (jmp0 ent).there < s.g.bo := by
      obtain ⟨b, hb, -⟩ := hM.ent
      exact (hl.lab _ _ hb).2
    refine ih (hyb s o g1) gF hA1 hnl hnd'.2 (fun x e' => ⟨fun h => ?_, fun hx => ?_⟩) I1.loc
      (fun x hx => (by
        have E := (hSE x (List.mem_cons_of_mem _ hx)).lift I1 hl
        exact ⟨E.out, E.plain, E.last, fun h => h.elim⟩))
      (fun o2 e2 h2 => H.start (H.other h2).1 (H.other h2).2 hlt (hst o2 e2 (H.other h2).2))
      (hS need s ent giv o e g1 hA hnl he hl hst hM e1)
      (softStep_cel hT need s ent giv o e g1 hA hnl he hl hst hM e1 entC hL) e2
    · rw [hyb_soft] at h
      split at h
      · cases h
      · rename_i hxo
        rcases List.mem_cons.1 ((hmem x e').1 h) with h1 | h1
        · cases h1; exact absurd rfl hxo
        · exact h1
    · rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
      exact (hmem x e').2 (List.mem_cons_of_mem _ hx)

/-- **`+soft-done` of a member keeps the cell guard**, when the steps with tries do: the statement of the totality
track's `SoftMid` with `CelLocal` in the place of `MidN` (the proof of `softMid_of_step` with the fold above). -/
theorem celDone_of_step (hP : SoftPre) (hT : SoftStepCelTries) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape) (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM)
    (g3 : Comp.Gen TM) (hsof : SofOK env (sndOf code)) (hh : Hinted env.cod nm) (hc : Called env nm)
    (ha : Axis10 nm)
    (hrun : runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hpre : PreOptN nex s1)
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3))
    (hM : MidN s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft))
    (hD : softDone softEmit TreapMap.tap s3 = some g3) (entC : Nat)
    (hL : CelLocal (renView s3.g.blocks (unproxy s3.g.cond)) entC) :
    CelLocal (renView g3.blocks (unproxy g3.cond)) entC := by
  obtain ⟨P, hR, hT', hst⟩ := hP env code nm nex s1 cape nedF g2 s3 hsof hh hc ha hrun hpre hcol hco
  obtain ⟨nex', s1', nedF', g2', bak, sur, hrun', -, hcol', -, -, -, -, -, -, -, hres⟩ :=
    memberRes_ret hsof hh hc ha cape (A 0)
  rw [hrun] at hrun'
  cases hrun'
  rw [hcol] at hcol'
  cases hcol'
  obtain ⟨-, T3, -, -⟩ := member_term hsof hh hc ha hres hco
  have hSE := member_softEnt hsof hh hc ha hres hco (rk := False) (rank := fun _ => 0) (fun h => h.elim)
  have hA : AllOK env.need ⟨s3.g, s3.soft, HoonMap.empty⟩ :=
    (hR.allOK hT').noLab fun l => HoonMap.get_empty l
  unfold Comp.softDone at hD
  rw [if_neg (by rw [hM.live]; exact Bool.false_ne_true)] at hD
  cases hl : softDoneL softEmit (TreapMap.tap s3.soft) s3.g with
  | none => rw [hl] at hD; cases hD
  | some p =>
    obtain ⟨⟨⟩, g⟩ := p
    rw [hl] at hD
    cases hD
    exact softDoneL_cel hT nex.th.there (flattenNeed nedF) entC (TreapMap.tap s3.soft)
      ⟨s3.g, s3.soft, HoonMap.empty⟩ g hA (fun x => HoonMap.get_empty x)
      (by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (TreapMap.tap_pairwise s3.soft).imp fun h => h.1)
      (fun x e => (TreapMap.mem_tap s3.soft x e).symm) T3.loc hSE hst hM hL hl

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.softDoneL_cel
#print axioms Formalization.SkaModel.Opt.softStep_cel
#print axioms Formalization.SkaModel.Opt.softDoneL_cel
#check @Formalization.SkaModel.Opt.celDone_of_step
#print axioms Formalization.SkaModel.Opt.celDone_of_step
