import lemmas.Compiler.AnaBakeSide
import lemmas.Compiler.AnaRestNew

/-!
# The gate `jetted` of `+ska-poke`, linked on the generated link of `+cole-match` (track BAKE, 2026-12-24)

```hoon
=/  jetted
  |=  c=bell
  ^-  ?
  ?|  (~(has by call.cole.jets.lon) c)
      ?=(^ (cole-match c ?~(d=(dat c) & seek.u.d) core.regs arms.regs hot))
  ==
```
(Hoon 1845 to 1850).  The gate leaf `JetLinkAt jt` of the call of `+bake-graph` (`AnaRest.lean`) says that the gate
slammed on a bell with a tidy code requirement is the loobean of `jt`.  The model's gate `Total.jetX` has no crash
channel (it answers "no" where `+cole-match` would crash in `+huge:so`), so the leaf holds only where the model's
`coleMatch` returns; that is paid from the invariant of the state (`AnaBakeSide.lean`).

This is NOT a port: the old proof (`lemmas/Compiler/PokeLinkJetted.lean`) stood on the hand proofs of
`+cole-match` (`PokeLinkColeMatch`, `PokeLinkColeTotal`, `PokeLinkJetsP`, behind the old compile side).  Here
`+cole-match` is the generated row `Gen.ColeUpd.«s8/cole-match».l2` (against `Link.coleMatchR`, which is the model's
`coleMatch` by `Link.coleMatchR_eq`), as track FAST uses the row of `+ska-cole-restore`.

* `cm_nock`: the row in plain `nock` at the pill's core `ana`, with no ring hot.
* `jetLinkAt_cole`: `JetLinkAt` at `jetX`, on registrations whose `core` and `arms` are nouns of typed jugs, where
  the model's `coleMatch` returns at every tidy bell.  The pieces: `has:by` on `call.cole` (`has_gate`), the gate
  `dat` (`datLinkAt`), `cm_nock`.
* **`jetLinkAt`**: `JetLinkAt` at the environment of (SP-REST), from `InvP st` and the analysis returning.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Frame
open Formalization.Link
open Formalization.SkaModel.Glue (libP)

/-! ## `+cole-match` at the pill's core -/

/-- The arm `+cole-match` of the core `ana`. -/
noncomputable def cmArm : Noun := (slot? 0x57dc ana).getD (A 0)

/-- The bunt of the sample of `+cole-match`. -/
def cmBunt : Noun := C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (C (A 0) (C (A 0) (A 0))))

theorem ana_cmArm : slot? 0x57dc ana = some cmArm := by kernel_rfl

/-- The arm is the gate with the battery `Gen.ColeUpd.fol3` of the generated table, under its `~%`. -/
theorem cmArm_eq : cmArm = C (A 7) (C (C (A 8) (C (C (A 1) cmBunt) (C (C (A 1) Gen.ColeUpd.fol3) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x686374616d2d656c6f63) (C (C (A 0) (A 4095)) (A 0)))))
      (C (A 0) (A 1))))) := by kernel_rfl

/-- The pill's core `ana` fits what the bell of `+cole-match` knows of its context. -/
theorem den_ana_cm : den Gen.ColeUpd.st Gen.ColeUpd.cole_match_ctxK ana := by
  den_fitH

/-- **`+cole-match` at the pill's core, with no ring hot**: the generated row in plain `nock`, where the model's
`coleMatch` returns. -/
theorem cm_nock (b : Bell) (seek : Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (rr : Option Noun)
    (h : coleMatch b seek (core.toNoun FinMap.setNoun) (arms.toNoun FinMap.setNoun) (fun _ _ => false) = some rr) :
    nock (C Gen.ColeUpd.fol3 (C (C b.toNoun (C seek.toNoun (C (core.toNoun FinMap.setNoun)
      (C (arms.toNoun FinMap.setNoun) (A 0))))) ana)) Gen.ColeUpd.fol3 = some (unitNoun (fun x => x) rr) := by
  have hfun : (fun (p : Noun) (a : Nat) => Treap.has (Treap.empty : FinMap Noun Unit) (C p (A a))) =
      fun _ _ => false := by
    funext p a
    rfl
  have hR : coleMatchR b seek core arms (Treap.empty : FinMap Noun Unit) = some rr := by
    rw [coleMatchR_eq, hfun]
    exact h
  have hm := Gen.ColeUpd.«s8/cole-match».l2 libP den_ana_cm b seek core arms (Treap.empty : FinMap Noun Unit)
    Fast.ana_layer1 FastC.ana_layer2 FastC.ana_lib rr hR (A 0) []
  have e0 : Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 := Link.State.setNoun_empty
  rw [e0] at hm
  exact nock_of_minkR hm

/-! ## The gate -/

section Jetted

variable (root : Ident) (r1 r2 r3 r4 codeN callsN varsN seekN : Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)

set_option maxHeartbeats 8000000 in
/-- **`JetLinkAt` at `jetX`**, on registrations whose `core` and `arms` are nouns of typed jugs, where the
model's `coleMatch` returns at every bell with a tidy code requirement. -/
theorem jetLinkAt_cole {H : Type} (h : H) (g1 : Callgraph FinMap) (pd bk : Noun) (j : JX FinMap Regs) (reg : Regs)
    (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hcore : core.toNoun FinMap.setNoun = reg.core) (harms : arms.toNoun FinMap.setNoun = reg.arms)
    (hret : ∀ (b : Bell) (seek : Cape), Tidy b.less →
      ∃ rr, coleMatch b seek reg.core reg.arms (fun _ _ => false) = some rr) :
    JetLinkAt root r1 r2 r3 r4 (C pd (C (FinMap.toNoun (fun x => x) j.cole) bk)) codeN callsN varsN seekN (A 0)
      (g1, reg.toNoun) r (jetX XN h j (pokeDat r.2.1 r.2.2.1) reg) := by
  obtain ⟨ro, co, ba, ar, nw⟩ := reg
  simp only at hcore harms hret
  subst hcore harms
  intro b hb
  have hdat := datLinkAt root r1 r2 r3 r4 (C pd (C (FinMap.toNoun (fun x => x) j.cole) bk)) codeN callsN varsN seekN
    (A 0) (g1, Regs.toNoun ⟨ro, core.toNoun FinMap.setNoun, ba, arms.toNoun FinMap.setNoun, nw⟩) r b
  have hgetF : getF mugF b.toNoun (FinMap.toNoun (fun x => x) j.cole) =
      some (unitNoun (fun x => x) (Treap.get j.cole b)) := FinMap.getF_toNoun (fun x => x) j.cole b
  simp only [jetX, XN, pokeDat_eq]
  cases hc : Treap.get j.cole b with
  | some v =>
    rw [hc] at hgetF
    have hhas := has_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b.toNoun _ _ hgetF
    simp only [Bell.toNoun, unitNoun] at hhas
    unfold srJetBat
    simp [srS0, spAfter, spT0, Regs.toNoun, nock_exec, ana_l2, by.arm_at, by_arm, by.has.arm_at, has_arm, hhas,
      Bell.toNoun, loob]
  | none =>
    rw [hc] at hgetF
    have hhas := has_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b.toNoun _ _ hgetF
    simp only [Bell.toNoun, unitNoun] at hhas hdat
    cases hd : pokeDatF r.2.1 r.2.2.1 b with
    | none =>
      rw [hd] at hdat
      simp only [srS0, spAfter, spT0, Regs.toNoun] at hdat
      obtain ⟨rr, hrr⟩ := hret b Cape.yes hb
      have hcm := cm_nock b Cape.yes core arms rr hrr
      have e0 : (Cape.yes).toNoun = A 0 := rfl
      rw [e0] at hcm
      simp only [Bell.toNoun] at hcm
      simp only [Option.map_none, hrr, Option.isSome_none, Bool.false_or]
      unfold srJetBat
      cases rr <;>
        simp [srS0, spAfter, spT0, Regs.toNoun, datG, nock_exec, ana_l2, by.arm_at, by_arm, by.has.arm_at, has_arm,
          hhas, loob, hdat, unitNoun, ana_cmArm, cmArm_eq, hcm, eqCode, Bell.toNoun]
    | some d =>
      rw [hd] at hdat
      simp only [srS0, spAfter, spT0, Regs.toNoun, unitNoun, FDatum.toNoun] at hdat
      obtain ⟨rr, hrr⟩ := hret b d.seek hb
      have hcm := cm_nock b d.seek core arms rr hrr
      simp only [Bell.toNoun] at hcm
      simp only [Option.map_some, FDatum.core, hrr, Option.isSome_none, Bool.false_or]
      unfold srJetBat
      cases rr <;>
        simp [srS0, spAfter, spT0, Regs.toNoun, datG, nock_exec, ana_l2, by.arm_at, by_arm, by.has.arm_at, has_arm,
          hhas, loob, hdat, unitNoun, FDatum.toNoun, ana_cmArm, cmArm_eq, hcm, eqCode, Bell.toNoun]

end Jetted

/-! ## At the environment of (SP-REST) -/

/-- The registrations of the graph are those that the analysis returns. -/
theorem regs_gr_ra {env : Env Regs} {n : Nat} {root : Ident} {memo : Memo FinMap} {reg : Regs}
    {gr : Callgraph FinMap × Regs}
    {ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs}
    (hgr : Ana.skaCallgraph env n root memo reg = some gr) (hra : Ana.skaPoke env n root memo reg = some ra) :
    ra.2.2.2.2 = gr.2 := by
  unfold Ana.skaPoke at hra
  rw [hgr] at hra
  simp only [Option.bind_some] at hra
  obtain ⟨pruned, -, h⟩ := Option.bind_eq_some_iff.mp hra
  obtain ⟨rd, -, h⟩ := Option.map_eq_some_iff.mp h
  rw [← h]

/-- **`JetLinkAt` of a `%full` poke**: on the subject that the analysis half of `+ska-poke` leaves, the gate
`jetted` slammed on a bell with a tidy code requirement is the loobean of the model's `jetX` on the registrations
after the analysis.  From `InvP st` and the analysis returning, for every `pend`, `back.cole` noun `bk` and
`[code calls vars seek]`. -/
theorem jetLinkAt (st : SX) (pend bk sub f₁ f₂ codeN callsN varsN seekN : Noun) (n : Nat) {env : Env Regs}
    (he : env.registerFast = registerFastN) (gr : Callgraph FinMap × Regs)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs) (hinv : InvP st)
    (hgr : Ana.skaCallgraph env n (Sock.mk Cape.yes sub, C f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr)
    (hra : Ana.skaPoke env n (Sock.mk Cape.yes sub, C f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra) :
    JetLinkAt (Sock.mk Cape.yes sub, C f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
      (C pend (C (FinMap.toNoun (fun x => x) st.jets.cole) bk)) codeN callsN varsN seekN (A 0)
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)
      (jetX XN st.hot st.jets (pokeDat ra.2.1 ra.2.2.1) ra.2.2.2.2) := by
  have hR := rgn_ana hinv he hra
  rw [← regs_gr_ra hgr hra]
  obtain ⟨core, hcore⟩ := Fast.exists_jugSock hR
  obtain ⟨arms, harms⟩ := Fast.exists_jugN hR.arms
  exact jetLinkAt_cole (Sock.mk Cape.yes sub, C f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt
    st.jets.reg.arms codeN callsN varsN seekN (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) st.hot gr.1 pend bk
    st.jets ra.2.2.2.2 core arms hcore harms
    (fun b seek hb => coleMatch_ret hb seek (regsOK_N.core _ hR) _ _)

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.cm_nock
#print axioms Formalization.Compiler.AnaR.jetLinkAt_cole
#print axioms Formalization.Compiler.AnaR.jetLinkAt
