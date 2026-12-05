import lemmas.Ska.OptRingDriver
import lemmas.Ska.OptRingSwitch
import lemmas.Compiler.PokeLinkOpt
import lemmas.Compiler.OptLinkAlWalkGate
import lemmas.Compiler.TreapList

/-!
# The pill's `+optimize` and the rings: statement (R) (track O1)

`optTotal_ringSame`, **statement (R)** on the treap of the pill: for two straights with uniform
rings that are equal after erasure, with the same need and argument count, where the second has
no `%lti` end and is in the class `OptTotal`, the first is in `OptTotal` and the two outputs of
`optimizeP` (the pill's `+optimize` read back) are equal after erasure, with the same need and
argument count, and uniform with the same rings.

It is (M) (`Opt.optimizeF_ringSame`, `Ska/OptRingDriver.lean`) with the pill link
`opt_gate_alias` on the first straight.  The link asks `NoLti` of its input, and `OptTotal`
does not carry it: this is why (R) has the premise `NoLti s'.blocks` (`noLti_ringSame` passes
it to the other side).

The key order: the passes fold the block map in the order of `+rep:by`, and two treaps with the
same key set list their keys in the same order (`optKeysCongr_treap`, from
`TreapMap.rap_keys_congr`), so the pointwise relation is enough.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp

/-- **The key order of the pill's treap is a function of the key set.** -/
theorem optKeysCongr_treap : Opt.KeysCongr (TreapMap mugF) := fun _ _ a b h => by
  rw [optKeys_eq, optKeys_eq]
  exact TreapMap.rap_keys_congr a b h

theorem finPlain_eraseT (t : Termin) : finPlain (eraseT t) = finPlain t := by cases t <;> rfl

/-- **No `%lti` passes across erasure.** -/
theorem noLti_ringSame {s s' : Straight (TreapMap mugF)} (hs : RingSame s s') (hl : NoLti s'.blocks) :
    NoLti s.blocks := by
  intro o b hb
  have e := hs o
  rw [hb] at e
  cases h2 : HoonMap.get s'.blocks o with
  | none => rw [h2] at e; cases e
  | some b' =>
    rw [h2] at e
    simp only [Option.map_some, Option.some.injEq] at e
    have ef : eraseT b.fin = eraseT b'.fin := congrArg Blob.fin e
    rw [← finPlain_eraseT, ef, finPlain_eraseT]
    exact hl o b' h2

/-- **The pill's passes commute with re-ringing.** -/
theorem passesRe_pill (sfuel : Nat) (rg : Bell → Option Ring) :
    Opt.PassesRe rg (⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints, Opt.switchChains sfuel⟩ :
      Opt.Passes (TreapMap mugF)) :=
  ⟨fun nargs _ _ rev topo _ h hr => Opt.aliasM_re _ nargs h rev topo hr,
   fun _ _ topo rev _ h hr => Opt.trimTraceHints_re optKeysCongr_treap h topo rev hr,
   fun _ _ _ h hr => Opt.switchChains_re optKeysCongr_treap h sfuel hr⟩

/-- **Statement (R)**, with the ring functions named (`MR rg bl bl` is "uniform with `rg`",
`Opt.mr_self_iff`). -/
theorem optTotal_ringSame {rg rg' : Bell → Option Ring} {s s' : Straight (TreapMap mugF)}
    (hu : Opt.MR rg s.blocks s.blocks) (hu' : Opt.MR rg' s'.blocks s'.blocks) (hs : RingSame s s')
    (hn : s.need = s'.need) (ha : s.nargs = s'.nargs) (hl : NoLti s'.blocks) (ht : OptTotal s') :
    OptTotal s ∧ RingSame (optimizeP s) (optimizeP s') ∧ (optimizeP s).need = (optimizeP s').need ∧
      (optimizeP s).nargs = (optimizeP s').nargs ∧ Opt.MR rg (optimizeP s).blocks (optimizeP s).blocks ∧
      Opt.MR rg' (optimizeP s').blocks (optimizeP s').blocks := by
  obtain ⟨fuel, sfuel, h1⟩ := optimizeP_ref ht
  obtain ⟨t, e, r1, r2, r3, r4, r5⟩ :=
    Opt.optimizeF_ringSame optKeysCongr_treap (fun rg => passesRe_pill sfuel rg) fuel hu hu' hs hn ha h1
  have hg := opt_gate_alias _ rfl (fun _ _ _ => rfl) sfuel (fun _ => rfl) fuel s t (noLti_ringSame hs hl) e
  have tot : OptTotal s := ⟨sfuel, fuel, t, e, hg⟩
  have et : optimizeP s = t := by
    have h2 := optP_hpill tot
    rw [hg, Option.some.injEq] at h2
    exact (straight_toNoun_inj h2).symm
  rw [et]
  exact ⟨tot, r1, r2, r3, r4, r5⟩

end Compiler
end Formalization

#check @Formalization.Compiler.optKeysCongr_treap
#check @Formalization.Compiler.noLti_ringSame
#check @Formalization.Compiler.passesRe_pill
#check @Formalization.Compiler.optTotal_ringSame
#print axioms Formalization.Compiler.optTotal_ringSame
#print axioms Formalization.SkaModel.Opt.optimizeF_ringSame
