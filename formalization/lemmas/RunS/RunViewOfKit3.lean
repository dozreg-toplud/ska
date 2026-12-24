import lemmas.RunS.RunViewOfKit
import lemmas.RunS.RunVwKit4

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The kit, third part: what needs `lemmas/Total` (track V, run three; split in run four, step A)

`RawOnce.region` ((RAW-ONCE) of a region put anew), `srcND_iff`, `srcND_preViewN` (the end form of (SRC-ND)).
The rest of run three's file is `RunVwKit3.lean`, below the site files.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

open Lazy

/-- **(RAW-ONCE) of a step that puts the blocks at the labels of `C` anew** and leaves the others: every region
block defines a register at one place, two region blocks define no register in common, and a region block
defines no register that a block outside defines.  (`RawOnce.put` is the case of one label.) -/
theorem RawOnce.region {s s' : GenSf TM} (h : RawOnce s) (C : Nat → Prop)
    (hout : ∀ k, ¬ C k → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k)
    (h1 : ∀ k b', C k → HoonMap.get s'.g.blocks k = some b' → BlkOnce b')
    (h2 : ∀ k k' b b', C k → C k' → k ≠ k' → HoonMap.get s'.g.blocks k = some b →
      HoonMap.get s'.g.blocks k' = some b' → ∀ r ∈ blockDefs b, r ∉ blockDefs b')
    (h3 : ∀ k b', C k → HoonMap.get s'.g.blocks k = some b' → ∀ r ∈ blockDefs b', ∀ k0 b0, ¬ C k0 →
      HoonMap.get s.g.blocks k0 = some b0 → r ∉ blockDefs b0) : RawOnce s' := by
  classical
  unfold RawOnce at h ⊢
  refine onceAll_of_blocks (fun k b hb => ?_) (fun k k' b bk hne hb hbk r hr hrk => ?_)
  · by_cases hk : C k
    · exact h1 k b hk hb
    · rw [hout k hk] at hb
      exact OnceAll.blk h hb
  · by_cases hk : C k
    · by_cases hk' : C k'
      · exact h2 k k' b bk hk hk' hne hb hbk r hr hrk
      · rw [hout k' hk'] at hbk
        exact h3 k b hk hb r hr k' bk hk' hbk hrk
    · rw [hout k hk] at hb
      by_cases hk' : C k'
      · exact h3 k' bk hk' hbk r hrk k b hk hb hr
      · rw [hout k' hk'] at hbk
        exact OnceAll.apart h hne hb hbk r hr hrk

/-- (SRC-ND) of the view of `(nex, s)` is `SrcNDv` at that view. -/
theorem srcND_iff (nex : NextL LS) (s : GenSf TM) : SrcND nex s ↔ SrcNDv (preViewN nex s) s := Iff.rfl

/-- **(SRC-ND) of the view from `SrcNDv` of the view without its block 0** (the twin of `argND_preViewN`): no jump
goes to the label 0 and the block of a bond is not at the label 0.  With `preViewN_psrcA` this is the field `psrc`
from `SrcFieldFlat` of a top run. -/
theorem srcND_preViewN {nex : NextL LS} {s : GenSf TM} (h : SrcNDv (viewE nex.laz.ents s) s)
    (h0 : ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hk : ∀ o c, HoonMap.get s.soft o = some c → o ≠ 0) : SrcND nex s := by
  intro o c hc q hq hd
  obtain ⟨z, bz, hz, hbz, hdz⟩ := hd
  obtain ⟨hz', hz0⟩ := gFrom_noZero h0 hz (hk o c hc)
  rw [noZero_preViewN] at hz'
  have hbzV : viewE nex.laz.ents s z = some bz := by rw [← noZero_preViewN, noZero_ne _ hz0]; exact hbz
  exact h o c hc q hq ⟨z, bz, hz', hbzV, hdz⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.RawOnce.region
#print axioms Formalization.SkaModel.Total.srcND_preViewN
