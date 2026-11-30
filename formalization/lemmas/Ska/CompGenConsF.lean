import lemmas.Ska.CompGenConsE
import lemmas.Ska.RawInvCLLabCopy
import lemmas.Ska.RawInvCLCopyIL

/-!
# The cons of two leaves: the shared statements of the assembly

README Gaps 12.39, item 11.  The run of `[[0 a] [0 b]]` under `%next L th`
with every state and fact named (`ConsAt`, `consAt_of_run`: `ConsSt` with
the halves, the labels of every entry list and the copy's run kept), and the
per-label semantics of `+copy` that the assembly reads (`CopyRunAt`, proved
from `CopyOKL` in `CompGenConsG.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`+copy` at one label, in the needs of the entries** (what `CopyOKL`
gives at each label, `CopyOKL.runAt`): where the needs of both inputs at
the label are clean, distinct, below the start and pairwise apart, the
merged needs fit iff both sides do, are distinct, take their registers from
the inputs' or fresh ones, are apart on old registers, and the ops build both
sides' needs from the merged ones. -/
def CopyRunAt (g g' : Gen Map) (fs ss rs : List (Nat × Lazy S)) : Prop :=
  ∃ P : Nat → List Pole, Pref g g' P ∧ (∀ k, k ∉ (fs ++ ss).map Prod.fst → P k = []) ∧ ∀ k,
    (∀ F ∈ atL fs k ++ atL ss k, Clean F.ned ∧ Distinct F.ned ∧ ∀ y, NMem F.ned y → y < g.re) →
    (atL fs k ++ atL ss k).Pairwise (fun L L' => ∀ r, NMem L.ned r → ¬ NMem L'.ned r) →
    (∀ z, (∀ M ∈ atL rs k, FitsS M z) ↔ (∀ F ∈ atL fs k, FitsS F z) ∧ (∀ T ∈ atL ss k, FitsS T z)) ∧
    (∀ M ∈ atL rs k, Distinct M.ned ∧ ∀ y, NMem M.ned y →
      (∃ F ∈ atL fs k ++ atL ss k, NMem F.ned y) ∨ (g.re ≤ y ∧ y < g'.re)) ∧
    (atL rs k).Pairwise (fun M M' => ∀ r, r < g.re → NMem M.ned r → ¬ NMem M'.ned r) ∧
    RegsIn (fun x => (∃ F ∈ atL fs k ++ atL ss k, NMem F.ned x) ∨ (g.re ≤ x ∧ x < g'.re)) (P k) ∧
    ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) (gul : Noun) (st' : σ) (t : Trace)
      (R : Map (Option Noun)) (z : Noun), (∀ M ∈ atL rs k, HoldsN M.ned R z) →
      ∃ R', Runs lib O c gul st' t (P k) R R' ∧ (∀ F ∈ atL fs k ++ atL ss k, HoldsN F.ned R' z) ∧
        ∀ y, (∀ F ∈ atL fs k ++ atL ss k, ¬ NMem F.ned y) → SkaModel.read y R' = SkaModel.read y R

/-- **What `CopyRunAt` asks at every label** of the two inputs' entry lists. -/
def CopyPreAt (g : Gen Map) (fs ss : List (Nat × Lazy S)) : Prop :=
  ∀ k, (∀ F ∈ atL fs k ++ atL ss k, Clean F.ned ∧ Distinct F.ned ∧ ∀ y, NMem F.ned y → y < g.re) ∧
    (atL fs k ++ atL ss k).Pairwise (fun L L' => ∀ r, NMem L.ned r → ¬ NMem L'.ned r)

/-- **The run of the cons of two leaves, every state named**: `gE` (the
split's block emitted), `gS` (after the split), `gC` (the copy's block
emitted), `g1`; the halves `hed`, `tel` and their moves `hed'`, `tel'`. -/
structure ConsAt (L : Lazy S) (th : Jmp) (a b : Nat) (g0 g1 : Gen Map) (nex : NextL S)
    (hed tel hed' tel' : Lazy S) (gS : Gen Map) : Prop where
  f1 : fromL b tel = some tel'
  f2 : fromL a hed = some hed'
  eo : HoonMap.get (g0.emitted ⟨[], [], Termin.hop th⟩).blocks g0.bo = some ⟨[], [], Termin.hop th⟩
  sp : SplitOKD (g0.emitted ⟨[], [], Termin.hop th⟩) gS ((g0.bo, L) :: entries L) ((g0.bo, hed) :: entries hed)
    ((g0.bo, tel) :: entries tel)
  luh : Raw.LabUniq hed'
  lut : Raw.LabUniq tel'
  eth : nex.th = jmp0 gS.bo
  boS : gS.bo = g0.bo + 1
  eC : HoonMap.get (gS.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).blocks gS.bo =
    some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩
  dS : gS.drop = false
  cp : CopyOKL (gS.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩) g1 ((gS.bo, hed') :: entries hed')
    ((gS.bo, tel') :: entries tel') ((gS.bo, nex.laz) :: entries nex.laz)
  hc : copyLazyL gS.bo hed' tel' (gS.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩) = some (nex.laz, g1)
  labH : ∀ e ∈ entries hed, e.1 ∈ (entries L).map Prod.fst
  labT : ∀ e ∈ entries tel, e.1 ∈ (entries L).map Prod.fst
  labH' : ∀ e ∈ entries hed', e.1 ∈ (entries L).map Prod.fst
  labT' : ∀ e ∈ entries tel', e.1 ∈ (entries L).map Prod.fst
  labN : ∀ e ∈ entries nex.laz, e.1 ∈ (entries L).map Prod.fst
  grow : GrowU g0 g1
  norep : ∀ k ∈ (entries L).map Prod.fst, ¬ RepointG g0 g1 k
  bo : g1.bo = g0.bo + 2
  reS : g0.re ≤ gS.re
  reC : gS.re ≤ g1.re
  drop : g1.drop = g0.drop
  condS : gS.cond = g0.cond
  cond : g1.cond = g0.cond

end Comp
end SkaModel
end Formalization
