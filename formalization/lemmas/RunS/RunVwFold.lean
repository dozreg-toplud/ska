import lemmas.RunS.RunVwSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The fold of a walk that meets every entry out of one list of sure registers (track VL, run two, 2026-12-24)

The walk of `+lerf` (Hoon 4896; `lerf`, `lemmas/Run/Model/Ska/CompLazyRun.lean` 403, and its form with soft
labels) meets every entry of a lazy need out of the registers of ONE need `l`: at an entry at a block by `+meet`,
at an entry at a soft label by `+meet-moves` in front of the block of the bond.  In the view the registers of `l`
stand as SURE registers of the side, before and behind every entry (`gL` below); the entry is consumed and
nothing is handed back.

`EntStep t gL s s' e`: the step of ONE entry `e` from `s` to `s'`, abstract (no walk, no gate is named, so that
the walk of the model without soft labels and the walk with them use the same fold):

* `vw`: the per-entry clause `VwG s s' [e] t gL [] t gL`, asked in a state where no block jumps to `t` and `t`
  is no block of a bond;
* `nj`: no block jumps to `t` behind the step either; `st`: `t` is no block of a bond behind it;
* `bo`, `re`: the counters do not shrink; `was`: an old label that is soft behind was soft before (the step
  retires labels only); `ok`: the state behind is well formed.

Nothing is asked of `cond` (a step makes proxies) and nothing of `soft` beside `st`.

`EntSteps.vw`: the fold, in the shape of `Turns.vw` (`RunVwSplit.lean`) with the sure registers `gL` carried by
the step: the entries not yet met and the entries `R` ride, the sure registers `g` ride (`VwG.frame`), and the
steps are put in a row (`VwG.then`).

The written attempt to refute the fold by a hand-built value (the per-entry clauses given, the conclusion
false).  (1) Two entries at one soft label: `+soft-end` of the first deletes the label and the fill of the
second leaves the view; excluded by the hypothesis that no two entries are at one label (`Pairwise`), as in
`Turns.vw`.  (2) A rider entry of `R` at the soft label of an entry met: excluded by the hypothesis on `R`
(the text of `FlightApart`).  (3) A register of a rider among `gL` or among the registers of an entry met: the
frame of a clause asks that a rider is apart from the side of the step, so the fold asks it (`hgL`, `hgE`, the
`Pairwise`, the hypothesis on `R`); with a shared register the clause (ARG-NS) of the frame is false, since
the step may define the register in front of a block that a jump passing it reaches.  (4) A step that makes a
jump to `t`: excluded by `nj` (with a jump to `t` behind, (SRC-NS) and (ENT-FAR) of the riders are not free).
No value that meets the hypotheses and breaks the conclusion was found; the proof below is the composition of
`VwG.frame` and `VwG.then`, which are proved.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-- **The step of one entry of a walk that meets every entry out of the sure registers `gL` at the block `t`**:
see the text at the top of the file. -/
structure EntStep (t : Nat) (gL : List Nat) (s s' : GenSf TM) (e : LazyEnt LS) : Prop where
  vw : (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) → HoonMap.get s.soft t = none →
    VwG s s' [e] t gL [] t gL
  nj : (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) →
    ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → t ∉ finTargets b0.fin
  st : HoonMap.get s.soft t = none → HoonMap.get s'.soft t = none
  bo : s.g.bo ≤ s'.g.bo
  re : s.g.re ≤ s'.g.re
  was : ∀ l, l < s.g.bo → (HoonMap.get s'.sofp l).isSome = true → (HoonMap.get s.sofp l).isSome = true
  ok : StOK s'

/-- The steps of the entries `es`, one after another. -/
inductive EntSteps (t : Nat) (gL : List Nat) : GenSf TM → GenSf TM → List (LazyEnt LS) → Prop
  | nil (s : GenSf TM) : EntSteps t gL s s []
  | cons {s s1 s' : GenSf TM} {e : LazyEnt LS} {es : List (LazyEnt LS)} (step : EntStep t gL s s1 e)
      (rest : EntSteps t gL s1 s' es) : EntSteps t gL s s' (e :: es)

/-- **The fold of the steps**: the three view clauses from the entries `es` with the sure registers `gL` to no
entry with the sure registers `gL`, the entries `R` and the sure registers `g` riding.  The entries are at old
labels, no two at one label, on old registers, no register twice; `R` and `g` are apart from them and from
`gL`. -/
theorem EntSteps.vw {t : Nat} {gL : List Nat} {s s' : GenSf TM} {es : List (LazyEnt LS)}
    (M : EntSteps t gL s s' es) :
    ∀ (R : List (LazyEnt LS)) (g : List Nat),
    (∀ e ∈ es ++ R, e.o < s.g.bo) →
    (∀ e ∈ es ++ R, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re ∧ r ∉ gL) →
    (∀ r ∈ g, r < s.g.re ∧ r ∉ gL) →
    es.Pairwise (fun a b => a.o ≠ b.o ∧ ∀ r ∈ flattenNeed a.sure.ned, r ∉ flattenNeed b.sure.ned) →
    (∀ e ∈ es, ∀ q ∈ R, ((HoonMap.get s.sofp e.o).isSome = true → q.o ≠ e.o) ∧
      ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed q.sure.ned) →
    (∀ e ∈ es, ∀ r ∈ flattenNeed e.sure.ned, r ∉ g) →
    (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) → HoonMap.get s.soft t = none →
    VwG s s' (es ++ R) t (gL ++ g) R t (gL ++ g) := by
  induction M with
  | nil s =>
    intro R g _ _ _ _ _ _ _ _
    exact VwG.idV s _ t _
  | @cons s s1 s' e es step rest ih =>
    intro R g hlab hreg hg hnd hR hgE hnj hst
    have hst1 : HoonMap.get s1.soft t = none := step.st hst
    obtain ⟨hne, hnd'⟩ := List.pairwise_cons.1 hnd
    have he : e ∈ e :: es := List.mem_cons_self
    have hes : ∀ q, q ∈ es → q ∈ e :: es := fun q hq => List.mem_cons_of_mem _ hq
    have inL : ∀ q, q ∈ es ++ R → q ∈ (e :: es) ++ R := fun q hq => List.mem_cons_of_mem _ hq
    -- the step of `e`, the others riding
    have A0 := (step.vw hnj hst).frame (es ++ R) g (fun q hq => hlab q (inL q hq))
      (fun q hq hs q' hq' => by
        have hq1 : q ∈ [e] := hq
        rw [List.mem_singleton.1 hq1] at hs ⊢
        rcases List.mem_append.1 hq' with h | h
        · exact fun h4 => (hne q' h).1 h4.symm
        · exact (hR e he q' h).1 hs)
      (fun q hq r hr => ⟨(hreg q (inL q hq) r hr).1, fun hm => by
        rcases mem_sideRegs.1 hm with h | ⟨e0, he0, h⟩
        · exact (hreg q (inL q hq) r hr).2 h
        · rw [List.mem_singleton.1 he0] at h
          rcases List.mem_append.1 hq with h1 | h1
          · exact (hne q h1).2 r h hr
          · exact (hR e he q h1).2 r h hr⟩)
      (fun r hr => ⟨(hg r hr).1, fun hm => by
        rcases mem_sideRegs.1 hm with h | ⟨e0, he0, h⟩
        · exact (hg r hr).2 h
        · rw [List.mem_singleton.1 he0] at h
          exact hgE e he r h hr⟩)
      (fun F _ => EntFar.of_noJmp step.ok.sofp (step.nj hnj) hst1 _)
    have A1 : VwG s s1 ((e :: es) ++ R) t (gL ++ g) (es ++ R) t (gL ++ g) := A0
    -- the other steps
    have B := ih R g
      (fun q hq => Nat.lt_of_lt_of_le (hlab q (inL q hq)) step.bo)
      (fun q hq r hr => ⟨Nat.lt_of_lt_of_le (hreg q (inL q hq) r hr).1 step.re, (hreg q (inL q hq) r hr).2⟩)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hg r hr).1 step.re, (hg r hr).2⟩)
      hnd'
      (fun e' he' q hq => ⟨fun hs => (hR e' (hes e' he') q hq).1
          (step.was e'.o (hlab e' (List.mem_append_left _ (hes e' he'))) hs), (hR e' (hes e' he') q hq).2⟩)
      (fun e' he' => hgE e' (hes e' he')) (step.nj hnj) hst1
    exact A1.then B step.bo step.re
      (fun q hq => Or.inr ⟨q, inL q hq, rfl⟩)
      step.was
      (fun r hr => by
        rcases mem_sideRegs.1 hr with h | ⟨q, hq, h⟩
        · exact Or.inr (mem_sideRegs.2 (Or.inl h))
        · exact Or.inr (mem_sideRegs.2 (Or.inr ⟨q, inL q hq, h⟩)))

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.EntSteps.vw
