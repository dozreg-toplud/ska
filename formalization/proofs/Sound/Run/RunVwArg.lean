import proofs.Sound.Run.RunVwLive
import proofs.Sound.Run.RunNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The lemmas for (ARG-ND) and (ARG-NS) on any graph



On any graph:

* `gFrom_home`, `DefB.home`: a step with a home function (`hm`: every edge behind goes, between the homes, along a
  way before; a new block's home is the old block it was cut out of): reach and "defined at or below" behind are
  those of the homes before, but for new definitions `N`.
* **`ArgND.home`**, **`ArgNS.home`**: (ARG-ND) and (ARG-NS) of such a step: the old jumps pass nothing of `N`; the
  new jumps are proved at the site (new registers; a register of the own block; a jump that moved from
  a cut block, by (ARG-ND) before and `DefB.home`).  The cut of an entry's block, the blocks of a call.
* **`ArgND.of_defs`**, **`ArgNS.of_jumps`**: a step that keeps the labels and the jumps (ops in front, a `cond`
  write, a change of the entry list, a recorded request): a block defines what it defined, or registers `N k` that
  no jump toward the block `k` passes.
* **`ArgND.emit`**, **`ArgNS.emit_new`**, **`ArgNS.emit_old`**: a new block that nothing jumps to.

* **`Live.regionN`**: a step that replaces a set of blocks: what is live behind outside the set was live before, or is one
  of the new registers `N`.
* `SrcNDv.step`, `SrcFieldFlat.srcND`: the fact `SrcNDv` about the soft calls across a step, and at the end of a flat
  statement.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.Opt (ReadAt)
open Lazy

/-! ## 1. A step with homes -/

/-- Reach behind a step with homes is reach before between the homes. -/
theorem gFrom_home {G G' : BG} (hm : Nat → Nat)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    {x z : Nat} (h : GFrom G' x z) : GFrom G (hm x) (hm z) := by
  induction h with
  | refl x => exact GFrom.refl _
  | step hb hj _ ih => exact GFrom.trans (hedge _ _ _ hb hj) ih

/-- "Defined at or below" behind a step with homes: at or below the home before, or a new definition. -/
theorem DefB.home {G G' : BG} (hm : Nat → Nat) (N : Nat → Prop)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    (hdefs : ∀ z bz r, G' z = some bz → r ∈ blockDefs bz → DefB G (hm z) r ∨ N r)
    {x r : Nat} (h : DefB G' x r) : DefB G (hm x) r ∨ N r := by
  obtain ⟨z, bz, hg, hz, hr⟩ := h
  rcases hdefs z bz r hz hr with ⟨w, bw, hgw, hw, hrw⟩ | hn
  · exact Or.inl ⟨w, bw, GFrom.trans (gFrom_home hm hedge hg) hgw, hw, hrw⟩
  · exact Or.inr hn

/-- **(ARG-ND) of a step with homes.**  `Old`: the blocks whose jumps with arguments are jumps of the same block
before, to targets that are their own homes, passing nothing of `N`. -/
theorem ArgND.home {G G' : BG} (h0 : ArgND G) (hm : Nat → Nat) (N : Nat → Prop) (Old : Nat → Prop)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    (hdefs : ∀ z bz r, G' z = some bz → r ∈ blockDefs bz → DefB G (hm z) r ∨ N r)
    (hold : ∀ y b' j r, Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args →
      (∃ b, G y = some b ∧ j ∈ getJmps b.fin) ∧ hm j.there = j.there ∧ ¬ N r)
    (hnew : ∀ y b' j r, ¬ Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args → ¬ DefB G' j.there r) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  by_cases hy : Old y
  · obtain ⟨⟨b, hb, hj0⟩, hmt, hn⟩ := hold y b' j r hy hb' hj hr
    rcases DefB.home hm N hedge hdefs hd with h1 | h1
    · rw [hmt] at h1
      exact h0 y b j hb hj0 r hr h1
    · exact hn h1
  · exact hnew y b' j r hy hb' hj hr hd

/-! ## 2. A step that keeps the labels and the jumps -/

/-- **(ARG-ND) of a step that keeps the labels and the jumps**: a block defines what it defined, or registers
`N k` that no jump toward the block `k` passes. -/
theorem ArgND.of_defs {G G' : BG} (h0 : ArgND G) (N : Nat → Nat → Prop)
    (hb : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧ (∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin) ∧
      ∀ r ∈ blockDefs b', r ∈ blockDefs b ∨ N k r)
    (hN : ∀ y b j r k, G y = some b → j ∈ getJmps b.fin → some r ∈ j.args → GFrom G j.there k → ¬ N k r) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨z, bz, hg, hz, hrz⟩ := hd
  obtain ⟨b, hbG, hjj, _⟩ := hb y b' hb'
  have hg0 : GFrom G j.there z := gFrom_congr (fun k bk hk => by
    obtain ⟨b0, h1, h2, _⟩ := hb k bk hk
    exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  obtain ⟨bz0, hz0, _, hd⟩ := hb z bz hz
  rcases hd r hrz with h1 | h1
  · exact h0 y b j hbG (hjj j hj) r hr ⟨z, bz0, hg0, hz0, h1⟩
  · exact hN y b j r z hbG (hjj j hj) hr hg0 h1

/-- **(ARG-NS) of a step that keeps the labels and the jumps**: the sure registers behind are sure registers
before, or registers that no jump passes. -/
theorem ArgNS.of_jumps {G G' : BG} {t : Nat} {s s' : List Nat} (h0 : ArgNS G t s)
    (hb : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧ ∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin)
    (hs : ∀ r ∈ s', r ∈ s ∨ ∀ y b j, G y = some b → j ∈ getJmps b.fin → some r ∉ j.args) :
    ArgNS G' t s' := by
  intro y b' j hb' hj r hr hg hrs
  obtain ⟨b, hbG, hjj⟩ := hb y b' hb'
  have hg0 : GFrom G j.there t := gFrom_congr (fun k bk hk => by
    obtain ⟨b0, h1, h2⟩ := hb k bk hk
    exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  rcases hs r hrs with h1 | h1
  · exact h0 y b j hbG (hjj j hj) r hr hg0 h1
  · exact h1 y b j hbG (hjj j hj) hr

/-! ## 3. A new block that nothing jumps to -/

/-- From a block that is not the new block, the ways behind are ways before and do not end at the new block. -/
theorem gFrom_emit {G G' : BG} {n : Nat} {b : Blob} (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n) {x z : Nat} (h : GFrom G' x z)
    (hx : x ≠ n) : GFrom G x z ∧ z ≠ n := by
  induction h with
  | refl x => exact ⟨GFrom.refl x, hx⟩
  | @step x z bx j hbx hj _ ih =>
    have hb0 : G x = some bx := by rw [hG' x, ite_eq_right hx] at hbx; exact hbx
    obtain ⟨h1, h2⟩ := ih (hno x bx j hb0 hj)
    exact ⟨GFrom.step hb0 hj h1, h2⟩

/-- **(ARG-ND) of a new block that nothing jumps to**: its jumps pass nothing that is defined at or below their
targets before. -/
theorem ArgND.emit {G G' : BG} {n : Nat} {b : Blob} (h0 : ArgND G)
    (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n)
    (hself : ∀ j ∈ getJmps b.fin, j.there ≠ n)
    (hnew : ∀ j ∈ getJmps b.fin, ∀ r, some r ∈ j.args → ¬ DefB G j.there r) : ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨z, bz, hg, hz, hrz⟩ := hd
  by_cases hy : y = n
  · rw [hG' y, ite_eq_left hy] at hb'
    cases hb'
    obtain ⟨h1, h2⟩ := gFrom_emit hG' hno hg (hself j hj)
    rw [hG' z, ite_eq_right h2] at hz
    exact hnew j hj r hr ⟨z, bz, h1, hz, hrz⟩
  · rw [hG' y, ite_eq_right hy] at hb'
    obtain ⟨h1, h2⟩ := gFrom_emit hG' hno hg (hno y b' j hb' hj)
    rw [hG' z, ite_eq_right h2] at hz
    exact h0 y b' j hb' hj r hr ⟨z, bz, h1, hz, hrz⟩

/-- **(ARG-NS) toward a new block that nothing jumps to**: no jump's target reaches it. -/
theorem ArgNS.emit_new {G G' : BG} {n : Nat} {b : Blob} (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n)
    (hself : ∀ j ∈ getJmps b.fin, j.there ≠ n) (s : List Nat) : ArgNS G' n s := by
  intro y b' j hb' hj r hr hg _
  have hne : j.there ≠ n := by
    by_cases hy : y = n
    · rw [hG' y, ite_eq_left hy] at hb'
      cases hb'
      exact hself j hj
    · rw [hG' y, ite_eq_right hy] at hb'
      exact hno y b' j hb' hj
  exact (gFrom_emit hG' hno hg hne).2 rfl

/-- **(ARG-NS) toward an old block behind a new block**: the jumps of the new block pass no sure register. -/
theorem ArgNS.emit_old {G G' : BG} {n t : Nat} {b : Blob} {s : List Nat} (h0 : ArgNS G t s)
    (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n)
    (hself : ∀ j ∈ getJmps b.fin, j.there ≠ n)
    (hnew : ∀ j ∈ getJmps b.fin, ∀ r, some r ∈ j.args → r ∉ s) : ArgNS G' t s := by
  intro y b' j hb' hj r hr hg hrs
  by_cases hy : y = n
  · rw [hG' y, ite_eq_left hy] at hb'
    cases hb'
    exact hnew j hj r hr hrs
  · rw [hG' y, ite_eq_right hy] at hb'
    exact h0 y b' j hb' hj r hr (gFrom_emit hG' hno hg (hno y b' j hb' hj)).1 hrs

/-! ## 4b. A region put anew, with new registers: the form for the cut

The blocks at the labels of a region `C` are put anew (new blocks, a cut block and its chain), with a certificate
`Av` on the region: what may be live at each of its blocks, closed along the jumps inside the region and covering
the reads.  `N` is a set of registers that may be live anywhere behind (the new
registers of the step: the site shows apart that the head handed back defines them or hands them back), the
certificate `Av` of a region block that a block outside jumps to gives "live there before, or of `N`", and what is
live behind outside the region is live before or of `N`.  No reach is named.

THE CERTIFICATE OF THE CUT of `+meet-lax` (by reading `meetLax`, `forkNeed`, `insertHop`, `CompLazyRun.lean`,
249, 210; not a theorem here).  Before: `o ↦ ⟨[], P ++ B, fin⟩` (`P`: the fills of the entries at `o`, among them
the registers `T` of the need that is met).  Behind: `o ↦ ⟨[], P', hop oif⟩` (`P'`: the fills that stay, those of
the entries in flight), `oif ↦ ⟨[], [], brz g o0 o1⟩`, `o0, o1 ↦ ⟨[], [], hop ⟨new registers, barg⟩⟩`,
`barg ↦ ⟨T, [], hop oin⟩`, `oin ↦ ⟨[], B, fin⟩`.  Region: the five new labels and `o`.  With `D` the registers
that `P` defines:
`Av oin r := Live G o r ∨ r ∈ D ∨ N r`; `Av barg r`, `Av o0 r`, `Av o1 r`, `Av oif r := Live G o r ∨ (r ∈ D ∧ r ∉ T)
∨ N r`; `Av o r := Live G o r ∨ N r`; `N`: the new registers (the flag and the registers of the need `l`, the
registers of `+fork-need`).  The one region block that a block outside jumps to is `o`.  A cut of `o0` or `o1`
again (the recursion of `+meet`) is one more step of the same kind on the graph behind. -/

/-- **(K-REGION-N)**: the blocks at the labels of `C` are put anew; `Av` certifies them; `N`: registers that may be
live anywhere behind.  What is live behind outside the region is live before, or of `N`. -/
theorem Live.regionN {G G' : BG} (C : Nat → Prop) (Av : Nat → Nat → Prop) (N : Nat → Prop)
    (hout : ∀ k, ¬ C k → G' k = G k)
    (hentry : ∀ x b j, ¬ C x → G x = some b → j ∈ getJmps b.fin → C j.there → ∀ r, Av j.there r →
      Live G j.there r ∨ N r)
    (hread : ∀ k b', C k → G' k = some b' → ∀ i r, ReadAt b' i r →
      Av k r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst)
    (hin : ∀ k b' j, C k → G' k = some b' → j ∈ getJmps b'.fin → C j.there → ∀ r, Av j.there r →
      Av k r ∨ r ∈ blockDefs b')
    (hexit : ∀ k b' j, C k → G' k = some b' → j ∈ getJmps b'.fin → ¬ C j.there →
      ∀ r, Live G j.there r ∨ N r → Av k r ∨ r ∈ blockDefs b')
    {k r : Nat} (h : Live G' k r) : (C k → Av k r) ∧ (¬ C k → Live G k r ∨ N r) := by
  classical
  have hS : Scope G' (fun k r => (C k ∧ Av k r) ∨ (¬ C k ∧ (Live G k r ∨ N r))) := by
    refine ⟨fun o b j hb hj r hr => ?_, fun o b i r hb hr => ?_⟩
    · by_cases hC : C o
      · rcases hr with ⟨hCj, ha⟩ | ⟨hnCj, hl⟩
        · rcases hin o b j hC hb hj hCj r ha with h1 | h1
          · exact Or.inl (Or.inl ⟨hC, h1⟩)
          · exact Or.inr h1
        · rcases hexit o b j hC hb hj hnCj r hl with h1 | h1
          · exact Or.inl (Or.inl ⟨hC, h1⟩)
          · exact Or.inr h1
      · have hb0 : G o = some b := by rw [← hout o hC]; exact hb
        have hlive : Live G j.there r ∨ N r := by
          rcases hr with ⟨hCj, ha⟩ | ⟨_, hl⟩
          · exact hentry o b j hC hb0 hj hCj r ha
          · exact hl
        rcases hlive with hl | hn
        · rcases (Live.scope G).edge o b j hb0 hj r hl with h1 | h1
          · exact Or.inl (Or.inr ⟨hC, Or.inl h1⟩)
          · exact Or.inr h1
        · exact Or.inl (Or.inr ⟨hC, Or.inr hn⟩)
    · by_cases hC : C o
      · rcases hread o b hC hb i r hr with h1 | h1
        · exact Or.inl (Or.inl ⟨hC, h1⟩)
        · exact Or.inr h1
      · have hb0 : G o = some b := by rw [← hout o hC]; exact hb
        rcases (Live.scope G).read o b i r hb0 hr with h1 | h1
        · exact Or.inl (Or.inr ⟨hC, Or.inl h1⟩)
        · exact Or.inr h1
  have key := Live.le hS h
  exact ⟨fun hC => key.elim (fun x => x.2) (fun x => absurd hC x.1),
    fun hC => key.elim (fun x => absurd x.1 hC) (fun x => x.2)⟩

/-! ## 5. (SRC-ND): the step form

(SRC-ND) is no consequence of (FAM-HOME) or of `rsrc`: those speak of the registers of the family of a call, and
the source of a request is none of them (`Home.src`); (SRC-BOND) of the walk's law covers the body of
the block of the bond only.  The source of a request stands for a register of a need in flight (the atom of
`+collapse-lazy-atom` or of `+crash-need` at a soft label), which the code ABOVE the head defines later; what must
not happen is a definition of it at or below the block of the bond: an op in front of a block there, a parameter of
a `barg` there, or the fill of an entry there.  So it is a field in the shape of `ArgField`, over the entries in
flight.

The written refutation attempt by a hand-built `F`: `F := [⟨o', [], this r⟩]` with `o'` a block below the block of
a bond and `r` the goal's sure register, toward a goal whose entry at a soft label of that call
`+collapse-lazy-atom` collapses into `r`: before no request has the source `r`; behind one has, and the fill of `r`
at `o'` defines it below the bond.  It refutes the field without the last hypothesis on `F` (the registers of the
entries in flight are none of the goal's need: true of the walk's riders, `RidersApart`), which is therefore in
the text.  A register at `re-gen` in `F` is refused as in `ArgField`. -/

/-- **The step of (SRC-ND).**  `N`: the new definitions.  At or below the block of a bond that is open behind,
what is defined behind was defined before or is of `N`; a request behind is a request before with the same source
that is none of `N`, or its source is defined by nothing at or below the block of its bond (a request that the
step records). -/
theorem SrcNDv.step {G G' : BG} {s s' : GenSf TM} (h0 : SrcNDv G s) (N : Nat → Prop)
    (hdef : ∀ o x, (HoonMap.get s'.soft o).isSome = true → DefB G' o x → DefB G o x ∨ N x)
    (hreq : ∀ o c' q, HoonMap.get s'.soft o = some c' → q ∈ c'.req →
      (∃ c, HoonMap.get s.soft o = some c ∧ q ∈ c.req ∧
        unproxy s'.g.cond q.1 = unproxy s.g.cond q.1 ∧ ¬ N (unproxy s.g.cond q.1)) ∨
      ¬ DefB G' o (unproxy s'.g.cond q.1)) : SrcNDv G' s' := by
  intro o c' hc' q hq hd
  rcases hreq o c' q hc' hq with ⟨c, hc, hqc, e, hn⟩ | h1
  · rw [e] at hd
    rcases hdef o _ (by rw [hc']; rfl) hd with h2 | h2
    · exact h0 o c hc q hqc h2
    · exact hn h2
  · exact h1 hd

/-- The flat field of a top run from a state with no soft call gives `SrcNDv` at the end view. -/
theorem SrcFieldFlat.srcND {sa sb : GenSf TM} {H : List Nat} {nex : NextL LS} (h : SrcFieldFlat sa sb H nex)
    (h0 : ∀ o, HoonMap.get sa.soft o = none) : SrcNDv (viewE nex.laz.ents sb) sb := by
  have h1 := (h [] [] (fun e he => by cases he) (fun e he => by cases he) (fun r hr => by cases hr)
    ⟨fun o c hc => (by rw [h0 o] at hc; cases hc), SrcAp.of_noCall h0⟩
    (fun _ _ o c hc => by rw [h0 o] at hc; cases hc)).1.1
  rwa [List.append_nil] at h1

end Formalization.SkaModel.Total
