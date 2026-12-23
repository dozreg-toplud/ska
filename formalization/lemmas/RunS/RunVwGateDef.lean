import lemmas.RunS.RunHop
import lemmas.Run.Model.Ska.OptAliasField

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the view needs of a gate: the definitions (track V, run four, 2026-12-23)

`RdOps`, `FrontV` ((READ) and (COVER)) and `FrontAt` ((DEFS-AT)), moved verbatim out of `RunVwGate.lean` so that
the files of the gates can state them without importing the view kit.  The text on what they say and why is at
the top of `RunVwGate.lean`; the consumer (`VwG.ofFront`) is there.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (aliasDst aliasReads)
open Lazy

/-- **(READ) of a list of ops**: each reads a register of `S`, or the destination of an op in front of it. -/
def RdOps (S : Nat → Prop) (K : List Pole) : Prop :=
  ∀ i op ρ, K[i]? = some op → ρ ∈ aliasReads op → S ρ ∨ ρ ∈ (K.take i).filterMap aliasDst

theorem RdOps.nil (S : Nat → Prop) : RdOps S [] := fun i op ρ h => by simp at h

/-- **(READ) and (COVER) of a step that puts ops in front of blocks and files records at calls**, from the state
`s` to `s'`, with the sources `S`, the registers `C x` of the requests at the block `x` and the registers `D o`
of the requests at the soft labels of the call `o`. -/
structure FrontV (S : Nat → Prop) (C D : Nat → Nat → Prop) (s s' : GenSf TM) : Prop where
  /-- a block keeps its parameters and its end and gets a front that reads `S` or itself, and covers `C` -/
  blk : ∀ x b, HoonMap.get s.g.blocks x = some b → ∃ K,
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ ∧
    RdOps S (K.map (renPole (unproxy s'.g.cond))) ∧ ∀ ρ, C x ρ → S ρ ∨ ρ ∈ K.filterMap aliasDst
  /-- no new block -/
  new : ∀ x, HoonMap.get s.g.blocks x = none → HoonMap.get s'.g.blocks x = none
  /-- a call gets records in front of its requests; the source of a new record is of `S` or defined by the front
  of the head block of the call; the records cover `D` -/
  req : ∀ o e, HoonMap.get s.soft o = some e → ∃ R,
    HoonMap.get s'.soft o = some { e with req := R ++ e.req } ∧
    (∀ y ∈ R, S (unproxy s'.g.cond y.1) ∨ ∃ b K, HoonMap.get s.g.blocks e.head = some b ∧
      HoonMap.get s'.g.blocks e.head = some ⟨b.par, K ++ b.body, b.fin⟩ ∧ y.1 ∈ K.filterMap aliasDst) ∧
    ∀ ρ, D o ρ → S ρ ∨ ∃ y ∈ R, ρ ∈ flattenNeed y.2.1

/-- A step that puts nothing. -/
theorem FrontV.none (S : Nat → Prop) (s : GenSf TM) : FrontV S (fun _ _ => False) (fun _ _ => False) s s :=
  ⟨fun x b hb => ⟨[], by rw [hb]; rfl, RdOps.nil S, fun ρ h => h.elim⟩, fun x h => h,
    fun o e he => ⟨[], by rw [he]; rfl, fun y hy => (by cases hy), fun ρ h => h.elim⟩⟩

/-- More requests named, the same facts: `C` and `D` may shrink. -/
theorem FrontV.mono {S : Nat → Prop} {C D C' D' : Nat → Nat → Prop} {s s' : GenSf TM} (h : FrontV S C D s s')
    (hC : ∀ x ρ, C' x ρ → C x ρ) (hD : ∀ o ρ, D' o ρ → D o ρ) : FrontV S C' D' s s' :=
  ⟨fun x b hb => by
      obtain ⟨K, h1, h2, h3⟩ := h.blk x b hb
      exact ⟨K, h1, h2, fun ρ hρ => h3 ρ (hC x ρ hρ)⟩,
    h.new,
    fun o e he => by
      obtain ⟨R, h1, h2, h3⟩ := h.req o e he
      exact ⟨R, h1, h2, fun ρ hρ => h3 ρ (hD o ρ hρ)⟩⟩

/-- **(DEFS-AT) of a gate**: a destination of the front of the block `x` is a new register or a register of a
request AT `x` (`C x`); a register of the need of a new record at the call `c` is new or a register of a request
at a soft label of `c` (`D c`).  (The walks' `dfs` / `rnew` say "of some request", which is not enough for
(ARG-ND): a register newly defined at a block must have been defined at the same block before.)  Owed by the
gates beside `FrontV`. -/
structure FrontAt (C D : Nat → Nat → Prop) (s s' : GenSf TM) : Prop where
  blk : ∀ x b K, HoonMap.get s.g.blocks x = some b →
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
    ∀ d ∈ K.filterMap aliasDst, s.g.re ≤ d ∨ C x d
  req : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
    ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, s.g.re ≤ ρ ∨ D c ρ

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.FrontV.none
#print axioms Formalization.SkaModel.Total.FrontV.mono
