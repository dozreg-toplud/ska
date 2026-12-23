import lemmas.RunS.RunVwRide

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the view needs of a gate (track V, run four, 2026-12-23)

A gate (`+kern`, the collapse, `+mede`, `+lerf`; later `+split`, `+into`, `+copy`) puts ops in front of blocks
and files records at calls.  The walks (`Wk`, `WkS`, `WkM`) say what those ops DEFINE (`dfs`) and what they
compute (`sem`).  The view clauses need two facts more, both syntactic, with `S` the SOURCE registers of the
gate (`+kern`, the collapse: the register `r` handed back; `+mede`: none):

* **(READ)**: an op of a front, read through the proxies of the state behind, reads a register of `S` or the
  destination of an op in front of it in the same front (`RdOps`); the source of a record filed at a call is,
  through the proxies, of `S`, or the destination of an op of the front of the HEAD block of the call (`+mede`
  at a soft label: the immediate goes in front of the head, Hoon `+crash-need`, branch `%&`).
* **(COVER)**: every register of a request at a block is of `S` or is defined by the front of the block; every
  register of a request at a soft label of a call is of `S` or a register of the need of a record filed at
  the call.  ("or of `S`": the collapse at `%this` with the source as the request's own register puts no op,
  Hoon `?: =(r r.ned-sure) gen`; `+crash-need` does not fill the register that holds the atom.)

`FrontV S C D s s'` states both on the two states (`C x ρ`: `ρ` is a register of a request at the block `x`;
`D o ρ`: of a request at a soft label of the call `o`), without naming the ops: the front of a block and the
records of a call are fixed by the two states.  The facts are owed by the gates (track W); the consumer
(`VwN.ofFront`, from `FrontV` to the three clauses) is the kit's.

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

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.FrontV.none
#print axioms Formalization.SkaModel.Total.FrontV.mono
