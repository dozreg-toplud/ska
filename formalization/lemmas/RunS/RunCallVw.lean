import lemmas.RunS.RunCall
import lemmas.RunS.RunVwRide

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Small pieces for the view of the block of a call, and the base with `re-gen` set back (track W, run five, 2026-12-23)

Below `RunCallN.lean` (imports `RunCall.lean` and `RunVwRide.lean` only), so that the sites of `RunCallN.lean`,
`RunMonoCall.lean` and `RunOpsNext.lean` can import it.  No site names these yet.

* `callOp_reads`: the reads of a call op are registers of its arguments.
* `callBlk_hread`, `callBlk_hdef`: the binders `hread` and `hdef` of `VwG.emit` (`RunVwRide.lean`) for the block
  `[~ [pl]~ %hop out]` of a call whose registers are no proxies (the site `call_mid` of `RunCallN.lean`).
* `VwG.rewBase`: the clauses between two sides from a base state with the same view and `re-gen` not below (the
  twin of `VwN.rewBase` of `RunVwLeaf.lean`), by `VwG.fresh` and `VwG.then`: no clause is proved by hand.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The registers of a call op: its destination and its arguments (`callOp_regs'` of `RunCallN.lean`, which is
above this file). -/
theorem callOp_regsV {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    ∀ x ∈ Opt.poleRegs pl, x = d ∨ x ∈ v := by
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
      exact fun x hx => by simp [Opt.poleRegs] at hx; rcases hx with h | h <;> simp [h]
  | true =>
    obtain ⟨s, rfl, rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩⟩ := hpl <;>
      exact fun x hx => by simp [Opt.poleRegs] at hx; rcases hx with h | h <;> simp [h]

/-- A call op defines its product register. -/
theorem callOp_dstV {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    Opt.aliasDst pl = some d := by
  cases md with
  | false => rcases hpl with rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩ <;> rfl
  | true => obtain ⟨s, rfl, rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩⟩ := hpl <;> rfl

/-- **The reads of a call op are registers of its arguments** (the product register is its destination). -/
theorem callOp_reads {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    ∀ x ∈ Opt.aliasReads pl, x ∈ v := by
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
      exact fun x hx => by
        have hx' : x ∈ (d :: v).erase d := hx
        simpa using hx'
  | true =>
    obtain ⟨s, rfl, rfl | ⟨n, rfl⟩ | ⟨k, rfl⟩⟩ := hpl <;>
      exact fun x hx => by
        have hx' : x ∈ [s, d].erase d := hx
        by_cases e : s = d
        · have h2 := List.mem_of_mem_erase hx'
          rw [e] at h2 ⊢
          simpa using h2
        · have h2 : [s, d].erase d = [s] := by simp [e]
          rw [h2] at hx'
          exact hx'

/-- **`hread` of `VwG.emit` for the block of a call** `[~ [pl]~ %hop out]` whose registers are no proxies: what
the block reads is a register of the arguments of the call. -/
theorem callBlk_hread {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md)
    (u : Nat → Nat) (hd : u d = d) (hv : ∀ x ∈ v, u x = x) (out : Nat) :
    ∀ i r, TotOpt.Opt.ReadAt (renBlob u ⟨[], [pl], Termin.hop (jmp0 out)⟩) i r → r ∈ v := by
  have hid : renPole u pl = pl := renPole_id u pl (fun x hx => by
    rcases callOp_regsV hpl x hx with h | h
    · rw [h, hd]
    · exact hv x h)
  have hbl : renBlob u ⟨[], [pl], Termin.hop (jmp0 out)⟩ = ⟨[], [pl], Termin.hop (renJmp u (jmp0 out))⟩ := by
    show (⟨[], [renPole u pl], Termin.hop (renJmp u (jmp0 out))⟩ : Blob) = _
    rw [hid]
  rw [hbl]
  intro i r hr
  rcases Total.readAt_iff.1 hr with ⟨op', hop, h⟩ | ⟨-, h⟩
  · rcases i with _ | i
    · simp at hop
      subst hop
      exact callOp_reads hpl r h
    · simp at hop
  · simp [Opt.finRegs, Opt.jmpRegs, renJmp, jmp0] at h

/-- **`hdef` of `VwG.emit` for the block of a call**: the block defines the product register. -/
theorem callBlk_hdef {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md)
    (u : Nat → Nat) (hd : u d = d) (hv : ∀ x ∈ v, u x = x) (fin : Termin) :
    d ∈ Opt.blockDefs (renBlob u ⟨[], [pl], fin⟩) := by
  have hid : renPole u pl = pl := renPole_id u pl (fun x hx => by
    rcases callOp_regsV hpl x hx with h | h
    · rw [h, hd]
    · exact hv x h)
  have hbl : renBlob u ⟨[], [pl], fin⟩ = ⟨[], [pl], renFin u fin⟩ := by
    show (⟨[], [renPole u pl], renFin u fin⟩ : Blob) = _
    rw [hid]
  rw [hbl]
  show d ∈ ([] : List Nat) ++ [pl].filterMap Opt.aliasDst
  simp [callOp_dstV hpl]

/-- **The clauses between two sides, from a base state with the same view and `re-gen` not below** (`re-gen`
set back before the step; the twin of `VwN.rewBase` of `RunVwLeaf.lean` for the rider form): the step from the
base that keeps the view (`VwG.fresh` with no register added), then the step itself (`VwG.then`). -/
theorem _root_.Formalization.SkaModel.Total.VwG.rewBase {sa sa' sb : GenSf TM} {Ea Eb : List (LazyEnt LS)}
    {ta tb : Nat} {ga gb : List Nat} (h : Total.VwG sa' sb Ea ta ga Eb tb gb)
    (hbl : sa'.g.blocks = sa.g.blocks) (hc : sa'.g.cond = sa.g.cond) (hso : sa'.soft = sa.soft)
    (hsp : sa'.sofp = sa.sofp) (hbo : sa'.g.bo = sa.g.bo) (hre : sa.g.re ≤ sa'.g.re) :
    Total.VwG sa sb Ea ta ga Eb tb gb := by
  have h0 : Total.VwG sa sa' Ea ta ga Ea ta (ga ++ []) :=
    Total.VwG.fresh hbl hc hso hsp (fun ents y b j hb hj r hr hm => by cases hm)
      (fun _ _ _ _ _ _ _ hm => by cases hm)
  rw [List.append_nil] at h0
  exact Total.VwG.then h0 h (Nat.le_of_eq hbo.symm) hre (fun q hq => Or.inr ⟨q, hq, rfl⟩)
    (fun l _ hl => by rw [hsp] at hl; exact hl) (fun r hr => Or.inr hr)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.callOp_reads
#print axioms Formalization.SkaModel.RunSpec.callBlk_hread
#print axioms Formalization.SkaModel.RunSpec.callBlk_hdef
#print axioms Formalization.SkaModel.Total.VwG.rewBase
