import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Optimizer/Opt.lean`, which holds the declarations that go with them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- `+get-jmps`, with `%lti` a branch. -/
def getJmps : Termin → List Jmp
  | Termin.clq _ z o => [z, o]
  | Termin.eqq _ _ z o => [z, o]
  | Termin.brn _ z o => [z, o]
  | Termin.brz _ z o => [z, o]
  | Termin.lti _ _ z o => [z, o]
  | Termin.hop t => [t]
  | _ => []

/-- `+jmp-regs`. -/
def jmpRegs (j : Jmp) : List Nat := j.args.filterMap id

/-- `+get-regs` of a terminator. -/
def finRegs : Termin → List Nat
  | Termin.clq s z o => s :: (jmpRegs z ++ jmpRegs o)
  | Termin.eqq l r z o => l :: r :: (jmpRegs z ++ jmpRegs o)
  | Termin.brn s z o => s :: (jmpRegs z ++ jmpRegs o)
  | Termin.brz s z o => s :: (jmpRegs z ++ jmpRegs o)
  | Termin.lti _ s z o => s :: (jmpRegs z ++ jmpRegs o)
  | Termin.hop t => jmpRegs t
  | Termin.jmp _ v => v
  | Termin.jmf _ v _ => v
  | Termin.jsp _ s => [s]
  | Termin.jsf _ s _ => [s]
  | Termin.don s => [s]
  | Termin.dox v _ => v
  | Termin.bom _ => []

/-- `+get-regs` of an op. -/
def poleRegs : Pole → List Nat
  | Pole.imm _ d => [d]
  | Pole.mov s d => [s, d]
  | Pole.inc s d => [s, d]
  | Pole.con h t d => [h, t, d]
  | Pole.hed s d => [s, d]
  | Pole.tal s d => [s, d]
  | Pole.cel p => [p]
  | Pole.lob p => [p]
  | Pole.equ l r => [l, r]
  | Pole.hsp _ _ => []
  | Pole.hse _ _ => []
  | Pole.hdp _ p _ => [p]
  | Pole.hde _ p _ => [p]
  | Pole.htp _ p _ => [p]
  | Pole.hmp _ v _ => v
  | Pole.hcp _ _ => []
  | Pole.hte => []
  | Pole.spy e p d => [e, p, d]
  | Pole.nok u f d => [u, f, d]
  | Pole.cal _ v d => d :: v
  | Pole.caf _ v d _ => d :: v
  | Pole.cam _ v d _ => d :: v
  | Pole.csl _ s d => [s, d]
  | Pole.csf _ s d _ => [s, d]
  | Pole.csm _ s d _ => [s, d]
  | Pole.rtl _ d => [d]

end Opt
end SkaModel
end Formalization
