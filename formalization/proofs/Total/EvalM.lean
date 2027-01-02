import proofs.Sound.Analysis.EvModel
import proofs.Total.RegFastTyped

/-!
# `+eval:ev` on typed registrations

`evalM` is the model of the door `+ev` (`proofs/Sound/Analysis/EvModel.lean`) at a call of the analysis: the
parameter `chain` of the door is `+chain-cape` on the typed `Regs`.
-/

set_option autoImplicit false

noncomputable section

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Jug

/-- `+chain-cape` (Hoon 1495) on typed registrations. -/
def Regs.chainCape (r : Regs) : Sock → Option (Option Cape) :=
  Ana.chainCape (Treap.has r.root) (fun b => (Treap.tap (getJu r.batt b)).map Prod.fst)
    (fun p => (Treap.tap (getJu r.core p)).map fun t => t.1.1)

/-- The steps of a run: `+ev-fuel` (Hoon 2224), the constant that `+poke` hands to `+ska-poke`. -/
def evFuel : Nat := 200000

/-- **`+eval:ev`** at `hot = ~`, `sta = |` and the fuel `+ev-fuel`.  The bells of the door in the pill hold these
constants: nothing is claimed of a call with others, which the analysis does not make. -/
def evalM (c : EvCall Regs) : Option EvEnd :=
  if c.sta = true ∨ c.fuel ≠ evFuel then none
  else EvDoor.eval Compiler.FinMap ⟨c.suk, c.reg.chainCape, false, c.src, c.kok⟩ c.fol evFuel c.cor

end Formalization.SkaModel.Total
