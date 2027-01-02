import proofs.Sound.Analysis.FoldAns
import proofs.Sound.Analysis.Analysis
import proofs.Link.Analysis.HeSock
import proofs.Link.Molds.Raw
import proofs.Total.RegFastTyped

/-!
# The abstract evaluator: the Nock of the door `+ev`

The analysis tries a call with `+eval:ev`.  This file states what it is for the Nock of that arm to compute a function
(`EvLink`).  It does for the model `evalM`: `evalM_link` (`EvEvalLink.lean`).  The two small arms that turn a value into
a sock and a provenance are linked in `SockOf.lean`.

`hot` is `~` in every call: the model has no hot rings.
-/

set_option autoImplicit false

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

/-- **Five nouns**: what the gate `+register-fast` of the pill takes and returns as `regs`. -/
structure Regs5 where
  root : Noun
  core : Noun
  batt : Noun
  arms : Noun
  new : Noun

/-- The noun of five nouns. -/
def Regs5.toNoun (r : Regs5) : Noun := C r.root (C r.core (C r.batt (C r.arms r.new)))

/-- The five nouns of a typed `regs`. -/
noncomputable def Regs5.of (r : Total.Regs) : Regs5 :=
  ⟨r.root.jugNoun, r.core.jugNoun, r.batt.jugNoun, r.arms.jugNoun, listNoun Total.newNoun r.new⟩

theorem Regs5.of_toNoun (r : Total.Regs) : (Regs5.of r).toNoun = r.toNoun := rfl

/-- The registrations of a run. -/
def fasNoun : List (Sock × Sock) → Noun := listNoun fun p => C p.1.toNoun p.2.toNoun

/-- `+$ev-end` as a noun. -/
def _root_.Formalization.SkaModel.EvEnd.toNoun : EvEnd → Noun
  | EvEnd.full pro rid fas used => C (A 0) (C pro (C rid.toNoun (C (fasNoun fas) (A used))))
  | EvEnd.part val sok src rid fas used =>
      C (A 112) (C val.toNoun (C sok.toNoun (C src (C rid.toNoun (C (fasNoun fas) (A used))))))
  | EvEnd.fail used => C (A 1) (A used)

/-- The core that the arm `+ev` of the analysis core makes. -/
noncomputable def evCore : Noun := ((slot? 380 ana).bind (nock ana)).getD (A 0)

/-- The core of the door `+ev` at a sample: `[battery [suk reg hot sta src kok] ana]`. -/
noncomputable def evDoor (suk reg hot sta src kok : Noun) : Noun :=
  C ((slot? 2 evCore).getD (A 0)) (C (C suk (C reg (C hot (C sta (C src kok))))) ((slot? 7 evCore).getD (A 0)))

/-- The gate that the arm at the axis `arm` of the core `door` makes, slammed on `sam`. -/
noncomputable def evSlam (door : Noun) (arm : Nat) (sam : Noun) : Option Noun :=
  (slot? arm door).bind fun f => (nock door f).bind fun g =>
    (slot? 2 g).bind fun bat => (slot? 7 g).bind fun ctx => nock (C bat (C sam ctx)) bat

/-- **`+eval:ev` computes `ev`**: where `ev` returns, the arm returns the noun of the same answer. -/
def EvLink (ev : EvCall Total.Regs → Option EvEnd) : Prop :=
  ∀ c e, ev c = some e →
    evSlam (evDoor c.suk.toNoun c.reg.toNoun (A 0) (flag c.sta) c.src c.kok.toNoun) 2811
      (C c.fol (C (A c.fuel) (flag c.cor))) = some e.toNoun

end Compiler
end Formalization
