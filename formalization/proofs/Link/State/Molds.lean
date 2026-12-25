import proofs.Link.Support.SecondFactBase
import proofs.Link.State.StateEncoders

/-!
# The molds `long-ska`, `ska-state`, `comp-cache`

The Lean side of the entries of `proofs/generated/tools/linkgen/molds.txt`: for each mold the type, the encoder,
the encoder's equation at the constructor (the three are structures, not recursive: a script names the equation, not
the definition) and the shape lemmas (every value is a cell).

* **`long-ska`** (Hoon 752): the model has no one type for it (the arms take the long state `LongB M`, the jets
  state `JX M Regs` and nothing for `pend.jets`): `LongSka` is the three together, and its encoder is the bridge's
  (`Frame.longNoun`: what `Frame.bridge` reads and writes at axis 14 of the core is `[%0 long-ska ~ cache]` of
  it).  `back.cole` is not a field: it is written as the inverse jug of `call.cole` (`Jug.backNoun`).
* **`ska-state`** (Hoon 721): the model's `SkaState FinMap Total.Regs` with the model's `SkaState.toNoun`, the
  registrations by `Total.Regs.toNoun` (`[root core batt arms new]`).
* **`comp-cache`** (Hoon 3044): the model's `PokeM.Cache FinMap TM (CRX FinMap)` with `Frame.cacheNoun`.

NOT DONE: no generated arm was tried on these entries.  Every field of the three is a bell-keyed or identity-keyed map
or set (`FinMap`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total Compiler
open Formalization.SkaModel.Raw.RawStGenCheck

/-! ## `long-ska` -/

/-- **`long-ska`**: the long state, the jets state and `pend.jets`. -/
structure LongSka where
  long : LongB FinMap
  jets : JX FinMap Total.Regs
  pend : Noun

/-- The encoder of `long-ska`: `[jets memo code calls vars seek]`. -/
noncomputable def LongSka.toNoun (x : LongSka) : Noun := Frame.longNoun x.long x.jets x.pend

/-- THE ENCODER BY CONSTRUCTOR. -/
theorem LongSka.toNoun_mk (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    (LongSka.mk L j pend).toNoun =
      C (C j.reg.root (C j.reg.core (C j.reg.batt (C j.reg.arms (C pend
          (C (FinMap.toNoun (fun x => x) j.cole) (Jug.backNoun j.cole)))))))
        (C (memoNoun L.memo) (C (Frame.codeNoun j.flags L.code)
          (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code)
            (C (FinMap.toNoun FinMap.setNoun L.vars) (FinMap.toNoun (fun e => e.seek.toNoun) L.code))))) := rfl

theorem LongSka.toNoun_wut (x : LongSka) : wut x.toNoun = A 0 := rfl

theorem LongSka.toNoun_ne_atom (x : LongSka) (a : Nat) : x.toNoun ≠ A a := by
  cases x; simp [LongSka.toNoun, Frame.longNoun, A, C]

theorem LongSka.atom_ne_toNoun (x : LongSka) (a : Nat) : A a ≠ x.toNoun :=
  fun h => LongSka.toNoun_ne_atom x a h.symm

/-! ## `ska-state` -/

/-- The encoder of `ska-state` at the instance. -/
noncomputable def skaStateNoun (st : SkaState FinMap Total.Regs) : Noun := SkaState.toNoun Total.Regs.toNoun st

/-- `regs` by constructor: `[root core batt arms new]`. -/
theorem Regs.toNoun_mk (root core batt arms new : Noun) :
    (Total.Regs.mk root core batt arms new).toNoun = C root (C core (C batt (C arms new))) := rfl

/-! ## `comp-cache` -/

/-- THE ENCODER BY CONSTRUCTOR: `[nary mono sccs inl sure]`. -/
theorem cacheNoun_mk (mono nary : FinMap Bell (Straight TM)) (sccs : FinMap Bell (FinMap Bell Unit))
    (sure : FinMap Bell NeedOrd) (inl : FinMap Bell Nomm) :
    Frame.cacheNoun ⟨mono, nary, sccs, ⟨sure, inl⟩⟩ =
      C (FinMap.toNoun Straight.toNoun nary) (C (FinMap.toNoun Straight.toNoun mono)
        (C (FinMap.toNoun FinMap.setNoun sccs) (C (FinMap.toNoun Nomm.toNoun inl) (FinMap.toNoun NeedOrd.toNoun sure)))) :=
  rfl

theorem cacheNoun_wut (c : PokeM.Cache FinMap TM (CRX FinMap)) : wut (Frame.cacheNoun c) = A 0 := rfl

end Link
end Formalization
