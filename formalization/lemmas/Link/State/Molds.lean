import lemmas.Link.L2Base
import lemmas.Link.State.Bridge

/-!
# The molds `long-ska`, `ska-state`, `comp-cache` (track ST, run one, 2026-12-23)

The Lean side of the entries of `tools/linkgen/molds-st.txt`, by the kit (`S/pil/MOLD-KIT.md`): for each mold the
type, the encoder, the encoder's equation at the constructor (the three are structures, not recursive: a script
names the equation, not the definition) and the shape lemmas (every value is a cell).

* **`long-ska`** (Hoon 752): the model has no one type for it (the arms take the long state `LongB M`, the jets
  state `JX M Regs` and nothing for `pend.jets`): `LongSka` is the three together, and its encoder is the bridge's
  (`Frame.longNoun`: what `Frame.bridge` reads and writes at axis 14 of the core is `[%0 long-ska ~ cache]` of
  it).  `back.cole` is not a field: it is written as the inverse jug of `call.cole` (`Jug.backNoun`).
* **`ska-state`** (Hoon 721): the model's `SkaState FinMap Total.Regs` with the model's `SkaState.toNoun`, the
  registrations by `Total.Regs.toNoun` (`[root core batt arms new]`).
* **`comp-cache`** (Hoon 3044): the model's `PokeM.Cache FinMap TM (CRX FinMap)` with `Frame.cacheNoun`.

NOT DONE: no generated arm was tried on these entries.  Every field of the three is a bell-keyed or
identity-keyed map or set (`FinMap`), which the generator does not state yet (the kit, section 6: track PIL's).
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

/-- The state of the bridge is `[%0 long-ska ~ cache]`. -/
theorem stNoun_longSka (st : Frame.SX) (pend : Noun) :
    Frame.stNoun st pend = C (A 0) (C (LongSka.mk st.long st.jets pend).toNoun (C (A 0) (Frame.cacheNoun st.cache))) :=
  rfl

/-! ## `ska-state` -/

/-- The encoder of `ska-state` at the instance. -/
noncomputable def skaStateNoun (st : SkaState FinMap Total.Regs) : Noun := SkaState.toNoun Total.Regs.toNoun st

/-- THE ENCODER BY CONSTRUCTOR. -/
theorem skaStateNoun_mk (g : Callgraph FinMap) (done : Memo FinMap) (order : FinMap Ident Nat) (stk : List Ident)
    (next : Nat) (moved : FinMap Ident Unit) (tick : Nat) (ticks : FinMap Ident (Nat × Nat)) (regs : Total.Regs)
    (stats : Stats) :
    skaStateNoun ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ =
      C (Treap.toNoun FDatum.toNoun g) (C (memoNoun done) (C (Treap.toNoun A order) (C (listNoun identNoun stk)
        (C (A next) (C (Treap.setNoun moved) (C (A tick) (C (Treap.toNoun (fun p => C (A p.1) (A p.2)) ticks)
          (C regs.toNoun stats.toNoun)))))))) := rfl

theorem skaStateNoun_wut (st : SkaState FinMap Total.Regs) : wut (skaStateNoun st) = A 0 := rfl

theorem skaStateNoun_ne_atom (st : SkaState FinMap Total.Regs) (a : Nat) : skaStateNoun st ≠ A a := by
  cases st; simp [skaStateNoun, SkaState.toNoun, A, C]

theorem atom_ne_skaStateNoun (st : SkaState FinMap Total.Regs) (a : Nat) : A a ≠ skaStateNoun st :=
  fun h => skaStateNoun_ne_atom st a h.symm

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

#print axioms Formalization.Link.LongSka.toNoun_mk
#print axioms Formalization.Link.LongSka.toNoun_ne_atom
#print axioms Formalization.Link.skaStateNoun_mk
#print axioms Formalization.Link.skaStateNoun_ne_atom
#print axioms Formalization.Link.cacheNoun_mk
