import lemmas.Run.Model.Ska.CoerceLazy

/-!
# Gates whose model is the gate's inner loop (track L2M)

Some arms are a gate with a test or a fixed argument in front of a trap, and the model function is the TRAP.  A
link of the gate needs a function that is the gate.  Each is one line here, with its equation to the model.  The
model is not changed.

## `+axe-in-need` (Hoon line 8039)

```hoon
++  axe-in-need
  |=  [axe=@ ned=need]
  ^-  ?
  ?<  =(0 axe)
  |-  ^-  ?
  ?:  =(1 axe)  &
  ..
```

The model `axeInNeedL` (`lemmas/Run/Model/Ska/AxeIn.lean`) is the trap, and it answers `some true` at `axe = 0`,
where the gate crashes.  `axeInNeed` is the gate: `none` at 0.  The two are equal where `axe ≠ 0`
(`axeInNeed_eq`).  The one reader of the model, `coerceLok` (`+coerce-sure`, Hoon line 6917), tests `axe = 0`
itself in front of `axeInNeedL`, so it is the gate that it calls (`coerceLok_eq`, no hypothesis): a 0 in the look
set is a crash on both sides, already at `+axe-in-less-cape`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- **`+axe-in-need`**, the gate: `?<  =(0 axe)`, then the loop. -/
def axeInNeed (axe : Nat) (ned : Need) : Option Bool :=
  if axe = 0 then Option.none else axeInNeedL axe ned

theorem axeInNeed_eq (axe : Nat) (ned : Need) (h : axe ≠ 0) : axeInNeed axe ned = axeInNeedL axe ned := by
  simp [axeInNeed, h]

theorem axeInNeed_zero (ned : Need) : axeInNeed 0 ned = Option.none := by
  simp [axeInNeed]

/-- The looks of `+coerce-sure` call the gate. -/
theorem coerceLok_eq {S : Type} [HoonSet S] (lok : S) (less : Cape) (ned : Need) :
    coerceLok lok less ned =
      (looks lok).foldl (fun acc axe => acc.bind fun s =>
        (axeInLessCape axe less).bind fun inLess =>
          if inLess then some s else
          (axeInNeed axe ned).map fun inNed => if inNed then s else HoonSet.put s axe) (some HoonSet.empty) := by
  unfold coerceLok
  congr 1
  funext acc axe
  cases acc with
  | none => rfl
  | some s =>
    simp only [Option.bind_some, axeInNeed]
    cases axeInLessCape axe less with
    | none => rfl
    | some b => by_cases h0 : axe = 0 <;> simp [h0]

end Link
end Formalization

#print axioms Formalization.Link.axeInNeed_eq
#print axioms Formalization.Link.coerceLok_eq
