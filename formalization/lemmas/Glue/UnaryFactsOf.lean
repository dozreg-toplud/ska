import lemmas.Glue.DireMap
import lemmas.Ska.TotInvUnary

/-!
# `UnaryFacts` from the end of the whole-subject run (track U1, 2026-12-07)

`Glue.UnaryFacts UD` (`Glue/DireMap.lean`, a premise of `direParts_of`) asks `TotFacts` of every
straight of the whole-subject finish `finishLUCH env.noRing snd nm` at the data `UD`.  Its five clauses,
by kind (report `track-U1.md`, section 3):

* `ParNodup`, `DefOnceR`: from the COUNT over `keyDK` at the state `+to-straight` is handed
  (`Raw.parNodup_toStraightF_gxd`, `Raw.defOnceR_toStraightF_gxd`: instances of `finPes_none_parNodup`,
  `defOnceR_finPes_none`); the count is a THEOREM at no ring since track U2 (`Raw.cnt_luFin`);
* `DownPar`: from the count, `RawSt` (a theorem, `runLUSt`), `DownPar` and `ArgNoKey` of that state
  (`toStraightF_downPar`);
* `DefFirst`: from `RawSt` and "no defined register live at the entry" there (`defFirst_finPes` at `~`);
* `ReadsLoop`: an instance of `Compiler.readsLoop_of_robust` (track O50), from the `TotInv` the other
  clauses give, the raw robust kids and `RubLoop` of the straight (EXECUTED, tracks O48b, O50b) and the
  global `MidKeeps` of `+remove-empty-middle` (OPEN, shared with `NaryFacts`).

So `UnaryFacts` is now ONE named record per data, `UnaryEnd` (`Raw.LUEnd` at the run's end: OPEN; the
straight's kid facts: EXECUTED), and the global `MidKeeps`:

* **`totFacts_finishLUCH`**: `TotFacts` of a whole-subject straight from `LUEnd` at its state and
  `ReadsLoop` given `TotInv`;
* **`unaryFacts_of`**: `UnaryFacts UD` from `UnaryEnd UD` and `MidKeeps`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **`TotFacts` of the whole-subject straight** (any `env`, `snd`) from `LUEnd` at the state its
finish hands to `+to-straight` (`Raw.totParts_finishLUCH`) and `ReadsLoop` given `TotInv` (whose
`StInv`, `Acyclic`, `NoLti`, `PassOK` are theorems, as in `optTotal_finishLUCH`). -/
theorem totFacts_finishLUCH {env : Comp.CallEnv} (hr : ∀ b, env.ring b = Option.none) {snd : Nomm → NeedOrd → Bool}
    {nm : Nomm}
    {c : Straight (TreapMap mugF)} (h : Comp.finishLUCH (S := CSet) env snd nm = some c)
    (hE : ∀ o sub (g : Comp.Gen (TreapMap mugF)), Raw.LUFin (S := CSet) env snd nm o sub g → Raw.LUEnd g o)
    (hR : Opt.TotInv c.blocks → ReadsLoop (Ana.pickR FinMap) c.nargs c.blocks) : TotFacts c := by
  obtain ⟨hP, hD, hF, hO⟩ := Raw.totParts_finishLUCH hr h hE
  obtain ⟨ρ, hI⟩ := Raw.finishLUCH_stInv h (Raw.runLUSt env snd nm)
  exact ⟨hP, hD, hF, hO, hR (Opt.totInv_iff.mpr ⟨hP, Opt.downPar_passOK hD, hI.acyclic, hD, hF,
    Comp.finishLUCH_noLti h, hO⟩)⟩

/-- **What `UnaryFacts UD` asks, by kind** (named premise): at every data of `UD`, `LUEnd` at the
state the no-ring whole-subject finish hands to `+to-straight` (OPEN: `DownPar`, `ArgNoKey`, no defined
register live at the entry; the count over `keyDK` is the theorem `Raw.cnt_luFin` since track U2), and the raw robust kids and `RubLoop` of its
straight (EXECUTED on the corpus maps, tracks O48b, O50b). -/
def UnaryEnd (UD : PSt → Bell → Comp.CallEnv → (Nomm → NeedOrd → Bool) → Nomm → Prop) : Prop :=
  ∀ st b env snd nm, UD st b env snd nm →
    (∀ o sub (g : Comp.Gen (TreapMap mugF)), Raw.LUFin (S := CSet) env.noRing snd nm o sub g → Raw.LUEnd g o) ∧
    ∀ s : Straight (TreapMap mugF), Comp.finishLUCH (S := CSet) env.noRing snd nm = some s →
      (∀ B, Opt.Reach s.blocks B → Opt.BadAt s.nargs s.blocks B →
        Opt.KidAtR s.blocks (Opt.ExN s.blocks true true 2) true true B) ∧ RubLoop s.blocks

/-- **`UnaryFacts` from the run's end** (`UnaryEnd`) and the global `MidKeeps` of
`+remove-empty-middle` (`readsLoop_of_robust`'s open premise, the same as on the n-ary side). -/
theorem unaryFacts_of {UD : PSt → Bell → Comp.CallEnv → (Nomm → NeedOrd → Bool) → Nomm → Prop}
    (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N)) (hU : UnaryEnd UD) : UnaryFacts UD := by
  intro st b env snd nm s hd h
  obtain ⟨hE, hK⟩ := hU st b env snd nm hd
  obtain ⟨hk, hr⟩ := hK s h
  exact totFacts_finishLUCH (env := env.noRing) (fun _ => rfl) h hE fun hJ => readsLoop_of_robust hM hJ hk hr

#check @totFacts_finishLUCH
#check @UnaryEnd
#check @unaryFacts_of
#print axioms totFacts_finishLUCH
#print axioms unaryFacts_of

end Glue
end SkaModel
end Formalization
