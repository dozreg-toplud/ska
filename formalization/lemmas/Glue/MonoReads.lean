import lemmas.Glue.MonoTrim
import lemmas.Ska.RawInvCLTopU

/-!
# `ReadsIn` of the hinted whole-subject finish from the raw run (track HT1, 2026-12-09)

`MonoEntry`'s second raw fact `ReadsIn c.nargs c.blocks` of `finishLUCH env snd nm` (`monoEntry_of`'s
`hB`), carried through `+to-straight` from the liveness at the top `+kerf` block, as the unhinted route
does (`tu_out`: `TopU.live`, `stOut_ren`, `readsIn_of_live`), with `RawSt` of the hinted run (`runLUSt`)
in place of the first fragment's invariant:

* `readsIn_toStraight` (`Ska/RawInvCLTopU.lean` since track HT2, where `tu_out` calls it): `ReadsIn` of
  `+to-straight` of one input register `sub` from `RawSt` and "every register live at the start in the
  unproxied blocks is `sub`";
* `TopLiveH`: that liveness at the state the hinted run and the top `+kerf` hand to `+to-straight`
  (`LUFin`); **`topLiveH_of`**: it is `NoDefLive` (the field `noDefLive` of U's `LUEnd`, asked through
  `UnaryEnd`) and **`LiveUndefH`** (the named run fact, OPEN, EXECUTED by `checks/Glue/MonoTrimCheck.lean`):
  "a register live there that no block defines is `sub`";
* **`readsIn_finishLUCH`**: `ReadsIn` of `finishLUCH env snd nm` from `TopLiveH`;
* **`bracketReads_of`**: `monoEntry_of`'s `hB` at a class read at no ring from `UnaryEnd` at the class and
  the two named run facts `RunBrH`, `LiveUndefH` at its members.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy Raw

/-! ## The named run facts and the finish -/

section
variable (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map]

/-- **Named run fact**: at the state `+compile-unary`'s run with hints and the top `+kerf` hand to
`+to-straight` (`LUFin`, block `o`, register `sub`), every register live at `o` in the unproxied blocks is
`sub` (the hinted run's `TopU.live`).  `topLiveH_of` splits it into U's `LUEnd.noDefLive` and `LiveUndefH`. -/
def TopLiveH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ o sub (g : Comp.Gen Map), LUFin (S := S) env snd nm o sub g → ∀ r, Live (unpM g) o r → r = sub

/-- **Named run fact (OPEN, EXECUTED `checks/Glue/MonoTrimCheck.lean`)**: at the same state, a register
live at `o` in the unproxied blocks that no block defines is `sub`: the whole-subject code reads no input
but the subject. -/
def LiveUndefH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ o sub (g : Comp.Gen Map), LUFin (S := S) env snd nm o sub g →
    ∀ r, Live (unpM g) o r → ¬ Defd (unpM g) r → r = sub

variable {S Map} [MapKeys Map]

/-- **`TopLiveH` from `LUEnd`** (whose `noDefLive` says no defined register is live at `o`) and `LiveUndefH`. -/
theorem topLiveH_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hE : ∀ o sub (g : Comp.Gen Map), LUFin (S := S) env snd nm o sub g → LUEnd g o) (hU : LiveUndefH S Map env snd nm) :
    TopLiveH S Map env snd nm :=
  fun o sub g hf r hl => hU o sub g hf r hl ((hE o sub g hf).noDefLive r hl)

/-- **`ReadsIn` of the whole-subject straight with hints** from `TopLiveH`. -/
theorem readsIn_finishLUCH {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hL : TopLiveH S Map env snd nm) {c : Straight Map} (h : finishLUCH (S := S) env snd nm = some c) :
    Compiler.ReadsIn c.nargs c.blocks := by
  obtain ⟨o, sub, g, hf, h⟩ := luFin_of h
  obtain ⟨⟨ρ, hd⟩, har, htw⟩ := rawSt_luFin hf
  exact readsIn_toStraight h hd har htw (hL o sub g hf)

end

open Compiler (CSet TreapMap emptySt) in
open Hoon (mugF) in
/-- **`monoEntry_of`'s `hB`** (the bracket and `ReadsIn` of every whole-subject straight of a class read at
no ring) from `UnaryEnd` at the class (asked by `classLeaves15_of_end` already: its `LUEnd`) and the two
named run facts `RunBrH`, `LiveUndefH` at its members, at the environment without rings. -/
theorem bracketReads_of {FM : MonoClassH} (hR : NoRingRead FM) (hU : UnaryEnd (ClassUD FM))
    (hT : ∀ snd env N bl nm, FM snd env N bl nm → RunBrH CSet (TreapMap mugF) env.noRing snd nm)
    (hL : ∀ snd env N bl nm, FM snd env N bl nm → LiveUndefH CSet (TreapMap mugF) env.noRing snd nm) :
    ∀ snd env N bl nm (c : Straight (TreapMap mugF)), FM snd env N bl nm →
      Comp.finishLUCH (S := CSet) env snd nm = some c → (∃ K, Opt.TrimBr c.blocks K) ∧
        Compiler.ReadsIn c.nargs c.blocks := by
  intro snd env N bl nm c hf hs
  rw [hR snd env N bl nm hf] at hs
  exact ⟨trimBr_finishLUCH (hT snd env N bl nm hf) hs,
    readsIn_finishLUCH (topLiveH_of (fun o sub g h => (hU emptySt bl env snd nm ⟨N, bl, hf⟩).1 o sub g h)
      (hL snd env N bl nm hf)) hs⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Raw.downRk_mapVals
open Formalization SkaModel Glue in
#check @Raw.readsIn_toStraight
open Formalization SkaModel Glue in
#check @Glue.TopLiveH
open Formalization SkaModel Glue in
#check @Glue.topLiveH_of
open Formalization SkaModel Glue in
#check @Glue.LiveUndefH
open Formalization SkaModel Glue in
#check @Glue.readsIn_finishLUCH
open Formalization SkaModel Glue in
#check @Glue.bracketReads_of
open Formalization SkaModel Glue in
#print axioms Glue.readsIn_finishLUCH
open Formalization SkaModel Glue in
#print axioms Glue.bracketReads_of
