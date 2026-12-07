import lemmas.Glue.MonoLeaves
import lemmas.Ska.RawInvCLKdmSpec
import lemmas.Ska.TotInvUnary

/-!
# The guard of `hK`'s mono side and the guard part of `MonoEntry` (track H2, 2026-12-08)

`classLeaves15_of_end` (`Glue/MonoLeaves.lean`) asks the guard `GuardMonoC` (NoPoison and a cell
annotation of the raw whole-subject code) of the class with direct calls, and `MonoEntry` (`EntryFacts`:
`TrimBr`, `ReadsIn`, `NoPoison`, `CelAnn`) of the whole-subject straights of `Frag0B` and the hinted
class.  Both guards are one final-pass fact at two runs: `finishLUCM` is `finishLUR` at
`runLCM env true ~`, `finishLUCH` at `runLCH env snd true ~`.  Since this track the leaves of that
fact take the run `R` and the class `C` as parameters (`StraightA`, `TopKerfA`, `ProxEnd`,
`KeyUndefC`, `NskEndC`; G's and D's leaves are the instances at `runLCM env true ~`, `NoSixC`), and
`guard_finishLUR` (`Glue/GuardCallsTop.lean`) gives the guard of any finish from `TopKerfA` and
`StraightA`, `straightA_keys` (`Glue/ProxCalls.lean`) `StraightA` from `KeyUndefC` and `NskEndC`.

* **`keyUndefC_lch`**: `KeyUndefC` at the hinted run `runLCH env snd true ~` at an environment with
  no ring is a THEOREM on EVERY nomm (`KeyDefFree` of U2's count `cnt_luFin`);
* the guard on `PlainDM` (`keyUndefC_plainD`, `nskEndC_plainD`, **`guardMonoC_plainDM`**) is a THEOREM
  since track H3 and lives in `Glue/SplitDefW.lean` (so that `Glue/MonoLeaves.lean` can use it);
* **`guardH_of`**: `NoPoison` and `CelAnn` of every whole-subject straight of a class read at no ring
  (`NoRingRead`) from `TopKerfA` and `NskEndC` at the hinted run (`KeyUndefC` is the theorem);
  **`monoEntry_of`**: `MonoEntry` from those two and the bracket and reads part (`TrimBr`, `ReadsIn`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy Raw

section
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]

/-! ## The keys have no definition -/

/-- **`KeyUndefC` at the hinted run with no ring, on every nomm**: `KeyDefFree` of the count `GXD (keyDK _)`
at the state `+to-straight` is handed (U2's `cnt_luFin`). -/
theorem keyUndefC_lch {env : CallEnv} (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (C : Nomm → Prop) : KeyUndefC S Map (runLCH env snd true Option.none) C :=
  fun nm _ nex g1 g2 o sub h1 h2 x hx => (keyDefFree_of_gxd (cnt_luFin (S := S) hr ⟨nex, g1, h1, h2⟩)).1 x hx

end

/-! ## The guard part of `MonoEntry` -/

open Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **`NoPoison` and `CelAnn` of the whole-subject straights of a class** read at no ring (`NoRingRead`)
from the two leaves of the final pass at the hinted no-ring run: `TopKerfA` (the top `+kerf` keeps the
annotation) and `NskEndC` (no split op splits a key); `KeyUndefC` is `keyUndefC_lch`. -/
theorem guardH_of {FM : MonoClassH} (hR : NoRingRead FM)
    (hA : ∀ snd env, TopKerfA CSet (TreapMap mugF) (Comp.runLCH env.noRing snd true Option.none)
      fun nm => ∃ N bl, FM snd env N bl nm)
    (hN : ∀ snd env, NskEndC CSet (TreapMap mugF) (Comp.runLCH env.noRing snd true Option.none)
      fun nm => ∃ N bl, FM snd env N bl nm) :
    ∀ snd env N bl nm (c : Straight (TreapMap mugF)), FM snd env N bl nm →
      Comp.finishLUCH (S := CSet) env snd nm = some c → NoPoison c.blocks ∧ ∃ K, CelAnn c.blocks K := by
  intro snd env N bl nm c hf hs
  rw [hR snd env N bl nm hf] at hs
  exact guard_finishLUR (hA snd env) (straightA_keys (keyUndefC_lch (fun _ => rfl) snd _) (hN snd env))
    ⟨N, bl, hf⟩ hs

/-- **`MonoEntry` from its three parts**: the guard's two leaves at the hinted no-ring run (`guardH_of`)
and the bracket of the trace hints with `ReadsIn` (`hB`). -/
theorem monoEntry_of {FM : MonoClassH} (hR : NoRingRead FM)
    (hA : ∀ snd env, TopKerfA CSet (TreapMap mugF) (Comp.runLCH env.noRing snd true Option.none)
      fun nm => ∃ N bl, FM snd env N bl nm)
    (hN : ∀ snd env, NskEndC CSet (TreapMap mugF) (Comp.runLCH env.noRing snd true Option.none)
      fun nm => ∃ N bl, FM snd env N bl nm)
    (hB : ∀ snd env N bl nm (c : Straight (TreapMap mugF)), FM snd env N bl nm →
      Comp.finishLUCH (S := CSet) env snd nm = some c → (∃ K, Opt.TrimBr c.blocks K) ∧
        Compiler.ReadsIn c.nargs c.blocks) : MonoEntry FM := by
  intro snd env N bl nm c hf hs
  obtain ⟨hP, K, hK⟩ := guardH_of hR hA hN snd env N bl nm c hf hs
  obtain ⟨hT, hI⟩ := hB snd env N bl nm c hf hs
  exact ⟨hT, hI, hP, K, hK⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.keyUndefC_plainD
open Formalization SkaModel Glue in
#check @Glue.keyUndefC_lch
open Formalization SkaModel Glue in
#check @Glue.nskEndC_plainD
open Formalization SkaModel Glue in
#check @Glue.guardMonoC_plainDM
open Formalization SkaModel Glue in
#check @Glue.guardH_of
open Formalization SkaModel Glue in
#check @Glue.monoEntry_of
open Formalization SkaModel Glue in
#print axioms Glue.guardMonoC_plainDM
open Formalization SkaModel Glue in
#print axioms Glue.monoEntry_of
