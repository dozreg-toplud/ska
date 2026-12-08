import lemmas.Glue.MonoLeaves
import lemmas.Ska.RawInvCLKdmSpec
import lemmas.Ska.TotInvUnary
import lemmas.Glue.GuardCallsSix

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
* `topKerfA_lch_plain`, `nskEndC_lch_plainD` (track H3): at the hinted run, `TopKerfA` on the members with
  no hint and no `%6` and `NskEndC` on `PlainD` are THEOREMS (`runLCH_eq`: there it is `runLCM`);
* **`nskEndC_lch`** (track H4): `NskEndC` at the hinted run with no ring is a THEOREM on EVERY nomm
  (`keyUndefC_lch` and `sdwEndC_lch` of `Glue/SplitDefW.lean`);
* **`guardH_of`**: `NoPoison` and `CelAnn` of every whole-subject straight of a class read at no ring
  (`NoRingRead`) from `TopKerfA` at the hinted run (asked at the members with a `%6` since track H7, whose
  `topKerfA_lch`, `Glue/GuardCallsH.lean`, covers the hints; `KeyUndefC` and `NskEndC` are the theorems);
  **`monoEntry_of`**: `MonoEntry` from it and the bracket and reads part (`TrimBr`, `ReadsIn`).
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

/-- **`NskEndC` at the hinted run with no ring, on EVERY nomm** (track H4): `nskEndC_of` of `keyUndefC_lch`
and the frame target `sdwEndC_lch` (`Glue/SplitDefW.lean`: `ks_runLCH` at `SDWK`). -/
theorem nskEndC_lch {env : CallEnv} (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (C : Nomm → Prop) : NskEndC S Map (runLCH env snd true Option.none) C :=
  nskEndC_of (keyUndefC_lch hr snd C) (sdwEndC_lch env snd C)

end

/-! ## The guard part of `MonoEntry` -/

open Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **`TopKerfA` at the hinted run on the members with no hint and no `%6`** (any environment, any
`snd`): there `runLCH` is `runLCM` (`runLCH_eq`), and `topKerfA_lcm`. -/
theorem topKerfA_lch_plain {nn : Bool} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    TopKerfA CSet (TreapMap mugF) nn (Comp.runLCH env snd true Option.none)
      fun nm => NoSixC nm ∧ nm.noHint = true :=
  fun nm hn nex g1 g2 o sub h1 h2 =>
    topKerfA_lcm env nm hn.1 nex g1 g2 o sub (by rw [← Comp.runLCH_eq env snd true nm hn.2]; exact h1) h2

/-- **`NskEndC` at the hinted run on `PlainD`** (any environment, any `snd`): `runLCH_eq`, `nskEndC_plainD`. -/
theorem nskEndC_lch_plainD (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    NskEndC CSet (TreapMap mugF) (Comp.runLCH env snd true Option.none) Raw.PlainD :=
  fun nm hp nex g1 g2 o sub h1 h2 =>
    nskEndC_plainD env nm hp nex g1 g2 o sub (by rw [← Comp.runLCH_eq env snd true nm (plainD_noHint nm hp)]; exact h1) h2

/-- **`CelAnn`, and `NoPoison` at `nn = true` or off `%6`, of the whole-subject straights of
a class** read at no ring (`NoRingRead`) from the leaf `TopKerfA nn` (the top `+kerf` keeps the annotation)
of the final pass at the hinted no-ring run.  Since track H7 that leaf is the THEOREM `topKerfA_lch` on the
nomms whose `%6` meet the arm premise `SixNextA nn`; since track H8 `SixNextA false` is a THEOREM
(`sixNextA_false`), so `hA` is asked at `nn = true` only (at the `%6` of the members: vacuous on the members
with no `%6`, hints included); `KeyUndefC` and `NskEndC` are THEOREMS there (`keyUndefC_lch`, and
`nskEndC_lch` since track H4).  Track H6: `nn = false` (no `NoPoison` asked of the raw state) is the form
that can hold where `+sect` threads. -/
theorem guardH_of {FM : MonoClassH} {nn : Bool} (hR : NoRingRead FM)
    (hA : nn = true → ∀ snd env N bl nm, FM snd env N bl nm →
      SixAll (SixNextA CSet (TreapMap mugF) nn env.noRing snd) nm) :
    ∀ snd env N bl nm (c : Straight (TreapMap mugF)), FM snd env N bl nm →
      Comp.finishLUCH (S := CSet) env snd nm = some c →
        (nn = true ∨ sixCount nm = 0 → NoPoison c.blocks) ∧ ∃ K, CelAnn c.blocks K := by
  intro snd env N bl nm c hf hs
  rw [hR snd env N bl nm hf] at hs
  have hT : ∀ nn, StraightA CSet (TreapMap mugF) nn (Comp.runLCH env.noRing snd true Option.none)
      (fun nm => ∃ N bl, FM snd env N bl nm) := fun _ =>
    straightA_keys (keyUndefC_lch (fun _ => rfl) snd _) (nskEndC_lch (fun _ => rfl) snd _)
  have hK : TopKerfA CSet (TreapMap mugF) nn (Comp.runLCH env.noRing snd true Option.none)
      (fun nm => ∃ N bl, FM snd env N bl nm) := by
    cases nn with
    | false => exact (topKerfA_lch_false env.noRing (fun _ => rfl) snd).sub fun _ _ => trivial
    | true => exact (topKerfA_lch env.noRing (fun _ => rfl) snd).sub fun nm ⟨N, bl, h⟩ => hA rfl snd env N bl nm h
  have h := guard_finishLUR hK (hT nn) (C := fun nm => ∃ N bl, FM snd env N bl nm) ⟨N, bl, hf⟩ hs
  refine ⟨fun h' => h'.elim h.1 fun hp => ?_, h.2⟩
  exact (guard_finishLUR (nn := true) ((topKerfA_lch env.noRing (fun _ => rfl) snd).sub fun nm h => sixAll_of_count _ nm h.2)
    ((hT true).sub fun _ h => h.1) (C := fun nm => (∃ N bl, FM snd env N bl nm) ∧ sixCount nm = 0)
    ⟨⟨N, bl, hf⟩, hp⟩ hs).1 rfl

/-- **`MonoEntry` from its open parts**: the `%6` arm premise `SixNextA nn` at the `%6` of the members,
asked at `nn = true` only (`hA`; with it `guardH_of` gives the guard, track H7; a THEOREM at `nn = false`,
track H8), at `nn = false` (track H6: the form that can hold
where `+sect` threads) the raw poison certificate `PoisEnd` at the state the top `+kerf` leaves at the
hinted no-ring run, asked at the members with a `%6` (`hP`, carried to the finish by `poisAnn_finishLUR`;
at `nn = true` or off `%6` it is vacuous and `NoPoison` gives the certificate); and the bracket of the
trace hints with `ReadsIn` of the finish (`hB`). -/
theorem monoEntry_of {FM : MonoClassH} {nn : Bool} (hR : NoRingRead FM)
    (hA : nn = true → ∀ snd env N bl nm, FM snd env N bl nm →
      SixAll (SixNextA CSet (TreapMap mugF) nn env.noRing snd) nm)
    (hP : nn = false → ∀ snd env, PoisEnd CSet (TreapMap mugF) (Comp.runLCH env.noRing snd true Option.none)
      fun nm => (∃ N bl, FM snd env N bl nm) ∧ sixCount nm ≠ 0)
    (hB : ∀ snd env N bl nm (c : Straight (TreapMap mugF)), FM snd env N bl nm →
      Comp.finishLUCH (S := CSet) env snd nm = some c → (∃ K, Opt.TrimBr c.blocks K) ∧
        Compiler.ReadsIn c.nargs c.blocks) : MonoEntry FM := by
  intro snd env N bl nm c hf hs
  obtain ⟨hN, K, hK⟩ := guardH_of hR hA snd env N bl nm c hf hs
  obtain ⟨hT, hI⟩ := hB snd env N bl nm c hf hs
  refine ⟨hT, hI, ?_, K, hK⟩
  by_cases hp : nn = true ∨ sixCount nm = 0
  · exact ⟨_, poisAnn_of_noPoison (hN hp)⟩
  · rw [hR snd env N bl nm hf] at hs
    exact poisAnn_finishLUR (hP (by simpa using fun h => hp (Or.inl h)) snd env) ⟨⟨N, bl, hf⟩, fun h => hp (Or.inr h)⟩ hs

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
#check @Glue.topKerfA_lch_plain
open Formalization SkaModel Glue in
#check @Glue.nskEndC_lch_plainD
open Formalization SkaModel Glue in
#check @Glue.nskEndC_lch
open Formalization SkaModel Glue in
#check @Glue.guardH_of
open Formalization SkaModel Glue in
#check @Glue.monoEntry_of
open Formalization SkaModel Glue in
#print axioms Glue.guardMonoC_plainDM
open Formalization SkaModel Glue in
#print axioms Glue.monoEntry_of
open Formalization SkaModel Glue in
#print axioms Glue.nskEndC_lch
open Formalization SkaModel Glue in
#check @Glue.chase_step
open Formalization SkaModel Glue in
#check @Glue.chase_keeps
open Formalization SkaModel Glue in
#check @Glue.renView
open Formalization SkaModel Glue in
#check @Glue.bypassable_par
open Formalization SkaModel Glue in
#check @Glue.finReads_chaseFin
open Formalization SkaModel Glue in
#check @Glue.edgeOuts_chaseFin
open Formalization SkaModel Glue in
#check @Glue.passFact_mono
open Formalization SkaModel Glue in
#check @Glue.poisAnn_rename
open Formalization SkaModel Glue in
#check @Glue.PoisEnd
open Formalization SkaModel Glue in
#check @Glue.poisAnn_finishLUR
open Formalization SkaModel Glue in
#check @Glue.BlocksOKA
open Formalization SkaModel Glue in
#check @Glue.InvA
open Formalization SkaModel Glue in
#check @Glue.KPA
open Formalization SkaModel Glue in
#check @Glue.TopKerfA
open Formalization SkaModel Glue in
#check @Glue.StraightA
open Formalization SkaModel Glue in
#check @Glue.guard_finishLUR
open Formalization SkaModel Glue in
#check @Glue.PoisAnn
open Formalization SkaModel Glue in
#check @Glue.topKerfA_lcm
open Formalization SkaModel Glue in
#print axioms Glue.poisAnn_rename
open Formalization SkaModel Glue in
#print axioms Glue.poisAnn_finishLUR
open Formalization SkaModel Glue in
#print axioms Glue.guardH_of
open Formalization SkaModel Glue in
#print axioms Glue.guard_finishLUR
open Formalization SkaModel Glue in
#print axioms Glue.chase_step
