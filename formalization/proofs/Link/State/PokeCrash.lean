import proofs.Link.State.PokeArm
import proofs.Link.State.CodeCell
import proofs.Total.CodeClosed
import proofs.Link.Interpreter.OvumMold
import proofs.Total.DireRet
import proofs.Sound.Compile.FinSoftStatic

/-!
# The domain of the pill's poke

`hpm_of_links_core` (`PokeLink.lean`) asks for a `PokeDom`: where the model's poke returns, that outside it the model
does not, and that outside it the Nock does not on an ovum from outside (`%full`, `%fast`).  Here the domain of the
pill (`DomP`) and its fields, kind by kind:

| kind | in the domain | the model returns there | outside: the model | outside: the Nock |
|---|---|---|---|---|
| `%full s f` | `f` is a cell | `pillPoke_full_some` (`fullAnswersJ`) | `pillPoke_full_atom` (F1) | `pokeN_full_atom` (`+validate-ovum`, the mold `fol=^`) |
| `%dire b m` | `b` has code | `pillPoke_dire_some` (`direAnswersN`) | `Total.dire_code` (it returns only at a bell
with code) | NOT ASKED: the link is one-way at a `%dire` |
| `%fast r p` | the model returns | by definition | by definition | THEOREM `Top.pokeCrashes` (`fastCrash`: `proofs/Link/State/FastCrash.lean`) |
| `%jets p` | not issued | | | |

**`PokeCrashes`** is a statement here and the theorem `Top.pokeCrashes` (`proofs/Link/State/FastCrash.lean`):

* `fastCrash`: where the model's `%fast` poke is `none`, the Nock of `+poke` does not return (the mold of the ovum,
  or the normalizing trap of `+register-template` under the roll, on a template with a cell cape over an atom).

The domain record is `domP`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `FromPokeModel.lean`). -/
local instance libAtP'' : LibAt libP := ⟨⟩

section
/-! ## `%full` at an atom formula: the Nock -/

/-- The mold `ovum` of the pill on a `%full` whose formula is an atom crashes (`fol=^`). -/
theorem mold_full_atomP (s : Noun) (a : Nat) : slamAt vcore 685 (C (A Tag.full) (C s (A a))) = none := by
  rw [slamAt_mold]
  nock_open ovumBat
  simp [nock_exec, Tag.full]

/-- `+validate-ovum` on a `%full` is the mold, on every context. -/
theorem vovum_fullP (c tl : Noun) :
    nock (C vovumBat (C (C (A Tag.full) tl) c)) vovumBat = slamAt c 685 (C (A Tag.full) tl) := by
  nock_open vovumBat
  simp [nock_exec, Tag.full, slamAt]

/-- **The pill's `+poke` does not return on a `%full` with an atom formula**, on every core with `CorIn`:
`+validate-ovum` runs first (`pokeN_validates`) and its mold refuses the formula. -/
theorem pokeN_full_atom {cr : Noun} (hc : CorIn cr) (s : Noun) (a : Nat) :
    pokeN cr (Ovum.full s (A a)).toNoun = none := by
  cases h : pokeN cr (Ovum.full s (A a)).toNoun with
  | none => rfl
  | some x =>
    obtain ⟨v, hv⟩ := pokeN_validates hc h
    rw [Ovum.toNoun, vovum_fullP, mold_full_atomP] at hv
    cases hv

/-! ## `%dire` -/

/-- **The model's `%dire` poke returns at a bell with code**, in either mode, from a state with the invariant
(`Total.direAnswersN`). -/
theorem pillPoke_dire_some (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) {st : SX} (hI : InvP st) {b : Bell}
    (hb : ∃ e, Treap.get st.long.code b = some e) (m : Bool) : ∃ r, pillPoke st (Ovum.dire b m) = some r := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hsoft : SoftRetX FinMap Total.Regs libP sccFuelX := softRetX_all hWN' sccFuelX libP
  exact direAnswersN (stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) hsoft (optInvX_of_walkPre hW' hsoft)
    (memberOpt_of hWN' (finishOpt_of_softPre RunSpec.softPre)) (hI.1.1.at (A 0)).n hb m

/-- **A bell with code has a sock that is not `%void`**: `InvB.bellNV`, a clause of the scan's invariant. -/
theorem code_notVoid {st : SX} (hI : InvP st) {b : Bell} {e : VarEntry FinMap}
    (he : Treap.get st.long.code b = some e) : b.less ≠ Sock.void :=
  (hI.1.1.at (A 0)).n.inv.inv.inv.scan.invB.bellNV b e.nomm (by simp [realOf, he])

/-! ## The pokes at which the model does not return (`Top.pokeCrashes`, `proofs/Link/State/FastCrash.lean`) -/

/-- **The fact of the poke's domain that this file takes as a record.**  It is a theorem: `Top.pokeCrashes`
(`proofs/Link/State/FastCrash.lean`), which `Top.full_of_pokeLink` (`proofs/Top/Full.lean`) reads. -/
structure PokeCrashes : Prop where
  /-- `%fast` where the model is `none`: the Nock of `+poke` does not return. -/
  fastCrash : ∀ (cr : Noun) (st : SX) (r : Bool) (p : Noun), CorIn cr → bridge.dec cr = some st → InvP st →
    pillPoke st (Ovum.fast r p) = none → pokeN cr (Ovum.fast r p).toNoun = none

/-! ## The domain of the pill -/

/-- **The domain of the pill's poke.** -/
def DomP (st : SX) : Ovum → Prop
  | Ovum.full _ f => ∃ a b, f = Noun.cell a b
  | Ovum.dire b _ => ∃ e, Treap.get st.long.code b = some e
  | Ovum.fast r p => ∃ q, pillPoke st (Ovum.fast r p) = some q
  | Ovum.jets _ => False

/-- A `%jets` poke is not issued. -/
theorem not_issued_jets (p : Noun) : ¬ Ska.Issued (Ovum.jets p).toNoun := by
  rintro ((⟨s, f, e⟩ | ⟨r, q, e⟩) | ⟨b, m, e⟩) <;>
    simp [Ovum.toNoun, T3, Tag.jets, Ska.full, Ska.fast, Ska.dire] at e

end

/-- **The domain record of the pill**, from `PokeCrashes` (a theorem: `Top.pokeCrashes`) and the top's `hW`, `hWN`. -/
def domP (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) (O : PokeCrashes) : PokeDom where
  Dom := DomP
  acc := fun st ov hI hok hD => by
    cases ov with
    | full s f => exact hD
    | dire b m =>
      obtain ⟨e, he⟩ := hD
      obtain ⟨f, g, hf⟩ := codeCell_ok hok he
      have hv := code_notVoid hI he
      obtain ⟨l, fo⟩ := b
      cases l with
      | void => exact absurd rfl hv
      | mk c d => exact ⟨c, d, f, g, by rw [show fo = Noun.cell f g from hf]⟩
    | fast r p => exact trivial
    | jets p => exact hD
  total := fun st ov hI hok hiss hD => by
    cases ov with
    | full s f =>
      obtain ⟨a, b, rfl⟩ := hD
      exact pillPoke_full_some hW hWN hI s a b
    | dire b m => exact pillPoke_dire_some hW hWN hI hD m
    | fast r p => exact hD
    | jets p => exact absurd hiss (not_issued_jets p)
  refuse := fun st ov hI hok hiss hD => by
    cases ov with
    | full s f =>
      cases f with
      | atom a => exact pillPoke_full_atom st s a
      | cell a b => exact absurd ⟨a, b, rfl⟩ hD
    | dire b m =>
      cases e : pillPoke st (Ovum.dire b m) with
      | none => rfl
      | some q =>
        exact absurd (dire_code (stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) (hI.1.1.at (A 0)).n
          (out := q.1) (st' := q.2) e).2.2 hD
    | fast r p =>
      cases e : pillPoke st (Ovum.fast r p) with
      | none => rfl
      | some q => exact absurd ⟨q, e⟩ hD
    | jets p => exact absurd hiss (not_issued_jets p)
  crash := fun cr st ov hc hd hI hout hD => by
    cases ov with
    | full s f =>
      cases f with
      | atom a => exact pokeN_full_atom hc s a
      | cell a b => exact absurd ⟨a, b, rfl⟩ hD
    | dire b m =>
      rcases hout with ⟨s, f, e⟩ | ⟨r, q, e⟩ <;>
        simp [Ovum.toNoun, T3, Tag.dire, Ska.full, Ska.fast] at e
    | fast r p =>
      have hn : pillPoke st (Ovum.fast r p) = none := by
        cases e : pillPoke st (Ovum.fast r p) with
        | none => rfl
        | some q => exact absurd ⟨q, e⟩ hD
      exact O.fastCrash cr st r p hc hd hI hn
    | jets p => exact absurd (Ska.issued_of_outer hout) (not_issued_jets p)

end Top
end SkaModel
end Formalization
