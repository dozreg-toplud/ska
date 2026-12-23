import lemmas.Link.State.PokeArm
import lemmas.Compiler.OvumMold
import lemmas.Total.DireRet
import lemmas.Fin.FinSoftStatic

/-!
# The domain of the pill's poke, as far as it is proved (track ST, run two, 2026-12-23)

`hpm_of_links` (`PokeArm.lean`) asks for a `PokeDom`: where the model's poke returns, and that outside it neither
the model nor the Nock does.  Here the domain of the pill (`DomP`) and its fields, kind by kind:

| kind | in the domain | the model returns there | outside: the model | outside: the Nock |
|---|---|---|---|---|
| `%full s f` | `f` is a cell | `pokeP_full_some` (`fullAnswersJ`) | `pokeP_full_atom` (F1) | `pokeN_full_atom` (`+validate-ovum`, the mold `fol=^`) |
| `%dire b m` | `b` has code | `pokeP_dire_some` (`direAnswersN`) | OWED (`direNoCode`) | invalid bell: `pokeN_dire_bad` (`pokeDireBad`); valid bell with no code: OWED (`direNoCode`) |
| `%fast r p` | the model returns | by definition | by definition | OWED (`fastCrash`) |
| `%jets p` | not issued | | | |

**`PokeOwed`**: the three facts that are not theorems yet, each one field.

* `codeCell`: a bell with code has a cell formula.  With `code_notVoid` (a theorem: `InvB.bellNV` is in the
  invariant) it is "a bell with code is one that `+validate-bell` accepts".  A fact of the model's scan (the root has
  a cell formula since F1; a callee is `⟨less, C fa fb⟩`, `Ana.callStep`); the analysis loop's invariant `CInv`
  (`lemmas/Ska/ConvInv.lean` 313) has the clause `nv` for the sock and none for the formula.
* `direNoCode`: at a bell with no code the model's `%dire` poke is `none`, and where `+validate-bell` accepts the
  bell the Nock of `+poke` does not return (the Hoon crashes inside `+inlined`, under `+compile-scc-in`).
* `fastCrash`: where the model's `%fast` poke is `none`, the Nock of `+poke` does not return (the mold of the ovum,
  or a `?>` of `+register-template` under the roll).

**`hpm_of_poke`**: `hpm` from the one-way link of `s2/poke`, `PokeOwed`, and the top's own `hW`, `hWN`.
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

/-- The library of the section is the pill's, in this file only (as in `GapTop.lean`). -/
local instance libAtP'' : LibAt libP := ⟨⟩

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

/-- A bell whose noun `+validate-bell` reads is a `Sock.mk` with a cell formula. -/
theorem accepted_of_bell {b : Bell} (m : Bool) (h : Bell.ofNoun? b.toNoun ≠ none) : Accepted (Ovum.dire b m) := by
  obtain ⟨l, f⟩ := b
  cases l with
  | void => exact absurd rfl h
  | mk c d =>
    cases f with
    | atom a => exact absurd rfl h
    | cell f g => exact ⟨c, d, f, g, rfl⟩

/-- **The pill's `+poke` does not return on a `%dire` whose bell `+validate-bell` refuses** (`pokeDireBad`). -/
theorem pokeN_dire_bad {cr : Noun} (hc : CorIn cr) (b : Bell) (m : Bool) (h : ¬ Accepted (Ovum.dire b m)) :
    pokeN cr (Ovum.dire b m).toNoun = none := by
  have hn : Bell.ofNoun? b.toNoun = none := by
    cases e : Bell.ofNoun? b.toNoun with
    | none => rfl
    | some x => exact absurd (accepted_of_bell m (by rw [e]; simp)) h
  exact pokeDireBad hc b.toNoun m hn

/-- **The model's `%dire` poke returns at a bell with code**, in either mode, from a state with the invariant
(`Total.direAnswersN`). -/
theorem pokeP_dire_some (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {st : SX} (hI : InvP st) {b : Bell}
    (hb : ∃ e, Treap.get st.long.code b = some e) (m : Bool) : ∃ r, pokeP st (Ovum.dire b m) = some r := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hsoft : SoftRetX FinMap Total.Regs libP sccFuelX := softRetX_all hWN' sccFuelX libP
  exact direAnswersN (stepArms_I a0P (envTop softSpotP) foldP frozenP) hsoft (optInvX_of_walkPre hW' hsoft)
    (memberOpt_of hWN' (finishOpt_of_softPre RunSpec.softPre)) (hI.1.1.at (A 0)).n hb m

/-- **A bell with code has a sock that is not `%void`**: `InvB.bellNV`, a clause of the scan's invariant. -/
theorem code_notVoid {st : SX} (hI : InvP st) {b : Bell} {e : VarEntry FinMap}
    (he : Treap.get st.long.code b = some e) : b.less ≠ Sock.void :=
  (hI.1.1.at (A 0)).n.inv.inv.inv.scan.invB.bellNV b e.nomm (by simp [realOf, he])

/-! ## What is owed -/

/-- **The facts of the poke's domain that are not theorems yet.** -/
structure PokeOwed : Prop where
  /-- A bell with code has a formula that is a cell.  (Its sock is not `%void`: `code_notVoid`, a theorem.) -/
  codeCell : ∀ (st : SX), InvP st → OkX st → ∀ (b : Bell) e, Treap.get st.long.code b = some e →
    ∃ f g, b.fol = Noun.cell f g
  /-- `%dire` at a bell with no code: the model is `none`; and where `+validate-bell` accepts the bell, the Nock of
  `+poke` does not return.  (Where it refuses the bell: `pokeN_dire_bad`.) -/
  direNoCode :
    (∀ (st : SX) (b : Bell) (m : Bool), InvP st → OkX st → Treap.get st.long.code b = none →
      pokeP st (Ovum.dire b m) = none) ∧
    ∀ (cr : Noun) (st : SX) (b : Bell) (m : Bool), CorIn cr → bridge.dec cr = some st → InvP st →
      Accepted (Ovum.dire b m) → Treap.get st.long.code b = none → pokeN cr (Ovum.dire b m).toNoun = none
  /-- `%fast` where the model is `none`: the Nock of `+poke` does not return. -/
  fastCrash : ∀ (cr : Noun) (st : SX) (r : Bool) (p : Noun), CorIn cr → bridge.dec cr = some st → InvP st →
    pokeP st (Ovum.fast r p) = none → pokeN cr (Ovum.fast r p).toNoun = none

/-! ## The domain of the pill -/

/-- **The domain of the pill's poke.** -/
def DomP (st : SX) : Ovum → Prop
  | Ovum.full _ f => ∃ a b, f = Noun.cell a b
  | Ovum.dire b _ => ∃ e, Treap.get st.long.code b = some e
  | Ovum.fast r p => ∃ q, pokeP st (Ovum.fast r p) = some q
  | Ovum.jets _ => False

/-- A `%jets` poke is not issued. -/
theorem not_issued_jets (p : Noun) : ¬ Ska.Issued (Ovum.jets p).toNoun := by
  rintro ((⟨s, f, e⟩ | ⟨r, q, e⟩) | ⟨b, m, e⟩) <;>
    simp [Ovum.toNoun, T3, Tag.jets, Ska.full, Ska.fast, Ska.dire] at e

/-- **The domain record of the pill**, from what is owed and the top's `hW`, `hWN`. -/
def domP (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (O : PokeOwed) : PokeDom where
  Dom := DomP
  acc := fun st ov hI hok hD => by
    cases ov with
    | full s f => exact hD
    | dire b m =>
      obtain ⟨e, he⟩ := hD
      obtain ⟨f, g, hf⟩ := O.codeCell st hI hok b e he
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
      exact pokeP_full_some hW hWN hI s a b
    | dire b m => exact pokeP_dire_some hW hWN hI hD m
    | fast r p => exact hD
    | jets p => exact absurd hiss (not_issued_jets p)
  refuse := fun st ov hI hok hiss hD => by
    cases ov with
    | full s f =>
      cases f with
      | atom a => exact pokeP_full_atom st s a
      | cell a b => exact absurd ⟨a, b, rfl⟩ hD
    | dire b m =>
      have hn : Treap.get st.long.code b = none := by
        cases e : Treap.get st.long.code b with
        | none => rfl
        | some x => exact absurd ⟨x, e⟩ hD
      exact O.direNoCode.1 st b m hI hok hn
    | fast r p =>
      cases e : pokeP st (Ovum.fast r p) with
      | none => rfl
      | some q => exact absurd ⟨q, e⟩ hD
    | jets p => exact absurd hiss (not_issued_jets p)
  crash := fun cr st ov hc hd hI hiss hD => by
    cases ov with
    | full s f =>
      cases f with
      | atom a => exact pokeN_full_atom hc s a
      | cell a b => exact absurd ⟨a, b, rfl⟩ hD
    | dire b m =>
      have hn : Treap.get st.long.code b = none := by
        cases e : Treap.get st.long.code b with
        | none => rfl
        | some x => exact absurd ⟨x, e⟩ hD
      by_cases ha : Accepted (Ovum.dire b m)
      · exact O.direNoCode.2 cr st b m hc hd hI ha hn
      · exact pokeN_dire_bad hc b m ha
    | fast r p =>
      have hn : pokeP st (Ovum.fast r p) = none := by
        cases e : pokeP st (Ovum.fast r p) with
        | none => rfl
        | some q => exact absurd ⟨q, e⟩ hD
      exact O.fastCrash cr st r p hc hd hI hn
    | jets p => exact absurd hiss (not_issued_jets p)

/-- **`hpm` FROM THE LINK OF `+poke` AND WHAT IS OWED.** -/
theorem hpm_of_poke (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) (O : PokeOwed) :
    PokeModelAt (pkTop bridge a0P softSpotP foldP frozenP) (invTop bridge a0P softSpotP foldP frozenP) :=
  hpm_of_links hL (domP hW hWN O)

/-- **`Ska.Full` from the link of `+poke`, what is owed, and the walk's two premises.** -/
theorem fullTopL (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hL : PokeLink) (O : PokeOwed) : Ska.Full :=
  fullTopP (hpm_of_poke hW hWN hL O) hW hWN

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.pokeN_full_atom
#print axioms Formalization.SkaModel.Top.pokeN_dire_bad
#print axioms Formalization.SkaModel.Top.pokeP_dire_some
#print axioms Formalization.SkaModel.Top.hpm_of_poke
#print axioms Formalization.SkaModel.Top.fullTopL
