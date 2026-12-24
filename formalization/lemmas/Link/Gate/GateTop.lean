import lemmas.Link.Gate.GateLink
import lemmas.Total.StrClosedTop

/-!
# The top from the link of `+poke` at the pill's core (track GATE, run one, 2026-12-24)

`Top.PokeLink` (`lemmas/Link/State/PokeArm.lean`) asks the link of the gate `s2/poke/$` at every context that fits
the knowledge of the bell.  That knowledge is masked at every core the callees of the gate live in, so the link
of the gate from the links of its callees is `Gate.PokeLinkCore` (`GateLink.lean`): the same text at the one core
`[corB2 corB6 state corLib]`.  The top reads `PokeLink` in one place, `Top.link_in_dom`, and there at that core.
So:

* `link_in_dom_core`, `hpm_of_links_core`: `Top.link_in_dom` and `Top.hpm_of_links` with `PokeLinkCore` for
  `PokeLink` (the two proofs are those of `PokeArm.lean` with the one line that reads the link changed; nothing of
  that file is edited);
* **`fullTopG : PokeLinkCore → Ska.Full`**: the chain of `Top.fullTopV` (`hpm_of_poke`, `fullTopL`, `fullTopS`,
  `fullTopF`) on `hpm_of_links_core`; a narrowing of `Top.fullTopV`, since `PokeLink → PokeLinkCore`
  (`Gate.pokeLinkCore_of_link`);
* **`fullTopC`**: `Ska.Full` from the links of the callees of the gate that are owed;
* `RegisterFastL` (P-RF) and **`fullTopR`**: the same with the premise of track ANA's link of `+ska-poke` visible.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization.Link.Gate

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link Formalization.SkaModel.Top

/-- The library of the section is the pill's, in this file only (as in `PokeArm.lean`). -/
local instance libAtG : LibAt libP := ⟨⟩

/-- `Top.link_in_dom` from the link at the pill's core. -/
theorem link_in_dom_core (hL : PokeLinkCore) (D : PokeDom) {cr : Noun} (hc : CorIn cr) {st : SX}
    (hd : bridge.dec cr = some st) (hInv : InvP st) {ov : Ovum} (hiss : Ska.Issued ov.toNoun)
    (hD : D.Dom st ov) :
    pokeN cr ov.toNoun = (pkFr bridge pokeP cr ov).map fun r => C r.1.toNoun r.2 := by
  have hok : OkX st := bridge.dec_ok cr st hd
  obtain ⟨r, hr⟩ := D.total st ov hInv hok hiss hD
  have e1 : pkFr bridge pokeP cr ov = some (r.1, bridge.enc cr ov r.1 r.2) := by
    unfold pkFr
    rw [hd]
    simp only [Option.bind_some, hr, Option.map_some]
  rw [e1, Option.map_some]
  obtain ⟨-, b2, b6, lib, pend, hj, rfl⟩ := shape_of_decX hd
  obtain ⟨rfl, rfl, rfl⟩ := core_of_reach hc.2.2 rfl
  have ha : pokeArm st pend ov.toNoun =
      some (r.1, r.2, pendNext pend st.jets.reg.core r.2.jets.reg.core ov r.1) := by
    rw [pokeArm_acc (D.acc st ov hInv hok hD), hr]
    rfl
  have hm := hL libP st pend ov.toNoun hj hok hInv _ ha (A 0) []
  rw [pokeN_gate (by rw [cor_parts]; rfl), ipokeBat_fol0]
  exact nock_of_minkR hm

/-- `Top.hpm_of_links` from the link at the pill's core. -/
theorem hpm_of_links_core (hL : PokeLinkCore) (D : PokeDom) :
    PokeModelAt (pkTop bridge a0P softSpotP foldP frozenP) (invTop bridge a0P softSpotP foldP frozenP) := by
  intro cr hc hI
  rw [invTop_eq] at hI
  obtain ⟨st, hd, hInv⟩ := hI
  rw [pkTop_eq]
  refine ⟨fun ov hout => ?_, fun b m r e => ?_⟩
  · have hiss := Ska.issued_of_outer hout
    by_cases hD : D.Dom st ov
    · exact link_in_dom_core hL D hc hd hInv hiss hD
    · rw [D.crash cr st ov hc hd hInv hout hD, pk_out_dom D hd hInv hiss hD]
      rfl
  · have hiss := iss_dire b m
    by_cases hD : D.Dom st (Ovum.dire b m)
    · rw [link_in_dom_core hL D hc hd hInv hiss hD, e]
      rfl
    · rw [pk_out_dom D hd hInv hiss hD] at e
      cases e

/-- **THE TOP FROM THE LINK OF `+poke` AT THE PILL'S CORE**: `Ska.Full`.  The chain of `Top.fullTopV` with the two
records (`Top.pokeOwed`, `Top.scOwed`) and the two premises of the walk (`Total.walkPreRest`,
`Total.walkPreNRest`) proved. -/
theorem fullTopG (hL : PokeLinkCore) : Ska.Full :=
  fullTopP ⟨KP, HasCode, kp_start, direG_P Total.walkPreRest Total.walkPreNRest scOwed,
    fun cr hc hK => hpm_of_links_core hL (domP Total.walkPreRest Total.walkPreNRest pokeOwed) cr hc hK.inv⟩
    Total.walkPreRest Total.walkPreNRest

/-- **THE TOP FROM THE LINKS OF THE CALLEES OF THE GATE** that are owed: `+ska-poke` (ANA), `+compiled-mono`,
`+compiled-nary` (DRV), `+optimize` (FAST), the `%fast` branch (FAST). -/
theorem fullTopC (hS : SkaPokeL) (hM : MonoL) (hN : NaryL) (hO : OptL) (hF : FastL) : Ska.Full :=
  fullTopG (pokeLinkCore_of hS hM hN hO hF)

/-- **(P-RF) THE LINK OF `+register-fast`** (the gate of the arm of `ana`; owner: k25 / k28), against the model
`Total.registerFastN`.  It is the text of track ANA's `Compiler.RegFastPays`, word for word: ANA's proof of
`SkaPokeL` takes it as a premise (with its own open half, the baking part of `+ska-poke`).  It speaks of the pill
and the model only, of no state. -/
def RegisterFastL : Prop :=
  ∀ (h f : Sock) (r : Total.Regs) (p : Bool × Total.Regs), Total.registerFastN h f r = some p →
    nock (C register_fast.battery (C (C h.toNoun (C f.toNoun r.toNoun)) ana)) register_fast.battery
      = some (C (flag p.1) p.2.toNoun)

/-- **THE TOP WITH (P-RF) VISIBLE**: `fullTopC` where the link of `+ska-poke` is given under the link of
`+register-fast`, as track ANA proves it. -/
theorem fullTopR (hRF : RegisterFastL) (hS : RegisterFastL → SkaPokeL) (hM : MonoL) (hN : NaryL) (hO : OptL)
    (hF : FastL) : Ska.Full :=
  fullTopC (hS hRF) hM hN hO hF

end Formalization.Link.Gate

#print axioms Formalization.Link.Gate.fullTopR
#print axioms Formalization.Link.Gate.link_in_dom_core
#print axioms Formalization.Link.Gate.hpm_of_links_core
#print axioms Formalization.Link.Gate.fullTopG
#print axioms Formalization.Link.Gate.fullTopC
