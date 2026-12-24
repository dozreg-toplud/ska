import lemmas.Top.GapTopP
import lemmas.Link.Gen.Entry.Links
import lemmas.Compiler.PokeFrame

/-!
# The last step of the pill link: `hpm` from the link of `+poke` (track ST, run two, 2026-12-23)

`Top.fullTopP` (`lemmas/Top/GapTopP.lean`) owes `hpm` (`Assembly.PokeModel`), whose last part is the pill link at
the cores of an invariant (`PokeModelAt`): at every core `cr` with `CorIn` that `bridge.dec` reads as a state with
the invariant, the Nock of the pill's `+poke` is the model's poke through the bridge: an EQUALITY of options on
`%full` and `%fast`, ONE-WAY on `%dire` (where the model returns, the Nock returns that; run three).  This file
derives that part.

**`pokeArm`**: the model function that the link of the arm `s2/poke` names: `+validate-ovum` (`ovumOf?`: the raw
sample `ovo=*` read as an ovum where the mold accepts it), then the model's poke (`pokeP`, whose three branches
`%full`, `%dire`, `%fast` follow the Hoon's), with `pend.jets` after the poke beside the new state (`Jug.pendNext`:
per branch what the Hoon writes).  Product: `[prod state pend]`.

**`PokeLink`**: the statement of the link of `s2/poke`, written BY HAND in the shape of `tools/linkgen/l2gen.py`
for a pure arm with a partial model (`∀ r, model .. = some r → ∀ gul tr, minkR lib gul tr (C fol (C sample ctx))
fol = some (Tone.zero ..)`, under `hctx : den st poke_ctxK ctx`), on the layer one of table `Entry` (`fol0`,
`«s2/poke/$».row`).  The script refuses `poke` today at the gate header: the product `[prod _..poke]` has no mold
(`_..poke` is the core itself), and it has no form for a state that is a typed binder at an axis of the context.
What is written by hand beyond the script's text: the state as the binders `s pend` with `hst : slot? 14 ctx =
some (stNoun s pend)` (the `hb` form of `s5/remove-empty-middle/$/^2/rewrite-jump/$`, `spec-k1.txt`), and the
product `C r.1.toNoun ctx'` with `ctx'` the context with the new state at axis 14.  The link is ONE-WAY, as every
generated link is.

**`PokeDom`**: on `%full` and `%fast` `PokeModelAt` is an EQUALITY of options, and a one-way link gives it only
where the model returns.  A domain `Dom st ov` with (1) `total`: in the domain, at the invariant, the model
returns; (2) `refuse`: outside it the model is `none`; (3) `crash`: outside it, on an ovum from outside (`Outer`),
the Nock of `+poke` does not return.  Nothing is asked of the Nock on a `%dire` outside the domain.

**`hpm_of_links`**: `PokeLink → PokeDom → PokeModelAt (pkTop bridge a0P ..) (invTop bridge a0P ..)` (`link_in_dom`,
`pk_out_dom`).

The parts of a `PokeDom` that are theorems here: `pokeP_full_atom` (the model at an atom formula: F1) and
`pokeP_full_some` (the model at a cell formula returns: `fullAnswersJ`).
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
local instance libAtP' : LibAt libP := ⟨⟩

/-! ## `+validate-ovum` -/

/-- A flag read off a noun. -/
def flagOf? : Noun → Option Bool
  | Noun.atom 0 => some true
  | Noun.atom 1 => some false
  | _ => none

/-- **`+validate-ovum`** (Hoon 9877) on the three issued kinds: the ovum that a noun is, where the mold accepts it.
`%full`: the formula is a cell (`fol=^`).  `%dire`: `+validate-bell` (`Bell.ofNoun?`: a sock that is a cell with a
cape, a cell formula) and a flag.  `%fast`: a flag; the list `p` is validated by the model's `%fast` branch
(`Total.fastRoll`).  `%jets` (not issued) and every other noun: `none`. -/
def ovumOf? : Noun → Option Ovum
  | Noun.cell (Noun.atom t) (Noun.cell x y) =>
    if t = Tag.full then
      match y with
      | Noun.cell a b => some (Ovum.full x (Noun.cell a b))
      | Noun.atom _ => none
    else if t = Tag.dire then (Bell.ofNoun? x).bind fun b => (flagOf? y).map fun m => Ovum.dire b m
    else if t = Tag.fast then (flagOf? x).map fun r => Ovum.fast r y
    else none
  | _ => none

/-- **What `+validate-ovum` accepts**, on the model's ova. -/
def Accepted : Ovum → Prop
  | Ovum.full _ f => ∃ a b, f = Noun.cell a b
  | Ovum.dire b _ => ∃ c d f g, b = ⟨Sock.mk c d, Noun.cell f g⟩
  | Ovum.fast _ _ => True
  | Ovum.jets _ => False

theorem flagOf?_flag (b : Bool) : flagOf? (flag b) = some b := by cases b <;> rfl

/-- An accepted ovum is read back. -/
theorem ovumOf?_acc : ∀ {ov : Ovum}, Accepted ov → ovumOf? ov.toNoun = some ov
  | Ovum.full s f, h => by
    obtain ⟨a, b, rfl⟩ := h
    simp [Ovum.toNoun, ovumOf?, C, A]
  | Ovum.dire b m, h => by
    obtain ⟨c, d, f, g, rfl⟩ := h
    have e := Bell.ofNoun?_toNoun c d f g
    simp only [Ovum.toNoun, C, A] at e ⊢
    simp [ovumOf?, Tag.full, Tag.dire, e, flagOf?_flag, C]
  | Ovum.fast r p, _ => by
    cases r <;> simp [Ovum.toNoun, ovumOf?, Tag.full, Tag.dire, Tag.fast, flag, flagOf?, C, A]
  | Ovum.jets p, h => by cases h

/-! ## The model function of the arm `s2/poke` -/

/-- **The invariant of the top on states**, at the data of the pill (`invTop bridge a0P .. = InvFr bridge InvP`). -/
def InvP : SX → Prop := fun st => InvGL (M := FinMap) (H := Unit) libP pokeP st ∧ StaticX st

theorem invTop_eq : invTop bridge a0P softSpotP foldP frozenP = InvFr bridge InvP := rfl

theorem pkTop_eq : pkTop bridge a0P softSpotP foldP frozenP = pkFr bridge pokeP := rfl

/-- **`+poke` on the encoded state** (the state of the model and the frame slot `pend.jets`), on the raw sample:
the product, the new state, the new `pend.jets`. -/
noncomputable def pokeArm (s : SX) (pend ovo : Noun) : Option (Prod TM × SX × Noun) :=
  (ovumOf? ovo).bind fun ov =>
    (pokeP s ov).map fun r => (r.1, r.2, pendNext pend s.jets.reg.core r.2.jets.reg.core ov r.1)

theorem pokeArm_acc {s : SX} {pend : Noun} {ov : Ovum} (h : Accepted ov) :
    pokeArm s pend ov.toNoun =
      (pokeP s ov).map fun r => (r.1, r.2, pendNext pend s.jets.reg.core r.2.jets.reg.core ov r.1) := by
  unfold pokeArm
  rw [ovumOf?_acc h]
  rfl

/-! ## The statement of the link of `s2/poke`, in the script's shape -/

/-- What the bell of `s2/poke/$` knows of the context of its gate (the script's `poke_ctxK`). -/
abbrev poke_ctxK : K := K.slotP Gen.Entry.st [true, true] Gen.Entry.«s2/poke/$».row.k

/-- **THE LINK OF `+poke`** (arm `s2/poke`, table `Entry`), one-way, in the shape of `l2gen.py`: on the gate with
the sample `ovo` in a context that fits the bell and holds the encoded state at axis 14, where `pokeArm` returns,
the Nock of the pill returns `[prod ..poke]`, the core with the new state at axis 14. -/
def PokeLink : Prop :=
  ∀ (lib : Lib) {ctx : Noun} (hctx : den Gen.Entry.st poke_ctxK ctx) (s : SX) (pend ovo : Noun)
    (hst : slot? 14 ctx = some (stNoun s pend)) (hpend : JugOK pend) (hok : OkX s) (hI : InvP s),
    ∀ r, pokeArm s pend ovo = some r →
    ∀ (gul : Noun) (tr : Trace) (ctx' : Noun), edit? 14 (stNoun r.2.1 r.2.2) ctx = some ctx' →
      minkR lib gul tr (C Gen.Entry.fol0 (C ovo ctx)) Gen.Entry.fol0 = some (Tone.zero (C r.1.toNoun ctx'))

/-! ## The domain -/

/-- **A domain of the poke**: where the model returns, and outside which neither the model nor the Nock does. -/
structure PokeDom where
  /-- The domain, on a state and an ovum. -/
  Dom : SX → Ovum → Prop
  /-- In the domain, at the invariant, the ovum is one that `+validate-ovum` accepts. -/
  acc : ∀ st ov, InvP st → OkX st → Dom st ov → Accepted ov
  /-- (1) TOTALITY ON THE DOMAIN: at the invariant the model returns. -/
  total : ∀ st ov, InvP st → OkX st → Ska.Issued ov.toNoun → Dom st ov → ∃ r, pokeP st ov = some r
  /-- (2) OUTSIDE THE DOMAIN the model is `none` .. -/
  refuse : ∀ st ov, InvP st → OkX st → Ska.Issued ov.toNoun → ¬ Dom st ov → pokeP st ov = none
  /-- .. and, on an ovum from outside (`%full`, `%fast`), the Nock of the pill's `+poke` does not return.
  (Nothing is asked on a `%dire`: the link is one-way there.) -/
  crash : ∀ cr st ov, CorIn cr → bridge.dec cr = some st → InvP st → Ska.Outer ov.toNoun → ¬ Dom st ov →
    pokeN cr ov.toNoun = none

/-! ## The Nock of the poke is the gate of table `Entry` -/

/-- **A poke of a core with the pill's battery is the run of the gate's battery** on `[battery ovo core]`. -/
theorem pokeN_gate {cr : Noun} (hb : slot? 2 cr = slot? 2 cor) (ovo : Noun) :
    pokeN cr ovo = nock (C ipokeBat (C ovo cr)) ipokeBat := by
  have h23 : slot? Ska.axPoke cr = slot? Ska.axPoke cor := slot_under (by decide) hb 3 _ (by decide)
  unfold pokeN
  rw [h23, cor_ipoke]
  simp [nock_exec]

/-- The battery of the gate of the pill's `+poke` is the formula of row 0 of table `Entry`. -/
theorem ipokeBat_fol0 : ipokeBat = Gen.Entry.fol0 := by kernel_rfl

/-! ## The context of the gate fits the bell -/

/-- The head and the tail of a noun. -/
def hdN : Noun → Noun
  | Noun.cell h _ => h
  | Noun.atom _ => A 0

def tlN : Noun → Noun
  | Noun.cell _ t => t
  | Noun.atom _ => A 0

theorem den_cellH {st : Store} {a b : K} {y : Noun} (e : y = C (hdN y) (tlN y)) (ha : den st a (hdN y))
    (hb : den st b (tlN y)) : den st (K.cell a b) y := ⟨hdN y, tlN y, e, ha, hb⟩

theorem den_atomI {st : Store} {n : Nat} {y : Noun} (h : y = A n) : den st (K.atom n) y := h

/-- "This constant noun of the pill fits this knowledge": the knowledge is opened by its definitions, the noun
never (its head and tail are named by `hdN`, `tlN`); every equation is the kernel's, checked at the end of the
theorem. -/
syntax "den_fitH" : tactic
macro_rules
  | `(tactic| den_fitH) => `(tactic| first
      | exact trivial
      | exact den_lit (by kernel_rfl)
      | exact den_atomI (by kernel_rfl)
      | (refine den_cellH (by kernel_rfl) ?_ ?_ <;> den_fitH))

/-- What the bell of `s2/poke/$` knows of the context of its gate is `k93` of table `Entry`: the gate is
`[battery sample context]`. -/
theorem poke_ctxK_eq : poke_ctxK = Gen.Entry.k93 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- **Every core with the pill's batteries and library fits the bell of `s2/poke`**, whatever its state: the bell
knows nothing of axis 14. -/
theorem den_core (x : Noun) : den Gen.Entry.st poke_ctxK (C corB2 (C corB6 (C x corLib))) := by
  rw [poke_ctxK_eq]
  refine den_cellI ?_ (den_cellI ?_ (den_cellI trivial ?_))
  · den_fitH
  · den_fitH
  · den_fitH

/-- A core that the pill reaches by pokes and that reads as a state is the pill's core around the noun of the
state. -/
theorem core_of_reach {cr b2 b6 lib sn : Noun} (h : PokeReach cr) (e : cr = C b2 (C b6 (C sn lib))) :
    b2 = corB2 ∧ b6 = corB6 ∧ lib = corLib := by
  obtain ⟨h2, h6, h15⟩ := pokeReach_frame h
  subst e
  rw [cor_parts] at h2 h6 h15
  simp only [nock_exec] at h2 h6 h15
  simp_all

/-! ## The reduction -/

/-- **In the domain, the Nock of the pill's `+poke` is the model's poke through the bridge** (from the one-way link:
the model returns there). -/
theorem link_in_dom (hL : PokeLink) (D : PokeDom) {cr : Noun} (hc : CorIn cr) {st : SX}
    (hd : bridge.dec cr = some st) (hInv : InvP st) {ov : Ovum} (hiss : Ska.Issued ov.toNoun)
    (hD : D.Dom st ov) :
    pokeN cr ov.toNoun = (pkFr bridge pokeP cr ov).map fun r => C r.1.toNoun r.2 := by
  have hok : OkX st := bridge.dec_ok cr st hd
  · obtain ⟨r, hr⟩ := D.total st ov hInv hok hiss hD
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
    have hm := hL libP (den_core (stNoun st pend)) st pend ov.toNoun rfl hj hok hInv _ ha (A 0) []
      (coreNoun corB2 corB6 corLib r.2 (pendNext pend st.jets.reg.core r.2.jets.reg.core ov r.1)) rfl
    rw [pokeN_gate (by rw [cor_parts]; rfl), ipokeBat_fol0]
    exact nock_of_minkR hm

/-- Outside the domain the model's poke through the bridge is `none`. -/
theorem pk_out_dom (D : PokeDom) {cr : Noun} {st : SX} (hd : bridge.dec cr = some st) (hInv : InvP st)
    {ov : Ovum} (hiss : Ska.Issued ov.toNoun) (hD : ¬ D.Dom st ov) : pkFr bridge pokeP cr ov = none := by
  unfold pkFr
  rw [hd]
  simp only [Option.bind_some, D.refuse st ov hInv (bridge.dec_ok cr st hd) hiss hD, Option.map_none]

/-- **`hpm` FROM THE LINK OF `+poke`.**  The pill link at the bridge of track ST and the data of the pill, at the
cores that read as a state with the invariant of the top, from the one-way link of the arm `s2/poke` (in the
script's shape) and a domain of the poke: an equality on `%full` and `%fast` (in the domain by the link, outside
it both sides are `none`), one-way on `%dire` (the model returns only in the domain). -/
theorem hpm_of_links (hL : PokeLink) (D : PokeDom) :
    PokeModelAt (pkTop bridge a0P softSpotP foldP frozenP) (invTop bridge a0P softSpotP foldP frozenP) := by
  intro cr hc hI
  rw [invTop_eq] at hI
  obtain ⟨st, hd, hInv⟩ := hI
  rw [pkTop_eq]
  refine ⟨fun ov hout => ?_, fun b m r e => ?_⟩
  · have hiss := Ska.issued_of_outer hout
    by_cases hD : D.Dom st ov
    · exact link_in_dom hL D hc hd hInv hiss hD
    · rw [D.crash cr st ov hc hd hInv hout hD, pk_out_dom D hd hInv hiss hD]
      rfl
  · have hiss := iss_dire b m
    by_cases hD : D.Dom st (Ovum.dire b m)
    · rw [link_in_dom hL D hc hd hInv hiss hD, e]
      rfl
    · rw [pk_out_dom D hd hInv hiss hD] at e
      cases e

/-! ## The `%full` kind: the model's two halves are theorems -/

/-- **The model's `%full` poke at an atom formula does not return** (F1: `Total.scanArmX_atom`). -/
theorem pokeP_full_atom (st : SX) (s : Noun) (a : Nat) : pokeP st (Ovum.full s (Noun.atom a)) = none := rfl

/-- **The model's `%full` poke at a cell formula returns** from a state with the invariant (`fullAnswersJ`). -/
theorem pokeP_full_some (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) {st : SX} (hI : InvP st)
    (s f₁ f₂ : Noun) : ∃ r, pokeP st (Ovum.full s (C f₁ f₂)) = some r :=
  fullAnswersJ a0P (envTop_he softSpotP) (envTop_registerFast softSpotP)
    (softRetX_all (Total.walkPreN_of_rest hWN) sccFuelX libP) (Total.walkPre_of_rest hW) st s f₁ f₂ hI.1.1

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.hpm_of_links
#print axioms Formalization.SkaModel.Top.ovumOf?_acc
#print axioms Formalization.SkaModel.Top.den_core
#print axioms Formalization.SkaModel.Top.pokeN_gate
#print axioms Formalization.SkaModel.Top.hpm_of_links
#print axioms Formalization.SkaModel.Top.pokeP_full_atom
#print axioms Formalization.SkaModel.Top.pokeP_full_some
