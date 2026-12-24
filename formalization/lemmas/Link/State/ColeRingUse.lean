import lemmas.Link.State.ColeRing
import lemmas.Fin.FinEnvDef
import lemmas.Total.InstanceX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `ColeRing` in the forms its users read (track RING, run one, 2026-12-24)

`ColeRing cole` (`ColeRing.lean`) says that every value of `call.cole` is the noun of its ring.  The links read
the table in three places; each form below is `ColeRing` itself after unfolding (every proof is the hypothesis).
A light file: it imports the model only (`ColeRing.lean`, `Drv.envOf`, `Total.tabX`), not the gate.

* **`ColeRing.h_ring`**: the premise `h_ring` of the generated row of `+coerce-soft`
  (`Gen.CoerceSoft.«s6/comp/$/coerce-soft».l2`, `lemmas/Link/Gen/CoerceSoft/L2.lean`) at `callm := cole`, for the
  bell `b`: `∀ u, Treap.get cole b = some u → (ringOfNoun u).toNoun = u`.
* **`EnvRing ring`**: every value of the function `ring : Bell → Option Noun` is the noun of its ring.  This is the
  form the walk of `+run` reads: `callOpR` / `jumpOpR` (`lemmas/Run/Model/Ska/CompRingCall.lean`) write
  `ringOfNoun u` into `%caf` / `%csf` / `%jmf` / `%jsf` at `rin = some u` with `rin := env.ring b`, and `+soft-new`
  stores `env.ring b` as the `rin` of a soft call (`callLS`, `keyBlockS`), where the Nock copies the noun `u`.
* **`ColeRing.envRing`**: `EnvRing (fun b => Treap.get cole b)`; **`ColeRing.tabX`**: `EnvRing` of the field `cole`
  of the table of the instance `Total.tabX .. j ..`; **`ColeRing.envOf`**: `EnvRing` of the field `ring` of the
  environment `Drv.envOf (Total.tabX .. j ..) ..` of `member`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.RunSpec

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The premise `h_ring` of the row of `+coerce-soft`**, at `callm := cole` and the bell `b`. -/
theorem ColeRing.h_ring {cole : M Bell Noun} (h : ColeRing cole) (b : Bell) :
    ∀ u : Noun, Treap.get cole b = some u → (ringOfNoun u).toNoun = u := h b

/-- **Every value of a function of rings is the noun of its ring** (the `ring` of a `CallEnv`, the `cole` of a
`Drv.Tab`). -/
def EnvRing (ring : Bell → Option Noun) : Prop :=
  ∀ (b : Bell) (u : Noun), ring b = some u → (ringOfNoun u).toNoun = u

/-- `ColeRing` is `EnvRing` of the lookup. -/
theorem ColeRing.envRing {cole : M Bell Noun} (h : ColeRing cole) : EnvRing (fun b => Treap.get cole b) := h

/-- **The rings of the table of the instance are rings.** -/
theorem ColeRing.tabX {fS : SccFuel M} {L : LongB M} {j : JX M R} (h : ColeRing j.cole)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    EnvRing (tabX fS L j sccs scc inl).cole := h

/-- **The rings of the environment of `member` at the instance are rings**: `env.ring` is `T.cole`. -/
theorem ColeRing.envOf {fS : SccFuel M} {L : LongB M} {j : JX M R} (h : ColeRing j.cole)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) (sc : List Bell)
    (ml top : Drv.Tbl NeedOrd) (c : Drv.Cache) :
    EnvRing (Drv.envOf (Total.tabX fS L j sccs scc inl) sc ml top c).ring := h

/-- `EnvRing` at a bell with a ring: the equation that `callOpR` / `jumpOpR` and `softEmit` need. -/
theorem EnvRing.at {ring : Bell → Option Noun} (h : EnvRing ring) {b : Bell} {u : Noun} (hb : ring b = some u) :
    (ringOfNoun u).toNoun = u := h b u hb

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.ColeRing.h_ring
#print axioms Formalization.SkaModel.Total.ColeRing.tabX
#print axioms Formalization.SkaModel.Total.ColeRing.envOf
