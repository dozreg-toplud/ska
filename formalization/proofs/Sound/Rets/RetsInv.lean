import proofs.Sound.Rets.RetsDom

/-!
# What the invariant of the state says of `rets.cache`

`RetsInv`, on the list of entries of `rets.cache` and the keys of `nary.cache`:

* `good`: `RetsGood` (a key has code, an SCC is in the table wholly or not at all, the callees of a key are keys,
  every entry is what the loop of `+rets-scc` gives on the table itself);
* `sound`: every entry is true of the products of its bell (P1);
* `nary`: **every key of `nary.cache` is a key of `rets.cache`**.  `+compile-scc-in` runs `+rets-scc` before it
  compiles a member, and `nary.cache` gets the members in the final pass behind it; `+poke` deletes the same
  stale bells from both at `%jets`, and empties both under one test at `%fast`.

It holds of the empty table, and `+rets-scc` on an SCC keeps it with the members of the SCC allowed into
`nary.cache` (`retsScc_inv`).  The clause goes into the invariant of the instance (`InvX`,
`proofs/Total/InstanceXRet.lean`) with the tables read off the state.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **The invariant of `rets.cache`**, with `nary` the keys of `nary.cache`. -/
structure RetsInv (lib : Lib) (inl : Bell → Option Nomm) (hot : Bell → Bool) (D : Bell → Prop)
    (kids S : Bell → List Bell) (nary : Bell → Prop) (r : RTbl) : Prop where
  good : RetsGood inl hot D kids S r
  sound : RetsAllSound lib (rget r)
  nary : ∀ b, nary b → RetsHas r b

section

variable {lib : Lib} {code : Bell → Option Nomm}
variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids : Bell → List Bell} {S : Bell → List Bell}
variable {D : Bell → Prop} {rk : Bell → Nat} {nary : Bell → Prop}

/-- The empty table, with an empty `nary.cache`: the start, and the state behind a `%fast` that changed
`call.cole`. -/
theorem retsInv_nil (hn : ∀ b, ¬ nary b) : RetsInv lib inl hot D kids S nary [] :=
  ⟨retsGood_nil inl hot D kids S, fun b r h => by simp [rget] at h, fun b hb => absurd hb (hn b)⟩

/-- Fewer keys of `nary.cache` keep it. -/
theorem RetsInv.mono {nary' : Bell → Prop} {r : RTbl} (h : RetsInv lib inl hot D kids S nary r)
    (hsub : ∀ b, nary' b → nary b) : RetsInv lib inl hot D kids S nary' r :=
  ⟨h.good, h.sound, fun b hb => h.nary b (hsub b hb)⟩

/-- `RetsGood` reads the table only through `rget`: a table with the same reads is good too (the list of the
entries of a map of the state, behind a write into the map). -/
theorem RetsGood.of_rget {r r' : RTbl} (h : RetsGood inl hot D kids S r) (e : ∀ b, rget r' b = rget r b) :
    RetsGood inl hot D kids S r' := by
  have e' : rget r' = rget r := funext e
  have hh : ∀ b, RetsHas r' b ↔ RetsHas r b := fun b => by unfold RetsHas; rw [e b]
  exact ⟨fun b hb => h.dom b ((hh b).mp hb),
    fun b hb m hm => (hh m).mpr (h.whole b ((hh b).mp hb) m hm),
    fun b hb c hc => (hh c).mpr (h.closed b ((hh b).mp hb) c hc),
    fun b v hv => by rw [e'] ; exact h.fixed b v (by rw [← e b]; exact hv)⟩

/-- The invariant of `rets.cache` reads the table only through `rget`. -/
theorem RetsInv.of_rget {r r' : RTbl} (h : RetsInv lib inl hot D kids S nary r) (e : ∀ b, rget r' b = rget r b) :
    RetsInv lib inl hot D kids S nary r' := by
  have e' : rget r' = rget r := funext e
  refine ⟨h.good.of_rget e, ?_, fun b hb => ?_⟩
  · rw [e']
    exact h.sound
  · have := h.nary b hb
    unfold RetsHas at this ⊢
    rw [e b]
    exact this

/-- **`+rets-scc` keeps the invariant of `rets.cache`**, every entry it found, and behind it the members of the
SCC may enter `nary.cache`. -/
theorem retsScc_inv (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hc : CodeOK lib code) (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {fuel : Nat} {scc : List Bell} {r r' : RTbl} (hcl : ∀ m, m ∈ scc → D m ∧ S m = scc)
    (h : RetsInv lib inl hot D kids S nary r) (hr : retsScc inl hot kids S fuel scc r = some r') :
    RetsInv lib inl hot D kids S (fun b => nary b ∨ b ∈ scc) r' ∧ RetsExt r r' := by
  have hst := retsScc_spec hK hsub fuel scc r r' hcl h.good hr
  refine ⟨⟨hst.good, retsScc_sound hc hinl fuel scc r r' h.sound hr, fun b hb => ?_⟩, hst.ext⟩
  rcases hb with hb | hb
  · exact hst.ext.has (h.nary b hb)
  · exact hst.mem b hb

end

end SkaModel
end Formalization
