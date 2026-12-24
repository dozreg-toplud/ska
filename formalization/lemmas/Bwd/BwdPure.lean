import lemmas.Bwd.BwdRet
import lemmas.Fin.FinEnvPure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part five: (PURE-T), a bell whose flag `pure` is `&` RETURNS: the statements (track BWD, 2026-12-22)

The compiled code emits no call of a callee whose flag `pure` is `&` when the goal needs nothing of the product
(`+run`, Hoon 3984 to 3994; `drop_core`, `RunS/RunDirect.lean`), and `+hinted` (8205) lets such a call be moved.
The forward laws take of the flag the PARTIAL promise `PureOK`: "whenever the reference of the callee returns, it
returns a product".  The converse (BWD) needs the TOTAL promise: the reference of the callee RETURNS, on every
subject that fits its bell.  This file has the statements:

* `PureBellT code b`: the bell returns a product on every subject that fits it, from every trace;
* `PureOKT env code`, `PureTabT T`: (PURE-T) of an environment and of a table, the total twins of `PureOK` and
  `PureTab`; `PureOKT.toPureOK`.

WHERE THE PROOF IS.  Run one proved (PURE-T) of the flag model here by its own induction over `+eval-finalized`
and the SCC loop (`efGo_term`, `sccLoop_soundT`, and `InvPT` over the pokes in `BwdPureInv.lean`).  Track FIN has
since proved more by the same walk: a nomm that `+eval-finalized` classes pure runs STATICALLY, one fuel for every
subject that fits, every trace and every gate (`efGo_static`, `InvPS`, `lemmas/Fin/FinPureStatic.lean`).  (PURE-T)
is its corollary (`PureBellN.ev`), stated at the tables of the pokes in `BwdEnvTab.lean` (`pureTabT_tabX`); the
induction of this track is deleted (run three). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.PokeF

/-- **A bell returns a product on every subject that fits it** (eventually in the fuel). -/
def PureBellT (code : Bell → Option Nomm) (b : Bell) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ t,
    ∃ v, SkaModel.Ev (fun m => nommF libT gul code m t x nb) (Tone.zero v)

/-- The total promise gives the partial one. -/
theorem PureBellT.toPure {code : Bell → Option Nomm} {b : Bell} (h : PureBellT (gul := gul) code b) : PureBell (gul := gul) code b := by
  intro nb hnb x hx m t r hr
  obtain ⟨v, hv⟩ := h nb hnb x hx t
  obtain ⟨m', hm'⟩ := hv.exists
  exact ⟨v, nommF_det code gul hr hm'⟩

theorem ev_tbind_z {F : Nat → Option Tone} {K : Noun → Nat → Option Tone} {a : Noun} {r : Tone}
    (hF : SkaModel.Ev F (Tone.zero a)) (hK : SkaModel.Ev (K a) r) : SkaModel.Ev (fun m => tbind (F m) (fun p => K p m)) r := by
  obtain ⟨m1, h1⟩ := hF
  obtain ⟨m2, h2⟩ := hK
  exact ⟨max m1 m2, fun m hm => by show tbind (F m) _ = _; rw [h1 m (by omega)]; exact h2 m (by omega)⟩

/-! ## (PURE-T) of a table -/

/-- **(PURE-T), the total twin of `PureOK`** (`RunS/RunDirect.lean`): a callee whose flag `pure` is set RETURNS
a product, on every subject that fits its bell and from every trace. -/
def PureOKT (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ b nb, (env.pure b = true ∨ env.cod b = some true) → code b = some nb → ∀ x, SkaModel.Fits b.less x →
    ∀ t, ∃ m v, nommF libT gul code m t x nb = some (Tone.zero v)

/-- (PURE-T) of a table: `PureOKT` of the driver's environment. -/
def PureTabT (T : Tab) (gul : Noun := A 0) : Prop := PureOKT (gul := gul) (envOf T [] [] [] ⟨[], []⟩) T.code

/-- The total promise gives the partial one. -/
theorem PureOKT.toPureOK {env : CallEnv} {code : Bell → Option Nomm} (h : PureOKT (gul := gul) env code) : PureOK (gul := gul) env code := by
  intro b nb hb hnb x hx m t r hr
  obtain ⟨m', v, hv⟩ := h b nb hb hnb x hx t
  exact ⟨v, nommF_det code gul hr hv⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms PureOKT.toPureOK
