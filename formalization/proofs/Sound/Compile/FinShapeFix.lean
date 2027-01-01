import proofs.Sound.Compile.FinShapeBake
import proofs.Sound.Compile.FinShapeCong
import proofs.Total.PesNorm
import proofs.Total.DrvStatic
import proofs.Sound.Compile.FinShapeTop
import proofs.Sound.Compile.FinShapeSimDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-FIX) from (SHAPE-SIM): the final pass of a recursive SCC finds the shapes of the sweeps

NOT CONDITIONAL on a law of `+run-shape` any more: (SHAPE-SIM) is taken at the state the sweeps ended in from
`simAt_member` (`FinShapeSimDrv.lean`), under the statics of the table and of the SCC (`Total.TabOK`, `Total.Members`,
`Total.OrderOK`; the `map-local` the sweeps leave is strictly normal by `sweeps_stat`, `FinEnvStat.lean`).  The rest
of (NEED-FIX): (LOOP-FIX), (ENV-CONG) of `+run-shape`, (K-IDEM) of `proofs/Total/KeptIdem.lean` (through
`sweep_fixed`), and L3 (`shape_of_sum`).

`sureOfDone_of_stat`: (SURE-OF) of `+run` at the driver's final compiles (`SureOfDone T`, restated over `DrvAt`)
is a THEOREM: (SHAPE-SIM) at that compile and (SURE-OF) of `+run-shape`.

`FinFix` is the invariant of the final pass, and `finalOne_fixed` (`FinShapeTab.lean`) is its step.  What it says:
when the sweep loop ended in `x` and the final pass (with `keep`) returns, every straight it
made has the need that `map-local` held for its bell when the sweeps ended, and the pass left `map-local` and
`sure.cache` reading as they were.  So a member compiled early in the final pass read, for a member compiled
later, the need that member's straight then got: (NEED-TAB) at the members of a recursive SCC.

How: the environment of a compile of the final pass is the SAME environment as that of the state the sweeps
ended in (`envOf_ext`: `envOf` reads the tables through `get` only), so no congruence of the `+run` model is
needed here.  In it the final compile's shape is the shape of the `%must` sweep compile (`simAt_member`, `shape_of_sum`),
for which `member` stores the shape of `map-local` again: the kept collapse of the two under the lore of the bell,
then `+held-out` (`sweep_fixed`); the straight gets that shape (`memberDone_need`: `+to-straight` of the block, or
of the product of `+coerce-soft` at a pessimized shape), and `.sur` is kept as it was found (`keptSur` at `%done`
with `keep`).
-/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- `envOf` reads `map-local` and `sure.cache` through `get` only. -/
theorem envOf_ext {T : Tab} {scc : List Bell} {top ml ml' : Tbl NeedOrd} {c c' : Cache}
    (h1 : ∀ k, get ml k = get ml' k) (h2 : ∀ k, get c.sure k = get c'.sure k) (h3 : c.nary = c'.nary)
    (h4 : c.rets = c'.rets) : envOf T scc ml top c = envOf T scc ml' top c' := by
  have e1 : needOf T scc ml top c = needOf T scc ml' top c' := by
    funext b; unfold needOf; rw [h1 b, h3]
  have e2 : sureOf T c = sureOf T c' := by
    funext b; unfold sureOf; rw [h2 b]
  unfold envOf
  rw [e1, e2, h4]

theorem memberRes_needNew {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm less hel fre = some (r, st)) :
    r.needNew = needToOrd r.bak.1 := by
  unfold memberRes at h
  cases less with
  | void => cases h
  | mk cape k =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨nex, g1⟩, -, ⟨⟨nedF, laz, o⟩, g2⟩, -, bak, -, sur, -, rfl, -⟩ := h
    rfl

/-- **The need of the straight of a final compile that had a previous shape** is `+held-out` of the kept collapse
of its shape with the previous one under the lore of the bell, and `.sur` is `keptSur`. -/
theorem memberDone_need {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {hel fre : Cape}
    {keep : Bool} {was : Option NeedOrd} {p topB : NeedOrd} {out : MemOut TM} {cape : Cape} {dat : Noun}
    (hl : b.less = Sock.mk cape dat) (h : memberDone env snd b nm hel fre keep was (some p) topB = some out) :
    ∃ r st kp np, memberRes env snd nm b.less hel fre = some (r, st) ∧
      msgOrdKept r.needNew p ⟨cape, hel⟩ = some kp ∧ heldOut kp fre = some np ∧
      out.str.need = np ∧ out.sur = keptSur true keep was r.sur := by
  unfold memberDone at h
  rw [hl] at h ⊢
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, st⟩, hr, np, ⟨kp, hkp, hnp⟩, s, hf, rfl⟩ := h
  refine ⟨r, st, kp, np, hr, hkp, hnp, ?_, rfl⟩
  show s.need = np
  unfold finishS at hf
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨x1, -, g3, -, x3, -, hf⟩ := hf
  by_cases e : np = r.needNew
  · rw [ite_eq_left e] at hf
    simp only [Option.map_none, finPes] at hf
    have h1 : s.need = needToOrd r.bak.1 := Total.toStraightF_need hf
    rw [h1, e, memberRes_needNew hr]
  · rw [ite_eq_right e] at hf
    simp only [Option.map_some, finPes, Option.bind_eq_some_iff] at hf
    obtain ⟨⟨⟨nd, first⟩, g'⟩, hc, hs⟩ := hf
    have h1 : s.need = needToOrd nd := Total.toStraightF_need hs
    rw [h1]
    exact Total.coerceSoftM_shape hc

/-- The invariant of the final pass against the state `(ml0, c0)` the sweeps ended in. -/
def FinFix (ml0 : Tbl NeedOrd) (c0 : Cache) (x : FinSt) : Prop :=
  (∀ k, get x.1 k = get ml0 k) ∧ (∀ k, get x.2.2.1.sure k = get c0.sure k) ∧
  (x.2.2.1.nary = c0.nary ∧ x.2.2.1.rets = c0.rets) ∧
  ∀ b s, get x.2.1 b = some s → get ml0 b = some s.need

/-- `callsOf` of (ENV-CONG) is `callB` of `proofs/Total`, so the premise `hcov` of `sweep_fixed` and `finalOne_fixed` is
in the words of its (CALLS-COVER). -/
theorem callsOf_eq : ∀ nm : Nomm, callsOf nm = Total.callB nm := by
  intro nm
  induction nm with
  | n2 p q o ihp ihq =>
    cases o with
    | none => simp only [callsOf, Total.callB, ihp, ihq]
    | some x => obtain ⟨b, y⟩ := x; simp only [callsOf, Total.callB, ihp, ihq]
  | _ => simp only [callsOf, Total.callB, *]

/-- **(SURE-OF) of `+run` at the driver's final compiles is a theorem**: `SureOfDone T` (restated over `DrvAt`,
`FinEnvRead.lean`) from (SHAPE-SIM) at the compile (`simAt_member`: the `%must` sweep compile returns there with
the same way-sum, so with the same `+sure-of`, `sur_of_sum`) and (SURE-OF) of `+run-shape`. -/
theorem sureOfDone_of_stat {T : Tab} (hT : HotOK T) (htb : Total.TabOK T) (hsw : SureOfSweep (gul := gul) T) :
    SureOfDone (gul := gul) T := by
  intro scc ml c b nm mi r st hinl hst hrd hen hsr hd hmi hm
  obtain ⟨order, c0, hmb, hoo, hb, hml, hc, hR⟩ := hd
  obtain ⟨rs, hrs, hw⟩ := simAt_member hT htb hmb hoo hb hml hc hR hst hinl hm
  have e := sur_of_sum hrs hm hw
  rw [← e]
  exact hsw scc ml [] c b nm mi true rs hinl hst hrd hen hsr hmi hrs

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms
