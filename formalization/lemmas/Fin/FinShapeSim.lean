import lemmas.Fin.FinShapeMean

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SHAPE-SIM) is a theorem (track FIN, run thirteen)

The law of the walk holds at EVERY nomm on the environments of the driver (`walkAt_env`): the two cases where a
soft entry is born (`walk_n2_dir`, `walk_mean`) take equations between the environment of `+run` (`envOf`) and
the environment of `+run-shape` (`senvOf`), which hold by the definitions, and "a normal need of the table is a
piece", which is the driver's invariant (`stOK_need`: no `%lax` in a need of the table, under `HotOK T` and
`StOK`).

* `walkAt_env`: `WalkAt (senvOf ..) (envOf ..) (sndOf T.code) nm` for every nomm, from `HotOK T` and `StOK`;
* `simAt`: (SHAPE-SIM) at ONE compile: where the final compile returns and (S-STATIC) `Total.ShOK` holds of its
  nomm in its environment, the `%must` sweep compile returns and its `laze` has the way-sum of the lazy need of
  the final compile.  No hypothesis on `+run-shape` or `+run` is left.

(S-STATIC) is the totality track's premise, the sweep compile does not return without it; `simAt_member`
(`FinShapeSimDrv.lean`) gives it at the final compiles of the driver.  The statement `SimSum T` over every state
under `StOK`, and `simSum`, are deleted (run fourteen): at the empty state (S-STATIC) fails for every table with a
direct call.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- A normal shape with no `%lax` is a piece. -/
theorem pc_of_norm : ∀ {n : NeedOrd}, NormO n → ordNoLax n = true → Pc n
  | NeedOrd.none, _, _ => trivial
  | NeedOrd.this, _, _ => trivial
  | NeedOrd.pair p q, h, hl => by
    have hl' : (ordNoLax p && ordNoLax q) = true := hl
    rw [Bool.and_eq_true] at hl'
    exact ⟨h.1, pc_of_norm h.2.1 hl'.1, pc_of_norm h.2.2 hl'.2⟩
  | NeedOrd.both p q, h, hl => by
    have hl' : (ordNoLax p && ordNoLax q) = true := hl
    rw [Bool.and_eq_true] at hl'
    exact ⟨pc_of_norm h.1 hl'.1, pc_of_norm h.2 hl'.2⟩
  | NeedOrd.lax _ _, _, hl => by cases hl

/-- **The test `sof` of `+run` is the test of `+run-shape`** on the environments of the driver, where the latter
returns. -/
theorem envOf_sof {T : Tab} {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache} (sup : Option Nomm) (p q : Nomm)
    (b : Bell) (k : Option Noun) (ned : NeedOrd) (r : Bool)
    (h : softTest (senvOf T scc ml [] c) p q b k ned
      (if (senvOf T scc ml [] c).jet b then NeedOrd.none else (senvOf T scc ml [] c).sure b) sup = some r) :
    (envOf T scc ml [] c).sof (made p sup) p q b ned = r := by
  unfold softTest at h
  show (!(sndOf T.code (made p sup) ned) &&
    (orB (needSoft ned (sureOf T c b) b.less) (orB (hinted T.flag p) (hinted T.flag q))).getD true) = r
  unfold sndOf
  have hs : soundS (senvOf T scc ml [] c) (made p sup) ned = soundFar T.code 3 (made p sup) ned := rfl
  rw [hs] at h
  cases hsf : soundFar T.code 3 (made p sup) ned with
  | none => rw [hsf] at h; cases h
  | some s =>
    rw [hsf] at h
    cases s with
    | true =>
      have h' : some false = some r := h
      cases h'
      rfl
    | false =>
      have h' : orB (needSoft ned (sureOf T c b) b.less) (orB (hinted T.flag p) (hinted T.flag q)) = some r := h
      rw [h']
      rfl

/-- **The law of the walk at every nomm, on the environments of the driver.** -/
theorem walkAt_env {T : Tab} (hT : HotOK T) {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache}
    (hst : StOK scc ml [] c) (nm : Nomm) :
    WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) nm :=
  have hsn : ∀ nom ned bb, soundS (senvOf T scc ml [] c) nom ned = some bb → sndOf T.code nom ned = bb :=
    fun nom ned bb h => by
      show (soundFar T.code 3 nom ned).getD false = bb
      rw [show soundFar T.code 3 nom ned = some bb from h]
      rfl
  have hpu : ∀ b pu, (senvOf T scc ml [] c).pure b = some pu → (envOf T scc ml [] c).pure b = pu :=
    fun b pu h => by
      show (T.flag b).getD false = pu
      rw [show T.flag b = some pu from h]
      rfl
  have hko : ∀ b kon, (senvOf T scc ml [] c).konst b = some kon → ((envOf T scc ml [] c).konst b).isSome = kon :=
    fun b kon h => by
      have h' : (konstOf T b).map Option.isSome = some kon := h
      show ((konstOf T b).getD Option.none).isSome = kon
      cases hv : konstOf T b with
      | none => rw [hv] at h'; cases h'
      | some v => rw [hv] at h'; exact Option.some.inj h'
  have hpc : ∀ b n, (senvOf T scc ml [] c).need b = some n → NormO n → Pc n :=
    fun b n h hn => pc_of_norm hn (stOK_need hT hst b n h).1
  walkAt_all rfl hsn
    (fun p q b k ihp ihq => walk_n2_dir rfl hpu (fun _ => rfl) hpc envOf_sof ihp ihq)
    (fun p b q body k ihp ihq => walk_mean hsn hko (fun _ => rfl) hpc ihp ihq) nm

/-- **(SHAPE-SIM) at one compile.**  In the environment of a final compile that returns, under the invariant of
its state and (S-STATIC) of its nomm, the `%must` sweep compile returns and its `laze` has the way-sum of the
lazy need of the final compile. -/
theorem simAt {T : Tab} (hT : HotOK T) {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache} {b : Bell} {nm : Nomm}
    {r : MemRes LS} {st : GenSf TM} (hst : StOK scc ml [] c) (hs : Total.ShOK (senvOf T scc ml [] c) nm)
    (hm : memberRes (envOf T scc ml [] c) (sndOf T.code) nm b.less = some (r, st)) :
    ∃ rs, sweepRes (senvOf T scc ml [] c) true nm b.less = some rs ∧ WaySum rs.l r.laz :=
  simAt_of_walk hs (walkAt_env hT hst nm) hm

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms walkAt_env
open Formalization.SkaModel.RunSpec.Drv in
#print axioms simAt
