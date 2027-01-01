import proofs.Sound.Compile.FinShapeMean
import proofs.Total.CalledMine

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SHAPE-SIM) is a theorem

The law of the walk holds at EVERY nomm on the environments of the driver (`walkAt_env`): the two cases where a
soft entry is born (`walk_n2_dir`, `walk_mean`) take equations between the environment of `+run` (`envOf`) and
the environment of `+run-shape` (`senvOf`), which hold by the definitions, and "a normal need of the table is a
piece", which is the driver's invariant (`stOK_need`: no `%lax` in a need of the table, under `HotOK T` and
`StOK`).

* `walkAt_env`: `WalkAt (senvOf ..) (envOf ..) (sndOf T.code) nm` for every nomm, from `HotOK T` and `StOK`;
* `simAt`: (SHAPE-SIM) at ONE compile: where the final compile returns and (S-STATIC) `Total.ShOK` holds of its
  nomm in its environment, the `%must` sweep compile returns and its `laze` has the way-sum of the lazy need of
  the final compile.  No hypothesis on `+run-shape` or `+run` is left.

(S-STATIC) is the premise, the sweep compile does not return without it; `simAt_member` (`FinShapeSimDrv.lean`) gives
it at the final compiles of the driver.  It cannot be dropped for a statement over every state under `StOK`: at the empty state (S-STATIC) fails for
every table with a direct call.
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
theorem envOf_sof {T : Tab} {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache} (p q : Nomm)
    (b : Bell) (k : Option Noun) (a : Sock) (ned : NeedOrd) (r : Bool)
    (h : softTest (senvOf T scc ml [] c) p q b k a ned
      (if (senvOf T scc ml [] c).jet b then NeedOrd.none else (senvOf T scc ml [] c).sure b) = some r) :
    (envOf T scc ml [] c).sof a p q b ned = r := by
  unfold softTest at h
  show (!(cellSound a ned) &&
    (orB (needSoft ned (sureOf T c b) b.less) (orB (hinted T.flag p) (hinted T.flag q))).getD true) = r
  cases hsf : cellSound a ned with
  | true =>
    rw [hsf] at h
    have h' : some false = some r := h
    cases h'
    rfl
  | false =>
    rw [hsf] at h
    have h' : orB (needSoft ned (sureOf T c b) b.less) (orB (hinted T.flag p) (hinted T.flag q)) = some r := h
    rw [h']
    rfl

/-- **The law of the walk at every nomm, on the environments of the driver** with the shape `mi` of the
member on both sides (`withMine`, as the driver sets it). -/
theorem walkAt_env {T : Tab} (hT : HotOK T) {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache}
    (hst : StOK scc ml [] c) (mi : Rets) (nm : Nomm) :
    WalkAt ((senvOf T scc ml [] c).withMine mi) ((envOf T scc ml [] c).withMine mi) (sndOf T.code) nm :=
  have hsn : ∀ nom ned bb, soundS ((senvOf T scc ml [] c).withMine mi) nom ned = some bb → sndOf T.code nom ned = bb :=
    fun nom ned bb h => by
      show (soundFar T.code 3 nom ned).getD false = bb
      rw [show soundFar T.code 3 nom ned = some bb from h]
      rfl
  have hpu : ∀ b pu, ((senvOf T scc ml [] c).withMine mi).pure b = some pu → ((envOf T scc ml [] c).withMine mi).pure b = pu :=
    fun b pu h => by
      show (T.flag b).getD false = pu
      rw [show T.flag b = some pu from h]
      rfl
  have hko : ∀ b kon, ((senvOf T scc ml [] c).withMine mi).konst b = some kon → (((envOf T scc ml [] c).withMine mi).konst b).isSome = kon :=
    fun b kon h => by
      have h' : (konstOf T b).map Option.isSome = some kon := h
      show ((konstOf T b).getD Option.none).isSome = kon
      cases hv : konstOf T b with
      | none => rw [hv] at h'; cases h'
      | some v => rw [hv] at h'; exact Option.some.inj h'
  have hpc : ∀ b n, ((senvOf T scc ml [] c).withMine mi).need b = some n → NormO n → Pc n :=
    fun b n h hn => pc_of_norm hn (stOK_need hT hst b n h).1
  walkAt_all rfl rfl rfl hsn
    (fun p q b k ka ihp ihq => walk_n2_dir rfl rfl hpu (fun _ => rfl) hpc
      (fun p q b k a ned r h => envOf_sof (T := T) (scc := scc) (ml := ml) (c := c) p q b k a ned r h) ihp ihq)
    (fun p b q body k ihp ihq => walk_mean rfl hsn hko (fun _ => rfl) hpc ihp ihq) nm

/-- **(SHAPE-SIM) at one compile.**  In the environment of a final compile that returns, under the invariant of
its state and (S-STATIC) of its nomm, the `%must` sweep compile returns and its `laze` has the way-sum of the
lazy need of the final compile.  Both compiles run with the shape `mi` of the member (`withMine`). -/
theorem simAt {T : Tab} (hT : HotOK T) {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache} {b : Bell} {nm : Nomm}
    {r : MemRes LS} {st : GenSf TM} {mi : Rets} (hst : StOK scc ml [] c) (hs : Total.ShOK (senvOf T scc ml [] c) nm)
    (hm : memberRes ((envOf T scc ml [] c).withMine mi) (sndOf T.code) nm b.less hel fre = some (r, st)) :
    ∃ rs, sweepRes ((senvOf T scc ml [] c).withMine mi) true nm b.less hel fre = some rs ∧ WaySum rs.l r.laz :=
  simAt_of_walk ((Total.shOK_withMine _ mi nm).2 hs) (walkAt_env hT hst mi nm) hm

end Drv
end Formalization.SkaModel.RunSpec
