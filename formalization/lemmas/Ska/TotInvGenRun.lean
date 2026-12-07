import lemmas.Ska.TotInvGen
import lemmas.Ska.RawInvCLKUStepsS

/-!
# `ParNodup` and `ParLt` through `+fork` and `+sect` (track O24)

`AB g` (`TotInvGen.lean`): every block's parameters are distinct and below `re`, that is
`ParNodup` and `ParLt` (`ab_iff`); executed after every sub-run of the 483 registered compiles
(`RawStRunCheck` mode `128`).  Here it is the invariant of `Trip` (`RawInvCAT.lean`; no frame):

* `trip_ab_of_bt`: a step whose blocks meet the per-block clause `PBR R` at every bound `R` (every
  emitter of `TotInvGen.lean` that makes no parameter) and that grows `re` keeps `AB`;
* `trip_ab_forkL`: `+fork` keeps `AB` from `GXL` of its tree at `re` (the joins' parameters are the
  registers of the tree's sure needs: distinct and below `re`) and `LL` (for `re` to grow);
* `trip_ab_sect`: `+sect` keeps `AB` with no premise (its join gets fresh parameters in front of
  its old ones, `sectThread_parNodup`).

These are the two steps of the soft run that make parameters from old registers; the others make
none, or one register of the tree or fresh (`+forl`).  Track O28: the bundle `kuStepsIS_ab` and
**`ab_runLCS2`**, `AB` through every run of `runLCS2` (`kurs_run` at `I = AB`); since track L1's
`+crash-need` with no hypothesis (`kurs_crashNeedS`, track O32).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A step that keeps the per-block clause at every bound and grows `re` keeps `AB`.** -/
theorem trip_ab_of_bt {α : Type} {m : CM Map α} (hb : ∀ R, BTrip id (PBR R) m) (hr : RB m) :
    Trip (Map := Map) id AB (fun _ _ => True) (fun _ => True) m (fun _ _ => True) :=
  ⟨fun g x g' A _ e => ⟨ab_of_le ((hb g.re).run g x g' A trivial e).1 (hr g x g' e).1, trivial, trivial⟩⟩

/-- **`+fork`** keeps `AB` from `GXL` of the tree at `re`. -/
theorem trip_ab_forkL {S : Type} [HoonSet S] (nex : NextL S) (rc : Nat) :
    Trip (Map := Map) id AB (fun _ _ => True) (fun g => GXL g.re nex.laz ∧ LL nex.laz g)
      (forkL nex rc) (fun _ _ => True) :=
  ⟨fun g x g' A ⟨hx, hl⟩ e =>
    ⟨ab_of_le ((bt_forkL (pbr_nil g.re) nex rc (kimLz_nodup_of_gxl hx)).run g x g' A trivial e).1
      (kur_forkL rc dAx_noD nex g x g' hl e).1, trivial, trivial⟩⟩

/-- **`+sect`** keeps `AB`. -/
theorem trip_ab_sect {S : Type} [HoonSet S] (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) :
    Trip (Map := Map) id AB (fun _ _ => True) (fun _ => True) (sect nex0 nex1 o0 o1 rb cb cw) (fun _ _ => True) := by
  have K : ∀ g0 g1 g2 : Comp.Gen Map, True → True → True := fun _ _ _ _ _ => trivial
  have E : ∀ b : Blob, b.par = [] →
      Trip (Map := Map) id AB (fun _ _ => True) (fun _ => True) (emit b) (fun _ _ => True) :=
    fun b hb => trip_ab_of_bt (fun R => BTrip.emit' (by rw [hb]; exact pbr_nil R _)) (rb_emit b)
  have T : ∀ o r, Trip (Map := Map) id AB (fun _ _ => True) (fun _ => True) (setTag o r) (fun _ _ => True) :=
    fun o r => trip_ab_of_bt (fun R => BTrip.blk fun g x g' e => by
      simp only [setTag, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      split <;> rfl) (rb_setTag o r)
  have G : Trip (Map := Map) id AB (fun _ _ => True) (fun _ => True) (get : CM Map (Comp.Gen Map))
      (fun _ _ => True) :=
    trip_ab_of_bt (fun R => BTrip.blk fun g x g' e => by rw [get_apply] at e; cases e; rfl) rb_get
  unfold sect
  split
  · exact Trip.fail
  · refine Trip.bind' K (E _ rfl) fun o0b => Trip.bind' K (E _ rfl) fun o1b => Trip.bind' K (T _ _) fun _ =>
      Trip.bind' K (T _ _) fun _ => Trip.bind' K G fun g => ?_
    dsimp only
    refine Trip.ite' _ ?_ (Trip.bind' K ⟨fun g x g' A _ e => ⟨sectThread_parNodup A e, trivial, trivial⟩⟩ fun _ => ?_)
    all_goals
      exact Trip.ite' _ Trip.fail (Trip.ite' _ Trip.fail (Trip.pure' (fun _ => trivial) fun _ _ => trivial))

/-! ## `AB` through every run of `runLCS2` (track O28)

`kurs_run` (`RawInvCLKURunCases.lean`) is proved once at every state invariant `I` from the bundle
`KUStepsIS S Map I`; here is the bundle at `AB` of the `Gen` part (the writes of the soft map keep the
`Gen` part). -/

/-- **A step of `CM` that makes no parameter keeps `AB`** (the field `neutral` of `KUStepsI` at
`AB`): its blocks meet `PBR` at the start's `re`, which only grows. -/
theorem neutral_ab {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} (hb : NP m)
    (h : ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo) : KeepI id AB P ri m :=
  fun g x g' p e A _ => ab_of_le ((hb (PBR g.re) (pbr_nil g.re)).run g x g' A trivial e).1 (h g x g' p e).1

/-- **The bundle at `AB`**: every step that makes no parameter keeps `AB` (`neutral_ab`); `+forl`'s
join has the parameter `[r]`, distinct and below `re` by `GXl`; `+fork` from `GXL` of its tree
(`trip_ab_forkL`); `+fork-sure`'s join has the sure need's registers, distinct and below `re` by
`GXl`; `+sect` (`trip_ab_sect`); the writes of the soft map keep the `Gen` part. -/
theorem kuStepsIS_ab {S : Type} [HoonSet S] : KUStepsIS S Map (fun s => AB s.g) where
  neutral := fun hb h => keepI_liftS (neutral_ab hb.np h)
  forl := fun _ r o => keepI_liftS (P := fun _ => True) fun g x g' _ e A gx =>
    ab_of_le ((bt_forl (pbr_nil g.re) r o fun _ => ⟨by simp, fun y hy => by
      rw [List.mem_singleton.mp hy]; exact (gxl_of_gxd gx).2 r (List.mem_singleton_self r)⟩).run g x g' A trivial e).1
      (rb_ofKur ((kuSteps (S := S)).forl r o) g x g' e).1
  ask := fun _ _ _ _ _ _ _ A _ => A
  new := fun _ _ _ _ _ A => A
  move := fun _ _ _ _ _ _ _ _ A => A
  pot := softPot_nil

/-- **`+fork`, `+fork-sure` and `+sect` keep `AB`** (split off `kuStepsIS_ab` by track G1c, `KUForkI`). -/
theorem kuForkI_ab {S : Type} [HoonSet S] : KUForkI S Map GenSf.g (fun m => liftS m) (fun s => AB s.g) where
  fork := fun nex rc => keepI_liftS (P := fun g => LL nex.laz g) fun g x g' hl e A gx =>
    ((trip_ab_forkL nex rc).run g x g' A ⟨gxl_of_gxd gx, hl⟩ e).1
  forkSure := fun sur o o0 o1 => keepI_liftS (P := fun _ => True) (m := forkSure sur o o0 o1) fun g x g' _ e A gx =>
    ab_of_le ((bt_forkSure (pbr_nil g.re) fun _ => gxl_of_gxd gx).run g x g' A trivial e).1
      (kus_forkSure sur o o0 o1 g x g' e).1
  sect := fun nex0 nex1 o0 o1 rb cb cw => keepI_liftS (P := fun _ => True) fun g x g' _ e A _ =>
    ((trip_ab_sect nex0 nex1 o0 o1 rb cb cw).run g x g' A trivial e).1

/-- **`ParNodup` and `ParLt` through every run of `runLCS2`** (`AB`, `ab_iff`): from a goal whose
tree's registers are distinct and below `re` (`GX`, kept by `gx_runLCS2`) and `LG`; no hypothesis
(since `+crash-need` of track L1). -/
theorem ab_runLCS2 {S : Type} [HoonSet S] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) (s s' : GenSf Map) (x : NextL S)
    (hx : GX s.g.re goal) (hl : LG goal s.g) (A : AB s.g) (h : runLCS2 env snd sup nm goal region s = some (x, s'))
    (hg : GoalNoArgs goal := by trivial) : AB s'.g :=
  (kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD) (gFam_const _) (KUStepsIS.toG kuStepsIS_ab kuForkI_ab) env snd (fun _ => false) nm sup [] () [] goal region
    (goalJ_noA_iff.mpr hg) s x s' hl h).2.2.2.2
    A (gxd_of_gxl (gx_sarG hx))

#check @trip_ab_of_bt
#check @trip_ab_forkL
#check @trip_ab_sect
#check @neutral_ab
#check @kuStepsIS_ab
#check @kuForkI_ab
#check @ab_runLCS2
#print axioms trip_ab_forkL
#print axioms trip_ab_sect
#print axioms kuStepsIS_ab
#print axioms ab_runLCS2

end Raw
end SkaModel
end Formalization
