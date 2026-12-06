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
none, or one fresh register.  The induction over `runLCS2` (with `GX` at every sub-run's start, from
`kurs_run`) is not done here.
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
      (kur_forkL rc nex g x g' hl e).1, trivial, trivial⟩⟩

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

#check @trip_ab_of_bt
#check @trip_ab_forkL
#check @trip_ab_sect
#print axioms trip_ab_forkL
#print axioms trip_ab_sect

end Raw
end SkaModel
end Formalization
