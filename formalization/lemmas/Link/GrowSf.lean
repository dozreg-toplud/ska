import lemmas.Link.GrowForm
import lemmas.Link.Drv.RunForm
import lemmas.Link.SfForm
import lemmas.Link.L2Fold
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.DropDefs

/-!
# The growing form on `GenSf`: the composition of a branch (track PIL, run eleven)

The trap of `+run` at `mono` `|` threads `GenSf` (the model `runLCS2` in `CMS`).  Its branches are composed by
`l2_grow` (lemmas/Link/GrowForm.lean) along the binds of the model's text; on `GenSf` two things are new:

* a front part `liftS m` (an arm of `+comp` on `gen` alone): the loop has opened the model's hypothesis down to
  `m g = some (x, g1)`, and the piece asks for `liftS m ⟨g, soft, sofp⟩ = some (x, ⟨g1, soft, sofp⟩)`
  (`liftS_some`);
* the product of the branch may still be a variable `rs` with an equation `(x, s) = rs` among the hypotheses (the
  loop keeps it where the model ends in `pure`): `subst_vars` first;
* a test of the model that the branch has settled by a hypothesis (`if ax = 1 then .. else ..`, a `match` on a
  computed value): the text of the model in the goal still holds it; `l2_growS` splits it and closes the branch
  that the hypotheses refute.

`l2_growS` is `l2_grow` with these two; nothing of `GrowForm.lean` is changed (the committed tables import it).

Also here, for the same trap:

* `den_doorS`: `den_door` (lemmas/Link/MoldsGen.lean) for a state whose `soft` and `sofp` are NEW (the state a
  recursive call or `+soft-from` returned): of the frame `[cache soft sofp sofs]` only `sofs` is the caller's, and
  the bell of the trap knows it (the atom 0); `den_gen` takes the frame whole or without its cache only;
* the mode of `gen` through `+simple-next` (`simpleNextL`), for `l2_drops` at the state it returned;
* `l2_hmatchS`: a hypothesis of the model that is a `match` on a computed value, applied to the state;
* the mode of `gen` through `+soft-from` (`softFrom`), for `l2_dropsS`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp
open Formalization.SkaModel.Total (SLe)

variable {Map : Type → Type}

/-- A model of `CM` under `liftS`, where it returns. -/
theorem liftS_some {α : Type} {m : CM Map α} {g g1 : Gen Map} {so : Map SoftCall} {sp : Map SoftPart} {x : α}
    (h : m g = some (x, g1)) : liftS m (⟨g, so, sp⟩ : GenSf Map) = some (x, ⟨g1, so, sp⟩) := by
  simp only [liftS, h, Option.map_some]

open Lean Elab Tactic Meta in
/-- The goal rewritten by the equations `hmD` that `l2_hmatchS` (below) left in the context (`fromL ax laz = some
v`): the text of the model in the goal still holds the `match` on that value. -/
elab "l2_gmD" : tactic => withMainContext do
  let mut hs : Array Term := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.userName == `hmD then hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "l2_gmD: no equation of a split value in the context"
  evalTactic (← `(tactic| simp only [$[$hs:term],*]))

/-- **The `ArmGrow` of a branch on `GenSf`** (`l2_grow` with `liftS` pieces and settled tests). -/
syntax "l2_growS " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| l2_growS ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           l2_growS ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | rfl | (exact liftS_some (by assumption))) (by assumption) ?_;
           l2_growS ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | rfl | (exact liftS_some (by assumption))) ?_)
        | (l2_gmD; l2_growS ($L) ($mono))
        | (split <;> first | contradiction | (simp_all; done) | l2_growS ($L) ($mono))))

/-- `den_gen` (lemmas/Link/MoldsGen.lean) with two more parts of the frame taken from the caller's context: the
rest after `soft` and the rest after `sofp` (a state with new soft tables). -/
syntax "den_genS" : tactic
macro_rules
  | `(tactic| den_genS) => `(tactic| first
      | exact trivial
      | (apply den_cellI <;> den_genS)
      | (refine den_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true]
          ‹den _ _ (C _ (C _ _))› ?_ ?_; (focus (simp [slotAtPath, genNoun]; done)); kernel_rfl)
      | (refine den_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true, true]
          ‹den _ _ (C _ (C _ _))› ?_ ?_; (focus (simp [slotAtPath, genNoun]; done)); kernel_rfl)
      | (refine den_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true, true, true]
          ‹den _ _ (C _ (C _ _))› ?_ ?_; (focus (simp [slotAtPath, genNoun]; done)); kernel_rfl)
      | (refine den_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true, true, true, true]
          ‹den _ _ (C _ (C _ _))› ?_ ?_; (focus (simp [slotAtPath, genNoun]; done)); kernel_rfl)
      | (simp [den, modeNoun, *]; done))

/-- `den_door` with `den_genS` at the state. -/
syntax "den_doorS" : tactic
macro_rules
  | `(tactic| den_doorS) => `(tactic| first
      | (refine den_door (mkStore_ok _) ‹den _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | kernel_rfl | den_genS))
      | den_fit
      | fail "den_doorS: the context is not the door's core with what the bell knows")

/-- `den_door!` with `den_genS` at the state. -/
syntax "den_doorS!" : tactic
macro_rules
  | `(tactic| den_doorS!) => `(tactic| first
      | (refine den_door (mkStore_ok _) ‹den _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | l2_krfl | den_genS))
      | den_fit!
      | fail "den_doorS!: the context is not the door's core with what the bell knows")

open Lean Elab Tactic Meta in
/-- **A hypothesis of the model is a `match` on a computed value, applied to the state** (`(match fromL ax laz with
| some laz => pure .. | none => fun _ => none) s = some r`; `l2_hsplit` of lemmas/Link/L2Base.lean does not split
a `match` that is applied to one more argument).  The first such hypothesis: the cases of the value, with the
equation `hmD`, and the hypothesis (renamed `hmS`) rewritten by it; the case that did not return closes. -/
elab "l2_hmatchS" : tactic => withMainContext do
  let env ← getEnv
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := (t.getArg! 1).consumeMData
    let .const n _ := lhs.getAppFn | continue
    let some info := Lean.Meta.getMatcherInfoCore? env n | continue
    let args := lhs.getAppArgs
    unless args.size ≥ info.numParams + 1 + info.numDiscrs do continue
    let discrs := args.extract (info.numParams + 1) (info.numParams + 1 + info.numDiscrs)
    let isCtor (e : Expr) : Bool := match e.getAppFn with
      | .const c _ => (match env.find? c with | some (.ctorInfo _) => true | _ => false)
      | _ => false
    let some disc := discrs.find? (fun x => !x.isFVar && !isCtor x) | continue
    let goal ← getMainGoal
    let goal ← goal.rename d.fvarId `hmS
    replaceMainGoal [goal]
    withMainContext do
      let ds ← Term.exprToSyntax disc
      let hS := mkIdent `hmS
      let hD := mkIdent `hmD
      evalTactic (← `(tactic| (cases $hD:ident : $ds:term <;> simp only [$hD:ident, reduceCtorEq] at $hS:ident)))
    return
  throwError "l2_hmatchS: no hypothesis is a match on a computed value, applied to the state"

/-- `+simple-next` keeps the mode of `gen`. -/
instance keepsDrop_simpleNextL {S : Type} [HoonSet S] [HoonMap Map] (goal : CGoalL S) :
    KeepsDrop (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL; keeps_drop

/-- `+soft-from` keeps the mode of `gen` (`DK.ok_softFrom` of lemmas/Run/DropDefs.lean in the form of the linking
side). -/
instance keepsDropS_softFrom {S : Type} [HoonSet S] [HoonMap Map] (axe : Nat) (laz : Lazy S) :
    KeepsDropS (softFrom axe laz : CMS Map (Lazy S)) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_softFrom axe (by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _)
    laz (by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _)).keep s r.1 r.2 h⟩

/-! ### The mode of `gen` through the arms that the cases of the trap of `+run` call (run twelve)

For `l2_drops` / `l2_dropsS` at the state such an arm returned: `DK.ok_NAME` of lemmas/Run/DropDefs.lean in the form
of the linking side, as `keepsDropS_softFrom` above.  The first six are helper k33's text (its `GrowSfK.lean`); a
case of any track that meets "den_door: the context is not the door's core" behind one of these arms has the
instance here.  An arm that takes runs as arguments (`sixNextLCS`, `callLS`) has none: its case states the mode of
the runs it is given.  `softNew` has its instance in lemmas/Link/SfForm.lean. -/

section Mode

local macro "dk_triv" : term => `(by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _ | exact fun _ _ => Formalization.SkaModel.DK.OkTriv.triv _ | exact fun _ _ _ _ => Formalization.SkaModel.DK.OkTriv.triv _)

instance keepsDropS_kerfS {S : Type} [HoonSet S] [HoonMap Map] (nex : NextL S) :
    KeepsDropS (kerfS nex : CMS Map (Nat × Nat)) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_kerfS nex dk_triv).keep s r.1 r.2 h⟩

instance keepsDropS_splitLS {S : Type} [HoonSet S] [HoonMap Map] (nex : NextL S) :
    KeepsDropS (splitLS nex : CMS Map (Lazy S × Lazy S × Nat)) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_splitLS nex dk_triv).keep s r.1 r.2 h⟩

instance keepsDropS_intoLS {S : Type} [HoonSet S] [HoonMap Map] (nex : NextL S) (axe : Nat) :
    KeepsDropS (intoLS nex axe : CMS Map (Lazy S × Lazy S × Nat)) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_intoLS nex dk_triv axe dk_triv).keep s r.1 r.2 h⟩

instance keepsDropS_copyLS {S : Type} [HoonSet S] [HoonMap Map] (first : NextL S) (second : Lazy S) :
    KeepsDropS (copyLS first second : CMS Map (NextL S)) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_copyLS first dk_triv second dk_triv).keep s r.1 r.2 h⟩

instance keepsDrop_pastL {S : Type} [HoonSet S] [HoonMap Map] (cod : Bell → Option Bool) (nex : NextL S)
    (nom : Nomm) (region : List Nat) : KeepsDrop (pastL cod nex nom region : CM Map (NextL S)) :=
  ⟨fun g r h => (Formalization.SkaModel.DK.ok_pastL cod dk_triv nex dk_triv nom dk_triv region dk_triv).keep g r.1 r.2 h⟩

instance keepsDrop_pastIfL {S : Type} [HoonSet S] [HoonMap Map] (snd : Nomm → NeedOrd → Bool) (nex : NextL S)
    (nom : Nomm) (region : List Nat) : KeepsDrop (pastIfL snd nex nom region : CM Map (NextL S)) :=
  ⟨fun g r h => (Formalization.SkaModel.DK.ok_pastIfL snd dk_triv nex dk_triv nom dk_triv region dk_triv).keep g r.1 r.2 h⟩

instance keepsDropS_medeLS {S : Type} [HoonSet S] [HoonMap Map] (th : Jmp) (som : Noun) (laz : Lazy S) :
    KeepsDropS (medeLS th som laz : CMS Map Nat) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_medeLS th dk_triv som dk_triv laz dk_triv).keep s r.1 r.2 h⟩

instance keepsDropS_collapseLazyAtomLS {S : Type} [HoonSet S] [HoonMap Map] (nex : NextL S) :
    KeepsDropS (collapseLazyAtomLS nex : CMS Map (Option (Nat × Nat))) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_collapseLazyAtomLS nex dk_triv).keep s r.1 r.2 h⟩

instance keepsDropS_softBond {S : Type} [HoonSet S] [HoonMap Map] (nex : NextL S) (region : List Nat) :
    KeepsDropS (softBond nex region : CMS Map (NextL S)) :=
  ⟨fun s r h => (Formalization.SkaModel.DK.ok_softBond nex dk_triv region dk_triv).keep s r.1 r.2 h⟩

end Mode

/-- The bells of the `%mean`s of a nomm (every part, as `infoB` of lemmas/Total/ShapeRun.lean walks them): the
premise `hmk` of the trap of `+run` says that `+mean-konst` returns on each. -/
def meanB : Nomm → List Bell
  | Nomm.cons p q => meanB p ++ meanB q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q _ => meanB p ++ meanB q
  | Nomm.n3 p => meanB p
  | Nomm.n4 p => meanB p
  | Nomm.n5 p q => meanB p ++ meanB q
  | Nomm.n6 p q r => meanB p ++ (meanB q ++ meanB r)
  | Nomm.n7 p q => meanB p ++ meanB q
  | Nomm.n10 _ v q => meanB v ++ meanB q
  | Nomm.n11s _ q _ => meanB q
  | Nomm.n11d _ h q _ => meanB h ++ meanB q
  | Nomm.n12 p q => meanB p ++ meanB q
  | Nomm.mean p b q _ _ => b :: (meanB p ++ meanB q)

/-- **A branch that reads a field of the environment which the cache does not change** (`pure`, `ring`, `cod`,
`konst`: the test of a pure callee, the constant of a `%mean`, the table of `+past`): under every environment the
conclusion of an arm's theorem speaks of (that of the end cache and the excluded ones, all above `E c`), the field
is that of the driving environment `e0` (`RunLawsM`).  A case of the trap of `+run` opens its model with this
before the composition (key `cache.unfold`: `refine armGrow_envM L W hP (fun en e => stepS en _ (RR e) _ _ _ _)
?_`), then rewrites the field by the tie of `e0` (`hpure`, `hcod`, `hring`, `hkonst`); what is left reads the
environment only through the run `RR e` and the needs. -/
theorem armGrow_envM {ε κ ι σ α : Type} {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop}
    {E : κ → ε} {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε}
    (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) (F : CallEnv → ε → StateT σ Option α) {g : σ} {r : α × σ}
    {run : κ → Prop}
    (h : ArmGrow R P E B (fun e => F { env e with pure := (env e0).pure, ring := (env e0).ring, cod := (env e0).cod, konst := (env e0).konst } e)
      g c r run) :
    ArmGrow R P E B (fun e => F (env e) e) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [← W.pure hP hl, ← W.ring hP hl, ← W.cod hP hl, ← W.konst hP hl])

end Link
end Formalization

#print axioms Formalization.Link.liftS_some
#print axioms Formalization.Link.keepsDrop_simpleNextL
#print axioms Formalization.Link.keepsDropS_softFrom
#print axioms Formalization.Link.keepsDropS_kerfS
#print axioms Formalization.Link.keepsDropS_splitLS
#print axioms Formalization.Link.keepsDropS_intoLS
#print axioms Formalization.Link.keepsDropS_copyLS
#print axioms Formalization.Link.keepsDrop_pastL
#print axioms Formalization.Link.keepsDrop_pastIfL
#print axioms Formalization.Link.keepsDropS_medeLS
#print axioms Formalization.Link.keepsDropS_collapseLazyAtomLS
#print axioms Formalization.Link.keepsDropS_softBond
#print axioms Formalization.Link.armGrow_envM
