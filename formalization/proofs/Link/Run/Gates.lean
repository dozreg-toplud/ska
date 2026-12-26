import proofs.Model.Ska.RunShape
import proofs.Model.Ska.CompLazyArms
import proofs.Link.Molds.Lazy
import proofs.Link.Library.LevyLoop

/-!
# The gates that the compiler hands to `+turn`, as model functions of their own

A gate handed to `+turn` that is a bell of its own in the pill (it is not inlined in the bell of `+turn`) gets a
`trap` entry in `proofs/generated/tools/linkgen/spec-36.txt` (`rec=False`) and a theorem of its own; the entry names a MODEL
FUNCTION of the gate.  The models of the arms write such a gate as a `fun` inside `List.mapM` / `List.map`: here
each is a definition with the text of that `fun`, and the arm's model is restated over it (`lazeSplit_eq`, `fromL_eq` and so on, by `rfl`), the
form in which the arm's script meets the fold (`open='rw [lazeSplit_eq]; ..'` of the arm's entry).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S]

/-- The gate of the `+turn` of `+laze-split`: the two pieces of one entry, each unless it asks
for nothing; `none` is the crash of `+laze-split-sure` (a look 0). -/
def lazeSplitEnt (e : LazeEnt S) : Option (List (LazeEnt S) × List (LazeEnt S)) :=
  (lazeSplitSure e.sure).map fun (eh, et) => (lazeEntIf e.o e.way eh, lazeEntIf e.o e.way et)

/-- `+laze-split` over its gate. -/
theorem lazeSplit_eq (laz : Laze S) :
    lazeSplit laz = (lazeSplitSure laz.sure).bind fun (h, t) =>
      if laz.ents.isEmpty then some (⟨h, []⟩, ⟨t, []⟩) else
      (laz.ents.mapM lazeSplitEnt).map fun halves =>
        (⟨h, (halves.map Prod.fst).flatten⟩, ⟨t, (halves.map Prod.snd).flatten⟩) := rfl

/-- The gate of the `+turn` of `+from`: `(ent-ne e(sure (from-sure axe sure.e)))`; `none` is the
crash of `+from-sure` or of `+ent-ne` (`%flat-ne`). -/
def fromEnt (axe : Nat) (e : LazyEnt S) : Option (LazyEnt S) :=
  (fromSure axe e.sure).bind fun s' => Lazy.entNe { e with sure := s' }

/-- The model's own recursion over the entries is the `mapM` of the gate. -/
theorem fromEnts_mapM (axe : Nat) : ∀ es : List (LazyEnt S), Lazy.fromEnts axe es = es.mapM (fromEnt axe)
  | [] => rfl
  | e :: rest => by
    rw [Lazy.fromEnts, List.mapM_cons, fromEnts_mapM axe rest]
    simp only [fromEnt, bind, Option.bind_assoc, pure]
    cases fromSure axe e.sure with
    | none => rfl
    | some s' =>
      simp only [Option.bind_some]
      cases Lazy.entNe ({ e with sure := s' } : LazyEnt S) with
      | none => rfl
      | some e' =>
        simp only [Option.bind_some]
        cases List.mapM (fromEnt axe) rest <;> rfl

/-- `+from` over its gate. -/
theorem fromL_eq (axe : Nat) (laz : Lazy S) :
    Lazy.fromL axe laz = (fromSure axe laz.sure).bind fun s' =>
      (laz.ents.mapM (fromEnt axe)).map fun es => ⟨s', es⟩ := by
  rw [Lazy.fromL, fromEnts_mapM]

/-- The gate of the `+turn` of `+laze-from`: `(laze-ent-ne e(sure (laze-from-sure axe sure.e)))`. -/
def lazeFromEnt (axe : Nat) (e : LazeEnt S) : Option (LazeEnt S) :=
  (fromSureS axe e.sure).bind fun es => lazeEntNe { e with sure := es }

/-- `+laze-from` over its gate. -/
theorem lazeFrom_eq (axe : Nat) (laz : Laze S) :
    lazeFrom axe laz = (fromSureS axe laz.sure).bind fun sur =>
      (laz.ents.mapM (lazeFromEnt axe)).map fun ents => ⟨sur, ents⟩ := rfl

/-- The gate of the `+turn` of `+laze-into`: the two pieces of one entry, each unless it asks for
nothing; `none` is the crash of `+laze-into-sure`. -/
def lazeIntoEnt (axe : Nat) (e : LazeEnt S) : Option (List (LazeEnt S) × List (LazeEnt S)) :=
  (lazeIntoSure axe e.sure).map fun (ed, er) => (lazeEntIf e.o e.way ed, lazeEntIf e.o e.way er)

/-- `+laze-into` over its gate. -/
theorem lazeInto_eq (axe : Nat) (laz : Laze S) :
    lazeInto axe laz = (lazeIntoSure axe laz.sure).bind fun (don, rec) =>
      if laz.ents.isEmpty then some (⟨don, []⟩, ⟨rec, []⟩) else
      (laz.ents.mapM (lazeIntoEnt axe)).map fun halves =>
        (⟨don, (halves.map Prod.fst).flatten⟩, ⟨rec, (halves.map Prod.snd).flatten⟩) := rfl

/-- The gate of the `+levy` of `+laze-soft-ok`, `sofs.gen` given: an entry is fine unless its
block is a soft one whose need does not move over `lo`; `none` is the crash of `+look-ord` (a look 0). -/
def lazeSoftOkEnt (sofs : S) (lo : NeedOrd) (e : LazeEnt S) : Option Bool :=
  if !sofsHas sofs e.o then some true else (lookOrd e.sure.ned e.sure.lok).map fun w => movable lo w

/-- `+laze-soft-ok` over its gate: the `+levy` that stops at the first no (`Hoon.allOpt`, the `hr` of `levyM_link`). -/
theorem lazeSoftOk_eq (sofs : S) (lo : NeedOrd) :
    ∀ ents : List (LazeEnt S), lazeSoftOk sofs lo ents = Hoon.allOpt (lazeSoftOkEnt sofs lo) ents
  | [] => rfl
  | e :: rest => by
    rw [lazeSoftOk, Hoon.allOpt, ← lazeSoftOk_eq sofs lo rest]
    show _ = (if !sofsHas sofs e.o then some true else (lookOrd e.sure.ned e.sure.lok).map fun w => movable lo w).bind _
    cases sofsHas sofs e.o with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases lookOrd e.sure.ned e.sure.lok <;> rfl
    | false => rfl

/-! ## A `+roll` that counts

The gate `|=  [x=item acc=@]  ?.  (test x)  acc  +(acc)` handed to `+roll`: the fold of the gate's model is the
count that a model writes with `filter` and `length`.  The form is the one `roll_link` asks (`hr`): an arm's entry
takes it by a `pre` line (`+recursive-call`). -/

theorem countFold_link {α : Type} (q : α → Prop) [DecidablePred q] (L : List α) (n : Nat) :
    L.foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) n
      = some (n + (L.filter (fun x => decide (q x))).length) := by
  induction L generalizing n with
  | nil => rfl
  | cons x L ih =>
    have h1 : (x :: L).foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) n
        = L.foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) (if q x then n + 1 else n) := rfl
    rw [h1, ih]
    by_cases h : q x <;> simp [h, List.filter_cons] <;> omega

theorem countFold0_link {α : Type} (q : α → Prop) [DecidablePred q] (L : List α) :
    L.foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) 0
      = some (L.filter (fun x => decide (q x))).length :=
  (countFold_link q L 0).trans (by rw [Nat.zero_add])

end Link
end Formalization
