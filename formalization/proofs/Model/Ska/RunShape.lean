import proofs.Model.Ska.SoundFar
import proofs.Model.Ska.ShapeCollapse
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.BakeNeed
import proofs.Model.Ska.Rets

/-! # `+run-shape` and the collapses of a `laze`

`++  run-shape` of `+comp` (`desk/lib/nock-compilation.hoon`, line 5203) with the arms it calls: `+laze-ent-if`,
`+laze-ent-ne`, `+laze-side`, `+laze-bound`, `+laze-none-equivalent`,
`+laze-must`, `+laze-split`, `+laze-split-sure`, `+laze-into`, `+laze-into-sure`,
`+laze-from`, `+laze-from-sure`, `+laze-copy`, `+laze-sect`, `+laze-lerf`,
`+laze-soft-ok`, `+laze-past-if`, `+laze-past`, `+laze-want`; and `+laze-to-inter1`,
`+laze-may`, `+laze-collapse`.  The sweeps of `+compile-scc-in` (the modes `%must` and `%may`
of `member`) run it.  Every arm follows the Hoon line by line.

The types: `$sure-ordered` is `SureO S`, `$laze` is `Laze S` (`LazeEnt S`, `LazeWay`), `$goal-shape` is `GoalS S`.
The state `RSt S` is what `+run-shape` changes of `gen`: `id-gen` (`+id`) and `sofs`.  What it reads of the door and
of `cache.gen` is the environment `ShapeEnv`: `need b` is `+callee-need` (4661: a hot jet's need, `map-local` or
`top` in the SCC, the n-ary cache, or a compile of the callee's SCC, of which the model sees only the need; `none`
where that crashes), `sure b` is `+callee-sure` (4656), `jet b` whether `(biff rin ~(get by jets-hot))` is a cell,
`pure b` the flag `pure` of `(~(got by code.long-ska) b)` (`none` where `got` crashes), `cod b` its nomm (for
`+sound-far`).  The monad `SM S = StateT (RSt S) Option`: `none` is a crash.

The case `%6` under `%next` runs the whole case again with another goal (`$(goal [%next u.ler])` after `+laze-lerf`,
`$(goal [%next this])` where it gives `~`); the new goal has no entry, so the second run takes the other path of the
case with the goal as it is: the model calls that path (`sixBranch`) at once.  The case `[^ *]` under `%done` runs
again with `[%next this]`: the model takes that goal at once (`consNext`).

Recursion: structural on the nomm or on a list, well-founded on the axis in `intoGo` and `fromOrd` (`mas axe`);
named fuel in `lazeCollapseT` (`colFuel`, as `shapeColT`) and in `lazeToI1` (`waysFuel`).

Crash sites, each `none` at the same place:
* `+laze-ent-ne`: `~|(%flat-ne !!)`: `lazeEntNe`, reached from `+laze-from`, `+laze-copy`,
  `+laze-past-if`, the soft entry of `%2` (4557) and of `%mean` (4641).
* `+laze-split-sure`: `?<  =(0 axe)`, `splitLokS`.
* `+laze-into-sure`: `?<  =(0 axe)`, `lazeIntoSure`; the `+gep` of a look at axis 0 (`gep` is `none`).
* `+laze-from-sure`: `?<  =(0 axe)`, `?<  =(1 axe)` under a `%none` need, `fromSureS`.
* `+laze-copy`: `~|(%flat-tag-way !!)`, `lazeMergeEnt`.
* `+run-shape`: `pure:(~(got by code.long-ska) b-callee)` (4527), `+mean-konst`'s `got`: `env.pure` is
  `none`; `+callee-need` (4540, 4634: `(~(got by m) b-callee)` at 4684 and the compile of the callee's SCC):
  `env.need` is `none`; `+sound` (4549, 4638) and `+laze-past-if`'s `+sound`: `soundFar` is `none` at
  `(~(got by cod) b)` (8283) or at the `+cap` of an axis 0 (8302); `+need-soft` (4549) at a `%void` sock;
  `+hinted` (4550, 4551, 6035) at its `got` (8338); `?>  ?=(%next -.simple)` (4596) holds always.
* `+laze-lerf`: `+laze-want` and `+laze-soft-ok` call `+look-ord`, `+lay-of` calls `+lay-slot` and `+lay-edit`:
  `none` where those are (`lookOrd`, `layOf`).
* `+laze-to-inter1`, `+laze-may`, `+laze-collapse`: the crash sites of `+ways-to-inter1`, `+inter1-to-inter2`,
  `+inter2-collapse` (`ShapeCollapse.lean`).
* `+laze-from-sure`: `(peg axe x)` at a look `x = 0` is `none` in `fromSureS` (`+peg` asserts on both
  arguments), and so it is in `fromSure` of the `Lazy` model. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler


/-- `$sure-ordered`. -/
structure SureO (S : Type) where
  ned : NeedOrd
  lok : S

/-- `$laze-way`: the forks whose branches hold the entry, outermost first. -/
abbrev LazeWay := List (Nat × Bool)

/-- `$laze-ent`. -/
structure LazeEnt (S : Type) where
  o : Nat
  way : LazeWay
  sure : SureO S

/-- `$laze`. -/
structure Laze (S : Type) where
  sure : SureO S
  ents : List (LazeEnt S)

/-- `$goal-shape`. -/
inductive GoalS (S : Type) where
  | pick
  | done
  | next (laz : Laze S)

/-- The part of `gen` that `+run-shape` changes: `id-gen` and `sofs`. -/
structure RSt (S : Type) where
  idg : Nat
  sofs : S

/-- What `+run-shape` reads of the door and of `cache.gen`. -/
structure ShapeEnv where
  need : Bell → Option NeedOrd
  sure : Bell → NeedOrd
  jet : Bell → Bool
  pure : Bell → Option Bool
  cod : Bell → Option Nomm
  /-- `?^ (mean-konst b)`: whether `+mean-konst` gives a constant for the bell; `none` where `+eval-finalized` of the
  bell crashes. -/
  konst : Bell → Option Bool
  /-- `+callee-rets` on a call without a memo key, as in `CallEnv.rets`. -/
  rets : Bell → Option Rets
  /-- `mine.gen`, as in `CallEnv.mine`: the shape arm starts from `(rets-ord mine.gen)`. -/
  mine : Rets

/-- `=.  mine.gen  r`, as `CallEnv.withMine`. -/
def ShapeEnv.withMine (senv : ShapeEnv) (r : Rets) : ShapeEnv := { senv with mine := r }

@[simp] theorem ShapeEnv.withMine_need (senv : ShapeEnv) (r : Rets) : (senv.withMine r).need = senv.need := rfl
@[simp] theorem ShapeEnv.withMine_sure (senv : ShapeEnv) (r : Rets) : (senv.withMine r).sure = senv.sure := rfl
@[simp] theorem ShapeEnv.withMine_jet (senv : ShapeEnv) (r : Rets) : (senv.withMine r).jet = senv.jet := rfl
@[simp] theorem ShapeEnv.withMine_pure (senv : ShapeEnv) (r : Rets) : (senv.withMine r).pure = senv.pure := rfl
@[simp] theorem ShapeEnv.withMine_cod (senv : ShapeEnv) (r : Rets) : (senv.withMine r).cod = senv.cod := rfl
@[simp] theorem ShapeEnv.withMine_konst (senv : ShapeEnv) (r : Rets) : (senv.withMine r).konst = senv.konst := rfl
@[simp] theorem ShapeEnv.withMine_rets (senv : ShapeEnv) (r : Rets) : (senv.withMine r).rets = senv.rets := rfl
@[simp] theorem ShapeEnv.withMine_mine (senv : ShapeEnv) (r : Rets) : (senv.withMine r).mine = r := rfl
@[simp] theorem ShapeEnv.withMine_withMine (senv : ShapeEnv) (r r' : Rets) :
    (senv.withMine r).withMine r' = senv.withMine r' := rfl
/-- Setting `mine` to what it is changes nothing. -/
theorem ShapeEnv.withMine_self (senv : ShapeEnv) : senv.withMine senv.mine = senv := rfl

/-- The monad: the state, `none` for a crash. -/
abbrev SM (S : Type) := StateT (RSt S) Option

variable {S : Type} [HoonSet S]

namespace SureO
/-- `*sure-ordered`. -/
def bunt : SureO S := ⟨NeedOrd.none, HoonSet.empty⟩
def toNoun (s : SureO S) : Noun := C s.ned.toNoun (HoonSet.toNoun s.lok)
end SureO

namespace Laze

/-- The noun of a `laze-way`. -/
def wayNoun : LazeWay → Noun
  | [] => A 0
  | (f, y) :: rest => C (C (A f) (A (if y then 0 else 1))) (wayNoun rest)

/-- The noun of the entries. -/
def entsNoun : List (LazeEnt S) → Noun
  | [] => A 0
  | e :: rest => C (C (A e.o) (C (wayNoun e.way) e.sure.toNoun)) (entsNoun rest)

/-- The noun of a `laze`. -/
def toNoun (l : Laze S) : Noun := C l.sure.toNoun (entsNoun l.ents)

end Laze

/-- `none` of `+run-shape`: `*laze`. -/
def noneL : Laze S := ⟨SureO.bunt, []⟩

/-- `this` of `+run-shape`: `[[this+~ ~] ~]`. -/
def thisL : Laze S := ⟨⟨NeedOrd.this, HoonSet.empty⟩, []⟩

/-- `[[ned ~] ~]`. -/
def nedL (ned : NeedOrd) : Laze S := ⟨⟨ned, HoonSet.empty⟩, []⟩

/-- `+id`. -/
def idS : SM S Nat := fun st => some (st.idg, { st with idg := st.idg + 1 })

/-- A crash or a value, in the monad. -/
def shLiftS {α : Type} (o : Option α) : SM S α := fun st => o.map (·, st)

/-- `(~(put in sofs.gen) i)`. -/
def putSofs (i : Nat) : SM S Unit := fun st => some ((), { st with sofs := HoonSet.put st.sofs i })

/-- `(~(has in sofs.gen) o)`. -/
def sofsHas (s : S) (o : Nat) : Bool := (HoonSet.toList s).contains o

/-- `+sound`: `(sound-far nom ned code.long-ska 3)`. -/
def soundS (env : ShapeEnv) (nom : Nomm) (ned : NeedOrd) : Option Bool := soundFar env.cod 3 nom ned

/-! ## The small arms -/

/-- `+sure-empty` of a `sure-ordered`. -/
def sureEmptyO (s : SureO S) : Bool := decide (s.ned = NeedOrd.none) && HoonSet.small s.lok

/-- `+laze-ent-if`: the entry of `o` for the sure need `sur`, unless it asks for nothing. -/
def lazeEntIf (o : Nat) (way : LazeWay) (sur : SureO S) : List (LazeEnt S) :=
  if sureEmptyO sur then [] else [⟨o, way, sur⟩]

/-- `+laze-ent-ne`: an entry that is known to need something; `none` is the crash
`%flat-ne`. -/
def lazeEntNe (e : LazeEnt S) : Option (LazeEnt S) :=
  if sureEmptyO e.sure then Option.none else some e

/-- `+laze-side`: the entries of the branch `y` of the fork `f`. -/
def lazeSide (f : Nat) (y : Bool) (o : Nat) (laz : Laze S) : List (LazeEnt S) :=
  lazeEntIf o [(f, y)] laz.sure ++ laz.ents.map fun e => { e with way := (f, y) :: e.way }

/-- `+laze-bound`. -/
def lazeBound (i : Nat) (laz : Laze S) : Laze S :=
  ⟨SureO.bunt, lazeEntIf i [] laz.sure ++ laz.ents⟩

/-- `+laze-none-equivalent`. -/
def noneEq (laz : Laze S) : Bool :=
  sureEmptyO laz.sure && laz.ents.all fun e => sureEmptyO e.sure

/-! ## `+laze-split` -/

/-- `+laze-must`. -/
def lazeMust : NeedOrd → NeedOrd
  | NeedOrd.both h t => NeedOrd.both h t
  | NeedOrd.this => NeedOrd.this
  | NeedOrd.pair p q => NeedOrd.both p q
  | NeedOrd.none => NeedOrd.this
  | NeedOrd.lax _ _ => NeedOrd.this

/-- The `roll` of `+laze-split-sure` over the looks (`(looks lok.sur)`). -/
def splitLokS (lok : S) : Option (S × S) :=
  (looks lok).foldl (fun acc axe => acc.bind fun (h, t) =>
    if axe = 0 then Option.none else
    if axe = 1 ∨ axe = 2 ∨ axe = 3 then some (h, t) else
    if cap axe = 2 then some (HoonSet.put h (mas axe), t) else some (h, HoonSet.put t (mas axe)))
    (some (HoonSet.empty, HoonSet.empty))

/-- The halves of the sure need in `+laze-split-sure`. -/
def splitNed : NeedOrd → NeedOrd × NeedOrd
  | NeedOrd.pair p q => (p, q)
  | NeedOrd.none => (NeedOrd.none, NeedOrd.none)
  | NeedOrd.this => (NeedOrd.this, NeedOrd.this)
  | NeedOrd.both h t => (lazeMust h, lazeMust t)
  | NeedOrd.lax h t => (h, t)

/-- `+laze-split-sure`. -/
def lazeSplitSure (s : SureO S) : Option (SureO S × SureO S) :=
  (splitLokS s.lok).map fun (lh, lt) => (⟨(splitNed s.ned).1, lh⟩, ⟨(splitNed s.ned).2, lt⟩)

/-- **`+laze-split`**: each half gets its piece of every entry, unless the piece asks for
nothing. -/
def lazeSplit (laz : Laze S) : Option (Laze S × Laze S) :=
  (lazeSplitSure laz.sure).bind fun (h, t) =>
    if laz.ents.isEmpty then some (⟨h, []⟩, ⟨t, []⟩) else
    (laz.ents.mapM fun e => (lazeSplitSure e.sure).map fun (eh, et) =>
      (lazeEntIf e.o e.way eh, lazeEntIf e.o e.way et)).map fun halves =>
      (⟨h, (halves.map Prod.fst).flatten⟩, ⟨t, (halves.map Prod.snd).flatten⟩)

/-! ## `+laze-into` -/

/-- The `roll` of `+laze-into-sure` over the looks (`(looks lok.sur)`), then `axe` put into the
recipient's looks unless it is `1`. -/
def intoLokS (axe : Nat) (lok : S) : Option (S × S) :=
  ((looks lok).foldl (fun acc a => acc.bind fun (d, r) =>
    (gep axe a).map fun rest => match rest with
      | Option.none => (d, HoonSet.put r a)
      | some u => if u = 1 then (d, r) else (HoonSet.put d u, r))
    (some (HoonSet.empty, HoonSet.empty))).map fun (d, r) => (d, if axe = 1 then r else HoonSet.put r axe)

/-- The trap of `+laze-into-sure` down the axis, with the stack `tack`.  A `%lax` is walked as the cell of its
parts (`$(ned [h.ned t.ned])`). -/
def intoGo (axe : Nat) (ned : NeedOrd) (tack : List (Bool × NeedOrd)) : Option (NeedOrd × NeedOrd) :=
  if axe = 1 then
    some (ned, tack.foldl (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc)
      NeedOrd.none)
  else if axe = 0 then Option.none
  else
    let h := decide (cap axe = 2)
    match ned with
    | NeedOrd.none => intoGo (mas axe) ned ((h, ned) :: tack)
    | NeedOrd.this => intoGo (mas axe) ned ((h, ned) :: tack)
    | NeedOrd.pair p q =>
      if h then intoGo (mas axe) p ((h, q) :: tack) else intoGo (mas axe) q ((h, p) :: tack)
    | NeedOrd.lax p q =>
      if h then intoGo (mas axe) p ((h, q) :: tack) else intoGo (mas axe) q ((h, p) :: tack)
    | NeedOrd.both l r =>
      if h then intoGo (mas axe) (lazeMust l) ((h, lazeMust r) :: tack)
      else intoGo (mas axe) (lazeMust r) ((h, lazeMust l) :: tack)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- The needs of the donor and the recipient in `+laze-into-sure`. -/
def intoNed (axe : Nat) (ned : NeedOrd) : Option (NeedOrd × NeedOrd) :=
  if axe = 1 then some (ned, NeedOrd.none) else intoGo axe ned []

/-- `+laze-into-sure`. -/
def lazeIntoSure (axe : Nat) (s : SureO S) : Option (SureO S × SureO S) :=
  if axe = 0 then Option.none else
  (intoLokS axe s.lok).bind fun (ld, lr) => (intoNed axe s.ned).map fun (nd, nr) => (⟨nd, ld⟩, ⟨nr, lr⟩)

/-- **`+laze-into`**. -/
def lazeInto (axe : Nat) (laz : Laze S) : Option (Laze S × Laze S) :=
  (lazeIntoSure axe laz.sure).bind fun (don, rec) =>
    if laz.ents.isEmpty then some (⟨don, []⟩, ⟨rec, []⟩) else
    (laz.ents.mapM fun e => (lazeIntoSure axe e.sure).map fun (ed, er) =>
      (lazeEntIf e.o e.way ed, lazeEntIf e.o e.way er)).map fun halves =>
      (⟨don, (halves.map Prod.fst).flatten⟩, ⟨rec, (halves.map Prod.snd).flatten⟩)

/-! ## `+laze-from` -/

/-- The trap of `+laze-from-sure` down the axis. -/
def fromOrd (axe : Nat) (ned : NeedOrd) : Option NeedOrd :=
  if axe = 1 then some ned else if axe = 0 then Option.none else
  if cap axe = 2 then (fromOrd (mas axe) ned).map fun x => NeedOrd.pair x NeedOrd.none
  else (fromOrd (mas axe) ned).map fun x => NeedOrd.pair NeedOrd.none x
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+laze-from-sure`.  A look 0 in `lok.sur` is a crash of `(peg axe x)` in the two branches
that run it; the branch `=(~ lok.sur)` has no look (`HoonSet.isEmpty_iff`).  As `fromSure`. -/
def fromSureS (axe : Nat) (s : SureO S) : Option (SureO S) :=
  if axe = 0 then Option.none else
  if 0 ∈ HoonSet.toList s.lok then Option.none else
  if s.ned = NeedOrd.none then
    if axe = 1 then Option.none else
    some ⟨NeedOrd.none, if HoonSet.isEmpty s.lok then setOne axe else setRun (Hoon.pegF axe) s.lok⟩
  else (fromOrd axe s.ned).map fun n => ⟨n, setRun (Hoon.pegF axe) s.lok⟩

/-- **`+laze-from`**. -/
def lazeFrom (axe : Nat) (laz : Laze S) : Option (Laze S) :=
  (fromSureS axe laz.sure).bind fun sur =>
    (laz.ents.mapM fun e => (fromSureS axe e.sure).bind fun es => lazeEntNe { e with sure := es }).map fun ents =>
      ⟨sur, ents⟩

/-! ## `+laze-copy` -/

/-- `(~(get by index) o)` of `+laze-copy`'s `malt`: the last entry with the key. -/
def lastE (sec : List (LazeEnt S)) (o : Nat) : Option (LazeEnt S) :=
  (sec.filter fun e => e.o == o).getLast?

/-- The gate of the `turn` of `+laze-copy` over the entries of the first: an entry of a soft call is kept
apart, another is united with the entry of the second at its identifier; `none` is the crash `%flat-tag-way`
or `%flat-ne`. -/
def lazeMergeEnt (sofs : S) (sec : List (LazeEnt S)) (e : LazeEnt S) : Option (LazeEnt S) :=
  if sofsHas sofs e.o then some e else
  match lastE sec e.o with
  | Option.none => some e
  | some m =>
    if e.way ≠ m.way then Option.none else
    lazeEntNe ⟨e.o, e.way, ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩

/-- **`+laze-copy`**, `sofs.gen` given. -/
def lazeCopy (sofs : S) (first second : Laze S) : Option (Laze S) :=
  let sur : SureO S := ⟨uniOrd first.sure.ned second.sure.ned, HoonSet.uni first.sure.lok second.sure.lok⟩
  if second.ents.isEmpty then some ⟨sur, first.ents⟩ else
  if first.ents.isEmpty then some ⟨sur, second.ents⟩ else
  (first.ents.mapM (lazeMergeEnt sofs second.ents)).map fun merged =>
    ⟨sur, merged ++ second.ents.filter fun e =>
      !((first.ents.any fun x => x.o == e.o) && !sofsHas sofs e.o)⟩

/-- `+laze-copy` in the monad: it reads `sofs.gen`. -/
def lazeCopyM (first second : Laze S) : SM S (Laze S) := do
  let st ← get
  shLiftS (lazeCopy st.sofs first second)

/-! ## The arms that take identifiers -/

/-- **`+laze-sect`**: the sides of one fork, named by the identifier of its yes branch. -/
def lazeSect (l0 l1 : Laze S) : SM S (Laze S) := do
  let o0 ← idS
  let o1 ← idS
  pure ⟨SureO.bunt, lazeSide o0 true o0 l0 ++ lazeSide o0 false o1 l1⟩

/-- **`+laze-past`**. -/
def lazePast (env : ShapeEnv) (laz : Laze S) (nom : Nomm) : SM S (Laze S) :=
  if sureEmptyO laz.sure then pure laz else do
  let h ← shLiftS (hinted env.pure nom)
  if !h then pure laz else do
  let i ← idS
  pure ⟨SureO.bunt, ⟨i, [], laz.sure⟩ :: laz.ents⟩

/-- **`+laze-past-if`**. -/
def lazePastIf (env : ShapeEnv) (laz : Laze S) (nom : Nomm) : SM S (Laze S) := do
  let keep ← (if HoonSet.small laz.sure.lok then shLiftS (soundS env nom laz.sure.ned) else pure false : SM S Bool)
  if keep then pure laz else do
  let i ← idS
  let e ← shLiftS (lazeEntNe ⟨i, [], laz.sure⟩)
  pure ⟨SureO.bunt, e :: laz.ents⟩

/-- The test of the soft branch of a direct call in `+run-shape`: not `(cell-sound a.u.info.nomm ned)`, and one
of `+need-soft` and the two `+hinted`.  `a` is the sock of the callee's subject at the call site. -/
def softTest (env : ShapeEnv) (p q : Nomm) (b : Bell) (_k : Option Noun) (a : Sock) (ned sur : NeedOrd) :
    Option Bool :=
  if cellSound a ned then some false else
    orB (needSoft ned sur b.less) (orB (hinted env.pure p) (hinted env.pure q))

/-- `?^ (mean-konst b)` (the bell alone). -/
def meanKonstS (env : ShapeEnv) (b : Bell) : Option Bool := env.konst b

/-! ## `+laze-lerf` -/

/-- The `roll` of `+laze-want` over the entries. -/
def lazeWantEnts : List (LazeEnt S) → NeedOrd → Option NeedOrd
  | [], acc => some acc
  | e :: rest, acc => (lookOrd e.sure.ned e.sure.lok).bind fun w => lazeWantEnts rest (uniOrd acc w)

/-- `+laze-want`: what the blocks of a lazy need may want of the noun. -/
def lazeWant (laz : Laze S) : Option NeedOrd :=
  (lookOrd laz.sure.ned laz.sure.lok).bind fun acc => lazeWantEnts laz.ents acc

/-- `+laze-soft-ok`: the `levy` over the entries, up to the first that gives no. -/
def lazeSoftOk (sofs : S) (lo : NeedOrd) : List (LazeEnt S) → Option Bool
  | [] => some true
  | e :: rest =>
    if !sofsHas sofs e.o then lazeSoftOk sofs lo rest else
    (lookOrd e.sure.ned e.sure.lok).bind fun w => if movable lo w then lazeSoftOk sofs lo rest else some false

/-- **`+laze-lerf`**, `sofs.gen` given: `none` is a crash, `some none` is `~`. -/
def lazeLerf (sofs : S) (laz : Laze S) (q r : Nomm) (lay : Nomm → Lay → Option Lay := layOf) :
    Option (Option (Laze S)) :=
  let rest : Laze S := ⟨SureO.bunt, laz.ents⟩
  (lazeWant rest).bind fun w => (lay q Lay.p).bind fun a => (lay r Lay.p).bind fun b =>
    let lo := laxOrd w a b
    (lazeSoftOk sofs lo rest.ents).map fun ok =>
      if !ok then Option.none else some ⟨⟨uniOrd laz.sure.ned lo, laz.sure.lok⟩, []⟩

/-! ## `+run-shape` -/

/-- The goal `simple` (what `+simple-next` does to the goal). -/
def simpleS : GoalS S → Laze S
  | GoalS.next l => l
  | _ => thisL

/-- `done` of `+run-shape`: the need of a product that is returned (`+done-next`), `[[(rets-ord mine.gen) ~] ~]`.
At the shape `~` it is `thisL`. -/
def doneL (mine : Rets) : Laze S := nedL (retsOrd mine)

/-- The goal `simple` of a function that returns in the shape `mine`: `done` at `%done`. -/
def simpleSM (mine : Rets) : GoalS S → Laze S
  | GoalS.next l => l
  | GoalS.done => doneL mine
  | GoalS.pick => thisL

/-- The case `[^ *]` under `[%next laz]`. -/
def consNext (env : ShapeEnv) (rp rq : GoalS S → SM S (Laze S)) (p q : Nomm) (laz : Laze S) :
    SM S (Laze S) := do
  let (hed, tel) ← shLiftS (lazeSplit laz)
  let hed ← lazePast env hed q
  let l2 ← rq (GoalS.next tel)
  let l2 ← lazePast env l2 p
  let l1 ← rp (GoalS.next hed)
  lazeCopyM l1 l2

/-- The second path of the case `%6`: the branches under `gb`, the test under `%pick`. -/
def sixBranch (rp rq rr : GoalS S → SM S (Laze S)) (gb : GoalS S) : SM S (Laze S) := do
  let l1 ← rr gb
  let l0 ← rq gb
  let lazy ← lazeSect l0 l1
  let lc ← rp GoalS.pick
  lazeCopyM lc lazy

/-- The case `%6` under `[%next laz]` (Hoon line 5303): where the goal has entries that need something, the
branches are run for the need of `+laze-lerf`, or for `this` where it gives none; the second run of the case
is its second path with that goal as it is (the goal has no entry). -/
def sixShape (rp rq rr : GoalS S → SM S (Laze S)) (q r : Nomm) (laz : Laze S)
    (lay : Nomm → Lay → Option Lay := layOf) : SM S (Laze S) :=
  if !(noneEq (⟨SureO.bunt, laz.ents⟩ : Laze S)) then do
    let st ← get
    let ler ← shLiftS (lazeLerf st.sofs laz q r lay)
    match ler with
    | some l => sixBranch rp rq rr (GoalS.next l)
    | Option.none => sixBranch rp rq rr (GoalS.next thisL)
  else sixBranch rp rq rr (GoalS.next ⟨laz.sure, []⟩)

/-- **`+run-shape`**. -/
def runShape (env : ShapeEnv) : Nomm → GoalS S → SM S (Laze S)
  | Nomm.cons p q, goal =>
    match goal with
    | GoalS.pick => do
      let l2 ← runShape env q (GoalS.next noneL)
      let l2 ← lazePast env l2 p
      let l1 ← runShape env p (GoalS.next noneL)
      lazeCopyM l1 l2
    | GoalS.done => consNext env (runShape env p) (runShape env q) p q (doneL env.mine)
    | GoalS.next laz => consNext env (runShape env p) (runShape env q) p q laz
  | Nomm.n0 ax, goal =>
    if ax = 0 then pure noneL else if ax = 1 then pure (simpleSM env.mine goal) else shLiftS (lazeFrom ax (simpleSM env.mine goal))
  | Nomm.n1 _, _ => pure noneL
  | Nomm.n2 p q info, goal =>
    match info with
    | Option.none => do
      let lf ← runShape env q (GoalS.next thisL)
      let lf ← lazePast env lf p
      let ls ← runShape env p (GoalS.next thisL)
      lazeCopyM ls lf
    | some (b, k, a) => do
      let pu ← shLiftS (env.pure b)
      let drop := pu && (match goal with | GoalS.next l => noneEq l | _ => false)
      let lf ← (if safeFolFol q then pure noneL else runShape env q (GoalS.next noneL) : SM S (Laze S))
      let lf ← lazePast env lf p
      let ls ← (if drop then runShape env p (GoalS.next noneL) else do
        let ned ← (match k with
          | some (Noun.cell _ _) => pure NeedOrd.this
          | _ => shLiftS (env.need b) : SM S NeedOrd)
        let sur := if env.jet b then NeedOrd.none else env.sure b
        let soft ← shLiftS (softTest env p q b k a ned sur)
        if !soft then runShape env p (GoalS.next (nedL ned)) else do
          let i ← idS
          putSofs i
          let e ← shLiftS (lazeEntNe ⟨i, [], ⟨ned, HoonSet.empty⟩⟩)
          runShape env p (GoalS.next ⟨SureO.bunt, [e]⟩) : SM S (Laze S))
      lazeCopyM ls lf
  | Nomm.n3 p, goal =>
    match goal with
    | GoalS.next l => if noneEq l then runShape env p goal else runShape env p (GoalS.next thisL)
    | _ => runShape env p (GoalS.next thisL)
  | Nomm.n4 p, _ => runShape env p (GoalS.next thisL)
  | Nomm.n5 p q, _ => do
    let lq ← runShape env q (GoalS.next thisL)
    let lq ← lazePast env lq p
    let lp ← runShape env p (GoalS.next thisL)
    lazeCopyM lp lq
  | Nomm.n6 p q r, goal =>
    match goal with
    | GoalS.next laz => sixShape (runShape env p) (runShape env q) (runShape env r) q r laz (layOfR env.rets)
    | g => sixBranch (runShape env p) (runShape env q) (runShape env r) g
  | Nomm.n7 p q, goal => do
    let l ← runShape env q goal
    runShape env p (GoalS.next l)
  | Nomm.n10 a v q, goal => do
    let (don, rec) ← shLiftS (lazeInto a (simpleSM env.mine goal))
    let rec ← lazePast env rec v
    let lDon ← runShape env v (GoalS.next don)
    let lDon ← lazePast env lDon q
    let lRec ← runShape env q (GoalS.next rec)
    lazeCopyM lRec lDon
  | Nomm.n11s tag q _, goal =>
    if !hintStatic tag then runShape env q goal else do
    let gol ← lazePastIf env (simpleSM env.mine goal) q
    let lf ← runShape env q (GoalS.next gol)
    let i ← idS
    pure (lazeBound i lf)
  | Nomm.n11d tag h q _, goal =>
    if !hintDynamic tag then do
      let lf ← runShape env q goal
      if safeNomm h then pure lf else do
      let lf ← lazePast env lf h
      let lt ← runShape env h (GoalS.next noneL)
      lazeCopyM lt lf
    else do
      let gol ← lazePastIf env (simpleSM env.mine goal) q
      let lf ← runShape env q (GoalS.next gol)
      let i ← idS
      let lt ← runShape env h (GoalS.next thisL)
      lazeCopyM lt (lazeBound i lf)
  | Nomm.mean p b q _ k, goal => do
    let gol ← lazePastIf env (simpleSM env.mine goal) q
    let lf ← runShape env q (GoalS.next gol)
    let i ← idS
    let kon ← shLiftS (meanKonstS env b)
    let ned ← (if kon then pure NeedOrd.none else shLiftS (env.need b) : SM S NeedOrd)
    let snd ← shLiftS (soundS env p ned)
    let la ← (if snd then pure (nedL ned) else do
      let j ← idS
      putSofs j
      let e ← shLiftS (lazeEntNe ⟨j, [], ⟨ned, HoonSet.empty⟩⟩)
      pure ⟨SureO.bunt, [e]⟩ : SM S (Laze S))
    let lt ← runShape env p (GoalS.next la)
    lazeCopyM lt (lazeBound i lf)
  | Nomm.n12 p q, _ => do
    let lq ← runShape env q (GoalS.next thisL)
    let lq ← lazePast env lq p
    let lp ← runShape env p (GoalS.next thisL)
    lazeCopyM lp lq

/-! ## `+laze-to-inter1`, `+laze-collapse`, `+laze-may` -/

/-- **`+laze-to-inter1`**: `+ways-to-inter1` on a `laze` (the sure needs are ordered
already). -/
def lazeToI1 (laz : Laze S) : Option (I1 S) :=
  let ents : List (WayEnt S) := laz.ents.map fun e => (e.way, e.sure.ned, e.sure.lok)
  waysToI1 (waysFuel ents) laz.sure.ned laz.sure.lok ents

/-- **`+laze-collapse`** before its `+held-out`, with fuel for the fixed point of
`+inter2-collapse`. -/
def lazeCollapse (fuel : Nat) (laz : Laze S) (less : Lore) : Option NeedOrd :=
  (lazeToI1 laz).bind fun i1 => (i12 less.les i1).bind fun intr => (inter2Collapse fuel intr less).map (laxOut true)

mutual
/-- The trap of `+laze-may`: the `+roll` over the forks from the sure need. -/
def mayGo : I2 → NeedOrd
  | I2.mk s f => mayF f s
def mayF : List (I2 × I2) → NeedOrd → NeedOrd
  | [], acc => acc
  | (y, n) :: r, acc => mayF r (uniOrd (uniOrd acc (mayGo y)) (mayGo n))
end

/-- **`+laze-may`** before its `+held-out`. -/
def lazeMay (laz : Laze S) (less : Cape) : Option NeedOrd :=
  (lazeToI1 laz).bind fun i1 => (i12 less i1).map fun intr => laxOut true (mayGo intr)

/-- **`+laze-may`**: the shape of `lazeMay`, through `+held-out` under what every call site makes anew. -/
def lazeMayH (laz : Laze S) (less : Cape) (fre : Cape) : Option NeedOrd :=
  (lazeMay laz less).bind fun n => heldOut n fre

/-- **`+laze-collapse` before its `+held-out`, to its fixed point**: `lazeCollapse` at `fixFuel` of its first tree
(as `shapeColT`). -/
def lazeCollapseT (laz : Laze S) (less : Lore) : Option NeedOrd :=
  lazeCollapse (colFuel ((lazeToI1 laz).bind (i12 less.les))) laz less

/-- **`+laze-collapse`**: the shape of `lazeCollapseT`, through `+held-out` under what every call site makes anew
(as `shapeColH`). -/
def lazeCollapseH (laz : Laze S) (less : Lore) (fre : Cape) : Option NeedOrd :=
  (lazeCollapseT laz less).bind fun n => heldOut n fre

/-- The start state of `+run-shape` in `member`: `id-gen` and `sofs` of the bunt `line-short`. -/
def rsSt0 : RSt S := ⟨0, HoonSet.empty⟩

end Comp
end SkaModel
end Formalization
