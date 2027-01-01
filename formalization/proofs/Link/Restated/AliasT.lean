import proofs.Link.Restated.TopoSet
import proofs.Link.State.JugLaws
import proofs.Link.Library.JugOps
import proofs.Sound.Optimizer.OptAliasBrz
import proofs.Sound.Optimizer.OptAliasPick

/-!
# `+alias` typed as the Hoon's state: the restated function

```hoon
++  alias
  |=  [n-args=@ud blocks=(map @uwoo blob) rev=(jar @uwoo @uwoo) topo=(list @uwoo)]
  =|  $=  gen
      $:  new=(map @uwoo blob)
          old=(map @uvre @uvre)  ::  eliminated register -> its alias
          info=(map @uwoo (map @uvre info-reg))
          imms=(map @uwoo (jug * @uvre))
          info-local=(map @uvre info-reg)
          imms-local=(jug * @uvre)
          rev=(jug @uwoo @uwoo)
          folded=_|   ::  a branch or a block was eliminated
      ==
```

The model `aliasM` (`proofs/Sound/Optimizer/OptAliasModel.lean`) keeps `old`, `info-local`, `imms-local`, `info`, `imms`,
`rev` as FUNCTIONS and the sets `hed-of`, `tel-of` as lists; the Nock run holds maps, sets and jugs.  This file
has the restated function, in the shape the Nock computes, on the classes of the tree:

* atom-keyed maps on `HoonMap` (`old`, `info-local`, `info`, `imms`, `new`);
* sets of registers, the jug `imms-local` (its keys are ANY noun: `TKey Noun`) and the jug `rev` on `Treap M`
  (`Jug.getJu`, `Jug.putJu` of `proofs/Link/State/Jug.lean`, `delJuB` of `proofs/Link/Library/JugOps.lean`).

TWO functions of the Hoon follow the SHAPE of their treaps and are parameters of the restated function:

* `ji` = `join-info`: it returns an equal subtree as it is, and `join-reg x x` is not `x` when
  `has-imm.x` is a loobean and `is-loob.x` is `|`; so its value is not a function of the contents of the maps.
* `jm` = `join-imms`: the same recursion; its value is a function of the MEMBERS of the two jugs
  (an empty set of an equal subtree is kept, elsewhere dropped).

What the refinement asks of them is in `proofs/Link/Restated/AliasRel.lean` (`JoinLaw`, `JoinImmsLaw`): theorems
about the instance, no premise of a caller.

The restated function, arm by arm: `rnT` (`rn`), `joinRegT` (`join-reg`), `paramInfoT` (`param-info`), `aliasOpT` (the
gate of the `+roll` over the body, on `gen`), `aliasBodyT`, `aliasFinT` (the end), `aliasStartT`, `aliasStartImmsT`,
`entryInfoT`, `edgesOf`, `aliasParsT` (the parameter loop, with its `out`), `aliasBlockT`, `aliasWalkT`,
`aliasT`.  A function that changes a part of `gen` is written on that part (`aliasOpB` on `old`, `info-local`,
`imms-local`; `aliasFinB` on `rev`, `folded`) and lifted to `gen`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

variable {Map : Type → Type} [HoonMap Map] {M : Type → Type → Type} [Treap M] [TKey Nat] [TKey Noun]

/-! ## `info-reg` -/

/-- `info-reg` with `hed-of`, `tel-of` as sets. -/
structure InfoRegT (M : Type → Type → Type) where
  isCell : Bool
  isLoob : Bool
  hedOf : M Nat Unit
  telOf : M Nat Unit
  hasHed : Option Nat
  hasTel : Option Nat
  decOf : Option Nat
  hasImm : Option Noun

/-- `*info-reg`. -/
def InfoRegT.bunt : InfoRegT M := ⟨false, false, Treap.empty, Treap.empty, none, none, none, none⟩

/-- `?=([~ ?] has-imm)`. -/
def InfoRegT.loobImm (a : InfoRegT M) : Bool :=
  match a.hasImm with
  | some (Noun.atom 0) | some (Noun.atom 1) => true
  | _ => false

/-- `?=([~ ^] has-imm)`. -/
def InfoRegT.cellImm (a : InfoRegT M) : Bool :=
  match a.hasImm with
  | some (Noun.cell _ _) => true
  | _ => false

/-- `?=([~ @] has-imm)`. -/
def InfoRegT.atomImm (a : InfoRegT M) : Bool :=
  match a.hasImm with
  | some (Noun.atom _) => true
  | _ => false

/-- `n.s` of a set that is not `~`: the root of its treap, the first key that `+rep:in` visits. -/
def rootOf (s : M Nat Unit) : Nat :=
  match Treap.rap s with
  | (k, _) :: _ => k
  | [] => 0

/-- The choice of the model: the root of the set of a list (`Ana.pickR M` at the instance `Ana.tkeyNat`). -/
def pickT (M : Type → Type → Type) [Treap M] [TKey Nat] (l : List Nat) : Nat := rootOf (Treap.silt l : M Nat Unit)

/-- `+int:in`: the members of `a` that are in `b`. -/
def intIn (a b : M Nat Unit) : M Nat Unit :=
  (Treap.tap a).foldl (fun s p => if Treap.has b p.1 then Treap.put s p.1 () else s) Treap.empty

/-- **`join-reg`.** -/
def joinRegT (a b : InfoRegT M) : InfoRegT M where
  isCell := a.isCell && b.isCell
  isLoob := (a.isLoob || a.loobImm) && (b.isLoob || b.loobImm)
  hedOf := intIn a.hedOf b.hedOf
  telOf := intIn a.telOf b.telOf
  hasHed := if a.hasHed = b.hasHed then a.hasHed else none
  hasTel := if a.hasTel = b.hasTel then a.hasTel else none
  decOf := if a.decOf = b.decOf then a.decOf else none
  hasImm := if a.hasImm = b.hasImm then a.hasImm else none

/-- **`param-info`.** -/
def paramInfoT (ins : List (Option (InfoRegT M))) : InfoRegT M :=
  match ins.filterMap id with
  | [] => InfoRegT.bunt
  | h :: t =>
    let joined := t.foldl (fun b a => joinRegT a b) h
    if (ins.filterMap id).length = ins.length then joined
    else { joined with hedOf := Treap.empty, telOf := Treap.empty, hasHed := none, hasTel := none, decOf := none }

/-! ## The state -/

/-- The state `gen` of the walk, typed as the Hoon's. -/
structure AGenT (Map : Type → Type) (M : Type → Type → Type) where
  new : Map Blob
  old : Map Nat
  info : Map (Map (InfoRegT M))
  imms : Map (M Noun (M Nat Unit))
  infoLocal : Map (InfoRegT M)
  immsLocal : M Noun (M Nat Unit)
  rev : M Nat (M Nat Unit)
  folded : Bool

/-- The part of `gen` that the body changes: `old`, `info-local`, `imms-local`. -/
structure ABodyT (Map : Type → Type) (M : Type → Type → Type) where
  old : Map Nat
  loc : Map (InfoRegT M)
  imml : M Noun (M Nat Unit)

def AGenT.body (gen : AGenT Map M) : ABodyT Map M := ⟨gen.old, gen.infoLocal, gen.immsLocal⟩

def AGenT.withBody (gen : AGenT Map M) (st : ABodyT Map M) : AGenT Map M :=
  { gen with old := st.old, infoLocal := st.loc, immsLocal := st.imml }

/-- **`rn`**: `(~(gut by old.gen) r r)`. -/
def rnT (old : Map Nat) (r : Nat) : Nat := (HoonMap.get old r).getD r

/-- `+jab:by`: crashes on a missing key. -/
def jabT {ν : Type} (m : Map ν) (k : Nat) (g : ν → ν) : Option (Map ν) :=
  (HoonMap.get m k).map fun v => HoonMap.put m k (g v)

/-! ## The body -/

/-- One op of the body on `old`, `info-local`, `imms-local`: the op kept (renamed) or `none` if dropped. -/
def aliasOpB (st : ABodyT Map M) : Pole → Option (Option Pole × ABodyT Map M)
  | Pole.imm n d =>
    let res := getJu st.imml n
    if !(Treap.tap res).isEmpty then some (none, { st with old := HoonMap.put st.old d (rootOf res) })
    else some (some (Pole.imm n d),
      { st with loc := HoonMap.put st.loc d { (InfoRegT.bunt : InfoRegT M) with hasImm := some n },
                imml := putJu st.imml n d })
  | Pole.mov s d => some (none, { st with old := HoonMap.put st.old d (rnT st.old s) })
  | Pole.inc s d =>
    let arg := rnT st.old s
    (HoonMap.get st.loc arg).bind fun ai =>
    match ai.decOf with
    | some x => some (none, { st with old := HoonMap.put st.old d x })
    | none =>
      (jabT (HoonMap.put st.loc d InfoRegT.bunt) arg fun i => { i with decOf := some d }).map fun loc =>
        (some (Pole.inc arg d), { st with loc := loc })
  | Pole.con h t d =>
    let h' := rnT st.old h
    let t' := rnT st.old t
    (HoonMap.get st.loc h').bind fun hi => (HoonMap.get st.loc t').bind fun ti =>
    let inter := intIn hi.hedOf ti.telOf
    if !(Treap.tap inter).isEmpty then some (none, { st with old := HoonMap.put st.old d (rootOf inter) })
    else
      (jabT (HoonMap.put st.loc d
          { (InfoRegT.bunt : InfoRegT M) with hasHed := some h', hasTel := some t', isCell := true }) h'
          fun i => { i with hedOf := Treap.put i.hedOf d () }).bind fun l1 =>
      (jabT l1 t' fun i => { i with telOf := Treap.put i.telOf d () }).map fun l2 =>
        (some (Pole.con h' t' d), { st with loc := l2 })
  | Pole.hed s d =>
    let arg := rnT st.old s
    (HoonMap.get st.loc arg).bind fun ai =>
    match ai.hasHed with
    | some x => some (none, { st with old := HoonMap.put st.old d x })
    | none =>
      (jabT (HoonMap.put st.loc d
          { (InfoRegT.bunt : InfoRegT M) with hedOf := Treap.put Treap.empty arg () }) arg
          fun i => { i with hasHed := some d }).map fun loc =>
        (some (Pole.hed arg d), { st with loc := loc })
  | Pole.tal s d =>
    let arg := rnT st.old s
    (HoonMap.get st.loc arg).bind fun ai =>
    match ai.hasTel with
    | some x => some (none, { st with old := HoonMap.put st.old d x })
    | none =>
      (jabT (HoonMap.put st.loc d
          { (InfoRegT.bunt : InfoRegT M) with telOf := Treap.put Treap.empty arg () }) arg
          fun i => { i with hasTel := some d }).map fun loc =>
        (some (Pole.tal arg d), { st with loc := loc })
  | Pole.cel p =>
    let arg := rnT st.old p
    (HoonMap.get st.loc arg).bind fun ai =>
    if ai.isCell then some (none, st)
    else (jabT st.loc arg fun i => { i with isCell := true }).map fun loc =>
      (some (Pole.cel arg), { st with loc := loc })
  | Pole.lob p =>
    let arg := rnT st.old p
    (HoonMap.get st.loc arg).bind fun ai =>
    if ai.isLoob || ai.loobImm then some (none, st)
    else (jabT st.loc arg fun i => { i with isLoob := true }).map fun loc =>
      (some (Pole.lob arg), { st with loc := loc })
  | Pole.equ l r =>
    if rnT st.old l = rnT st.old r then some (none, st)
    else some (some (Pole.equ (rnT st.old l) (rnT st.old r)), st)
  | Pole.hsp n f => some (some (Pole.hsp n f), st)
  | Pole.hse n f => some (some (Pole.hse n f), st)
  | Pole.hdp n p f => some (some (Pole.hdp n (rnT st.old p) f), st)
  | Pole.hde n p f => some (some (Pole.hde n (rnT st.old p) f), st)
  | Pole.hmp a v f => some (some (Pole.hmp a (v.map (rnT st.old)) f), st)
  | Pole.htp n p f => some (some (Pole.htp n (rnT st.old p) f), st)
  | Pole.hcp n f => some (some (Pole.hcp n f), st)
  | Pole.hte => some (some Pole.hte, st)
  | Pole.spy e p d =>
    some (some (Pole.spy (rnT st.old e) (rnT st.old p) d), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.nok u f d =>
    some (some (Pole.nok (rnT st.old u) (rnT st.old f) d), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.cal a v d =>
    some (some (Pole.cal a (v.map (rnT st.old)) d), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.caf a v d n =>
    some (some (Pole.caf a (v.map (rnT st.old)) d n), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.cam a v d k =>
    some (some (Pole.cam a (v.map (rnT st.old)) d k), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.csl a s d =>
    some (some (Pole.csl a (rnT st.old s) d), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.csf a s d n =>
    some (some (Pole.csf a (rnT st.old s) d n), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.csm a s d k =>
    some (some (Pole.csm a (rnT st.old s) d k), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })
  | Pole.rtl i d => some (some (Pole.rtl i d), { st with loc := HoonMap.put st.loc d InfoRegT.bunt })

/-- The steps of the body on the part of `gen` it changes, the ops kept in REVERSED order (`body-new`). -/
def aliasStepB (acc : List Pole × ABodyT Map M) (op : Pole) : Option (List Pole × ABodyT Map M) :=
  (aliasOpB acc.2 op).map fun r => (r.1.toList ++ acc.1, r.2)

/-- **The gate of the `+roll` over the body**, on `[body-new gen]`. -/
def aliasOpT (acc : List Pole × AGenT Map M) (op : Pole) : Option (List Pole × AGenT Map M) :=
  (aliasStepB (acc.1, acc.2.body) op).map fun r => (r.1, acc.2.withBody r.2)

/-- **The body**: the `+roll`, then `[(flop -<) ->]`. -/
def aliasBodyT (gen : AGenT Map M) (body : List Pole) : Option (List Pole × AGenT Map M) :=
  (body.foldlM aliasOpT ([], gen)).map fun r => (r.1.reverse, r.2)

/-! ## The end -/

/-- A two-way end folded to a hop to `go`, the edge to `cut` deleted unless it is `go`. -/
def aliasFoldT (rev : M Nat (M Nat Unit)) (o go cut : Nat) : Termin × M Nat (M Nat Unit) × Bool :=
  (Termin.hop { args := [], there := go }, if go = cut then rev else delJuB rev cut o, true)

/-- The end on `rev`, `folded`. -/
def aliasFinB (old : Map Nat) (loc : Map (InfoRegT M)) (rev : M Nat (M Nat Unit)) (f : Bool) (o : Nat) :
    Termin → Option (Termin × M Nat (M Nat Unit) × Bool)
  | Termin.clq s z o' =>
    if z.args ≠ [] ∨ o'.args ≠ [] then none else
    let c := rnT old s
    (HoonMap.get loc c).map fun ic =>
    if ic.isCell || ic.cellImm then aliasFoldT rev o z.there o'.there
    else if ic.isLoob || ic.atomImm then aliasFoldT rev o o'.there z.there
    else (Termin.clq c z o', rev, f)
  | Termin.eqq l r z o' =>
    if z.args ≠ [] ∨ o'.args ≠ [] then none else
    if rnT old l ≠ rnT old r then some (Termin.eqq (rnT old l) (rnT old r) z o', rev, f)
    else some (aliasFoldT rev o z.there o'.there)
  | Termin.brn s z o' =>
    if z.args ≠ [] ∨ o'.args ≠ [] then none else
    let c := rnT old s
    (HoonMap.get loc c).map fun ic =>
    match ic.hasImm with
    | none => if ic.isLoob then (Termin.brz c z o', rev, true) else (Termin.brn c z o', rev, f)
    | some (Noun.atom 0) => aliasFoldT rev o z.there o'.there
    | some (Noun.atom 1) => aliasFoldT rev o o'.there z.there
    | some _ => (Termin.bom none, delJuB (delJuB rev o'.there o) z.there o, f)
  | Termin.brz s z o' =>
    if z.args ≠ [] ∨ o'.args ≠ [] then none else
    let c := rnT old s
    (HoonMap.get loc c).map fun ic =>
    let zero : Option Bool := match ic.hasImm with
      | some v => some (decide (v = Noun.atom 0))
      | none => if ic.isCell then some false else none
    match zero with
    | none => (Termin.brz c z o', rev, f)
    | some true => aliasFoldT rev o z.there o'.there
    | some false => aliasFoldT rev o o'.there z.there
  | Termin.hop t => some (Termin.hop { t with args := t.args.map (Option.map (rnT old)) }, rev, f)
  | Termin.jmp a v => some (Termin.jmp a (v.map (rnT old)), rev, f)
  | Termin.jmf a v n => some (Termin.jmf a (v.map (rnT old)) n, rev, f)
  | Termin.jsp a s => some (Termin.jsp a (rnT old s), rev, f)
  | Termin.jsf a s n => some (Termin.jsf a (rnT old s) n, rev, f)
  | Termin.don s => some (Termin.don (rnT old s), rev, f)
  | Termin.dox v n => some (Termin.dox (v.map (rnT old)) n, rev, f)
  | Termin.bom b => some (Termin.bom b, rev, f)
  | Termin.lti n s z o' => some (Termin.lti n s z o', rev, f)

/-- **The end**, on `gen`. -/
def aliasFinT (gen : AGenT Map M) (o : Nat) (fin : Termin) : Option (Termin × AGenT Map M) :=
  (aliasFinB gen.old gen.infoLocal gen.rev gen.folded o fin).map fun r =>
    (r.1, { gen with rev := r.2.1, folded := r.2.2 })

/-! ## The start of a block -/

section start

variable (ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M))
  (jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit))

/-- The facts at the start of a block with predecessors `pre`: the join, then the refinement after a
one-predecessor `%brn`, `%brz`, `%clq`. -/
def aliasStartT (info : Map (Map (InfoRegT M))) (new : Map Blob) (o : Nat) : List Nat → Option (Map (InfoRegT M))
  | [] => none
  | p :: t =>
    (HoonMap.get info p).bind fun i0 =>
    (t.foldlM (fun acc o1 => (HoonMap.get info o1).map fun i1 => ji acc i1) i0).bind fun inf =>
    if t ≠ [] then some inf else
    (HoonMap.get new p).bind fun pb =>
    match pb.fin with
    | Termin.brn s z o' =>
      if z.there = o ∧ o'.there ≠ o then jabT inf s fun i => { i with hasImm := some (Noun.atom 0) }
      else if o'.there = o ∧ z.there ≠ o then jabT inf s fun i => { i with hasImm := some (Noun.atom 1) }
      else if z.there = o'.there ∧ z.there = o then jabT inf s fun i => { i with isLoob := true }
      else none
    | Termin.brz s z o' =>
      if z.there = o ∧ o'.there ≠ o then jabT inf s fun i => { i with hasImm := some (Noun.atom 0) }
      else if o'.there = o ∧ z.there ≠ o then
        (HoonMap.get inf s).bind fun si =>
          if si.isLoob then jabT inf s fun i => { i with hasImm := some (Noun.atom 1) } else some inf
      else some inf
    | Termin.clq s z o' =>
      if z.there = o ∧ o'.there ≠ o then jabT inf s fun i => { i with isCell := true }
      else if o'.there = o then some inf else none
    | _ => some inf

/-- The immediates at the start of a block. -/
def aliasStartImmsT (imms : Map (M Noun (M Nat Unit))) : List Nat → Option (M Noun (M Nat Unit))
  | [] => some Treap.empty
  | p :: t =>
    (HoonMap.get imms p).bind fun m0 => t.foldlM (fun acc o1 => (HoonMap.get imms o1).map fun m1 => jm acc m1) m0

end start

/-- The facts of the entry block: `*info-reg` for `0 .. n-args - 1`. -/
def entryInfoT (nargs : Nat) : Map (InfoRegT M) :=
  (List.range nargs).foldl (fun m r => HoonMap.put m r InfoRegT.bunt) HoonMap.empty

/-- The edges into `o`: each predecessor with the arguments of each of its jumps to `o`. -/
def edgesOf (new : Map Blob) (o : Nat) (pre : List Nat) : Option (List (Nat × List (Option Nat))) :=
  (pre.mapM fun p => (HoonMap.get new p).map fun pb =>
    (getJmps pb.fin).filterMap fun j => if j.there = o then some (p, j.args) else none).map List.flatten

/-- The facts of the argument of one edge: `?>  ?=(^ args)`. -/
def aliasInT (info : Map (Map (InfoRegT M))) : Nat × List (Option Nat) → Option (Option (InfoRegT M))
  | (_, []) => none
  | (_, none :: _) => some none
  | (p, some u :: _) => ((HoonMap.get info p).bind fun ip => HoonMap.get ip u).map some

/-- The parameter loop on `info-local`, with its `out`. -/
def aliasParsB (info : Map (Map (InfoRegT M))) :
    List Nat → List Nat → List (Nat × List (Option Nat)) → Map (InfoRegT M) → Option (List Nat × Map (InfoRegT M))
  | out, [], _, loc => some (out.reverse, loc)
  | out, x :: ps, edges, loc =>
    (edges.mapM (aliasInT info)).bind fun ins =>
    aliasParsB info (x :: out) ps (edges.map fun e => (e.1, e.2.tail)) (HoonMap.put loc x (paramInfoT ins))

/-- **The parameter loop**, on `gen`: `[par-new gen]`. -/
def aliasParsT (gen : AGenT Map M) (out ps : List Nat) (edges : List (Nat × List (Option Nat))) :
    Option (List Nat × AGenT Map M) :=
  (aliasParsB gen.info out ps edges gen.infoLocal).map fun r => (r.1, { gen with infoLocal := r.2 })

/-! ## The walk -/

section walk

variable (ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M))
  (jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit))

/-- `pre`: `~(tap in (~(get ju rev.gen) o))`. -/
def preOf (rev : M Nat (M Nat Unit)) (o : Nat) : List Nat := (Treap.tap (getJu rev o)).map Prod.fst

/-- **One block of `topo`.** -/
def aliasBlockT (nargs : Nat) (bl : Map Blob) (gen : AGenT Map M) (o : Nat) : Option (AGenT Map M) :=
  let pre := preOf gen.rev o
  if pre = [] ∧ o ≠ 0 then
    (HoonMap.get bl o).map fun b =>
      { gen with folded := true, rev := (getJmps b.fin).foldl (fun acc j => delJuB acc j.there o) gen.rev }
  else
  (if pre = [] then some (entryInfoT nargs) else aliasStartT ji gen.info gen.new o pre).bind fun inf =>
  (aliasStartImmsT jm gen.imms pre).bind fun imms =>
  (HoonMap.get bl o).bind fun b =>
  (edgesOf gen.new o pre).bind fun edges =>
  (aliasParsT { gen with infoLocal := inf, immsLocal := imms } [] b.par edges).bind fun rp =>
  (aliasBodyT rp.2 b.body).bind fun rb =>
  (aliasFinT rb.2 o b.fin).map fun rf =>
    { rf.2 with new := HoonMap.put rf.2.new o { par := rp.1, body := rb.1, fin := rf.1 }
                info := HoonMap.put rf.2.info o rf.2.infoLocal
                imms := HoonMap.put rf.2.imms o rf.2.immsLocal }

/-- **The walk over `topo`.** -/
def aliasWalkT (nargs : Nat) (bl : Map Blob) : List Nat → AGenT Map M → Option (AGenT Map M)
  | [], gen => some gen
  | o :: topo, gen => (aliasBlockT ji jm nargs bl gen o).bind fun gen' => aliasWalkT nargs bl topo gen'

/-- `(~(run by rev) (bake silt (list @uwoo)))`: the jar as a jug. -/
def revJugT [MapKeys Map] (rev : Map (List Nat)) : M Nat (M Nat Unit) :=
  (MapKeys.keys rev).foldl (fun a k =>
    match HoonMap.get rev k with
    | some l => Treap.put a k (Treap.silt l)
    | none => a) Treap.empty

/-- The state at the start of the walk. -/
def aliasInitT [MapKeys Map] (rev : Map (List Nat)) : AGenT Map M :=
  { new := HoonMap.empty, old := HoonMap.empty, info := HoonMap.empty, imms := HoonMap.empty,
    infoLocal := HoonMap.empty, immsLocal := Treap.empty, rev := revJugT rev, folded := false }

/-- **`+alias`** typed as the Hoon's state: `[folded new]`. -/
def aliasT [MapKeys Map] (nargs : Nat) (bl : Map Blob) (rev : Map (List Nat)) (topo : List Nat) :
    Option (Bool × Map Blob) :=
  (aliasWalkT ji jm nargs bl topo (aliasInitT rev)).map fun g => (g.folded, g.new)

end walk

end Link
end Formalization
