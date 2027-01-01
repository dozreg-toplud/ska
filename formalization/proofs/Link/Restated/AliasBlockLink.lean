import proofs.Link.Restated.AliasWalkLink
import proofs.Link.Restated.TopoSet
import proofs.Link.Restated.MiddleLink
import proofs.Link.Restated.BindLink

/-!
# The walk of `+alias` (the arm `$` of its `|^`): the model in the Hoon's steps, and the cut of a run at a phase

The trap `s5/alias/$/^0/$` is one long formula: the predecessors, the dead block, the facts at the start (with the
refinement after a one-predecessor branch), the immediates, the parameters, the body, the end (thirteen terminators),
three `+put:by`, the loop.  Run as one script, the branches of the start multiply with the branches of the end.
Here the run is CUT at the two phases that branch (`refineL`, `finL`): `link_phase_cut PHASE ENC` proves, as a goal of
its own, that the part of the run that computes the phase returns `ENC args r` where the model's phase returned
`r`, and the rest of the run goes on from that value with `r` a variable.  The branches add, they do not multiply.

The model `aliasWalkL` is the restated function's `aliasWalkT` with `+get-jmps` as the Nock answers (`getJmpsH`), the
tests in the order of the Nock (one equation each), the gates of the folds as the closed bells state them.

The entry of the walk is in `proofs/generated/tools/linkgen/spec-34.txt`; the
gate of `+alias` over it is in `AliasGateLink.lean`.  The equation of `aliasWalkL` to the restated function is not
stated.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-! ## The cut -/

open Lean Elab Tactic Meta in
/-- **The cut of a run at a phase.**  The goal is `tbind (tbind X K1) K2 = _` (a push whose value `X` is still
running) and a hypothesis `h : PHASE args = some r` stands in the context.  Two goals: `X = some (Tone.zero (ENC
args r))` with `h` under the name `he` (the phase is run there, with its branches), and the goal with `X` replaced
by that value, `h` cleared (the rest of the run, `r` a variable). -/
elab "link_phase_cut " ph:ident ppSpace enc:ident : tactic => withMainContext do
  let phN ← realizeGlobalConstNoOverloadWithInfo ph
  let encN ← realizeGlobalConstNoOverloadWithInfo enc
  let g ← getMainGoal
  -- the goal of a phase (the first goal of an earlier cut, tagged `cut`) is not cut again
  if (← g.getTag).getRoot == `cut then throwError "link_phase_cut: the goal is a phase"
  let tgt ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := tgt.eq? | throwError "link_phase_cut: the goal is no equation"
  unless lhs.isAppOfArity ``tbind 2 do throwError "link_phase_cut: the run is no push"
  let x1 := lhs.getArg! 0
  unless x1.isAppOfArity ``tbind 2 do throwError "link_phase_cut: the pushed value is not running"
  let x := x1.getArg! 0
  -- where the run stands in `x`: at a call that no step has rewritten yet, the phase has not begun (the cut would
  -- claim the phase's value of an earlier part of the run)
  let mut hd := x
  while hd.isAppOfArity ``tbind 2 do hd := hd.getArg! 0
  if hd.isAppOf ``minkR then throwError "link_phase_cut: the run stands at a call"
  let mut found : Option (FVarId × Expr × Expr) := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, l, r) := t.eq? then
      -- (a hypothesis named `he` is the phase being run in the first goal of an earlier cut: not cut again)
      if l.getAppFn.isConstOf phN && r.isAppOfArity ``Option.some 2 && d.userName != `he then
        found := some (d.fvarId, l, r.getArg! 1)
  let some (h, l, r) := found | throwError "link_phase_cut: no hypothesis of the phase"
  -- the phase begins where the run first reads the phase's last argument (the end `fin.bob`, the list `t.pre`):
  -- the next step of the run (`stuckAt`) must hold it.  A push before the phase that waits for a fact of the
  -- context (`link_context`) or for a split is not the phase.
  let key := l.getAppArgs.back!
  let spot ← stuckAt x
  let env ← getEnv
  let same (e : Expr) : Bool := e == key || (match e with
    | .proj _ i s => (match key.getAppFn with
        | .const n _ => (match env.getProjectionFnInfo? n with
            | some info => info.i == i && key.getAppNumArgs == info.numParams + 1 && key.appArg! == s
            | none => false)
        | _ => false)
    | _ => false)
  unless (spot.find? same).isSome do throwError "link_phase_cut: the run does not stand at the input of the phase"
  let v ← mkAppM encN (l.getAppArgs.push r)
  let rhs ← mkAppM ``Option.some #[← mkAppM ``Tone.zero #[v]]
  let hm ← mkFreshExprSyntheticOpaqueMVar (← mkEq x rhs) `cut
  let rw ← g.rewrite tgt hm
  let g2 ← g.replaceTargetEq rw.eNew rw.eqProof
  let g1 ← hm.mvarId!.rename h `he
  let g2 ← (try g2.clear h catch _ => pure g2)
  replaceMainGoal ([g1, g2] ++ rw.mvarIds)

open Lean Elab Tactic in
/-- Holds in the goal of a phase (the first goal of a cut, tag `cut`), fails elsewhere: the steps that open the
phase's model stand behind it. -/
elab "link_in_phase" : tactic => do
  unless (← (← getMainGoal).getTag).getRoot == `cut do throwError "link_in_phase: the goal is no phase"

open Lean Elab Tactic in
/-- Holds outside the goals of the phases. -/
elab "link_outside_phase" : tactic => do
  if (← (← getMainGoal).getTag).getRoot == `cut then throwError "link_outside_phase: the goal is a phase"

open Lean Elab Tactic in
/-- (a tool of the search for a script) Runs the steps; where they fail, the error goes to the build's log under
the label, and the failure stays a failure. -/
elab "link_phase_debug " lbl:str " (" t:tacticSeq ")" : tactic => do
  let s ← saveState
  let n0 := (← getThe Core.State).messages.toList.length
  try evalTactic t
  catch e =>
    let mut m ← (match e with
      | .internal id _ => do pure s!"internal exception {← id.getName}"
      | _ => e.toMessageData.toString)
    for x in (← getThe Core.State).messages.toList.drop n0 do
      m := m ++ " ¶ LOGGED: " ++ ((← x.data.toString).take 600)
    s.restore
    IO.eprintln s!"LINKDEBUG {lbl.getString}: {((m.take 3000).replace "\n" " ¶ ")}"
    throw e

open Lean Elab Tactic Meta in
/-- The run asks whether a list that is a variable is empty (`wut (listNoun f l)`, or the test `l = []` that
`listNoun_nil_link` leaves of `=(~ l)`): the list is split. -/
elab "link_list_empty" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let isL (e : Expr) : Bool := e.isAppOfArity ``listNoun 3 && (e.getArg! 2).isFVar
  let some x := tgt.find? (fun e =>
      (e.isAppOfArity ``wut 1 && isL (e.getArg! 0))
      || (e.isAppOfArity ``ite 5 && (e.getArg! 1).isAppOfArity ``Eq 3 && ((e.getArg! 1).getArg! 1).isFVar
          && ((e.getArg! 1).getArg! 2).isAppOfArity ``List.nil 1))
    | throwError "link_list_empty: the run asks no list"
  let l := if x.isAppOfArity ``wut 1 then (x.getArg! 0).getArg! 2 else (x.getArg! 1).getArg! 1
  let s ← Term.exprToSyntax l
  evalTactic (← `(tactic| cases $s:term))

/-! ## Library links at the nouns of the walk -/

/-- **`+jab:by`** at a lens that sets `has-imm` (`|=(info-reg +<(has-imm `&))`, the same with `|`). -/
theorem jabImm_link (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k : Nat) (x : Noun) (v : InfoRegT FinMap)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun fc)) fp
      = some (Tone.zero (InfoRegT.toNoun { i with hasImm := some x }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc)))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k { v with hasImm := some x }))) :=
  jabByR_link lib InfoRegT.toNoun (fun i => { i with hasImm := some x }) m k v fp fs _ gul tr h hg

/-- **`+put:by`** into `new.gen`, the block by its three parts. -/
theorem putNew_link (lib : Lib) (m : TreapMap mugF Blob) (k : Nat) (par : List Nat) (body : List Pole) (fin : Termin)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (C (listNoun A par) (C (listNoun Pole.toNoun body) fin.toNoun)))
        (C by.battery (C (HoonMap.toNoun Blob.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k ⟨par, body, fin⟩))) :=
  putBy_link lib Blob.toNoun m k ⟨par, body, fin⟩ gul tr

/-- **`+put:by`** into `info.gen`. -/
theorem putInfo_link (lib : Lib) (m : InfoMaps) (k : Nat) (v : TreapMap mugF (InfoRegT FinMap)) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (HoonMap.toNoun InfoRegT.toNoun v))
        (C by.battery (C (infoMapsN m) layer2)))) by.put.battery
      = some (Tone.zero (infoMapsN (HoonMap.put m k v))) :=
  putBy_link lib (HoonMap.toNoun InfoRegT.toNoun) m k v gul tr

/-- **`+put:by`** into `imms.gen`. -/
theorem putImms_link (lib : Lib) (m : ImmsMaps) (k : Nat) (v : FinMap Noun (FinMap Nat Unit)) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (jugN v))
        (C by.battery (C (immsMapsN m) layer2)))) by.put.battery
      = some (Tone.zero (immsMapsN (HoonMap.put m k v))) :=
  putBy_link lib (fun s : FinMap Noun (FinMap Nat Unit) => jugN s) m k v gul tr

/-- **`+got:by`** of `info.gen` and of `imms.gen`. -/
theorem gotInfo_link (lib : Lib) (m : InfoMaps) (k : Nat) (v : TreapMap mugF (InfoRegT FinMap)) (gul : Noun)
    (tr : Trace) (h : HoonMap.get m k = some v) :
    minkR lib gul tr (C by.got.battery (C (A k) (C by.battery (C (infoMapsN m) layer2)))) by.got.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun v)) :=
  gotBy_link lib (HoonMap.toNoun InfoRegT.toNoun) m k v gul tr h

theorem gotImms_link (lib : Lib) (m : ImmsMaps) (k : Nat) (v : FinMap Noun (FinMap Nat Unit)) (gul : Noun)
    (tr : Trace) (h : HoonMap.get m k = some v) :
    minkR lib gul tr (C by.got.battery (C (A k) (C by.battery (C (immsMapsN m) layer2)))) by.got.battery
      = some (Tone.zero (jugN v)) :=
  gotBy_link lib (fun s : FinMap Noun (FinMap Nat Unit) => jugN s) m k v gul tr h

/-! ## The model -/

/-- The state `gen` at the classes of the link. -/
abbrev AGenL := AGenT (TreapMap mugF) FinMap

/-- `flag` under a name of its own: the walk never tests `folded.gen`, and a script must not split it (the
scripts split every closed test of the goal, and `flag b` is one). -/
def flagK (b : Bool) : Noun := flag b

theorem flagK_eq (b : Bool) : flagK b = flag b := rfl
theorem flagK_true : flagK true = A 0 := rfl
theorem flagK_false : flagK false = A 1 := rfl

/-- The noun of `gen`. -/
noncomputable def agenN (g : AGenL) : Noun :=
  C (HoonMap.toNoun Blob.toNoun g.new) (C (HoonMap.toNoun A g.old) (C (infoMapsN g.info) (C (immsMapsN g.imms)
    (C (HoonMap.toNoun InfoRegT.toNoun g.infoLocal) (C (jugN g.immsLocal) (C (jugN g.rev) (flagK g.folded)))))))

/-- The refinement of the facts after a one-predecessor `%brn`, `%brz`, `%clq`, on the terminator of the
predecessor; the tests in the order of the Nock. -/
noncomputable def refineFinL (o : Nat) (inf : TreapMap mugF (InfoRegT FinMap)) :
    Termin → Option (TreapMap mugF (InfoRegT FinMap))
  | Termin.brn s z o' =>
    if z.there = o then
      if o'.there = o then jabT inf s fun i => { i with isLoob := true }
      else jabT inf s fun i => { i with hasImm := some (A 0) }
    else
      if o'.there = o then jabT inf s fun i => { i with hasImm := some (A 1) }
      else none
  | Termin.brz s z o' =>
    if z.there = o then
      if o'.there = o then some inf
      else jabT inf s fun i => { i with hasImm := some (A 0) }
    else
      if o'.there = o then
        (HoonMap.get inf s).bind fun si =>
          if si.isLoob then jabT inf s fun i => { i with hasImm := some (A 1) } else some inf
      else some inf
  | Termin.clq s z o' =>
    if z.there = o then
      if o'.there = o then some inf
      else jabT inf s fun i => { i with isCell := true }
    else
      if o'.there = o then some inf else none
  | _ => some inf

/-- **The phase of the refinement** (`?^  t.pre  info  ..`), after the join over the predecessors `p :: t`. -/
noncomputable def refineL (g : AGenL) (o p : Nat) (inf : TreapMap mugF (InfoRegT FinMap)) :
    List Nat → Option (TreapMap mugF (InfoRegT FinMap))
  | _ :: _ => some inf
  | [] => (HoonMap.get g.new p).bind fun pb => refineFinL o inf pb.fin

/-- What the Nock of the phase returns: `[info gen]`. -/
noncomputable def refineV (g : AGenL) (_o _p : Nat) (_inf : TreapMap mugF (InfoRegT FinMap)) (_t : List Nat)
    (r : TreapMap mugF (InfoRegT FinMap)) : Noun :=
  C (HoonMap.toNoun InfoRegT.toNoun r) (agenN g)

/-- A two-way end folded to a hop to `go`; the edge to `cut` is deleted unless it is `go`. -/
noncomputable def foldL (g : AGenL) (o go cut : Nat) : Termin × AGenL :=
  (Termin.hop { args := [], there := go },
    { g with rev := if cut = go then g.rev else delJuB g.rev cut o, folded := true })

/-- The end `%dox` of a block with its registers renamed.  The Hoon reads `i.v.fin` of a `lest`: on an empty list
the Nock crashes. -/
def finDox (old : TreapMap mugF Nat) : List Nat → Rets → Option Termin
  | [], _ => none
  | r :: v, n => some (Termin.dox (rnT old r :: v.map (rnT old)) n)

/-- `finDox` where it returns: the list has a head.  The link script reads the phase by it. -/
theorem finDox_some {old : TreapMap mugF Nat} {v : List Nat} {n : Rets} {t : Termin} :
    finDox old v n = some t ↔ ∃ r w, v = r :: w ∧ Termin.dox (rnT old r :: w.map (rnT old)) n = t := by
  cases v with
  | nil => simp [finDox]
  | cons r w =>
    simp only [finDox, Option.some.injEq, List.cons.injEq]
    exact ⟨fun h => ⟨r, w, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => h1 ▸ h2 ▸ h⟩

/-- **The phase of the end**, on `gen`; the tests in the order of the Nock. -/
noncomputable def finL (g : AGenL) (o : Nat) : Termin → Option (Termin × AGenL)
  | Termin.clq s z o' =>
    if z.args = [] then
      if o'.args = [] then
        (HoonMap.get g.infoLocal (rnT g.old s)).bind fun ic =>
          if ic.isCell then some (foldL g o z.there o'.there)
          else if ic.cellImm then some (foldL g o z.there o'.there)
          else if ic.isLoob then some (foldL g o o'.there z.there)
          else if ic.atomImm then some (foldL g o o'.there z.there)
          else some (Termin.clq (rnT g.old s) z o', g)
      else none
    else none
  | Termin.eqq l r z o' =>
    if z.args = [] then
      if o'.args = [] then
        if rnT g.old l = rnT g.old r then some (foldL g o z.there o'.there)
        else some (Termin.eqq (rnT g.old l) (rnT g.old r) z o', g)
      else none
    else none
  | Termin.brn s z o' =>
    if z.args = [] then
      if o'.args = [] then
        (HoonMap.get g.infoLocal (rnT g.old s)).bind fun ic =>
          match ic.hasImm with
          | none =>
            if ic.isLoob then some (Termin.brz (rnT g.old s) z o', { g with folded := true })
            else some (Termin.brn (rnT g.old s) z o', g)
          | some v =>
            if v = A 0 then some (foldL g o z.there o'.there)
            else if v = A 1 then some (foldL g o o'.there z.there)
            else some (Termin.bom none, { g with rev := delJuB (delJuB g.rev o'.there o) z.there o })
      else none
    else none
  | Termin.brz s z o' =>
    if z.args = [] then
      if o'.args = [] then
        (HoonMap.get g.infoLocal (rnT g.old s)).bind fun ic =>
          match ic.hasImm with
          | some v =>
            if v = A 0 then some (foldL g o z.there o'.there) else some (foldL g o o'.there z.there)
          | none =>
            if ic.isCell then some (foldL g o o'.there z.there) else some (Termin.brz (rnT g.old s) z o', g)
      else none
    else none
  | Termin.hop t => some (Termin.hop { t with args := t.args.map (Option.map (rnT g.old)) }, g)
  | Termin.jmp a v => some (Termin.jmp a (v.map (rnT g.old)), g)
  | Termin.jmf a v n => some (Termin.jmf a (v.map (rnT g.old)) n, g)
  | Termin.jsp a s => some (Termin.jsp a (rnT g.old s), g)
  | Termin.jsf a s n => some (Termin.jsf a (rnT g.old s) n, g)
  | Termin.don s => some (Termin.don (rnT g.old s), g)
  | Termin.dox v n => (finDox g.old v n).map (·, g)
  | Termin.bom b => some (Termin.bom b, g)
  | Termin.lti n s z o' => some (Termin.lti n s z o', g)

/-- What the Nock of the phase returns: `[fin-new gen]`. -/
noncomputable def finV (_g : AGenL) (_o : Nat) (_fin : Termin) (r : Termin × AGenL) : Noun :=
  C r.1.toNoun (agenN r.2)

/-- The state of the roll over the body: `[body-new gen]` as the gate of the roll has it. -/
abbrev BodyS := List Pole × ABodyL

/-- The edges into `o`: `(turn pre gate)`, the gate `edgeStepT` (under a name: no `simp` opens the `mapM` of a
list that is written out, so the hypothesis stays as `turnM_link` asks for it). -/
noncomputable def edgesL (new : TreapMap mugF Blob) (o : Nat) (pre : List Nat) :
    Option (List (List (Nat × List (Option Nat)))) :=
  pre.mapM (edgeStepT new o)

/-- A key of the driver's treap at a register or a label is the atom. -/
theorem tkeyEnc_nat (n : Nat) : (Ana.TKey.enc n : Noun) = A n := rfl

theorem listNoun_tkey (l : List Nat) : listNoun (fun n : Nat => (Ana.TKey.enc n : Noun)) l = listNoun A l := rfl

/-- The noun of the empty jug of immediates (`imms` of the entry block is `~`). -/
theorem jugN_empty_imm : jugN (Treap.empty : FinMap Noun (FinMap Nat Unit)) = A 0 := by
  show (FinMap.empty : FinMap Noun (FinMap Nat Unit)).toNoun FinMap.setNoun = A 0
  unfold FinMap.toNoun
  generalize (FinMap.empty : FinMap Noun (FinMap Nat Unit)).supp = l
  induction l with
  | nil => rfl
  | cons k l ih => simpa [List.foldl, FinMap.step, FinMap.empty] using ih

/-- **A live block** from the facts `inf` and the immediates `imms` at its start: the edges, the parameters, the
body, the end, the three `+put:by` (into `new`, `info`, `imms` of the state AFTER the end, as the Nock reads them;
the end changes none of the three). -/
noncomputable def aliasLiveL (g : AGenL) (o : Nat) (b : Blob) (pre : List Nat)
    (inf : TreapMap mugF (InfoRegT FinMap)) (imms : FinMap Noun (FinMap Nat Unit)) : Option AGenL :=
  (edgesL g.new o pre).bind fun es =>
  (aliasParsL g.info [] b.par es.flatten inf).bind fun rp =>
  (b.body.foldlM (fun (s : BodyS) op => aliasStepL s.1 s.2.old s.2.loc s.2.imml op)
      (([], ⟨g.old, rp.2, imms⟩) : BodyS)).bind fun rb =>
  (finL { g with old := rb.2.old, infoLocal := rb.2.loc, immsLocal := rb.2.imml } o b.fin).map fun rf =>
    { rf.2 with new := HoonMap.put rf.2.new o ⟨rp.1, rb.1.reverse, rf.1⟩
                info := HoonMap.put rf.2.info o rf.2.infoLocal
                imms := HoonMap.put rf.2.imms o rf.2.immsLocal }

/-- **One block of `topo`**, on its list of predecessors. -/
noncomputable def aliasBlockP (nargs : Nat) (bl : TreapMap mugF Blob) (g : AGenL) (o : Nat) :
    List Nat → Option AGenL
  | [] =>
    if o = 0 then
      (entryLoopT nargs (nargs + 1) 0 HoonMap.empty).bind fun inf =>
      (HoonMap.get bl o).bind fun b => aliasLiveL g o b [] inf Treap.empty
    else
      (HoonMap.get bl o).map fun b =>
        { g with folded := true, rev := (getJmpsH b.fin).foldl (fun acc j => delJuB acc j.there o) g.rev }
  | p :: t =>
    (HoonMap.get g.info p).bind fun i0 =>
    (t.foldlM (fun acc o1 => jiStepT g.info acc o1) i0).bind fun inf0 =>
    (refineL g o p inf0 t).bind fun inf =>
    (HoonMap.get g.imms p).bind fun m0 =>
    (t.foldlM (fun acc o1 => jmStepT g.imms acc o1) m0).bind fun imms =>
    (HoonMap.get bl o).bind fun b => aliasLiveL g o b (p :: t) inf imms

/-- **One block of `topo`.** -/
noncomputable def aliasBlockL (nargs : Nat) (bl : TreapMap mugF Blob) (g : AGenL) (o : Nat) : Option AGenL :=
  aliasBlockP nargs bl g o (preOf g.rev o)

/-- **The walk over `topo`**: the arm `$` of the `|^` of `+alias`, product `[folded.gen new.gen]`.  The state is ONE
argument: the induction hypothesis is then at any `g`, and the model's hypothesis of the recursive call fixes it
(with the eight fields as arguments the call would stand at projections of the block's result, which no rewrite with
the induction hypothesis can unify). -/
noncomputable def aliasWalkL (nargs : Nat) (bl : TreapMap mugF Blob) : List Nat → AGenL → Option (Bool × TreapMap mugF Blob)
  | [], g => some (g.folded, g.new)
  | o :: topo, g => (aliasBlockL nargs bl g o).bind fun g' => aliasWalkL nargs bl topo g'

/-- The predecessors as the run has them after `+get:ju` and `+tap:in` (a simp rule of the walk's entry: the test
`=(~ pre)` then stays a test on `preOf`, which no simp lemma opens). -/
theorem preOf_fold (rev : FinMap Nat (FinMap Nat Unit)) (o : Nat) :
    (Treap.tap (getJu rev o)).map Prod.fst = preOf rev o := rfl

end Link
end Formalization
