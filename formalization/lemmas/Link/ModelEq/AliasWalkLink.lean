import lemmas.Link.ModelEq.AliasJoinLink
import lemmas.Link.ModelEq.AliasLink
import lemmas.Link.ModelEq.JabLink

/-!
# `+alias`: the models of its loop bells (track L2M, run five)

The gates and traps that the arm `$` of the `|^` core of `+alias` builds (the bells `s5/alias/$/^0/$/^N/$`), each
with the function its Nock computes, at `Map := TreapMap mugF`, `M := FinMap`, in the terms of the twin of
`lemmas/Link/ModelEq/AliasT.lean`.

Layout of the `|^` core (read off the formulas of the bells): `gen` at 6 (`new` 12, `old` 26, `info` 54, `imms`
110, `info-local` 222, `imms-local` 446, `rev` 894, `folded` 895), the gate of `+alias` at 7, its sample at 30
(`n-args` 60, `blocks` 122, `rev` 246, `topo` 247, `i.topo` 494), the library at 2097151.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-- The maps of the facts per block (`info.gen`). -/
abbrev InfoMaps := TreapMap mugF (TreapMap mugF (InfoRegT FinMap))

/-- The jugs of immediates per block (`imms.gen`). -/
abbrev ImmsMaps := TreapMap mugF (FinMap Noun (FinMap Nat Unit))

/-- The noun of `info.gen`. -/
noncomputable abbrev infoMapsN (m : InfoMaps) : Noun := HoonMap.toNoun (HoonMap.toNoun InfoRegT.toNoun) m

/-- The noun of `imms.gen`. -/
noncomputable abbrev immsMapsN (m : ImmsMaps) : Noun :=
  HoonMap.toNoun (fun s : FinMap Noun (FinMap Nat Unit) => jugN s) m

/-- The gate of the `+roll` that joins the facts of the predecessors:
`|=([o1=@uwoo acc=_(~(got by info.gen) i.pre)] (join-info acc (~(got by info.gen) o1)))`. -/
noncomputable def jiStepT (info : InfoMaps) (acc : TreapMap mugF (InfoRegT FinMap)) (o1 : Nat) :
    Option (TreapMap mugF (InfoRegT FinMap)) :=
  (HoonMap.get info o1).map fun i1 => joinInfoT joinRegT acc i1

/-- The gate of the `+roll` that joins the immediates of the predecessors:
`|=([o1=@uwoo acc=_(~(got by imms.gen) i.pre)] (join-imms acc (~(got by imms.gen) o1)))`. -/
noncomputable def jmStepT (imms : ImmsMaps) (acc : FinMap Noun (FinMap Nat Unit)) (o1 : Nat) :
    Option (FinMap Noun (FinMap Nat Unit)) :=
  (HoonMap.get imms o1).map fun m1 => joinImmsT acc m1

/-- The trap that initializes the facts of the entry block, with fuel (the Hoon loops for ever from `r` above
`n-args`):
```hoon
|-  ^+  [info gen]
?:  =(r n-args)  [info gen]
=.  info  (~(put by info) r *info-reg)
$(r `@uvre`+(r))
``` -/
noncomputable def entryLoopT (nargs : Nat) :
    Nat → Nat → TreapMap mugF (InfoRegT FinMap) → Option (TreapMap mugF (InfoRegT FinMap))
  | 0, _, _ => none
  | n + 1, r, info =>
    if r = nargs then some info else entryLoopT nargs n (r + 1) (HoonMap.put info r InfoRegT.bunt)

theorem entryLoopT_range (nargs : Nat) : ∀ (k r : Nat) (info : TreapMap mugF (InfoRegT FinMap)), r + k = nargs →
    entryLoopT nargs (k + 1) r info
      = some ((List.range' r k).foldl (fun m r => HoonMap.put m r InfoRegT.bunt) info)
  | 0, r, info, h => by
    unfold entryLoopT
    rw [if_pos (by omega)]
    rfl
  | k + 1, r, info, h => by
    unfold entryLoopT
    rw [if_neg (by omega), entryLoopT_range nargs k (r + 1) _ (by omega)]
    rfl

/-- **The trap returns the twin's `entryInfoT`** from `r = 0` and the empty map. -/
theorem entryLoopT_run (nargs : Nat) :
    entryLoopT nargs (nargs + 1) 0 HoonMap.empty = some (entryInfoT (M := FinMap) nargs) := by
  rw [entryLoopT_range nargs nargs 0 _ (by omega)]
  unfold entryInfoT
  rw [List.range_eq_range']

/-- The gate of the `+turn` over `pre` that collects the edges into `o`:
`|=(p=@uwoo (murn (get-jmps fin:(~(got by new.gen) p)) |=(j=jmp ?.(=(there.j o) ~ `[p args.j]))))`, with
`+get-jmps` as the Nock answers (`getJmpsH`: `~` at `%lti`). -/
noncomputable def edgeStepT (new : TreapMap mugF Blob) (o p : Nat) : Option (List (Nat × List (Option Nat))) :=
  (HoonMap.get new p).map fun pb =>
    (getJmpsH pb.fin).filterMap fun j => if j.there = o then some (p, j.args) else none

/-- The gate of the `+turn` over `edges` in the parameter trap, the twin's `aliasInT` with the edge as two
arguments (a script splits the `match` of a hypothesis on a variable, not on a pair):
`|=([p=@uwoo args=(list (unit @uvre))] ?>(?=(^ args) ?~(i.args ~ `(~(got by (~(got by info.gen) p)) u.i.args))))`. -/
noncomputable def aliasInL (info : InfoMaps) (p : Nat) : List (Option Nat) → Option (Option (InfoRegT FinMap))
  | [] => none
  | none :: _ => some none
  | some u :: _ => ((HoonMap.get info p).bind fun ip => HoonMap.get ip u).map some

theorem aliasInL_eq (info : InfoMaps) (p : Nat) (args : List (Option Nat)) :
    aliasInL info p args = aliasInT (Map := TreapMap mugF) (M := FinMap) info (p, args) := by
  cases args with
  | nil => rfl
  | cons a t => cases a <;> rfl

/-! ## The parameter trap -/

/-- The gate of the second `+turn` over `edges`: `|=([p=@uwoo args=(list (unit @uvre))] [p ?>(?=(^ args) t.args)])`. -/
def edgeTailT (e : Nat × List (Option Nat)) : Option (Nat × List (Option Nat)) :=
  match e.2 with
  | [] => none
  | _ :: t => some (e.1, t)

/-- The parameter trap in the Hoon's steps: the two `+turn` over `edges` are `mapM` of their gates (the twin's
`aliasParsB` maps `List.tail` over the edges, which the second gate computes only on an edge with an argument). -/
noncomputable def aliasParsL (info : InfoMaps) :
    List Nat → List Nat → List (Nat × List (Option Nat)) → TreapMap mugF (InfoRegT FinMap) →
      Option (List Nat × TreapMap mugF (InfoRegT FinMap))
  | out, [], _, loc => some (out.reverse, loc)
  | out, x :: ps, edges, loc =>
    (edges.mapM fun e => aliasInL info e.1 e.2).bind fun ins =>
    (edges.mapM edgeTailT).bind fun edges' =>
    aliasParsL info (x :: out) ps edges' (HoonMap.put loc x (paramInfoT ins))

theorem mapM_edgeTail (info : InfoMaps) : ∀ (edges : List (Nat × List (Option Nat))) (ins : List (Option (InfoRegT FinMap))),
    edges.mapM (aliasInT (Map := TreapMap mugF) (M := FinMap) info) = some ins →
    edges.mapM edgeTailT = some (edges.map fun e => (e.1, e.2.tail))
  | [], _, _ => rfl
  | e :: es, ins, h => by
    rw [List.mapM_cons] at h ⊢
    cases hb : aliasInT (Map := TreapMap mugF) (M := FinMap) info e with
    | none => simp [hb] at h
    | some b =>
      cases hbs : es.mapM (aliasInT (Map := TreapMap mugF) (M := FinMap) info) with
      | none => simp [hb, hbs] at h
      | some bs =>
        have ih := mapM_edgeTail info es bs hbs
        have he : edgeTailT e = some (e.1, e.2.tail) := by
          obtain ⟨p, a⟩ := e
          cases a with
          | nil => cases hb
          | cons x t => rfl
        rw [he, ih]; rfl

/-- **The trap's model IS the twin's parameter loop.** -/
theorem aliasParsL_eq (info : InfoMaps) : ∀ (ps out : List Nat) (edges : List (Nat × List (Option Nat)))
    (loc : TreapMap mugF (InfoRegT FinMap)),
    aliasParsL info out ps edges loc = aliasParsB (Map := TreapMap mugF) (M := FinMap) info out ps edges loc
  | [], out, edges, loc => by unfold aliasParsL aliasParsB; rfl
  | x :: ps, out, edges, loc => by
    unfold aliasParsL aliasParsB
    have e1 : (edges.mapM fun e => aliasInL info e.1 e.2)
        = edges.mapM (aliasInT (Map := TreapMap mugF) (M := FinMap) info) := by
      congr 1; funext e; exact aliasInL_eq info e.1 e.2
    rw [e1]
    cases hm : edges.mapM (aliasInT (Map := TreapMap mugF) (M := FinMap) info) with
    | none => rfl
    | some ins =>
      simp only [Option.bind_some]
      rw [mapM_edgeTail info edges ins hm]
      simp only [Option.bind_some]
      exact aliasParsL_eq info ps (x :: out) _ _

/-! ## The lens gates of `%con` that call `+put:in` (bells of their own) -/

/-- `|=(info-reg +<(hed-of (~(put in hed-of) new)))`. -/
noncomputable def lensHedT (i : InfoRegT FinMap) (d : Nat) : InfoRegT FinMap := { i with hedOf := Treap.put i.hedOf d () }

/-- `|=(info-reg +<(tel-of (~(put in tel-of) new)))`. -/
noncomputable def lensTelT (i : InfoRegT FinMap) (d : Nat) : InfoRegT FinMap := { i with telOf := Treap.put i.telOf d () }

open Lean Elab Tactic Meta in
/-- **Two reads of the same value are one**: of two hypotheses `X = some a`, `X = some b` with the same left side
(the model reads `info-local` at a key, and `+jab:by` reads it again) the second is replaced by `a = b`. -/
elab "l2m_same" : tactic => withMainContext do
  let ds := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  for i in [0:ds.size] do
    let t1 ← instantiateMVars ds[i]!.type
    unless t1.isAppOfArity ``Eq 3 && (t1.getArg! 2).isAppOfArity ``Option.some 2 do continue
    for j in [i+1:ds.size] do
      let t2 ← instantiateMVars ds[j]!.type
      unless t2.isAppOfArity ``Eq 3 && (t2.getArg! 2).isAppOfArity ``Option.some 2 do continue
      unless (t1.getArg! 1) == (t2.getArg! 1) do continue
      let g ← getMainGoal
      let pf ← g.withContext do
        mkAppM ``Option.some.inj #[← mkEqTrans (← mkEqSymm ds[i]!.toExpr) ds[j]!.toExpr]
      let ty ← g.withContext (inferType pf)
      let g1 ← g.assert `l2same ty pf
      let (_, g2) ← g1.intro1P
      let g3 ← g2.clear ds[j]!.fvarId
      replaceMainGoal [g3]
      return
  throwError "l2m_same: no two hypotheses read the same value"

example (f : Nat → Option Nat) (a b : Nat) (h1 : f 0 = some a) (h2 : f 0 = some b) : a = b := by
  l2m_same
  assumption

open Lean Elab Tactic Meta in
/-- **The model's hypothesis under its name again.**  A script of a partial gate settles the model's tests in its
hypothesis `he` (`l2_split_sym at he`); where the model first reads a map (`(get m k).bind fun v => if ..`) the
existence is opened and what is left of `he` has no name.  The hypothesis `X = some _` whose left side is a test, a
`match`, an `Option.map` or an `Option.bind` is named `he` (only when no `he` is there). -/
elab "l2m_he" : tactic => withMainContext do
  let lctx ← getLCtx
  if (lctx.findFromUserName? `he).isSome then throwError "l2m_he: `he` is there"
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOfArity ``Option.some 2 do continue
    let l := (t.getArg! 1).consumeMData
    let ok := l.isAppOf ``ite || l.isAppOf ``Option.map || l.isAppOf ``Option.bind || (← matchMatcherApp? l).isSome
    unless ok do continue
    let g ← (← getMainGoal).rename d.fvarId `he
    replaceMainGoal [g]
    return
  throwError "l2m_he: no hypothesis of the model without a name"

/-! ## The body: the gate of the `+roll` over `body.bob` -/

/-- The part of `gen` that the body changes, at the link's instance. -/
abbrev ABodyL := ABodyT (TreapMap mugF) FinMap

/-- **The gate of the `+roll` over the body**, the state by its three parts (they stand apart in the noun of `gen`):
the twin's `aliasStepB`. -/
noncomputable def aliasStepL (body_new : List Pole) (old : TreapMap mugF Nat) (loc : TreapMap mugF (InfoRegT FinMap))
    (imml : FinMap Noun (FinMap Nat Unit)) (op : Pole) : Option (List Pole × ABodyL) :=
  aliasStepB (body_new, ⟨old, loc, imml⟩) op

/-- The noun of a set of registers by cases: `~`, or a node whose `n` is the twin's `rootOf`. -/
theorem fs_shape (s : FinMap Nat Unit) :
    (Treap.setNoun s = A 0 ∧ (Treap.tap s).isEmpty = true) ∨
    (∃ l r, Treap.setNoun s = C (A (rootOf s)) (C l r) ∧ (Treap.tap s).isEmpty = false) := by
  by_cases h : (Treap.tap s).isEmpty = true
  · exact Or.inl ⟨(fs_nil_iff s).2 h, h⟩
  · right
    have hne : Treap.setNoun s ≠ A 0 := fun e => h ((fs_nil_iff s).1 e)
    have hset : IsSet mugF (Treap.setNoun s) := fs_isSet s
    have hp : preorder (Treap.setNoun s) = (Treap.rap s).map fun p => A p.1 := preorder_setNoun s
    generalize hx : Treap.setNoun s = x at hne hset hp
    unfold IsSet at hset
    cases x with
    | atom k =>
      simp only [toMap_atom] at hset
      cases hset
      exact absurd rfl hne
    | cell n t =>
      cases t with
      | atom k => simp only [toMap_cell_atom] at hset; cases hset
      | cell l r =>
        refine ⟨l, r, ?_, by simpa using h⟩
        simp only [preorder] at hp
        unfold rootOf
        cases hr : Treap.rap s with
        | nil => rw [hr] at hp; cases hp
        | cons p ps =>
          rw [hr] at hp
          simp only [List.map_cons, List.cons.injEq] at hp
          rw [hp.1]

/-- The test `?^  res` / `?~  res` on the noun of a set of registers. -/
theorem wut_setNoun (s : FinMap Nat Unit) :
    wut (Treap.setNoun s) = if Treap.tap s = [] then A 1 else A 0 := by
  rcases fs_shape s with ⟨h1, h2⟩ | ⟨l, r, h1, h2⟩
  · rw [h1, if_pos (List.isEmpty_iff.1 h2)]; rfl
  · rw [h1, if_neg (fun e => by rw [e] at h2; cases h2)]; rfl

/-- `n.res` of a set of registers that is not `~`: the twin's `rootOf`. -/
theorem slot2_setNoun (s : FinMap Nat Unit) (h : ¬ Treap.tap s = []) :
    slot? 2 (Treap.setNoun s) = some (A (rootOf s)) := by
  rcases fs_shape s with ⟨h1, h2⟩ | ⟨l, r, h1, h2⟩
  · exact absurd (List.isEmpty_iff.1 h2) h
  · rw [h1]; first | rfl | simp [slotLit]

/-! ### The library calls of the body, as the run has them -/

/-- **`+get:ju`** on the jug of immediates (the key is any noun). -/
theorem getJuN_l2 (lib : Lib) (a : FinMap Noun (FinMap Nat Unit)) (n B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C n (C B (C (jugN a) layer2)))) ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJu a n))) := by
  have h := getJuT_l2 lib (fun s : FinMap Nat Unit => Treap.setNoun s) a n B gul tr
  rw [getJuT_set] at h
  exact h

/-- **`+put:ju`** on the jug of immediates. -/
theorem putJuN_l2 (lib : Lib) (a : FinMap Noun (FinMap Nat Unit)) (n : Noun) (d : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C n (A d)) (C ju.battery (C (jugN a) layer2)))) ju.put.battery
      = some (Tone.zero (jugN (putJu a n d))) :=
  putJuT_l2 lib a n d gul tr

/-- The facts of the register of an `%imm`: `info(has-imm `n.op)` on the bunt. -/
noncomputable def immInfoT (n : Noun) : InfoRegT FinMap := { (InfoRegT.bunt : InfoRegT FinMap) with hasImm := some n }

/-- The facts of the register of a `%con`: `info(has-hed `h, has-tel `t, is-cell &)`. -/
noncomputable def conInfoT (h t : Nat) : InfoRegT FinMap :=
  { (InfoRegT.bunt : InfoRegT FinMap) with hasHed := some h, hasTel := some t, isCell := true }

/-- The facts of the register of a `%hed`: `info(hed-of [arg ~ ~])`. -/
noncomputable def hedInfoT (arg : Nat) : InfoRegT FinMap :=
  { (InfoRegT.bunt : InfoRegT FinMap) with hedOf := Treap.put Treap.empty arg () }

/-- The facts of the register of a `%tal`: `info(tel-of [arg ~ ~])`. -/
noncomputable def telInfoT (arg : Nat) : InfoRegT FinMap :=
  { (InfoRegT.bunt : InfoRegT FinMap) with telOf := Treap.put Treap.empty arg () }

/-- The twin's records, named (the form in which the links of `+put:by` below return them). -/
theorem immInfoT_eq (n : Noun) :
    ({ (InfoRegT.bunt : InfoRegT FinMap) with hasImm := some n } : InfoRegT FinMap) = immInfoT n := rfl

theorem conInfoT_eq (h t : Nat) :
    ({ (InfoRegT.bunt : InfoRegT FinMap) with hasHed := some h, hasTel := some t, isCell := true } : InfoRegT FinMap)
      = conInfoT h t := rfl

theorem hedInfoT_eq (arg : Nat) :
    ({ (InfoRegT.bunt : InfoRegT FinMap) with hedOf := Treap.put Treap.empty arg () } : InfoRegT FinMap)
      = hedInfoT arg := rfl

theorem telInfoT_eq (arg : Nat) :
    ({ (InfoRegT.bunt : InfoRegT FinMap) with telOf := Treap.put Treap.empty arg () } : InfoRegT FinMap)
      = telInfoT arg := rfl

/-- The constant `*info-reg` of the pill by its cells (the body edits it: `info(has-imm ..)`). -/
theorem infoReg_cells :
    Pill.nh86c30d8496d7 = C (A 1) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) :=
  infoReg_bunt_noun.trans InfoRegT.toNoun_bunt

/-- The noun of a set of one register: `[arg ~ ~]`. -/
theorem setNoun_single (arg : Nat) :
    Treap.setNoun (Treap.put (Treap.empty : FinMap Nat Unit) arg ()) = C (A arg) (C (A 0) (A 0)) := by
  have h := FinMap.putInF_setNoun (Treap.empty : FinMap Nat Unit) arg
  have e0 : FinMap.setNoun (Treap.empty : FinMap Nat Unit) = A 0 := setNoun_empty_fin
  rw [e0] at h
  have e : putInF mugF (A arg) (A 0) = some (C (A arg) (C (A 0) (A 0))) := by first | rfl | simp [putInF]
  have h' : some (C (A arg) (C (A 0) (A 0))) = some (FinMap.setNoun (FinMap.put (Treap.empty : FinMap Nat Unit) arg ())) :=
    e.symm.trans h
  exact (Option.some.inj h').symm

theorem immInfo_noun (n : Noun) :
    (immInfoT n).toNoun = C (A 1) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) n))))))) := by
  simp only [immInfoT, InfoRegT.bunt, InfoRegT.toNoun_mk, setNoun_empty_fin]; rfl

theorem conInfo_noun (h t : Nat) :
    (conInfoT h t).toNoun
      = C (A 0) (C (A 1) (C (A 0) (C (A 0) (C (C (A 0) (A h)) (C (C (A 0) (A t)) (C (A 0) (A 0))))))) := by
  simp only [conInfoT, InfoRegT.bunt, InfoRegT.toNoun_mk, setNoun_empty_fin]; rfl

theorem hedInfo_noun (arg : Nat) :
    (hedInfoT arg).toNoun
      = C (A 1) (C (A 1) (C (C (A arg) (C (A 0) (A 0))) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) := by
  simp only [hedInfoT, InfoRegT.bunt, InfoRegT.toNoun_mk, setNoun_empty_fin, setNoun_single]; rfl

theorem telInfo_noun (arg : Nat) :
    (telInfoT arg).toNoun
      = C (A 1) (C (A 1) (C (A 0) (C (C (A arg) (C (A 0) (A 0))) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) := by
  simp only [telInfoT, InfoRegT.bunt, InfoRegT.toNoun_mk, setNoun_empty_fin, setNoun_single]; rfl

/-- **`+put:by`** of `*info-reg` into `info-local`, the record by its cells (the run has edited the constant). -/
theorem putBunt_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (C (A 1) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k InfoRegT.bunt))) := by
  rw [← InfoRegT.toNoun_bunt]; exact putBy_l2 lib InfoRegT.toNoun m k _ gul tr

theorem putImm_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k : Nat) (n gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (C (A 1) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) n)))))))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k (immInfoT n)))) := by
  rw [← immInfo_noun]; exact putBy_l2 lib InfoRegT.toNoun m k _ gul tr

theorem putCon_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k h t : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k)
        (C (A 0) (C (A 1) (C (A 0) (C (A 0) (C (C (A 0) (A h)) (C (C (A 0) (A t)) (C (A 0) (A 0)))))))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k (conInfoT h t)))) := by
  rw [← conInfo_noun]; exact putBy_l2 lib InfoRegT.toNoun m k _ gul tr

theorem putHed_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k arg : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k)
        (C (A 1) (C (A 1) (C (C (A arg) (C (A 0) (A 0))) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k (hedInfoT arg)))) := by
  rw [← hedInfo_noun]; exact putBy_l2 lib InfoRegT.toNoun m k _ gul tr

theorem putTel_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k arg : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k)
        (C (A 1) (C (A 1) (C (A 0) (C (C (A arg) (C (A 0) (A 0))) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k (telInfoT arg)))) := by
  rw [← telInfo_noun]; exact putBy_l2 lib InfoRegT.toNoun m k _ gul tr

/-- The noun of a set of registers as a value that the run does not look into (the simproc `slotLit` opens
`Treap.setNoun` on its way to a part; the two reads of the body are `wut_setN`, `slot2_setN`). -/
noncomputable def setN (s : FinMap Nat Unit) : Noun := Treap.setNoun s

/-- **`+get:ju`** on the jug of immediates, the set closed. -/
theorem getJuS_l2 (lib : Lib) (a : FinMap Noun (FinMap Nat Unit)) (n B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C n (C B (C (jugN a) layer2)))) ju.get.battery
      = some (Tone.zero (setN (getJu a n))) := getJuN_l2 lib a n B gul tr

/-- **`+int:in`** on two sets of registers, the product closed. -/
theorem intInS_l2 (lib : Lib) (a b : FinMap Nat Unit) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.int.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.int.battery = some (Tone.zero (setN (intIn a b))) := intInA_l2 lib a b gul tr

theorem wut_setN (s : FinMap Nat Unit) : wut (setN s) = if Treap.tap s = [] then A 1 else A 0 := wut_setNoun s

theorem slot2_setN (s : FinMap Nat Unit) (h : ¬ Treap.tap s = []) : slot? 2 (setN s) = some (A (rootOf s)) :=
  slot2_setNoun s h

attribute [irreducible] setN

/-! ### `+jab:by` at the lenses of the body

Each lens is `|=(info-reg +<(FIELD ..))`; the register `new` it writes is read in its context (`fc`): the first
push for `dec-of`, the second (under the pushed `info`) for the others.  The gate's own link is the hypothesis
`hg`, closed where the lemma is used (the lens' Nock is run; the two lenses that are bells by their entries). -/

theorem jabDec_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k d : Nat) (v : InfoRegT FinMap)
    (fp fs c1 gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun (C (A d) c1))) fp
      = some (Tone.zero (InfoRegT.toNoun { i with decOf := some d }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs (C (A d) c1))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k { v with decOf := some d }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => { i with decOf := some d }) m k v fp fs _ gul tr h hg

theorem jabHasHed_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k d : Nat) (v : InfoRegT FinMap)
    (fp fs x c1 gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun (C x (C (A d) c1)))) fp
      = some (Tone.zero (InfoRegT.toNoun { i with hasHed := some d }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs (C x (C (A d) c1)))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k { v with hasHed := some d }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => { i with hasHed := some d }) m k v fp fs _ gul tr h hg

theorem jabHasTel_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k d : Nat) (v : InfoRegT FinMap)
    (fp fs x c1 gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun (C x (C (A d) c1)))) fp
      = some (Tone.zero (InfoRegT.toNoun { i with hasTel := some d }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs (C x (C (A d) c1)))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k { v with hasTel := some d }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => { i with hasTel := some d }) m k v fp fs _ gul tr h hg

theorem jabIsCell_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k : Nat) (v : InfoRegT FinMap)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun fc)) fp
      = some (Tone.zero (InfoRegT.toNoun { i with isCell := true }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc)))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k { v with isCell := true }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => { i with isCell := true }) m k v fp fs _ gul tr h hg

theorem jabIsLoob_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k : Nat) (v : InfoRegT FinMap)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun fc)) fp
      = some (Tone.zero (InfoRegT.toNoun { i with isLoob := true }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc)))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun (HoonMap.put m k { v with isLoob := true }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => { i with isLoob := true }) m k v fp fs _ gul tr h hg

theorem jabHedOf_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k d : Nat) (v : InfoRegT FinMap)
    (fp fs x c1 gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun (C x (C (A d) c1)))) fp
      = some (Tone.zero (lensHedT i d).toNoun)) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs (C x (C (A d) c1)))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun
          (HoonMap.put m k { v with hedOf := Treap.put v.hedOf d () }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => lensHedT i d) m k v fp fs _ gul tr h hg

theorem jabTelOf_l2 (lib : Lib) (m : TreapMap mugF (InfoRegT FinMap)) (k d : Nat) (v : InfoRegT FinMap)
    (fp fs x c1 gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : InfoRegT FinMap) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun (C x (C (A d) c1)))) fp
      = some (Tone.zero (lensTelT i d).toNoun)) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs (C x (C (A d) c1)))))
      (C by.battery (C (HoonMap.toNoun InfoRegT.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun InfoRegT.toNoun
          (HoonMap.put m k { v with telOf := Treap.put v.telOf d () }))) :=
  jabByR_l2 lib InfoRegT.toNoun (fun i => lensTelT i d) m k v fp fs _ gul tr h hg

/-- `?=([~ ?] has-imm)` at a noun that is neither `0` nor `1` (the two tests of the run have failed). -/
theorem loobImm_ne (x : Noun) (h0 : ¬ A 0 = x) (h1 : ¬ A 1 = x) :
    InfoRegT.loobImm (⟨false, false, Treap.empty, Treap.empty, none, none, none, some x⟩ : InfoRegT FinMap) = false := by
  cases x with
  | atom a =>
    rcases a with _ | _ | a
    · exact absurd rfl h0
    · exact absurd rfl h1
    · first | rfl | simp [InfoRegT.loobImm]
  | cell p q => first | rfl | simp [InfoRegT.loobImm]

/-- **`+put:in`** on a set of registers, the member written as the run has it. -/
theorem putInA_l2 (lib : Lib) (s : FinMap Nat Unit) (k : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.put.battery (C (A k) (C in.battery (C (Treap.setNoun s) layer2)))) in.put.battery
      = some (Tone.zero (Treap.setNoun (Treap.put s k ()))) :=
  putInT_l2 lib s k gul tr

end Link
end Formalization

#print axioms Formalization.Link.entryLoopT_run
#print axioms Formalization.Link.aliasInL_eq
#print axioms Formalization.Link.aliasParsL_eq
#print axioms Formalization.Link.putInA_l2
#print axioms Formalization.Link.wut_setNoun
#print axioms Formalization.Link.slot2_setNoun
#print axioms Formalization.Link.getJuN_l2
#print axioms Formalization.Link.putJuN_l2
#print axioms Formalization.Link.putTel_l2
#print axioms Formalization.Link.putCon_l2
#print axioms Formalization.Link.getJuS_l2
#print axioms Formalization.Link.intInS_l2
#print axioms Formalization.Link.jabDec_l2
#print axioms Formalization.Link.jabTelOf_l2
#print axioms Formalization.Link.loobImm_ne
