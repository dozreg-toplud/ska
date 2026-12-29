import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Lazy
import proofs.Link.Molds.Nomm

/-!
# A straight run of a nomm, evaluated

`link_simp` runs a nomm by `simp`: it walks into both branches of every test and expands every dead one.  For an arm
as large as `+run-shape` whose branch the hypotheses have fixed, `link_eval_nomm` does the run alone: it follows the nomm
node by node (`nommG`), takes a test by the value of its condition, and at a direct call looks for a FACT of the
context `∀ gul tr, minkR lib gul tr (C F x) F = some (Tone.zero v)` whose call it is (definitional equality of the
subjects).  The result is one proof term built from the lemmas `ev_*` below; nothing is searched or split.

`link_eval_nomm n` closes a goal `nommG lib gul t s N = some (Tone.zero V)`; where it stops it says at which node.
-/

namespace Formalization
namespace Link

open Nock SkaModel

section
variable {lib : Lib} {gul : Noun} {t : Trace} {s : Noun}

theorem ev_cons {p q : Nomm} {a b : Noun} (h1 : nommG lib gul t s p = some (Tone.zero a))
    (h2 : nommG lib gul t s q = some (Tone.zero b)) : nommG lib gul t s (.cons p q) = some (Tone.zero (C a b)) := by
  simp only [nommG, h1, h2, tbind_zero]

theorem ev_n0 {ax : Nat} {v : Noun} (h : slot? ax s = some v) :
    nommG lib gul t s (.n0 ax) = some (Tone.zero v) := by simp only [nommG, h]; rfl

theorem ev_n1 {k : Noun} : nommG lib gul t s (.n1 k) = some (Tone.zero k) := by simp only [nommG]

theorem ev_call {p q : Nomm} {b : Bell} {k : Option Noun × Sock} {s' f' f v : Noun}
    (h1 : nommG lib gul t s p = some (Tone.zero s')) (h2 : nommG lib gul t s q = some (Tone.zero f'))
    (hf : b.fol = f) (h : minkR lib gul t s' f = some (Tone.zero v)) :
    nommG lib gul t s (.n2 p q (some (b, k))) = some (Tone.zero v) := by
  subst hf; simp only [nommG, h1, h2, tbind_zero, h]

theorem ev_n3 {p : Nomm} {a v : Noun} (h1 : nommG lib gul t s p = some (Tone.zero a)) (h : wut a = v) :
    nommG lib gul t s (.n3 p) = some (Tone.zero v) := by simp only [nommG, h1, tbind_zero, h]

theorem ev_n4 {p : Nomm} {a : Noun} {n : Nat} (h1 : nommG lib gul t s p = some (Tone.zero a)) (h : a = A n) :
    nommG lib gul t s (.n4 p) = some (Tone.zero (A (n + 1))) := by
  subst h; simp only [nommG, h1, tbind_zero]; rfl

theorem ev_n5_eq {p q : Nomm} {a b : Noun} (h1 : nommG lib gul t s p = some (Tone.zero a))
    (h2 : nommG lib gul t s q = some (Tone.zero b)) (h : a = b) :
    nommG lib gul t s (.n5 p q) = some (Tone.zero (A 0)) := by
  subst h; simp only [nommG, h1, h2, tbind_zero, eqCode_self]

theorem ev_n5_ne {p q : Nomm} {a b : Noun} (h1 : nommG lib gul t s p = some (Tone.zero a))
    (h2 : nommG lib gul t s q = some (Tone.zero b)) (h : a ≠ b) :
    nommG lib gul t s (.n5 p q) = some (Tone.zero (A 1)) := by
  simp only [nommG, h1, h2, tbind_zero, eqCode, ite_eq_right h]

theorem ne_atoms {a b : Nat} (h : a ≠ b) : A a ≠ A b := fun e => h (Noun.atom.inj e)
theorem ne_atom_cell {a : Nat} {x y : Noun} : A a ≠ C x y := fun e => Noun.noConfusion e
theorem ne_cell_atom {a : Nat} {x y : Noun} : C x y ≠ A a := fun e => Noun.noConfusion e

theorem ev_n6_0 {p q r : Nomm} {v : Noun} (h1 : nommG lib gul t s p = some (Tone.zero (A 0)))
    (h : nommG lib gul t s q = some (Tone.zero v)) : nommG lib gul t s (.n6 p q r) = some (Tone.zero v) := by
  simp only [nommG, h1, tbind_zero, h]

theorem ev_n6_1 {p q r : Nomm} {v : Noun} (h1 : nommG lib gul t s p = some (Tone.zero (A 1)))
    (h : nommG lib gul t s r = some (Tone.zero v)) : nommG lib gul t s (.n6 p q r) = some (Tone.zero v) := by
  simp only [nommG, h1, tbind_zero, h]

theorem ev_n7 {p q : Nomm} {s' v : Noun} (h1 : nommG lib gul t s p = some (Tone.zero s'))
    (h : nommG lib gul t s' q = some (Tone.zero v)) : nommG lib gul t s (.n7 p q) = some (Tone.zero v) := by
  simp only [nommG, h1, tbind_zero, h]

theorem ev_n10 {a : Nat} {q w : Nomm} {tg x v : Noun} (ha : a ≠ 0) (h1 : nommG lib gul t s q = some (Tone.zero tg))
    (h2 : nommG lib gul t s w = some (Tone.zero x)) (h : edit? a x tg = some v) :
    nommG lib gul t s (.n10 a w q) = some (Tone.zero v) := by
  simp only [nommG, ite_eq_right ha, h1, h2, tbind_zero, h]; rfl

theorem ev_n11s {tag : Nat} {q : Nomm} {body v : Noun} (h : nommG lib gul t s q = some (Tone.zero v)) :
    nommG lib gul t s (.n11s tag q body) = some (Tone.zero v) := by simp only [nommG, h]

theorem ev_n11d {tag : Nat} {p q : Nomm} {body c v : Noun} (h1 : nommG lib gul t s p = some (Tone.zero c))
    (h : nommG lib gul (if stopTag tag then (tag, c) :: t else t) s q = some (Tone.zero v)) :
    nommG lib gul t s (.n11d tag p q body) = some (Tone.zero v) := by simp only [nommG, h1, tbind_zero, h]

theorem ev_mean {p q : Nomm} {b : Bell} {body c v : Noun} {k : Option Noun}
    (h1 : nommG lib gul t s p = some (Tone.zero c))
    (h : nommG lib gul ((Tag.mean, c) :: t) s q = some (Tone.zero v)) :
    nommG lib gul t s (.mean p b q body k) = some (Tone.zero v) := by simp only [nommG, h1, tbind_zero, h]
end

open Lean Meta Elab Tactic

namespace EvRun

structure Ctx where
  lib : Expr
  gul : Expr
  /-- the facts about callees: the formula, the proof -/
  facts : Array (Expr × Expr)
  /-- the facts about parts of the context: the axis, the noun, the noun there, the proof -/
  slots : Array (Nat × Expr × Expr × Expr)
  /-- the facts about nodes of the nomm: the node, the proof -/
  nodes : Array (Expr × Expr)
  /-- the hypotheses, for the test of two atoms -/
  arith : TSyntax `tactic

/-- a proof by a tactic, or none -/
def byTac (p : Expr) (tac : TSyntax `tactic) : TermElabM (Option Expr) := do
  let s ← saveState
  try
    let m ← mkFreshExprMVar p
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do s.restore; return none
    return some (← instantiateMVars m)
  catch _ => s.restore; return none

/-- `(bellAt store table K).fol = formulaK`, the generated fact `bellK_formula` of the table (`K` is the number of the row). -/
def bellFol (b : Expr) : MetaM (Expr × Expr) := do
  let some k := (b.getAppArgs.back?.bind (·.nat?)) | throwError "link_eval_nomm: the bell {b} is no row"
  let some (.const tn _) := b.getAppArgs[b.getAppNumArgs - 2]? | throwError "link_eval_nomm: no table in {b}"
  let ns := tn.getPrefix
  return (mkConst (ns ++ .mkSimple s!"formula{k}"), mkConst (ns ++ .mkSimple s!"bell{k}_formula"))

def isCell (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← whnfD e
  if e.isAppOfArity ``Noun.cell 2 then return some (e.getArg! 0, e.getArg! 1) else return none

partial def ev (cx : Ctx) (t s n : Expr) : TermElabM (Expr × Expr) := do
  let n' ← whnfR (← withTransparency .default (whnfCore n))
  let n' ← if n'.getAppFn.isConst && !(← isCtor n') then pure ((← unfoldDefinition? n').getD n') else pure n'
  let a := n'.getAppArgs
  let ty (v : Expr) : MetaM Expr := do
    mkEq (mkAppN (mkConst ``nommG) #[cx.lib, cx.gul, t, s, n]) (← mkAppOptM ``Option.some #[none, mkApp (mkConst ``Tone.zero) v])
  let done (v pf : Expr) : MetaM (Expr × Expr) := do return (v, ← mkExpectedTypeHint pf (← ty v))
  if n.isConst || n'.isAppOf ``Nomm.n6 then
    if let some (v, h) ← node cx t s n then return ← done v h
  match n'.getAppFn.constName? with
  | some ``Nomm.cons =>
    let (x, h1) ← ev cx t s a[0]!
    let (y, h2) ← ev cx t s a[1]!
    done (mkApp2 (mkConst ``Noun.cell) x y) (← mkAppM ``ev_cons #[h1, h2])
  | some ``Nomm.n0 =>
    let some ax := (← instantiateMVars a[0]!).nat? | throwError "link_eval_nomm: axis {a[0]!}"
    match ← findSlot s ax with
    | .noun v pf => done v (← mkAppOptM ``ev_n0 #[cx.lib, cx.gul, t, s, a[0]!, v, pf])
    | .atom _ => throwError "link_eval_nomm: the read of {ax} crashes in{indentExpr s}"
    | .sub v r pf =>
      for (k, x, w, h) in cx.slots do
        if k == r then
          if ← isDefEq x v then
            return ← done w (← mkAppOptM ``ev_n0 #[cx.lib, cx.gul, t, s, a[0]!, w, ← mkEqTrans pf h])
      throwError "link_eval_nomm: the read of {ax} goes to {r} of{indentExpr v}"
    | .stuck => throwError "link_eval_nomm: the read of {ax} is stuck at{indentExpr s}"
  | some ``Nomm.n1 => done a[0]! (← mkAppOptM ``ev_n1 #[cx.lib, cx.gul, t, s, a[0]!])
  | some ``Nomm.n2 =>
    let (s', h1) ← ev cx t s a[0]!
    let (_, h2) ← ev cx t s a[1]!
    let info ← whnfD a[2]!
    unless info.isAppOf ``Option.some do throwError "link_eval_nomm: an indirect call"
    let pr ← whnfD info.appArg!
    let (f, hf) ← bellFol pr.getAppArgs[2]!
    let (v, h) ← call cx t s' f
    done v (← mkAppOptM ``ev_call #[cx.lib, cx.gul, t, s, a[0]!, a[1]!, pr.getAppArgs[2]!, pr.getAppArgs[3]!, none, none, none,
      none, h1, h2, hf, h])
  | some ``Nomm.n3 =>
    let (x, h1) ← ev cx t s a[0]!
    let xr ← whnfR x
    if xr.isAppOfArity ``Nomm.toNoun 1 then
      let v := mkApp (mkConst ``Noun.atom) (mkNatLit 0)
      return ← done v (← mkAppM ``ev_n3 #[h1, ← mkExpectedTypeHint (← mkAppM ``Nomm.toNoun_wut #[xr.appArg!])
        (← mkEq (mkApp (mkConst ``wut) x) v)])
    let w ← whnfD x
    let v := mkApp (mkConst ``Noun.atom) (mkNatLit (if w.isAppOf ``Noun.cell then 0 else 1))
    unless w.isAppOf ``Noun.cell || w.isAppOf ``Noun.atom do throwError "link_eval_nomm: the test ?=(^ x) at{indentExpr x}"
    let hw ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp (mkConst ``wut) x) v)
    done v (← mkAppM ``ev_n3 #[h1, hw])
  | some ``Nomm.n4 =>
    let (x, h1) ← ev cx t s a[0]!
    let w ← whnfD x
    unless w.isAppOf ``Noun.atom do throwError "link_eval_nomm: +(x) at{indentExpr x}"
    let hw ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x w)
    done (mkApp (mkConst ``Noun.atom) (← mkAppM ``HAdd.hAdd #[w.appArg!, mkNatLit 1])) (← mkAppM ``ev_n4 #[h1, hw])
  | some ``Nomm.n5 =>
    let (x, h1) ← ev cx t s a[0]!
    let (y, h2) ← ev cx t s a[1]!
    let x' ← whnfDN x
    let y' ← whnfDN y
    let v0 := mkApp (mkConst ``Noun.atom) (mkNatLit 0)
    let v1 := mkApp (mkConst ``Noun.atom) (mkNatLit 1)
    let neTy ← mkAppM ``Ne #[x, y]
    match x'.getAppFn.constName?, y'.getAppFn.constName? with
    | some ``Noun.atom, some ``Noun.atom =>
      let i := x'.appArg!; let j := y'.appArg!
      if ← isDefEq i j then
        done v0 (← mkAppM ``ev_n5_eq #[h1, h2, ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x y)])
      else
        let i' := if let .lit (.natVal k) := (← whnfD i) then mkNatLit k else i
        let j' := if let .lit (.natVal k) := (← whnfD j) then mkNatLit k else j
        if let some h ← byTac (← mkAppM ``Ne #[i', j']) cx.arith then
          done v1 (← mkAppM ``ev_n5_ne #[h1, h2, ← mkExpectedTypeHint (← mkAppM ``ne_atoms #[h]) neTy])
        else if let some h ← byTac (← mkEq i' j') cx.arith then
          done v0 (← mkAppM ``ev_n5_eq #[h1, h2, ← mkExpectedTypeHint
            (← mkCongrArg (mkConst ``Noun.atom) h) (← mkEq x y)])
        else throwError "link_eval_nomm: the test {i} = {j}"
    | some ``Noun.atom, some ``Nomm.toNoun =>
      done v1 (← mkAppM ``ev_n5_ne #[h1, h2, ← mkExpectedTypeHint
        (← mkAppM ``Ne.symm #[← mkAppM ``Nomm.toNoun_ne_atom #[y'.appArg!, x'.appArg!]]) neTy])
    | some ``Noun.atom, some ``Noun.cell =>
      done v1 (← mkAppM ``ev_n5_ne #[h1, h2, ← mkExpectedTypeHint
        (← mkAppOptM ``ne_atom_cell #[x'.appArg!, y'.getArg! 0, y'.getArg! 1]) neTy])
    | some ``Noun.cell, some ``Noun.atom =>
      done v1 (← mkAppM ``ev_n5_ne #[h1, h2, ← mkExpectedTypeHint
        (← mkAppOptM ``ne_cell_atom #[y'.appArg!, x'.getArg! 0, x'.getArg! 1]) neTy])
    | _, _ => throwError "link_eval_nomm: the test ={indentExpr x}\nand{indentExpr y}"
  | some ``Nomm.n6 =>
    let (c, h1) ← ev cx t s a[0]!
    let c' ← whnfD c
    unless c'.isAppOf ``Noun.atom do throwError "link_eval_nomm: the condition{indentExpr c}"
    let k ← whnfD c'.appArg!
    let k ← match k with
      | .lit (.natVal k) => pure k
      | _ => match k.nat? with
        | some k => pure k
        | none => if k.isAppOf ``Nat.zero then pure 0 else if ← isDefEq k (mkNatLit 1) then pure 1 else throwError "link_eval_nomm: the condition{indentExpr c}"
    unless k ≤ 1 do throwError "link_eval_nomm: the condition is {k}"
    let ck := mkApp (mkConst ``Noun.atom) (mkNatLit k)
    let h1 ← mkExpectedTypeHint h1 (← mkEq (mkAppN (mkConst ``nommG) #[cx.lib, cx.gul, t, s, a[0]!])
      (← mkAppOptM ``Option.some #[none, mkApp (mkConst ``Tone.zero) ck]))
    let b := a[k + 1]!
    let (v, h) ← ev cx t s b
    if k == 0 then done v (← mkAppOptM ``ev_n6_0 #[cx.lib, cx.gul, t, s, a[0]!, a[1]!, a[2]!, v, h1, h])
    else done v (← mkAppOptM ``ev_n6_1 #[cx.lib, cx.gul, t, s, a[0]!, a[1]!, a[2]!, v, h1, h])
  | some ``Nomm.n7 =>
    let (s', h1) ← ev cx t s a[0]!
    let (v, h) ← ev cx t s' a[1]!
    done v (← mkAppM ``ev_n7 #[h1, h])
  | some ``Nomm.n10 =>
    let some ax := (← instantiateMVars a[0]!).nat? | throwError "link_eval_nomm: axis {a[0]!}"
    let (tg, h1) ← ev cx t s a[2]!
    let (x, h2) ← ev cx t s a[1]!
    let some (v, he) ← findEdit x tg ax | throwError "link_eval_nomm: the edit at {ax} of{indentExpr tg}"
    let he ← mkExpectedTypeHint he (← mkEq (mkApp3 (mkConst ``edit?) a[0]! x tg) (someNoun v))
    let ha ← mkDecideProof (← mkAppM ``Ne #[a[0]!, mkNatLit 0])
    done v (← mkAppM ``ev_n10 #[ha, h1, h2, he])
  | some ``Nomm.n11s =>
    let (v, h) ← ev cx t s a[1]!
    done v (← mkAppOptM ``ev_n11s #[cx.lib, cx.gul, t, s, a[0]!, a[1]!, a[2]!, v, h])
  | some ``Nomm.n11d =>
    let (c, h1) ← ev cx t s a[1]!
    let t' ← mkAppM ``ite #[← mkEq (mkApp (mkConst ``stopTag) a[0]!) (mkConst ``Bool.true),
      ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[a[0]!, c], t], t]
    let (v, h) ← ev cx t' s a[2]!
    done v (← mkAppOptM ``ev_n11d #[cx.lib, cx.gul, t, s, a[0]!, a[1]!, a[2]!, a[3]!, c, v, h1, h])
  | some ``Nomm.mean =>
    let (c, h1) ← ev cx t s a[0]!
    let t' ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[mkConst ``Tag.mean, c], t]
    let (v, h) ← ev cx t' s a[2]!
    done v (← mkAppOptM ``ev_mean #[cx.lib, cx.gul, t, s, a[0]!, a[2]!, a[1]!, a[3]!, c, v, a[4]!, h1, h])
  | _ => throwError "link_eval_nomm: the node {n'}"
where
  /-- `whnfD`, but a nomm's noun that is no cell yet stays `Nomm.toNoun n` -/
  whnfDN (e : Expr) : MetaM Expr := do
    let w ← whnfD e
    if w.isAppOf ``Noun.cell || w.isAppOf ``Noun.atom then return w
    let r ← whnfR e
    return if r.isAppOfArity ``Nomm.toNoun 1 then r else w
  isCtor (e : Expr) : MetaM Bool := do
    let some c := e.getAppFn.constName? | return false
    return (← getEnv).find? c matches some (.ctorInfo _)
  /-- a node of the nomm that a fact of the context runs -/
  node (cx : Ctx) (t s n : Expr) : TermElabM (Option (Expr × Expr)) := do
    for (_, h) in cx.nodes do
      let (ms, _, ty) ← forallMetaTelescope (← inferType h)
      let some (_, l, r) := ty.eq? | continue
      let st ← saveState
      if ← withTransparency .reducible (isDefEq (l.getArg! 4) n) then
        unless ← isDefEq l (mkAppN (mkConst ``nommG) #[cx.lib, cx.gul, t, s, l.getArg! 4]) do
          throwError "link_eval_nomm: the fact {h} is about this node, but not at{indentExpr s}\nbut at{indentExpr (l.getArg! 3)}"
        let r ← instantiateMVars r
        return some (r.appArg!.appArg!, ← instantiateMVars (mkAppN h ms))
      st.restore
    return none
  /-- a call: the first fact at this formula whose subject is the subject of the call -/
  call (cx : Ctx) (t s f : Expr) : TermElabM (Expr × Expr) := do
    let mut seen := 0
    for (g, h) in cx.facts do
      unless g == f do continue
      seen := seen + 1
      let st ← saveState
      try
        let (ms, _, ty) ← forallMetaTelescope (← inferType h)
        let some (_, l, r) := ty.eq? | throwError "no equation"
        -- l = minkR lib gul tr x F
        let want := mkAppN (mkConst ``minkR) #[cx.lib, cx.gul, t, s, f]
        if ← isDefEq l want then
          let r ← instantiateMVars r
          return (r.appArg!.appArg!, ← instantiateMVars (mkAppN h ms))
        st.restore
      catch _ => st.restore
    throwError "link_eval_nomm: no fact ({seen} at this formula) for the call of {f} at{indentExpr s}"

end EvRun

/-- **Run the nomm of the goal** `nommG lib gul t s N = some (Tone.zero V)` (see the head of this file).  The facts
about the callees are the hypotheses `∀ gul tr, minkR lib gul tr (C F x) F = some (Tone.zero v)`. -/
elab "link_eval_nomm" : tactic => withMainContext do
  let goal ← getMainGoal
  let gt ← whnfR (← instantiateMVars (← goal.getType)).consumeMData
  let some (_, l, r) := gt.eq? | throwError "link_eval_nomm: the goal is no equation{indentExpr gt}"
  unless l.isAppOfArity ``nommG 5 do throwError "link_eval_nomm: the goal is no run of a nomm"
  let a := l.getAppArgs
  let mut facts := #[]
  let mut slots := #[]
  let mut nodes := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if let some (_, sl, w) := ty.eq? then
      if sl.isAppOfArity ``slot? 2 && w.isAppOfArity ``Option.some 2 then
        -- Slot facts may use generated axis abbreviations.
        if let some k := (← whnfR (sl.getArg! 0)).nat? then
          slots := slots.push (k, sl.getArg! 1, w.appArg!, d.toExpr)
    unless ty.isForall do continue
    let b := ty.getForallBody
    unless b.isAppOfArity ``Eq 3 do continue
    let m := b.getArg! 1
    if m.isAppOfArity ``nommG 5 then nodes := nodes.push (m.getArg! 4, d.toExpr)
    unless m.isAppOfArity ``minkR 5 do continue
    facts := facts.push (m.getArg! 4, d.toExpr)
  let arith ← `(tactic| first | decide | omega)
  let (v, pf) ← EvRun.ev ⟨a[0]!, a[1]!, facts, slots, nodes, arith⟩ a[2]! a[3]! a[4]!
  let want := r.appArg!.appArg!
  unless ← isDefEq want v do throwError "link_eval_nomm: the run gives{indentExpr v}\nthe goal says{indentExpr want}"
  goal.assign (← mkExpectedTypeHint pf gt)

end Link
end Formalization
