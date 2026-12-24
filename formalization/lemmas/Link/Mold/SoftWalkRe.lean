import lemmas.Link.Mold.SoftWalk
import Lean

/-!
# `+soft-walk-emit`: the register that is fresh or kept (helper k23), inner tests as one step (helper k27)

`=^  ph  gen  ?.((need-has-none h) [rh gen] re)`: in the model `if needHasNone h then re else pure rh`.  The script opens
the model's hypotheses before the run has decided the test; `re_if` gives the value and the state of the step with the
test inside.  The loop splits on that test when the run stands at it, with the case's fact in the context, and the
hypotheses of the later `+emit` still hold the test: `iteHyp` settles an `if` whose test stands in the context, so that
the loop's `l2_stuck` brings them to the values of the case (it reads the fact only, so the fact itself stays).
-/

namespace Formalization
namespace Link

open SkaModel SkaModel.Comp

theorem re_if {Map : Type → Type} [HoonMap Map] (c : Bool) (r : Nat) (g : Gen Map) :
    (if c = true then re else pure r : CM Map Nat) g
      = some (if c = true then g.re else r, { g with re := if c = true then g.re + 1 else g.re }) := by
  cases c <;> rfl

open Lean Meta in
/-- `if c then a else b` where the context has `c`, `¬ c` or, at `c := (b = true)`, `b = false`. -/
simproc_decl iteHyp (ite _ _ _) := fun e => do
  let_expr ite α c inst a b := e | return .continue
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t == c then
      return .visit { expr := a, proof? := some (← mkAppOptM ``if_pos #[c, inst, d.toExpr, α, a, b]) }
    if t == mkNot c then
      return .visit { expr := b, proof? := some (← mkAppOptM ``if_neg #[c, inst, d.toExpr, α, a, b]) }
    if let some (_, x, y) := c.eq? then
      if y.isConstOf ``Bool.true then
        if let some (_, x', y') := t.eq? then
          if x' == x && y'.isConstOf ``Bool.false then
            let hn ← mkAppM ``ne_true_of_eq_false #[d.toExpr]
            return .visit { expr := b, proof? := some (← mkAppOptM ``if_neg #[c, inst, hn, α, a, b]) }
  return .continue

open Lean Meta in
/-- A state written out whose mode is `g.drop`, where the context has `g.drop = false`: the mode is `false`, as the run
shows it.  The fact itself is no state, so it stays. -/
simproc_decl dropHyp (SkaModel.Comp.Gen.mk _ _ _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let some i := args.findIdx? (fun a => a.isAppOf ``SkaModel.Comp.Gen.drop) | return .continue
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, x, y) := (← instantiateMVars d.type).eq? then
      if x == args[i]! && y.isConstOf ``Bool.false then
        let f ← withLocalDeclD `d (mkConst ``Bool) fun v => mkLambdaFVars #[v] (mkAppN e.getAppFn (args.set! i v))
        return .visit { expr := mkAppN e.getAppFn (args.set! i y), proof? := some (← mkCongrArg f d.toExpr) }
  return .continue

/-! ## Inner tests as one step

Four tests of the arm are inlined in its nomm: `+hed:so k`, `+tel:so k`, and the two halves of the block that takes the
cell apart (`?:(?=(%none -.h) ~ [%hed src rh]~)`, and the same for the tail).  Evaluated branch by branch they multiply
with everything that follows.  Here each piece of nomm is folded into a run of its own name before the simp set opens it
(`.._fold`, used downwards), and the named run has its value as the model writes it, so the branches join again. -/
section
open Nock

/-- The noun of `So.tel k` under a name of its own: the entry of the arm opens `So.tel`, at a variable too, and the
induction hypothesis then does not meet the call.  `telN_walk` brings the hypothesis to the same name. -/
def telN (k : Sock) : Noun := (So.tel k).toNoun

theorem telN_walk (r : Nat) (n : Need) (k : Sock) (p : Nat) :
    softWalkNoun (r, n, So.tel k, p) = C (A r) (C (needNoun n) (C (telN k) (A p))) := rfl

/-- The body of `+tel:so`, run on its gate. -/
noncomputable def telSoR (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone := nommG lib gul tr x
  (Nomm.n7 (Nomm.n0 1) (Nomm.n6
  (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
  (Nomm.n0 6)
  (Nomm.n6
    (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0))
      (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
    (Nomm.n1 (C (A 1) (A 0)))
    (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
      (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27))
      (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))

theorem telSoR_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : nommG lib gul tr x
  (Nomm.n7 (Nomm.n0 1) (Nomm.n6
  (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
  (Nomm.n0 6)
  (Nomm.n6
    (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0))
      (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
    (Nomm.n1 (C (A 1) (A 0)))
    (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
      (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27))
      (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)))))) = telSoR lib gul tr x := rfl

theorem telSoR_val (lib : Lib) (gul : Noun) (tr : Trace) (b c : Noun) (k : Sock) :
    telSoR lib gul tr (C b (C k.toNoun c)) = some (Tone.zero (telN k)) := by
  unfold telSoR telN
  rcases k with _ | ⟨_ | _ | ⟨p, q⟩, _ | ⟨h, t⟩⟩ <;>
    simp [nommG, nock_exec, eqCode, Sock.toNoun, Cape.toNoun, So.tel, Sock.dunno]

/-- The noun of `So.hed k` under a name of its own: the entry of the arm opens `So.hed`, at a variable too, and the
induction hypothesis then does not meet the call.  `hedN_walk` brings the hypothesis to the same name. -/
def hedN (k : Sock) : Noun := (So.hed k).toNoun

theorem hedN_walk (r : Nat) (n : Need) (k : Sock) (p : Nat) :
    softWalkNoun (r, n, So.hed k, p) = C (A r) (C (needNoun n) (C (hedN k) (A p))) := rfl

/-- The body of `+hed:so`, run on its gate. -/
noncomputable def hedSoR (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone := nommG lib gul tr x
  (Nomm.n7 (Nomm.n0 1) (Nomm.n6
  (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
  (Nomm.n0 6)
  (Nomm.n6
    (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0))
      (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
    (Nomm.n1 (C (A 1) (A 0)))
    (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
      (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26))
      (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))

theorem hedSoR_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : nommG lib gul tr x
  (Nomm.n7 (Nomm.n0 1) (Nomm.n6
  (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
  (Nomm.n0 6)
  (Nomm.n6
    (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0))
      (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
    (Nomm.n1 (C (A 1) (A 0)))
    (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
      (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26))
      (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)))))) = hedSoR lib gul tr x := rfl

theorem hedSoR_val (lib : Lib) (gul : Noun) (tr : Trace) (b c : Noun) (k : Sock) :
    hedSoR lib gul tr (C b (C k.toNoun c)) = some (Tone.zero (hedN k)) := by
  unfold hedSoR hedN
  rcases k with _ | ⟨_ | _ | ⟨p, q⟩, _ | ⟨h, t⟩⟩ <;>
    simp [nommG, nock_exec, eqCode, Sock.toNoun, Cape.toNoun, So.hed, Sock.dunno]

/-- What a half of the block is, from the need as a noun and the two registers as they are read. -/
def halfK (tag : Nat) (tr : Trace) (h : Noun) (s r : Option Noun) : Option Tone :=
  tbind (okOr tr (slot? 2 h)) fun t => if A 1701736302 = t then some (Tone.zero (A 0)) else
    tbind (okOr tr s) fun a => tbind (okOr tr r) fun b => some (Tone.zero (C (C (A tag) (C a b)) (A 0)))

theorem halfK_hed (tr : Trace) (h : Need) (src r : Nat) : halfK 6579560 tr (needNoun h) (some (A src)) (some (A r))
    = some (Tone.zero (listNoun Pole.toNoun (if h = Need.none then [] else [Pole.hed src r]))) := by
  cases h <;> simp [halfK, needNoun, nock_exec, okOr, tbind, atom_ne_needNoun, listNoun, Pole.toNoun, Tag.hed, Tag.none, Tag.this, Tag.both, Tag.lax]

theorem halfK_tal (tr : Trace) (h : Need) (src r : Nat) : halfK 7102836 tr (needNoun h) (some (A src)) (some (A r))
    = some (Tone.zero (listNoun Pole.toNoun (if h = Need.none then [] else [Pole.tal src r]))) := by
  cases h <;> simp [halfK, needNoun, nock_exec, okOr, tbind, atom_ne_needNoun, listNoun, Pole.toNoun, Tag.tal, Tag.none, Tag.this, Tag.both, Tag.lax]

theorem half_hed_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : nommG lib gul tr x
  (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 16376)) (Nomm.n1 (A 0))
  (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 65528) (Nomm.n0 510))) (Nomm.n1 (A 0))))
    = tbind (okOr tr (slot? 8188 x)) fun h => halfK 6579560 tr h (slot? 65528 x) (slot? 510 x) := by
  simp only [nommG]
  cases e : slot? 8188 x with
  | none => rw [show slot? 16376 x = none from slot?_left_none (k := 8188) (by decide) e]; rfl
  | some h =>
    rw [show slot? 16376 x = slot? 2 h from slot?_var_left (k := 8188) e]
    simp only [halfK, okOr_some, tbind_zero]
    cases slot? 2 h with
    | none => rfl
    | some t =>
      by_cases e : A 1701736302 = t
      · simp [okOr, tbind, eqCode, e]
      · cases slot? 65528 x <;> cases slot? 510 x <;> simp [okOr, tbind, eqCode, e]

theorem half_tal_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : nommG lib gul tr x
  (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 16378)) (Nomm.n1 (A 0))
  (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 65528) (Nomm.n0 254))) (Nomm.n1 (A 0))))
    = tbind (okOr tr (slot? 8189 x)) fun h => halfK 7102836 tr h (slot? 65528 x) (slot? 254 x) := by
  simp only [nommG]
  cases e : slot? 8189 x with
  | none => rw [show slot? 16378 x = none from slot?_left_none (k := 8189) (by decide) e]; rfl
  | some h =>
    rw [show slot? 16378 x = slot? 2 h from slot?_var_left (k := 8189) e]
    simp only [halfK, okOr_some, tbind_zero]
    cases slot? 2 h with
    | none => rfl
    | some t =>
      by_cases e : A 1701736302 = t
      · simp [okOr, tbind, eqCode, e]
      · cases slot? 65528 x <;> cases slot? 254 x <;> simp [okOr, tbind, eqCode, e]

end

open Lean Meta in
/-- An annotation (`mdata`) dropped.  A `have` before the induction leaves `noImplicitLambda` on the goal (`refine_lift`
is `refine no_implicit_lambda% ..`), `fun_induction` copies it into the MIDDLE of each induction hypothesis
(`∀ rt pt con g, .. → [mdata] ∀ r, ..`), and there `l2_rec` does not see that the hypothesis ends in a run. -/
dsimproc_decl dropMdata (_) := fun e => do
  if e.isMData then return .visit e.consumeMData else return .continue

end Link
end Formalization

#print axioms Formalization.Link.re_if
#print axioms Formalization.Link.telSoR_val
#print axioms Formalization.Link.hedSoR_val
#print axioms Formalization.Link.halfK_hed
#print axioms Formalization.Link.halfK_tal
#print axioms Formalization.Link.half_hed_fold
#print axioms Formalization.Link.half_tal_fold
