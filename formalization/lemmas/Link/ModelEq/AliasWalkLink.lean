import lemmas.Link.ModelEq.AliasJoinLink
import lemmas.Link.ModelEq.AliasLink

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
