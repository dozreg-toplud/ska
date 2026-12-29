import proofs.Sound.Workers.Paired
import proofs.Sound.Run.NoSubCore

/-! Use the type-directed walk of NoSubCore with a different invariant.
All op lists passed between gates contain no head extraction. The internal
list made by kernNeed is consumed immediately at addOps, and is handled
as one step. Blocks can contain the resulting pairs. -/
namespace Formalization.SkaModel.WorkerCel
open Nock Comp NS

scoped instance (priority := high) okPole : Ok Pole := ⟨fun p => headOp p = false⟩
scoped instance (priority := high) okBlob : Ok Blob := ⟨fun b => Paired b.body⟩
scoped instance (priority := high) okTermin : Ok Termin := ⟨fun _ => True⟩
scoped instance : OkTriv Termin := ⟨fun _ => trivial⟩
scoped instance (priority := high) okCM {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] :
    Ok (StateT (Comp.Gen Map) Option α) := ⟨Keeps (fun g => Bodies g.blocks)⟩
scoped instance (priority := high) okCMS {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] :
    Ok (StateT (GenSf Map) Option α) := ⟨Keeps (fun s => Bodies s.g.blocks)⟩

@[ns_simp] theorem ok_head (p : Pole) : Ok.ok p = (headOp p = false) := rfl
@[ns_simp] theorem ok_body (b : Blob) : Ok.ok b = Paired b.body := rfl
@[ns_simp] theorem paired_cons {p : Pole} (h : headOp p = false) (l : List Pole) :
    Paired (p :: l) = Paired l := propext ⟨Paired.tail,.cons h⟩
@[ns_simp] theorem paired_nil : Paired [] = True := eq_true .nil
@[ns_simp] theorem paired_of_noHead {l : List Pole} (h : Ok.ok l) : Paired l = True :=
  eq_true (.noHead h)

variable {Map : Type → Type} [HoonMap Map]

theorem Bodies.put {blocks : Map Blob} (h : Bodies blocks) {o : Nat} {b : Blob} (hb : Paired b.body) :
    Bodies (HoonMap.put blocks o b) := by
  intro o' b' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hb
  · exact h o' b' e

theorem add_paired {o : Nat} {ops : List Pole} (hop : Paired ops) :
    Keeps (fun g : Comp.Gen Map => Bodies g.blocks) (addOps o ops) := by
  refine ⟨fun s a s' e h => ?_⟩
  unfold addOps at e
  split at e
  · cases e; exact ⟨h,trivial⟩
  · cases hg : HoonMap.get s.blocks o with
    | none => rw [hg] at e; cases e
    | some b =>
      rw [hg] at e; cases e
      exact ⟨h.put (hop.append (h _ _ hg)),trivial⟩

theorem kern_add (o r : Nat) (n : Need) :
    Keeps (fun g : Comp.Gen Map => Bodies g.blocks) (kernNeed r n >>= addOps o) := by
  refine ⟨fun s a s' h hs => ?_⟩
  simp only [bind,StateT.bind] at h
  obtain ⟨⟨l,v⟩,he,h⟩ := Option.bind_eq_some_iff.mp h
  have hv : v.blocks = s.blocks := by
    have aux : ∀ (n : Need) r l (s v : Comp.Gen Map) m, kernLoop r n l s = some (m,v) → v.blocks = s.blocks := by
      intro n
      induction n <;> intro i a g g' m h <;>
        simp only [kernLoop,kernBoth,bind,StateT.bind,re,Option.bind_some] at h
      case none => cases h; rfl
      case this => split at h <;> cases h; rfl
      case lax => split at h <;> cases h; rfl
      all_goals
        rename_i ih jh
        obtain ⟨⟨_,_⟩,e₁,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_,_⟩,e₂,h⟩ := Option.bind_eq_some_iff.mp h
        split at h <;> cases h
        have ht := jh _ _ _ _ _ e₁
        exact (ih _ _ _ _ _ e₂).trans ht
    exact aux _ _ _ _ _ _ he
  exact (add_paired (kern_paired he)).keep _ _ _ h (by rw [hv]; exact hs)

@[ns_simp] theorem headOp_imm (n : Noun) (d : Nat) : headOp (Pole.imm n d) = false := rfl
@[ns_simp] theorem headOp_mov (s d : Nat) : headOp (Pole.mov s d) = false := rfl
@[ns_simp] theorem headOp_inc (s d : Nat) : headOp (Pole.inc s d) = false := rfl
@[ns_simp] theorem headOp_con (h t d : Nat) : headOp (Pole.con h t d) = false := rfl
@[ns_simp] theorem headOp_cel (p : Nat) : headOp (Pole.cel p) = false := rfl
@[ns_simp] theorem headOp_lob (p : Nat) : headOp (Pole.lob p) = false := rfl
@[ns_simp] theorem headOp_equ (l r : Nat) : headOp (Pole.equ l r) = false := rfl
@[ns_simp] theorem headOp_hsp (n : Nat) (f : Noun) : headOp (Pole.hsp n f) = false := rfl
@[ns_simp] theorem headOp_hse (n : Nat) (f : Noun) : headOp (Pole.hse n f) = false := rfl
@[ns_simp] theorem headOp_hdp (n : Nat) (p : Nat) (f : Noun) : headOp (Pole.hdp n p f) = false := rfl
@[ns_simp] theorem headOp_hde (n : Nat) (p : Nat) (f : Noun) : headOp (Pole.hde n p f) = false := rfl
@[ns_simp] theorem headOp_hmp (a : Bell) (v : List Nat) (f : Noun) : headOp (Pole.hmp a v f) = false := rfl
@[ns_simp] theorem headOp_hme (a : Bell) (v : List Nat) (f : Noun) : headOp (Pole.hme a v f) = false := rfl
@[ns_simp] theorem headOp_hcp (n : Noun) (f : Noun) : headOp (Pole.hcp n f) = false := rfl
@[ns_simp] theorem headOp_hce (n : Noun) (f : Noun) : headOp (Pole.hce n f) = false := rfl
@[ns_simp] theorem headOp_spy (e p d : Nat) : headOp (Pole.spy e p d) = false := rfl
@[ns_simp] theorem headOp_nok (u f d : Nat) : headOp (Pole.nok u f d) = false := rfl
@[ns_simp] theorem headOp_cal (a : Bell) (v : List Nat) (d : Nat) : headOp (Pole.cal a v d) = false := rfl
@[ns_simp] theorem headOp_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : headOp (Pole.caf a v d n) = false := rfl
@[ns_simp] theorem headOp_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : headOp (Pole.cam a v d k) = false := rfl

@[ns_simp] theorem headOp_csl (a : Bell) (s d : Nat) : headOp (Pole.csl a s d) = false := rfl
@[ns_simp] theorem headOp_csf (a : Bell) (s d : Nat) (n : Ring) : headOp (Pole.csf a s d n) = false := rfl
@[ns_simp] theorem headOp_csm (a : Bell) (s d : Nat) (k : Noun) : headOp (Pole.csm a s d k) = false := rfl

open Lean Meta Elab Tactic

/-- Use the worker lemmas for state primitives and the shared combinators
for structural recursion. Keep kernNeed and its consumer together. -/
def pairStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let opens := t.isAppOfArity ``Ok.ok 3 &&
    (let i := (t.getArg! 1).getAppFn; i.isConstOf ``okCM || i.isConstOf ``okCMS)
  let t' ← if opens then withTransparency .instances (whnf t) else pure t
  let g ← if t' == t then pure g else g.replaceTargetDefEq t'
  if t'.isAppOfArity ``Keeps 5 || t'.isAppOfArity ``Ok.ok 3 then
    let m := t'.appArg!.consumeMData.headBeta
    if m.isAppOf ``Bind.bind && m.appFn!.appArg!.isAppOf ``kernNeed then
      return ← runOn g `(tactic| apply kern_add)
    if let .const (.str _ s) _ := m.getAppFn then
      let lem := `Formalization.SkaModel.WorkerCel ++ Name.mkSimple ("ok_" ++ s)
      if (← getEnv).contains lem then
        return ← runOn g `(tactic| apply $(mkIdent lem))
  let st ← saveState
  try NS.nsStep g
  catch _ =>
    st.restore
    NS.applyHyp g

elab "pair_run" : tactic => do
  let mut todo := [← getMainGoal]
  let rest := (← getGoals).tail
  let mut stuck : Array MVarId := #[]
  let mut fuel := 20000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail
    if ← g.isAssigned then continue
    let s ← saveState
    try
      let gs ← pairStep g
      todo := gs ++ todo
    catch _ =>
      s.restore
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

macro "pair_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; pair_run))
macro "pair_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> pair_run))

end Formalization.SkaModel.WorkerCel
