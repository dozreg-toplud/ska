import lemmas.Ska.CompRingContract
import Lean

/-!
# The arms of `+comp` do not read the ops of the blocks: a simulation over a relation of blocks (track R)

PLACEHOLDER HEADER
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Plain ops, the relation of blocks, of states, of steps -/

/-- An op that is no call. -/
def plainP : Pole → Bool
  | Pole.cal _ _ _ | Pole.caf _ _ _ _ | Pole.cam _ _ _ _ | Pole.csl _ _ _ | Pole.csf _ _ _ _ | Pole.csm _ _ _ _ => false
  | _ => true

/-- An end that is no tail call. -/
def plainT : Termin → Bool
  | Termin.jmp _ _ | Termin.jmf _ _ _ | Termin.jsp _ _ | Termin.jsf _ _ _ => false
  | _ => true

/-- Ops with no call among them. -/
def PlainOps (ops : List Pole) : Prop := ∀ p ∈ ops, plainP p = true

theorem PlainOps.nil : PlainOps [] := fun _ h => by cases h

theorem PlainOps.cons {p : Pole} {l : List Pole} (hp : plainP p = true) (hl : PlainOps l) : PlainOps (p :: l) :=
  fun q hq => by
    rcases List.mem_cons.mp hq with rfl | h
    · exact hp
    · exact hl q h

theorem PlainOps.map {α : Type} (f : α → Pole) (hf : ∀ a, plainP (f a) = true) (l : List α) : PlainOps (l.map f) :=
  fun q hq => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    exact hf a

/-- **A relation of blocks that the arms of `+comp` keep**: they read a block's parameters and
whether it ends in a `%hop` (and where to), put plain ops in front of its body, and replace its
parameters or its end by a plain one; a new block of plain ops is related to itself. -/
class BlobRel (B : Blob → Blob → Prop) : Prop where
  par : ∀ {b b' : Blob}, B b b' → b.par = b'.par
  hop : ∀ {b b' : Blob}, B b b' → ∀ t, b.fin = Termin.hop t ↔ b'.fin = Termin.hop t
  plain : ∀ (par : List Nat) (body : List Pole) (fin : Termin), PlainOps body → plainT fin = true →
    B ⟨par, body, fin⟩ ⟨par, body, fin⟩
  body : ∀ {b b' : Blob} (ops : List Pole), B b b' → PlainOps ops →
    B ⟨b.par, ops ++ b.body, b.fin⟩ ⟨b'.par, ops ++ b'.body, b'.fin⟩
  setPar : ∀ {b b' : Blob} (p : List Nat), B b b' → B ⟨p, b.body, b.fin⟩ ⟨p, b'.body, b'.fin⟩
  setFin : ∀ {b b' : Blob} (t : Termin), B b b' → plainT t = true → B ⟨b.par, b.body, t⟩ ⟨b'.par, b'.body, t⟩

/-- Two options related: both `none`, or values related. -/
def OptRel {α : Type} (B : α → α → Prop) : Option α → Option α → Prop
  | Option.none, Option.none => True
  | some a, some b => B a b
  | _, _ => False

variable {B : Blob → Blob → Prop} [BlobRel B]

/-- Two blocks related both end in the same `%hop`, or neither ends in a `%hop`. -/
theorem BlobRel.hopCases {b b' : Blob} (h : B b b') :
    (∃ t, b.fin = Termin.hop t ∧ b'.fin = Termin.hop t) ∨ ((∀ t, b.fin ≠ Termin.hop t) ∧ ∀ t, b'.fin ≠ Termin.hop t) := by
  by_cases hh : ∃ t, b.fin = Termin.hop t
  · obtain ⟨t, ht⟩ := hh
    exact Or.inl ⟨t, ht, (BlobRel.hop h t).1 ht⟩
  · exact Or.inr ⟨fun t ht => hh ⟨t, ht⟩, fun t ht => hh ⟨t, (BlobRel.hop h t).2 ht⟩⟩

/-- **Two states of `+comp` with related blocks**, every other field equal. -/
structure GenRel (B : Blob → Blob → Prop) (g g' : Gen Map) : Prop where
  re : g.re = g'.re
  bo : g.bo = g'.bo
  id : g.id = g'.id
  drop : g.drop = g'.drop
  tags : g.tags = g'.tags
  cond : g.cond = g'.cond
  blocks : ∀ k, OptRel B (HoonMap.get g.blocks k) (HoonMap.get g'.blocks k)

/-- The second state is the first with other blocks. -/
theorem GenRel.elim {g g' : Gen Map} (h : GenRel B g g') :
    ∃ bl' : Map Blob, g' = { g with blocks := bl' } ∧ ∀ k, OptRel B (HoonMap.get g.blocks k) (HoonMap.get bl' k) := by
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  rcases g' with ⟨re', bo', id', drop', blocks', tags', cond'⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6
  exact ⟨blocks', rfl, h7⟩

/-- A related block put at the same label. -/
theorem OptRel.put {bl bl' : Map Blob} (h : ∀ k, OptRel B (HoonMap.get bl k) (HoonMap.get bl' k)) (o : Nat)
    {b b' : Blob} (hb : B b b') (k : Nat) :
    OptRel B (HoonMap.get (HoonMap.put bl o b) k) (HoonMap.get (HoonMap.put bl' o b') k) := by
  simp only [HoonMap.get_put]
  split
  · exact hb
  · exact h k

/-- Two results of steps related: both crash, or the same value at related states. -/
def ResRel {α : Type} (B : Blob → Blob → Prop) : Option (α × Gen Map) → Option (α × Gen Map) → Prop
  | Option.none, Option.none => True
  | some (a, g1), some (a0, g1') => a = a0 ∧ GenRel B g1 g1'
  | _, _ => False

/-- **Two steps of `+comp` simulate each other over `B`**: from related states both crash, or
both return the same value at related states. -/
def CMSim {α : Type} (B : Blob → Blob → Prop) (m m0 : CM Map α) : Prop :=
  ∀ g g', GenRel B g g' → ResRel B (m g) (m0 g')

namespace CMSim

theorem pure' {α : Type} (a : α) : CMSim (Map := Map) B (pure a) (pure a) := fun _ _ h => ⟨rfl, h⟩

/-- `bind`, with a fact `P` of the value the first step returns. -/
theorem bindPost {α β : Type} {P : α → Prop} {m m0 : CM Map α} {f f0 : α → CM Map β} (hm : CMSim B m m0)
    (hp : ∀ g a g1, m g = some (a, g1) → P a) (hf : ∀ a, P a → CMSim B (f a) (f0 a)) :
    CMSim B (m >>= f) (m0 >>= f0) := by
  intro g g' hg
  have h := hm g g' hg
  have hp' := hp g
  show ResRel B ((m g).bind fun p => f p.1 p.2) ((m0 g').bind fun p => f0 p.1 p.2)
  generalize m g = r at h hp' ⊢
  generalize m0 g' = r0 at h ⊢
  rcases r with _ | ⟨a, g1⟩ <;> rcases r0 with _ | ⟨a0, g1'⟩
  · trivial
  · exact h.elim
  · exact h.elim
  obtain ⟨rfl, h1⟩ := h
  exact hf a (hp' a g1 rfl) g1 g1' h1

theorem bind' {α β : Type} {m m0 : CM Map α} {f f0 : α → CM Map β} (hm : CMSim B m m0)
    (hf : ∀ a, CMSim B (f a) (f0 a)) : CMSim B (m >>= f) (m0 >>= f0) :=
  bindPost (P := fun _ => True) hm (fun _ _ _ _ => trivial) fun a _ => hf a

/-- `get` and a step that may read the state: the states read are related. -/
theorem bindGet {β : Type} {f f0 : Gen Map → CM Map β} (hf : ∀ g g', GenRel B g g' → CMSim B (f g) (f0 g')) :
    CMSim B (get >>= f) (get >>= f0) := fun g g' hg => hf g g' hg g g' hg

theorem crash {α : Type} : CMSim (Map := Map) B (fun _ => Option.none : CM Map α) (fun _ => Option.none) :=
  fun _ _ _ => trivial

theorem crashM' {α : Type} : CMSim (Map := Map) B (crashM : CM Map α) crashM := fun _ _ _ => trivial

end CMSim

/-! ## The primitives -/

/-- Close a goal about a primitive that does not touch the blocks, after `GenRel.elim`. -/
macro "raw_sim " hb:ident : tactic => `(tactic| (
  try dsimp only
  repeat (first
    | exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, $hb⟩⟩
    | exact True.intro
    | split)))

theorem re_sim : CMSim (Map := Map) B re re := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold re; raw_sim hb

theorem oo_sim : CMSim (Map := Map) B oo oo := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold oo; raw_sim hb

theorem freshId_sim : CMSim (Map := Map) B freshId freshId := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold freshId; raw_sim hb

theorem idM_sim : CMSim (Map := Map) B idM idM := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold idM; raw_sim hb

theorem getCond_sim : CMSim (Map := Map) B getCond getCond := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold getCond; raw_sim hb

theorem setTag_sim (o : Nat) (region : List Nat) : CMSim (Map := Map) B (setTag o region) (setTag o region) :=
  fun g g' h => by
    obtain ⟨bl', rfl, hb⟩ := h.elim
    unfold setTag; raw_sim hb

theorem liftO_sim {α : Type} (x : Option α) : CMSim (Map := Map) B (liftO x) (liftO x) := fun g g' h => by
  unfold liftO
  cases x
  · exact True.intro
  · exact ⟨rfl, h⟩

theorem copyTag_sim (frm : Nat) (tos : List Nat) : CMSim (Map := Map) B (copyTag frm tos) (copyTag frm tos) :=
  fun g g' h => by
    obtain ⟨bl', rfl, hb⟩ := h.elim
    unfold copyTag
    cases HoonMap.get g.tags frm <;> raw_sim hb

theorem proxy_sim (r o : Nat) : CMSim (Map := Map) B (proxy r o) (proxy r o) := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold proxy
  dsimp only
  generalize HoonMap.get g.tags o = x
  cases x <;> raw_sim hb

theorem sectStep_sim (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    CMSim (Map := Map) B (sectStep rid yes made acc k) (sectStep rid yes made acc k) := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold sectStep; raw_sim hb

/-- `+emir` of related blocks. -/
theorem emir_rel (o : Nat) {b b' : Blob} (hb : B b b') : CMSim (Map := Map) B (emir o b) (emir o b') := fun g g' h => by
  show ResRel B (some ((), if g.drop then g else _)) (some ((), if g'.drop then g' else _))
  rw [h.drop]
  split
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, ⟨h.re, h.bo, h.id, rfl, h.tags, h.cond, OptRel.put h.blocks o hb⟩⟩

/-- `+emit` of related blocks. -/
theorem emit_rel {b b' : Blob} (hb : B b b') : CMSim (Map := Map) B (emit b) (emit b') :=
  CMSim.bind' oo_sim fun o => CMSim.bind' (emir_rel o hb) fun _ => CMSim.pure' _

/-- `+emit` of a block of plain ops. -/
theorem emit_sim (par : List Nat) (body : List Pole) (fin : Termin) (hb : PlainOps body) (hf : plainT fin = true) :
    CMSim (Map := Map) B (emit ⟨par, body, fin⟩) (emit ⟨par, body, fin⟩) :=
  emit_rel (BlobRel.plain par body fin hb hf)

/-- `+add-ops` of plain ops. -/
theorem addOps_sim (o : Nat) (ops : List Pole) (ho : PlainOps ops) : CMSim (Map := Map) B (addOps o ops) (addOps o ops) := by
  intro g g' h
  show ResRel B (if g.drop then _ else _) (if g'.drop then _ else _)
  rw [h.drop]
  split
  · exact ⟨rfl, h⟩
  · have hk := h.blocks o
    generalize HoonMap.get g.blocks o = b1 at hk ⊢
    generalize HoonMap.get g'.blocks o = b0 at hk ⊢
    rcases b1 with _ | b1 <;> rcases b0 with _ | b0
    · trivial
    · exact hk.elim
    · exact hk.elim
    exact ⟨rfl, ⟨h.re, h.bo, h.id, rfl, h.tags, h.cond, OptRel.put h.blocks o (BlobRel.body ops hk ho)⟩⟩

/-- `+insert-hop`. -/
theorem insertHop_sim (a o1 o2 : Nat) : CMSim (Map := Map) B (insertHop a o1 o2) (insertHop a o1 o2) := by
  intro g g' h
  show ResRel B (if g.drop then _ else _) (if g'.drop then _ else _)
  rw [h.drop]
  split
  · exact ⟨rfl, h⟩
  · have hk := h.blocks a
    generalize HoonMap.get g.blocks a = b1 at hk ⊢
    generalize HoonMap.get g'.blocks a = b0 at hk ⊢
    rcases b1 with _ | b1 <;> rcases b0 with _ | b0
    · trivial
    · exact hk.elim
    · exact hk.elim
    have hp := BlobRel.par hk
    simp only [Option.bind_some]
    rcases BlobRel.hopCases hk with ⟨t, ht, ht'⟩ | ⟨hn, hn'⟩
    · simp only [ht, ht', ← hp]
      split
      · trivial
      · refine ⟨rfl, ⟨h.re, h.bo, h.id, rfl, h.tags, h.cond, ?_⟩⟩
        refine OptRel.put (OptRel.put h.blocks o2 ?_) a (BlobRel.plain _ _ _ PlainOps.nil rfl)
        have := BlobRel.setPar [] hk
        rw [ht, ht'] at this
        exact this
    · repeat (first | exact True.intro | exact absurd ‹_› (hn _) | exact absurd ‹_› (hn' _) | split)

/-- `~(jab by blocks)` with gates that keep the relation. -/
theorem jabBlock_sim (o : Nat) {f f0 : Blob → Option Blob} (hf : ∀ b b', B b b' → OptRel B (f b) (f0 b')) :
    CMSim (Map := Map) B (jabBlock o f) (jabBlock o f0) := by
  intro g g' h
  unfold jabBlock
  have hk := h.blocks o
  generalize HoonMap.get g.blocks o = b1 at hk ⊢
  generalize HoonMap.get g'.blocks o = b0 at hk ⊢
  rcases b1 with _ | b1 <;> rcases b0 with _ | b0
  · trivial
  · exact hk.elim
  · exact hk.elim
  have h2 := hf b1 b0 hk
  simp only [Option.bind_some]
  generalize f b1 = c1 at h2 ⊢
  generalize f0 b0 = c0 at h2 ⊢
  rcases c1 with _ | c1 <;> rcases c0 with _ | c0
  · trivial
  · exact h2.elim
  · exact h2.elim
  exact ⟨rfl, ⟨h.re, h.bo, h.id, h.drop, h.tags, h.cond, OptRel.put h.blocks o h2⟩⟩

/-- The `lens-hop` of `+sect` keeps the relation. -/
theorem lensHop_rel (args : List (Option Nat)) {b b' : Blob} (h : B b b') : OptRel B (lensHop args b) (lensHop args b') := by
  unfold lensHop
  rcases BlobRel.hopCases h with ⟨t, ht, ht'⟩ | ⟨hn, hn'⟩
  · simp only [ht, ht']
    exact BlobRel.setFin _ h rfl
  · repeat (first | exact True.intro | exact absurd ‹_› (hn _) | exact absurd ‹_› (hn' _) | split)

/-- A left fold of steps. -/
theorem foldlM_sim {α β : Type} {f f0 : α → β → CM Map α} (hf : ∀ a b, CMSim B (f a b) (f0 a b)) :
    ∀ (l : List β) (a : α), CMSim B (l.foldlM f a) (l.foldlM f0 a)
  | [], a => by simp only [List.foldlM_nil]; exact CMSim.pure' _
  | b :: l, a => by
    simp only [List.foldlM_cons]
    exact CMSim.bind' (hf a b) fun a' => foldlM_sim hf l a'

/-! ## The tactic -/

open Lean Elab Meta Tactic in
/-- On a goal `CMSim B (c ..) (c ..)`, apply the theorem `c_sim` if there is one. -/
elab "cmsim_base" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``CMSim do throwError "cmsim_base: not a CMSim goal"
  let args := t.getAppArgs
  let m := args[args.size - 2]!.headBeta
  let some c := m.getAppFn.constName? | throwError "cmsim_base: no head constant"
  let thm := c.appendAfter "_sim"
  unless (← getEnv).contains thm do throwError "cmsim_base: no theorem {thm}"
  let gs ← g.apply (← mkConstWithFreshMVarLevels thm)
  replaceMainGoal gs

/-- Close a goal `PlainOps ops` or `plainT fin = true`. -/
macro "plain_side" : tactic => `(tactic| first
  | exact PlainOps.nil
  | assumption
  | (show plainT _ = true; rfl)
  | (show PlainOps _; intro p hp; simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.not_mem_nil, or_false, false_or] at hp; (try rcases hp with rfl | rfl | rfl | rfl); first | rfl | (subst_vars; rfl) | (rcases hp with ⟨_, _, rfl⟩ ; rfl) | (simp_all [PlainOps, plainP]; done)))

open Lean Elab Meta Tactic in
/-- `intro` on a goal that is a `∀` as it stands (`intro` alone would unfold `CMSim`). -/
elab "cmsim_intro" : tactic => do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isForall do throwError "cmsim_intro: not a forall"
  let (_, g) ← (← getMainGoal).intro1
  replaceMainGoal [g]

/-- One step of `cmsim`. -/
macro "cmsim_step" : tactic => `(tactic| first
  | exact CMSim.pure' _
  | exact CMSim.crash
  | exact CMSim.crashM'
  | cmsim_base
  | (apply CMSim.bindGet; intro _ _ hgd; simp only [hgd.drop]; clear hgd)
  | apply CMSim.bind'
  | cmsim_intro
  | apply_assumption
  | plain_side
  | split)

/-- Prove `CMSim` of a step built from the arms. -/
macro "cmsim" : tactic => `(tactic| repeat cmsim_step)

open Lean Elab Meta Command in
/-- `cm_sim c by tac`: the theorem `c_sim : ∀ args {B} [BlobRel B], CMSim B (c args) (c args)`. -/
elab "cm_sim " id:ident " by " tac:tacticSeq : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let thmName := n.appendAfter "_sim"
  let (type, value) ← liftTermElabM do
    let lvls := ci.levelParams.map mkLevelParam
    forallTelescope ci.type fun xs _ => do
      let e := mkAppN (mkConst n lvls) xs
      -- a constant that does not use the map laws has no `[HoonMap Map]`: add one
      let mut hasInst := false
      let mut mapV : Option Expr := none
      for x in xs do
        let tx ← inferType x
        if tx.isAppOf ``HoonMap then hasInst := true
        if tx.isArrow && mapV.isNone then mapV := some x
      let k (xs : Array Expr) : TermElabM (Expr × Expr) := do
        let blob := mkConst ``Blob
        withLocalDecl `B BinderInfo.implicit (← mkArrow blob (← mkArrow blob (mkSort Level.zero))) fun B => do
        withLocalDecl `hB BinderInfo.instImplicit (← mkAppM ``BlobRel #[B]) fun hB => do
          let t ← instantiateMVars (← mkAppM ``CMSim #[B, e, e])
          let mvar ← mkFreshExprSyntheticOpaqueMVar t
          let goals ← Tactic.run mvar.mvarId! (Tactic.evalTactic tac)
          unless goals.isEmpty do throwError "cm_sim {n}: unsolved goals\n{goalsToMessageData goals}"
          let value ← instantiateMVars mvar
          let fvars := xs ++ #[B, hB]
          return (← mkForallFVars fvars t, ← mkLambdaFVars fvars value)
      match hasInst, mapV with
      | false, some mv => withLocalDecl `instMap BinderInfo.instImplicit (← mkAppM ``HoonMap #[mv]) fun i => k (xs.push i)
      | _, _ => k xs
  liftCoreM <| addDecl (Declaration.thmDecl { name := thmName, levelParams := ci.levelParams, type, value })

/-! ## The arms of the needs -/

cm_sim must by unfold must; cmsim
#check @must_sim

cm_sim splitNeed by unfold splitNeed; cmsim
#check @splitNeed_sim

end Comp
end SkaModel
end Formalization
