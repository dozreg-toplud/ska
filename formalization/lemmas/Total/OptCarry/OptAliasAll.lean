import lemmas.Total.OptCarry.OptAliasInv

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasAll.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The walk invariant of `+alias` over executions

The induction over `topo` that assembles the pieces of `OptAliasInv.lean`
along executions of the code before.  **`AWInv`** is the invariant at the
point `pre` of the walk with state `g`: `ARev`, `OldW`, every edge of a block
not walked yet still listed in `rev` (`pend`), and at the end of every walked
jumping block `q` that an execution from the entry reaches, **`EndOK`**: the
facts, immediates and block after of `q` are stored, the registers the end
after reads are in `DefW bl pre`, `AOK` and `ABInv` hold with the global `old`
of `g` and `Done` = `DoneE bl pre p bq` for the path `p` the execution took
(`epath`), and the jump the end before takes is listed in `rev` and is taken
by the end after, to the same block, with its arguments renamed by the
global `old` (so of the same values, `argV`).

* **`awa_steps_last`**, **`awa_inblock_passed`**: an execution from the entry
  either stays in block `0`, or ends with a jump into the block it stands in
  and then runs its pass and a prefix of its ops (`OpsRun`, through `as_sem`).
* **`awa_start_entry`**, **`awa_start_jump`**: `AOK` and `ABInv` at the start
  of the block, from `entryInfo` or from `EndOK` at the predecessor taken
  (`aedge_aok`, `aedge_abinv`, `awi_edge_side`, `aedge_pass`).
* **`awa_end`**: `EndOK` at the end of the block just walked (`awi_bodyOK`,
  `as_body`, `afn_jump`).
* **`awa_rebase`**: `EndOK` at a block walked before survives one more block
  of the walk (`awi_frame_step`, `awi_old_step`, `awi_self`).
* **`awa_step`**, **`awa_walk`**, **`alias_walk_inv`**: the induction.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock
variable {Map : Type → Type} [HoonMap Map]

set_option linter.unusedSectionVars false

/-! ## Small facts on bodies, `rev` and ends -/

theorem awa_bodyDone_base {Cl : Nat → Prop} : ∀ (l : List Pole) (D : Nat → Prop) (x : Nat), D x → bodyDone Cl l D x
  | [], _, _, h => h
  | _ :: l, _, x, h => awa_bodyDone_base l _ x (Or.inl h)

theorem awa_bodyDone_dst {Cl : Nat → Prop} : ∀ (l : List Pole) (D : Nat → Prop) (x : Nat),
    x ∈ l.filterMap aliasDst → Cl x → bodyDone Cl l D x
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | op :: l, D, x, h, hc => by
    simp only [bodyDone]
    rw [List.filterMap_cons] at h
    split at h
    · exact awa_bodyDone_dst l _ x h hc
    · rename_i e heq
      rcases List.mem_cons.mp h with rfl | h
      · exact awa_bodyDone_base l _ _ (Or.inr ⟨heq, hc⟩)
      · exact awa_bodyDone_dst l _ x h hc

theorem awa_bodyDef_cases : ∀ (l : List Pole) (D : Nat → Prop) (x : Nat), bodyDef l D x →
    D x ∨ x ∈ l.filterMap aliasDst
  | [], _, _, h => Or.inl h
  | op :: l, D, x, h => by
    rcases awa_bodyDef_cases l _ x h with (h | h) | h
    · exact Or.inl h
    · right; rw [List.filterMap_cons, h]; exact List.mem_cons_self
    · right; rw [List.filterMap_cons]; split
      · exact h
      · exact List.mem_cons_of_mem _ h

theorem awa_abinv_mono {st : ABody} {Def Def' Done Done' Cl : Nat → Prop} (hi : ABInv st Def Done Cl)
    (hD : ∀ x, Def x → Def' x) (hDo : ∀ x, Done' x → Done x) : ABInv st Def' Done' Cl :=
  ⟨fun n r hr => hD r (hi.imm n r hr), ab_loc_mono hi.loc hD, fun d hd => hD _ (hi.old d (hDo d hd)),
    fun d hd => hD d (hi.done d (hDo d hd)), fun d hn hc => hi.self d (fun h => hn (hD d h)) hc⟩

theorem awa_del_keep {rev : Nat → List Nat} {k o x p : Nat} (hp : p ∈ rev x) (hne : p ≠ o) :
    p ∈ delJu rev k o x := by
  unfold delJu updA
  split
  · rename_i e; subst e; exact (List.mem_erase_of_ne hne).mpr hp
  · exact hp

theorem awa_drop_keep {o p x : Nat} (hne : p ≠ o) : ∀ (js : List Jmp) (rev : Nat → List Nat), p ∈ rev x →
    p ∈ (js.foldl (fun acc j => delJu acc j.there o) rev) x
  | [], _, hp => hp
  | _ :: js, _, hp => awa_drop_keep hne js _ (awa_del_keep hp hne)

/-- `aliasFin` deletes from `rev` only the block it ends. -/
theorem awa_fin_keep {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {r : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some r) {x p : Nat}
    (hp : p ∈ rev x) (hne : p ≠ o) : p ∈ r.2.1 x := by
  have fold : ∀ go cut, p ∈ (aliasFold rev o go cut).2.1 x := by
    intro go cut; unfold aliasFold; split
    · exact hp
    · exact awa_del_keep hp hne
  cases fin with
  | clq s z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, e⟩ := Option.map_eq_some_iff.mp h
      try dsimp only at e
      split at e
      · subst e; exact fold _ _
      · split at e
        · subst e; exact fold _ _
        · subst e; exact hp
  | eqq l r' z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · split at h
      · cases h; exact hp
      · cases h; exact fold _ _
  | brn s z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, e⟩ := Option.map_eq_some_iff.mp h
      try dsimp only at e
      split at e
      · split at e
        · subst e; exact hp
        · subst e; exact hp
      · subst e; exact fold _ _
      · subst e; exact fold _ _
      · subst e; exact awa_del_keep (awa_del_keep hp hne) hne
  | brz s z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, e⟩ := Option.map_eq_some_iff.mp h
      try dsimp only at e
      split at e
      · subst e; exact hp
      · subst e; exact fold _ _
      · subst e; exact fold _ _
  | hop t => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | jmp => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | jmf => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | jsp => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | jsf => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | don => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | bom => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp
  | lti => simp only [aliasFin, Option.some.injEq] at h; subst h; exact hp

/-- **A block of the walk deletes from `rev` only itself.** -/
theorem awa_rev_keep {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') {x p : Nat} (hp : p ∈ g.rev x) (hne : p ≠ o) : p ∈ g'.rev x := by
  unfold aliasBlock at h
  dsimp only at h
  split at h
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact awa_drop_keep hne _ _ hp
  · obtain ⟨info, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨edges, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨loc0, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rf, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact awa_fin_keep hf hp hne

/-! ## Executions: the path taken, the last jump, the steps inside a block -/

section
variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

end

/-! ## The invariant at the end of a walked block -/

section
variable [MapKeys Map]

end

/-! ## The induction over `topo` -/

section
variable [MapKeys Map]

/-- The parts of a block of the walk that is not dropped. -/
theorem awa_block_parts {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (hne : ¬ (g.rev o = [] ∧ o ≠ 0)) :
    ∃ info imms b edges loc0 rb rf,
      (if g.rev o = [] then some (entryInfo nargs) else aliasStart g o (g.rev o)) = some info ∧
      aliasStartImms g (g.rev o) = some imms ∧ HoonMap.get bl o = some b ∧
      aliasEdges g o (g.rev o) = some edges ∧ aliasPars g b.par edges info = some loc0 ∧
      aliasBody pick b.body ⟨g.old, loc0, imms⟩ = some rb ∧
      aliasFin rb.2.old rb.2.loc g.rev g.folded o b.fin = some rf ∧
      g' = AGen.mk (HoonMap.put g.new o { par := b.par, body := rb.1, fin := rf.1 }) rb.2.old
        (updA g.info o (some rb.2.loc)) (updA g.imms o (some rb.2.imml)) rf.2.1 rf.2.2 := by
  unfold aliasBlock at h
  dsimp only at h
  rw [if_neg hne] at h
  obtain ⟨info, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imms, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨edges, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨loc0, h5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rb, h6, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rf, h7, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨info, imms, b, edges, loc0, rb, rf, h1, h2, h3, h4, h5, h6, h7, rfl⟩

/-- No block of `topo` jumps to `0`, so `rev` lists nothing for it. -/
theorem awa_rev_zero {bl : Map Blob} {T pre : List Nat} {g : AGen Map} (ht : TopoOK bl T) (hi : ARev bl T pre g) :
    g.rev 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hpT, b, j, hb, hj, he⟩ := hi.sound 0 p hp
  have hlt := (awi_fwd ht hpT hb hj).2
  rw [he] at hlt
  obtain ⟨-, h0, -⟩ := ht
  cases T with
  | nil => cases h0
  | cons a T =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    simp [List.idxOf_cons_self] at hlt

variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

/-- **The state at the start of the body of `o`** in the walk at state `g`
(steps 2 to 5 of `aliasBlock`). -/
def aStart (nargs : Nat) (g : AGen Map) (o : Nat) (b : Blob) : Option ABody :=
  (if g.rev o = [] then some (entryInfo nargs) else aliasStart g o (g.rev o)).bind fun info =>
  (aliasStartImms g (g.rev o)).bind fun imms =>
  (aliasEdges g o (g.rev o)).bind fun edges =>
  (aliasPars g b.par edges info).map fun loc0 => ⟨g.old, loc0, imms⟩

theorem aStart_of_parts {nargs : Nat} {g : AGen Map} {o : Nat} {b : Blob} {info : AInfo} {imms : AImms}
    {edges : List (Nat × List (Option Nat))} {loc0 : AInfo}
    (e1 : (if g.rev o = [] then some (entryInfo nargs) else aliasStart g o (g.rev o)) = some info)
    (e2 : aliasStartImms g (g.rev o) = some imms) (e4 : aliasEdges g o (g.rev o) = some edges)
    (e5 : aliasPars g b.par edges info = some loc0) : aStart nargs g o b = some ⟨g.old, loc0, imms⟩ := by
  unfold aStart
  rw [e1, Option.bind_some, e2, Option.bind_some, e4, Option.bind_some, e5]
  rfl

end

/-! ## Inside a body: the corollary the simulation reads -/

section
variable [MapKeys Map] {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

theorem awa_walk_append {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} : ∀ (a b : List Nat) (g : AGen Map),
    aliasWalk pick nargs bl (a ++ b) g = (aliasWalk pick nargs bl a g).bind (aliasWalk pick nargs bl b)
  | [], b, g => by simp [aliasWalk]
  | o :: a, b, g => by
    simp only [List.cons_append, aliasWalk]
    cases aliasBlock pick nargs bl g o with
    | none => rfl
    | some g1 => simp only [Option.bind_some]; exact awa_walk_append a b g1

/-- A register read at place `k` of a block at the end of a path is done there
(`DefFirst`). -/
theorem awa_read_done {bl : Map Blob} (hS : AliasSSAB bl) {o : Nat} {p pre : List Nat} {b : Blob}
    (hπ : BPath bl (o :: p)) (hb : HoonMap.get bl o = some b) (hopre : o ∉ pre) {k x : Nat}
    (hread : ReadAt b k x) : bodyDone (ClR bl) (b.body.take k) (DoneS bl pre p b) x := by
  have hR : Reach bl o := ssk_bpath_reach hπ o List.mem_cons_self
  have hcl : ClR bl x := Or.inr ⟨o, b, k, hR, hb, hread⟩
  have hdf : ∀ o' i, DeadFill bl x o' i → o' = o := fun o' i ⟨_, _, _, _, _, hreads⟩ =>
    (hreads o b k hR hb hread).1.symm
  have hdone : PathDef bl p b x → bodyDone (ClR bl) (b.body.take k) (DoneS bl pre p b) x :=
    fun h => awa_bodyDone_base _ _ _ (awi_doneS_body hopre x h hcl hdf)
  by_cases hx' : x ∈ allDefs bl
  · rcases hS.2 o p b hπ hb k x hread hx' with h | h | h
    · exact hdone (Or.inr (Or.inl h))
    · exact awa_bodyDone_dst _ _ _ h hcl
    · exact hdone (Or.inr (Or.inr h))
  · exact hdone (Or.inl hx')

end

/-! ## Ends that leave the function, over executions -/

section
variable [MapKeys Map] {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

end

/-! ## Toward the simulation: what the code after agrees on -/

end Opt
end TotOpt
end SkaModel
end Formalization
