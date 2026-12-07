import lemmas.Ska.DefFirstRun
import lemmas.Ska.DownParVRunEnd

/-! # `DFRunEnd` as a goal-stack consumer of the run calculus: the family `DF` (track O51)

`DFRunEnd` (`DefFirstRun.lean`) asks `DFCoEnd` after the top run: the orphan form and five state facts.
The run calculus (`kurs_run`, `kuStepsGS_of`) proves a fact of the top run's end from an invariant over
the goal stack (`GEl`: goal, riders, ghost) that meets the seven laws (`GFam`) and every step.

**The state part `DFSt`** (this file): `DFCoEnd`'s five state facts, stated over the goal stack where
`DFCoEnd` reads the answer: `unp` at the registers of EVERY element's trees (`elsV`, DI's virtual
parameters) and of the req needs, `ent` and `sese` at the targets of EVERY element (`gTgts`).  EXECUTED
before and after every sub-run of `runLCS2` at the running goal (`checks/Ska/DFEndCheck.lean`, mode
`124`: 0 failures on the registered corpus and the hand witnesses).  It meets the seven laws
(`gFam_DFSt`: it reads the stack only through `elsV` and the targets, as `DI` does); it holds at the
start (`dfSt_gen0`); at the one-element stack of the answer it is the state part of `DFCoEnd`
(`dfCoEnd_of`).

**The orphan part** is not a field yet (track O51's finding, `DFEndCheck.lean`): the ABSOLUTE orphan
form at the running goal (`DFCoEnd.orphan` at every sub-run's goal and answer, which would imply (LCO))
FAILS modulo `unproxy` at 11 of the 501 registered compiles (a `%6` branch's run starts at a target
where a proxy of a register that the other branch's call defines is read after the join: `+sect` has
not yet redirected it); its RAW form (no `unproxy`, virtual ops kept) holds at every sub-run.  As a
per-element clause it fails by construction at the pending element `(%next bunt th, R)` that `+fork`
leaves (the fork's join block defines the tree's root registers as parameters, live at `th`). -/

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The state part of the family `DF`** (track O51): `DFCoEnd`'s state facts over the goal stack.
`defLt`: every register with a definition (modulo `unproxy`) is below `re`; `unp`: `unproxy` keeps the
fresh registers, the registers of every element's trees and those of the req needs; `into`: every jump
into a soft key comes from the key's head; `ent`: no target of an element is a soft key; `sese`: the
structural facts `SoftSese` of every soft entry from every target of an element. -/
structure DFSt {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  defLt : ∀ y, Defd (unpM s.g) y → y < s.g.re
  unp : ∀ y, (s.g.re ≤ y ∨ ∃ z, y ∈ elsV Gs z ∨ y ∈ softV s.soft z) → unproxy s.g.cond y = y
  into : ∀ k b (j : Jmp) c, HoonMap.get (unpM s.g) k = some b → j ∈ getJmps b.fin →
    HoonMap.get s.soft j.there = some c → k = c.head
  ent : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, HoonMap.get s.soft t = Option.none
  sese : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ∀ o c, HoonMap.get s.soft o = some c → SoftSese s.g.blocks t o c

/-- **`DFSt` at a smaller stack**: the trees of `Gs'` within those of `Gs` (`elsV`), the targets of
`Gs'` among those of `Gs`. -/
theorem DFSt.sub {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : DFSt Gs s)
    (hv : ∀ z r, r ∈ elsV Gs' z → r ∈ elsV Gs z)
    (ht : ∀ e' ∈ Gs', ∀ t ∈ gTgts e'.1, ∃ e ∈ Gs, t ∈ gTgts e.1) : DFSt Gs' s where
  defLt := h.defLt
  unp y hy := h.unp y (hy.imp_right fun ⟨z, hz⟩ => ⟨z, hz.imp_left (hv z y)⟩)
  into := h.into
  ent e' he' t ht' := by
    obtain ⟨e, he, hte⟩ := ht e' he' t ht'
    exact h.ent e he t hte
  sese e' he' t ht' := by
    obtain ⟨e, he, hte⟩ := ht e' he' t ht'
    exact h.sese e he t hte

/-- `DFSt.sub` element by element: each tree of `Gs'` within a tree of `Gs` (`TW`), each target of
`Gs'` a target of an element of `Gs`. -/
theorem DFSt.subEl {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : DFSt Gs s)
    (hv : ∀ e' ∈ Gs', ∀ z r, TW (elEs e') z r → ∃ e ∈ Gs, TW (elEs e) z r)
    (ht : ∀ e' ∈ Gs', ∀ t ∈ gTgts e'.1, ∃ e ∈ Gs, t ∈ gTgts e.1) : DFSt Gs' s :=
  h.sub (fun z r hr => by
      obtain ⟨e', he', hw⟩ := mem_elsV.mp hr
      exact mem_elsV.mpr (hv e' he' z r hw)) ht

/-- `DFSt.subEl` when only the top element changes: its trees within the old top's, its targets the
old top's. -/
theorem DFSt.top {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : DFSt (e :: Gs) s)
    (hv : ∀ z r, TW (elEs e') z r → TW (elEs e) z r) (ht : gTgts e'.1 = gTgts e.1) : DFSt (e' :: Gs) s :=
  h.subEl (fun x hx z r hw => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨e, List.mem_cons_self .., hv z r hw⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hw⟩)
    fun x hx t htx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨e, List.mem_cons_self .., ht ▸ htx⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, htx⟩

/-- **`DFSt` meets the seven laws** (`GFam`): it reads the stack only through the trees (`elsV`) and the
targets, which the order (`perm`), a rider moved to the goal (`swap`, `shelve`: the bunt tree has no
register), a goal with no tree pushed again with no rider (`dup0`) and a frame `(%done, [], γ)` do not
change; the ghost is not read (`enter`, `leave`, `reset`). -/
theorem gFam_DFSt {Γ : Type} : GFam (S := S) (Γ := Γ) (DFSt (Map := Map)) where
  perm s hp h := h.subEl (fun e' he' _ _ hw => ⟨e', hp.symm.subset he', hw⟩)
    fun e' he' _ ht => ⟨e', hp.symm.subset he', ht⟩
  swap {a b th R γ Gs} s h := h.top (fun z r hw => hw.mono fun x hx => by
      simp only [elEs, gTree_next, List.flatMap_cons, riderEs_next, List.mem_append] at hx ⊢
      rcases hx with hx | hx | hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)) rfl
  shelve {a th R γ Gs} s h := h.top (fun z r hw => by
      obtain ⟨x, hx, h1, h2⟩ := hw
      simp only [elEs, gTree_next, List.flatMap_cons, riderEs_next, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact absurd ⟨x, hx, h1, h2⟩ tw_bunt_nil
      · exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
      · exact ⟨x, List.mem_append_right _ hx, h1, h2⟩) rfl
  dup0 {G R γ Gs} s hG h := h.subEl (fun e' he' z r hw => by
      rcases List.mem_cons.mp he' with rfl | he'
      · obtain ⟨x, hx, -⟩ := hw
        cases G with
        | next laz th => exact absurd rfl (hG laz th)
        | pick y n => simp [elEs, gTree] at hx
        | done => simp [elEs, gTree] at hx
      · exact ⟨e', he', hw⟩)
    fun e' he' t ht => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., ht⟩
      · exact ⟨e', he', ht⟩
  enter {g R γ0 Gs} s h := ⟨γ0, h.subEl (fun e' he' z r hw => by
      simp only [List.mem_cons] at he'
      rcases he' with rfl | rfl | he'
      · exact ⟨_, List.mem_cons_self .., hw⟩
      · obtain ⟨x, hx, -⟩ := hw; simp [elEs_done] at hx
      · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩)
    fun e' he' t ht => by
      simp only [List.mem_cons] at he'
      rcases he' with rfl | rfl | he'
      · exact ⟨_, List.mem_cons_self .., ht⟩
      · simp [gTgts] at ht
      · exact ⟨e', List.mem_cons_of_mem _ he', ht⟩⟩
  leave {x R γ γ0 Gs} s h := h.subEl (fun e' he' z r hw => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., hw⟩
      · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hw⟩)
    fun e' he' t ht => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., ht⟩
      · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), ht⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- **`DFSt` at the start of the top run**: no block, no proxy, no soft entry, the goal `%done` (no
target, no tree). -/
theorem dfSt_gen0 {Γ : Type} (γ : Γ) :
    DFSt (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  defLt y h := by
    obtain ⟨⟨o, i⟩, hd⟩ := h
    cases i with
    | none =>
      obtain ⟨b, hb, -⟩ := hd
      simp [unpM, get_mapVals, GenSf.ofGen, gen0, HoonMap.get_empty] at hb
    | some i =>
      obtain ⟨b, -, hb, -⟩ := hd
      simp [unpM, get_mapVals, GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  unp y _ := unproxy_none (by simp [GenSf.ofGen, gen0, HoonMap.get_empty])
  into k b j c hb := by simp [unpM, get_mapVals, GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  ent e he t ht := by
    simp only [List.mem_singleton] at he; subst he; simp [gTgts] at ht
  sese e he t ht := by
    simp only [List.mem_singleton] at he; subst he; simp [gTgts] at ht

/-- The registers of the answer's tree at a label are its kills there (`lazK`). -/
theorem mem_elsV_answer {Γ : Type} (nex : NextL S) (γ : Γ) (x y : Nat) :
    y ∈ elsV [(nex.goal, ([] : List (Lazy S)), γ)] x ↔ lazK nex.th.there nex.laz x y := by
  rw [mem_elsV]
  simp only [List.mem_singleton, exists_eq_left, TW, lazK, NextL.goal, elEs, gTree_next, treeEs,
    List.flatMap_nil, List.append_nil, mem_flatten]

/-- **`DFCoEnd` from the orphan form and `DFSt` at the answer's one-element stack** (the state part of
`DFRunEnd` is the family's at the run's end). -/
theorem dfCoEnd_of {Γ : Type} {nex : NextL S} {g1 : GenSf Map} {γ : Γ}
    (horph : ∀ bl, Post (vOpsL (unproxy g1.g.cond) ((softCalls g1.soft).map Prod.snd)) (unpM g1.g) bl →
      ∀ r, LiveK bl (lazK nex.th.there nex.laz) nex.th.there r → Orphan g1 nex r)
    (h : DFSt [(nex.goal, ([] : List (Lazy S)), γ)] g1) : DFCoEnd nex g1 where
  orphan := horph
  defLt := h.defLt
  unp y hy := h.unp y (hy.imp_right fun ⟨x, hx⟩ => ⟨x, hx.imp_left (mem_elsV_answer nex γ x y).mpr⟩)
  into := h.into
  ent := h.ent _ (List.mem_singleton_self _) _ (by simp [NextL.goal, gTgts])
  sese o c hc := h.sese _ (List.mem_singleton_self _) _ (by simp [NextL.goal, gTgts]) o c hc

#check @DFSt
#check @DFSt.sub
#check @DFSt.subEl
#check @DFSt.top
#check @gFam_DFSt
#check @dfSt_gen0
#check @mem_elsV_answer
#check @dfCoEnd_of
#print axioms gFam_DFSt
#print axioms dfSt_gen0
#print axioms dfCoEnd_of

end Raw
end SkaModel
end Formalization
