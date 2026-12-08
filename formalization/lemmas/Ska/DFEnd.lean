import lemmas.Ska.DefFirstRun
import lemmas.Ska.DownParVRunEnd
import lemmas.Ska.DefFirstRunRegion
import lemmas.Ska.DownParTree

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

**The orphan part `DFOrph`** (tracks O51b, O51c): at the ENTRIES of the stack (targets no target of
the stack reaches by a non-empty path), in the raw virtual blocks with a pseudo-definition of every proxy
key after each definition of its original (`augBlob`, `keysTo`), with every stack tree's kills: every
live register's ORIGINAL is an orphan of no stack tree, or the register is a key live at a target that
is no entry (a pending `+sect`'s join).  EXECUTED at every sub-run with the calculus' stack (a scratch
stack-aware runner): 0 failures at the 501 registered compiles and the 396 witnesses.  (Track O51: modulo
`unproxy` at the running goal the form fails at 11 of 501; O51c: without the pending-join alternative it
fails at 11 of 501 and 24 of 396, at the start of a `%6`'s branch 0.)  `DFSt` and `DFOrph` read the
stack only through `elsV` and the targets (`StackEq`), so both meet the seven laws (`gFam_of_stackEq`);
the family is `DFG` (`gFam_DFG`, `dfG_gen0`).  At the answer, `DFOrph` is the augmented form at the
entry (`dfOrph_end`), and the bridge `dfOrphan_aug` (liveness modulo `unproxy` is the image of the
augmented one, `liveK_aug`) gives `DFCoEnd.orphan`: `dfCoEnd_of_DFG` assembles `DFCoEnd` from `DFG` and
`DownRk` alone.  O51b's bridge `dfOrphan_unproxy` (raw form, `hkey`, `horig`) is superseded.  The step
fields are OPEN. -/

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

/-! ## The seven laws of a family that reads only the trees and the targets (track O51b) -/

/-- **Two stacks with the same trees and the same targets** (track O51b): at every label the same
registers of the stack's trees (`elsV`), the same targets (`gTgts`).  Each of the seven laws gives it
(`gFam_of_stackEq`), so a family that reads the stack only through them meets the laws (`DFSt`, `DFOrph`). -/
structure StackEq {Γ Γ' : Type} (Gs : List (GEl S Γ)) (Gs' : List (GEl S Γ')) : Prop where
  tw : ∀ z r, r ∈ elsV Gs' z ↔ r ∈ elsV Gs z
  tg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1)

theorem mem_elsV_cons {Γ : Type} {e : GEl S Γ} {Gs : List (GEl S Γ)} {z r : Nat} :
    r ∈ elsV (e :: Gs) z ↔ TW (elEs e) z r ∨ r ∈ elsV Gs z := by
  rw [mem_elsV, mem_elsV]
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- The trees of a `%next` element: the goal's and each rider's at the target. -/
theorem elEs_next {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) :
    elEs ((CGoalL.next laz th, R, γ) : GEl S Γ) = treeEs laz th.there ++ R.flatMap fun r => treeEs r th.there := rfl

/-- **`StackEq` when only the top changes**, to one with the same trees per label and the same targets. -/
theorem StackEq.top {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)}
    (hv : ∀ z r, TW (elEs e') z r ↔ TW (elEs e) z r) (ht : gTgts e'.1 = gTgts e.1) :
    StackEq (e :: Gs) (e' :: Gs) where
  tw z r := by rw [mem_elsV_cons, mem_elsV_cons, hv]
  tg t := by simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ht]

/-- **`StackEq` with one more element on top** that has no tree and whose targets are the stack's
(`dup0`'s copy, `enter`'s frame). -/
theorem StackEq.cons {Γ : Type} {e : GEl S Γ} {Gs : List (GEl S Γ)} (hv : elEs e = [])
    (ht : ∀ t ∈ gTgts e.1, ∃ e' ∈ Gs, t ∈ gTgts e'.1) : StackEq Gs (e :: Gs) where
  tw z r := by
    rw [mem_elsV_cons, hv]
    exact ⟨fun h => h.elim (fun ⟨_, hx, _⟩ => absurd hx List.not_mem_nil) id, Or.inr⟩
  tg t := by
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact ⟨fun h => h.elim (ht t) id, Or.inr⟩

theorem StackEq.ofPerm {Γ : Type} {Gs Gs' : List (GEl S Γ)} (hp : Gs.Perm Gs') : StackEq Gs Gs' :=
  ⟨fun z r => by
      rw [mem_elsV, mem_elsV]
      exact ⟨fun ⟨e, he, hw⟩ => ⟨e, hp.mem_iff.mpr he, hw⟩, fun ⟨e, he, hw⟩ => ⟨e, hp.mem_iff.mp he, hw⟩⟩,
    fun t => ⟨fun ⟨e, he, ht⟩ => ⟨e, hp.mem_iff.mpr he, ht⟩, fun ⟨e, he, ht⟩ => ⟨e, hp.mem_iff.mp he, ht⟩⟩⟩

theorem StackEq.symm {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} (h : StackEq Gs Gs') :
    StackEq Gs' Gs := ⟨fun z r => (h.tw z r).symm, fun t => (h.tg t).symm⟩

theorem StackEq.trans {Γ Γ' Γ'' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {Gs'' : List (GEl S Γ'')}
    (h : StackEq Gs Gs') (h' : StackEq Gs' Gs'') : StackEq Gs Gs'' :=
  ⟨fun z r => (h'.tw z r).trans (h.tw z r), fun t => (h'.tg t).trans (h.tg t)⟩

/-- **The seven laws from `StackEq`**: `perm` keeps the members, `swap` and `shelve` the trees at the
target (the bunt tree has no register), `dup0` and `enter` push an element with no tree whose targets
are the top's (or none), `leave` drops one, and no family of this kind reads a ghost. -/
theorem gFam_of_stackEq {Γ σ : Type} {I : List (GEl S Γ) → σ → Prop}
    (h : ∀ {Gs Gs' : List (GEl S Γ)} (s : σ), StackEq Gs Gs' → I Gs s → I Gs' s) : GFam I where
  perm s hp i := h s (StackEq.ofPerm hp) i
  swap {a b th R γ Gs} s i := h s (StackEq.top (e := (CGoalL.next a th, b :: R, γ)) (fun z r => by
      simp only [TW, elEs_next, List.flatMap_cons, List.mem_append]
      exact ⟨fun ⟨x, hx, h1⟩ => ⟨x, or_left_comm.mp hx, h1⟩, fun ⟨x, hx, h1⟩ => ⟨x, or_left_comm.mp hx, h1⟩⟩) rfl) i
  shelve {a th R γ Gs} s i := h s (StackEq.top (e := (CGoalL.next a th, R, γ)) (fun z r => by
      rw [elEs_next, elEs_next, List.flatMap_cons, tw_append, tw_append]
      exact ⟨fun h => h.elim (fun h => absurd h tw_bunt_nil) id, Or.inr⟩) rfl) i
  dup0 {G R γ Gs} s hG i := h s (StackEq.cons (e := (G, [], γ)) (Gs := (G, R, γ) :: Gs) (by
      cases G with
      | next laz th => exact absurd rfl (hG laz th)
      | pick y n => rfl
      | done => rfl) fun t ht => ⟨(G, R, γ), List.mem_cons_self .., ht⟩) i
  enter {g R γ0 Gs} s i := ⟨γ0, h s ((StackEq.cons (e := ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0))
    (Gs := (g, R, γ0) :: Gs) rfl fun t ht => by simp [gTgts] at ht).trans (StackEq.ofPerm (List.Perm.swap _ _ _))) i⟩
  leave {x R γ γ0 Gs} s i := h s (((StackEq.ofPerm (List.Perm.swap _ _ _)).trans
    (StackEq.cons (e := ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0)) (Gs := (x, R, γ) :: Gs) rfl
      fun t ht => by simp [gTgts] at ht).symm).trans (StackEq.top (e := (x, R, γ)) (fun _ _ => Iff.rfl) rfl)) i
  reset {g R γ Gs} s i := ⟨γ, i⟩

/-- **`DFSt` meets the seven laws** (`GFam`): it reads the stack only through the trees (`elsV`) and the
targets (`gFam_of_stackEq`; track O51b: was seven proofs inline). -/
theorem gFam_DFSt {Γ : Type} : GFam (S := S) (Γ := Γ) (DFSt (Map := Map)) :=
  gFam_of_stackEq fun _ he h => h.sub (fun z r hr => (he.tw z r).mp hr) fun e' he' t ht => (he.tg t).mp ⟨e', he', ht⟩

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

/-! ## The end bridge from the raw form to `unproxy` (track O51b) -/

/-- A register read first by a renamed block is the image of one read first by the block. -/
theorem blockRF_ren_back {u : Nat → Nat} {b : Blob} {r : Nat} (h : BlockRF (renBlob u b) r) :
    ∃ y, u y = r ∧ BlockRF b y := by
  obtain ⟨hp, h | ⟨hd, hf⟩⟩ := h
  · obtain ⟨y, rfl, hy⟩ := opsRF_ren_back b.body h
    exact ⟨y, rfl, fun hm => hp (List.mem_map_of_mem hm), Or.inl hy⟩
  · simp only [renBlob, finRegs_renFin, List.mem_map] at hf
    obtain ⟨y, hy, rfl⟩ := hf
    refine ⟨y, rfl, fun hm => hp (List.mem_map_of_mem hm), Or.inr ⟨fun hm => hd ?_, hy⟩⟩
    simp only [renBlob, defsOf_ren]
    exact List.mem_map_of_mem hm

/-- **Liveness through a renaming** (need not be injective): a register live in the renamed blocks is
the image of one live in the blocks, when the kills are closed under the renaming. -/
theorem liveK_ren_back {u : Nat → Nat} {bl bl' : Map Blob}
    (hg : ∀ k, HoonMap.get bl' k = (HoonMap.get bl k).map (renBlob u)) {K : Nat → Nat → Prop}
    (hK : ∀ x y, K x y → K x (u y)) {k r : Nat} (h : LiveK bl' K k r) : ∃ y, u y = r ∧ LiveK bl K k y := by
  induction h with
  | here hb hr hk =>
    rw [hg] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨y, rfl, hy⟩ := blockRF_ren_back hr
    exact ⟨y, rfl, LiveK.here hb0 hy fun e => hk (hK _ _ e)⟩
  | next hb hj _ hd hk ih =>
    rw [hg] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨y, rfl, hy⟩ := ih
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    refine ⟨y, rfl, LiveK.next hb0 hj0 hy (fun hm => hd ?_) fun e => hk (hK _ _ e)⟩
    rw [blockDefs_renBlob]; exact List.mem_map_of_mem hm

/-- The virtual ops through a renaming are the raw ones renamed. -/
theorem vOpsL_ren (u : Nat → Nat) (cs : List SoftCall) (k : Nat) : (vOpsL id cs k).map (renPole u) = vOpsL u cs k := by
  simp only [vOpsL, vCels, vImms, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, renPole, id]

/-- The virtual blocks modulo `unproxy` are the raw virtual blocks renamed (track O51c, shared by the two
end bridges). -/
theorem post_unpM_ren {g : Comp.Gen Map} {cs : List SoftCall} {bl bl0 : Map Blob}
    (hp : Post (vOpsL (unproxy g.cond) cs) (unpM g) bl) (hp0 : Post (vOpsL id cs) g.blocks bl0) :
    ∀ k, HoonMap.get bl k = (HoonMap.get bl0 k).map (renBlob (unproxy g.cond)) := fun k => by
  rw [hp k, hp0 k, unpM, get_mapVals]
  cases HoonMap.get g.blocks k with
  | none => rfl
  | some b =>
    simp only [Option.map_some, post, renBlob, List.map_append, Option.some.injEq]
    rw [vOpsL_ren]

/-- **The end bridge** (track O51b; superseded by `dfOrphan_aug`, which `dfCoEnd_of_DFG` uses): the
orphan form modulo `unproxy` (`DFCoEnd.orphan`) from the RAW form at the run's entry (`hraw`), no proper key of
`cond` defined as they are (`hkey`, `DefFirstRunCheck` [38], 0 failures), `unproxy` keeping the tree's
and the req registers (`hunp`, from `DFSt.unp`), and the orphan form modulo `unproxy` at the ORIGINALS
of the proper keys (`horig`, OPEN; EXECUTED: implied by [20], 0 failures).  The bridge track O51
proposed in place of `horig`, "a proxy key raw-live at the entry has an undefined original" ([37]), is
FALSE (157 of 501): the original is defined before every read of the key. -/
theorem dfOrphan_unproxy [MapKeys Map] {nex : NextL S} {g1 : GenSf Map}
    (hraw : ∀ bl, Post (vOpsL id ((softCalls g1.soft).map Prod.snd)) g1.g.blocks bl →
      ∀ r, LiveK bl (lazK nex.th.there nex.laz) nex.th.there r → r < g1.g.re ∧ ¬ Defd g1.g.blocks r ∧ ∀ x, ¬ RunK nex g1.soft x r)
    (hkey : ∀ y, unproxy g1.g.cond y ≠ y → ¬ Defd g1.g.blocks y)
    (hunp : ∀ y, (∃ x, RunK nex g1.soft x y) → unproxy g1.g.cond y = y)
    (horig : ∀ bl, Post (vOpsL (unproxy g1.g.cond) ((softCalls g1.soft).map Prod.snd)) (unpM g1.g) bl →
      ∀ y, unproxy g1.g.cond y ≠ y → LiveK bl (lazK nex.th.there nex.laz) nex.th.there (unproxy g1.g.cond y) →
        Orphan g1 nex (unproxy g1.g.cond y)) :
    ∀ bl, Post (vOpsL (unproxy g1.g.cond) ((softCalls g1.soft).map Prod.snd)) (unpM g1.g) bl →
      ∀ r, LiveK bl (lazK nex.th.there nex.laz) nex.th.there r → Orphan g1 nex r := by
  intro bl hp r hl
  obtain ⟨bl0, hp0⟩ := post_exists (vOpsL id ((softCalls g1.soft).map Prod.snd)) g1.g.blocks
  have hg := post_unpM_ren hp hp0
  obtain ⟨y, rfl, hy⟩ := liveK_ren_back hg (fun x y hk => by rw [hunp y ⟨x, Or.inl hk⟩]; exact hk) hl
  by_cases hu : unproxy g1.g.cond y = y
  · rw [hu]
    obtain ⟨h1, h2, h3⟩ := hraw bl0 hp0 y hy
    refine ⟨h1, fun hd => ?_, h3⟩
    obtain ⟨y', hy', hd'⟩ := defd_unpM_back hd
    by_cases hu' : unproxy g1.g.cond y' = y'
    · exact h2 (by rw [← hy', hu']; exact hd')
    · exact hkey y' hu' hd'
  · exact horig bl hp y hu hl

/-! ## The augmented raw form: the orphan form from pseudo-definitions of the keys (track O51c)

`horig` (and with it `hraw` and `hkey`) follows from ONE raw form at the run's entry: in the raw virtual
blocks with, after every definition of `w`, a pseudo-definition of every register `ks w` (the proxy keys
with `w`'s original, `keysTo`), every live register's ORIGINAL is an orphan (`dfOrphan_aug`).  Liveness
there remembers which key a path reads; a renamed path is the image of one (`liveK_aug`), for every
choice of pseudo-definitions that only defines registers with the original of the definition (`hks`).
Its run form is the orphan part `DFOrph` of the family (EXECUTED, 0 failures). -/

/-- A pseudo-definition of `z`: an op that defines `z` and reads nothing. -/
def pdef (z : Nat) : Pole := Pole.imm (A 0) z

theorem aliasDst_pdef (z : Nat) : aliasDst (pdef z) = some z := rfl

theorem filterMap_pdefs (zs : List Nat) : (zs.map pdef).filterMap aliasDst = zs := by
  simp [List.filterMap_map, Function.comp_def, aliasDst_pdef]

/-- The ops `A` with, after each op that defines `w`, a pseudo-definition of every register of `ks w`. -/
def augOps (ks : Nat → List Nat) (A : List Pole) : List Pole :=
  A.flatMap fun op => op :: ((aliasDst op).toList.flatMap ks).map pdef

theorem augOps_cons (ks : Nat → List Nat) (op : Pole) (A : List Pole) :
    augOps ks (op :: A) = op :: (((aliasDst op).toList.flatMap ks).map pdef ++ augOps ks A) := by
  simp [augOps]

/-- **The block `b` with pseudo-definitions** (track O51c): every register of `ks w` defined right after
each definition of `w` (those of the parameters at the body's start). -/
def augBlob (ks : Nat → List Nat) (b : Blob) : Blob :=
  ⟨b.par, (b.par.flatMap ks).map pdef ++ augOps ks b.body, b.fin⟩

/-- The proxy keys (and every register) with the original of `w`: the pseudo-definitions of the form. -/
def keysTo (cond : Map (Nat × List Nat)) (w : Nat) : List Nat :=
  (HoonMapKeys.keys cond).filter fun z => unproxy cond z == unproxy cond w

theorem keysTo_sound (cond : Map (Nat × List Nat)) :
    ∀ w z, z ∈ keysTo cond w → unproxy cond z = unproxy cond w :=
  fun _ _ h => beq_iff_eq.mp (List.mem_filter.mp h).2

theorem opsRF_pdefs {A : List Pole} {y : Nat} : ∀ (zs : List Nat), y ∉ zs → OpsRF A y → OpsRF (zs.map pdef ++ A) y
  | [], _, h => h
  | z :: zs, hy, h => Or.inr ⟨fun e => hy (by rw [aliasDst_pdef, Option.some.injEq] at e; subst e; exact List.mem_cons_self ..),
      opsRF_pdefs zs (fun hm => hy (List.mem_cons_of_mem _ hm)) h⟩

variable {u : Nat → Nat} {ks : Nat → List Nat}

/-- A register defined by the augmented ops has the original of one the ops define. -/
theorem mem_defsOf_augOps (hks : ∀ w z, z ∈ ks w → u z = u w) {A : List Pole} {y : Nat}
    (h : y ∈ defsOf (augOps ks A)) : ∃ w ∈ defsOf A, u y = u w := by
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp h
  obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp hop
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨y, List.mem_filterMap.mpr ⟨op, ho, hd⟩, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    rw [aliasDst_pdef, Option.some.injEq] at hd; subst hd
    obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.mp hz
    exact ⟨w, List.mem_filterMap.mpr ⟨o, ho, by simpa using hw⟩, hks w _ hzw⟩

/-- A register defined by the augmented block has the original of one the block defines. -/
theorem mem_blockDefs_aug (hks : ∀ w z, z ∈ ks w → u z = u w) {b : Blob} {y : Nat}
    (h : y ∈ blockDefs (augBlob ks b)) : ∃ w ∈ blockDefs b, u y = u w := by
  have h' : y ∈ b.par ∨ y ∈ b.par.flatMap ks ∨ y ∈ (augOps ks b.body).filterMap aliasDst := by
    simpa only [blockDefs, augBlob, List.filterMap_append, List.mem_append, filterMap_pdefs] using h
  rcases h' with h | h | h
  · exact ⟨y, List.mem_append_left _ h, rfl⟩
  · obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp h
    exact ⟨w, List.mem_append_left _ hw, hks w y hz⟩
  · obtain ⟨w, hw, hz⟩ := mem_defsOf_augOps hks h
    exact ⟨w, List.mem_append_right _ hw, hz⟩

/-- A register read first by renamed ops is the original of one read first by the augmented ops. -/
theorem opsRF_aug (hks : ∀ w z, z ∈ ks w → u z = u w) :
    ∀ (A : List Pole) {r : Nat}, OpsRF (A.map (renPole u)) r → ∃ y, u y = r ∧ OpsRF (augOps ks A) y
  | [], _, h => h.elim
  | op :: A, r, h => by
    rw [List.map_cons] at h
    rw [augOps_cons]
    rcases h with h | ⟨hd, h⟩
    · rw [mem_aliasReads, srcs_ren] at h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact ⟨x, rfl, Or.inl (mem_aliasReads.mpr hx)⟩
    · obtain ⟨y, rfl, hy⟩ := opsRF_aug hks A h
      refine ⟨y, rfl, Or.inr ⟨fun e => hd (by rw [dst_ren, e]; rfl), opsRF_pdefs _ (fun hm => ?_) hy⟩⟩
      obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hm
      have hw' : aliasDst op = some w := by simpa using hw
      exact hd (by rw [dst_ren, hw', hks w y hyw]; rfl)

/-- A register read first by a renamed block is the original of one read first by the augmented block. -/
theorem blockRF_aug (hks : ∀ w z, z ∈ ks w → u z = u w) {b : Blob} {r : Nat} (h : BlockRF (renBlob u b) r) :
    ∃ y, u y = r ∧ BlockRF (augBlob ks b) y := by
  obtain ⟨hp, h | ⟨hd, hf⟩⟩ := h
  · have hpar : ∀ y, u y = r → y ∉ b.par ∧ y ∉ b.par.flatMap ks := fun y hy =>
      ⟨fun hm => hp (hy ▸ List.mem_map_of_mem hm), fun hm => by
        obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp hm
        exact hp (by rw [← hy, hks w y hz]; exact List.mem_map_of_mem hw)⟩
    obtain ⟨y, rfl, hy⟩ := opsRF_aug hks b.body h
    exact ⟨y, rfl, (hpar y rfl).1, Or.inl (opsRF_pdefs _ (hpar y rfl).2 hy)⟩
  · simp only [renBlob, finRegs_renFin, List.mem_map] at hf hp
    obtain ⟨y, hy, rfl⟩ := hf
    refine ⟨y, rfl, fun hm => hp ⟨y, hm, rfl⟩, Or.inr ⟨fun hm => ?_, hy⟩⟩
    simp only [augBlob, defsOf, List.filterMap_append, List.mem_append, filterMap_pdefs] at hm
    rcases hm with hm | hm
    · obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp hm
      exact hp ⟨w, hw, (hks w y hz).symm⟩
    · obtain ⟨w, hw, hz⟩ := mem_defsOf_augOps hks hm
      exact hd (by rw [renBlob, defsOf_ren, hz]; exact List.mem_map_of_mem hw)

/-- **Liveness modulo a renaming from the augmented blocks** (track O51c): a register live in the renamed
blocks is the original of one live in the augmented blocks, the kills read at the original. -/
theorem liveK_aug (hks : ∀ w z, z ∈ ks w → u z = u w) {bl bl' : Map Blob}
    (hg : ∀ k, HoonMap.get bl' k = (HoonMap.get bl k).map (renBlob u)) {K : Nat → Nat → Prop} {k r : Nat}
    (h : LiveK bl' K k r) : ∃ y, u y = r ∧ LiveK (mapVals (augBlob ks) bl) (fun x z => K x (u z)) k y := by
  induction h with
  | here hb hr hk =>
    rw [hg] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨y, rfl, hy⟩ := blockRF_aug hks hr
    exact ⟨y, rfl, LiveK.here (b := augBlob ks b0) (by rw [get_mapVals, hb0]; rfl) hy hk⟩
  | next hb hj _ hd hk ih =>
    rw [hg] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨y, rfl, hy⟩ := ih
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    refine ⟨y, rfl, LiveK.next (b := augBlob ks b0) (by rw [get_mapVals, hb0]; rfl) hj0 hy (fun hm => hd ?_) hk⟩
    obtain ⟨w, hw, hyw⟩ := mem_blockDefs_aug hks hm
    rw [blockDefs_renBlob, hyw]; exact List.mem_map_of_mem hw

/-- **The end bridge from the augmented raw form** (track O51c): `DFCoEnd.orphan` from the raw virtual
blocks with sound pseudo-definitions (`hks`; `keysTo` is one), where every register live at the run's
entry, the kills read at its original, has an orphan original.  It needs neither `hkey` nor `unproxy`
keeping the trees (O51b's `dfOrphan_unproxy` needed both and `horig`, the form at the originals).
`DFOrph` at the answer gives its premise (`dfOrph_end`). -/
theorem dfOrphan_aug [MapKeys Map] {nex : NextL S} {g1 : GenSf Map}
    (hks : ∀ w z, z ∈ ks w → unproxy g1.g.cond z = unproxy g1.g.cond w)
    (haug : ∀ bl, Post (vOpsL id ((softCalls g1.soft).map Prod.snd)) g1.g.blocks bl →
      ∀ z, LiveK (mapVals (augBlob ks) bl) (fun x y => lazK nex.th.there nex.laz x (unproxy g1.g.cond y))
        nex.th.there z → Orphan g1 nex (unproxy g1.g.cond z)) :
    ∀ bl, Post (vOpsL (unproxy g1.g.cond) ((softCalls g1.soft).map Prod.snd)) (unpM g1.g) bl →
      ∀ r, LiveK bl (lazK nex.th.there nex.laz) nex.th.there r → Orphan g1 nex r := by
  intro bl hp r hl
  obtain ⟨bl0, hp0⟩ := post_exists (vOpsL id ((softCalls g1.soft).map Prod.snd)) g1.g.blocks
  obtain ⟨y, rfl, hy⟩ := liveK_aug hks (post_unpM_ren hp hp0) hl
  exact haug bl0 hp0 y hy

/-! ## The orphan part of `DF` (tracks O51b, O51c) -/

/-- **An entry of the stack** in the blocks `bl`: a label that no target of the stack reaches by a
non-empty path (the pending `th` that `+fork` leaves is reached from the kids' targets through the
join, whose parameters define the tree's registers). -/
def GEntry {Γ : Type} (bl : Map Blob) (Gs : List (GEl S Γ)) (t : Nat) : Prop :=
  ∀ e ∈ Gs, ∀ t' ∈ gTgts e.1, ∀ b (j : Jmp), HoonMap.get bl t' = some b → j ∈ getJmps b.fin → ¬ RFrom bl j.there t

/-- **The mark of a ghost** (track DF2): the family `DFG` reads one bit of an element's ghost.  The calculus sets it
(`Pm` of `KUStepsG`) on the element a `%6` leaves under its two branches: the pending element of `+fork` and
`+fork-sure` until `+sect`, the parked goal of a `%6` at a goal with no register until the join (`park`, `hopJoin`);
the element the run is at is never marked (`Tp` of `GFam`). -/
class GMark (Γ : Type) where
  mark : Γ → Bool
  /-- Track DF4 (CALC-HOP): the registers a ghost holds (the token of a dynamic hint, the sub-need of `%mean`, made
  before the epilogue's block that reads them; the calculus' `Oh`).  None by default. -/
  held : Γ → List Nat := fun _ => []

instance {Γ : Type} : GMark (Bool × Γ) := { mark := Prod.fst }

/-- An element the run is at or will be at as it stands: its ghost has no mark. -/
def UnM {Γ : Type} [GMark Γ] (e : GEl S Γ) : Prop := GMark.mark e.2.2 = false

/-- **A pending element**: a marked `%next` element (what `+fork` and `+fork-sure` leave at the join's target; the
parked goal of a `%6` at a goal with no register is marked and is no `%next`). -/
def PendE {Γ : Type} [GMark Γ] (e : GEl S Γ) : Prop :=
  GMark.mark e.2.2 = true ∧ ∃ laz th, e.1 = CGoalL.next laz th

theorem PendE.not_unM {Γ : Type} [GMark Γ] {e : GEl S Γ} (h : PendE e) (hu : UnM e) : False := by
  have := h.1; rw [UnM] at hu; rw [hu] at this; cases this

/-- **The orphan part of the family `DF`** (tracks O51b, O51c; restated by track DF2): at every target of an
UNMARKED element of the stack, in the raw
virtual blocks with the pseudo-definitions of the proxy keys (`augBlob (keysTo cond)`: after every
definition of `w`, every key with `w`'s original), every register `z` live with the kills of every stack
tree (read at `z`'s original) has an ORIGINAL below `re`, undefined modulo `unproxy`, of no stack tree and
of no req need; or `z` is a proxy key live at the target of a PENDING element that the target
reaches (the join of a pending `+sect`, which threads the key there).  Track DF2: the claim was asked at the
ENTRIES of the stack (the labels no target reaches by a non-empty path), and the family needed the run fact "the
top's target is an entry", which is FALSE (a `%1` under `%pick y n` answers `%next` at `y` itself, which the sibling
branch's result may already reach).  EXECUTED in this form at every sub-run and before and after every step with the
calculus' stack and marks (scratch `track-df2/mk3.py`, `t4h.log`, `t4s.log`, `t4r.log`): 0 failures at the 501
registered compiles, the 396 witnesses of `MeanForkCheck`, DF1's witness and 1500 random nomms, but in the state
between `+forl` and its test block (one calculus step since CALC-O51). -/
def DFOrph {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop :=
  ∀ bl, Post (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks bl →
    ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, UnM e →
      ∀ z, LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t z →
        (unproxy s.g.cond z < s.g.re ∧ ¬ Defd (unpM s.g) (unproxy s.g.cond z) ∧
          ∀ x, unproxy s.g.cond z ∉ elsV Gs x ∧ unproxy s.g.cond z ∉ softV s.soft x) ∨
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ Gs, ∃ t' ∈ gTgts e'.1, PendE e' ∧
          RFrom s.g.blocks t t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t' z)

/-- `DFOrph` at a stack with the same trees per label, whose unmarked targets are unmarked targets of the old stack
and that keeps the targets of the pending elements. -/
theorem DFOrph.congr {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s : GenSf Map}
    (h : DFOrph Gs s) (hv : ∀ z r, r ∈ elsV Gs' z ↔ r ∈ elsV Gs z)
    (hu : ∀ e' ∈ Gs', UnM e' → ∀ t ∈ gTgts e'.1, ∃ e ∈ Gs, UnM e ∧ t ∈ gTgts e.1)
    (hp : ∀ e ∈ Gs, PendE e → ∀ t ∈ gTgts e.1, ∃ e' ∈ Gs', PendE e' ∧ t ∈ gTgts e'.1) : DFOrph Gs' s := by
  intro bl hpo e' he' t ht' hm' z hl
  obtain ⟨e, he0, hm, hte⟩ := hu e' he' hm' t ht'
  rcases h bl hpo e he0 t hte hm z (hl.mono fun x y hy => (hv x _).mpr hy) with
    h1 | ⟨hk, e2, he2, t2, ht2, hn, hr, hl2⟩
  · exact Or.inl ⟨h1.1, h1.2.1, fun x => ⟨fun hm => (h1.2.2 x).1 ((hv x _).mp hm), (h1.2.2 x).2⟩⟩
  · obtain ⟨e3, he3, hp3, ht3⟩ := hp e2 he2 hn t2 ht2
    exact Or.inr ⟨hk, e3, he3, t2, ht3, hp3, hr, hl2.mono fun x y hy => (hv x _).mp hy⟩

/-- **`DFOrph` at the start of the top run**: the goal `%done` has no target. -/
theorem dfOrph_gen0 {Γ : Type} [GMark Γ] (γ : Γ) :
    DFOrph (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) := by
  intro bl _ e he t ht
  simp only [List.mem_singleton] at he; subst he; simp [gTgts] at ht

/-- **No target of `e'` is or reaches a target of `e`, if `e` has a register** (one half of `NoSide`). -/
def SideOf {Γ : Type} (bl : Map Blob) (e e' : GEl S Γ) : Prop :=
  (∃ x q, TW (elEs e) x q) → ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts e'.1, ¬ RFrom bl t x

/-- **Two unmarked elements are apart** (track DF2): no target of one is or reaches a target of the other if the
other has a register (in its goal's tree or a rider's).  This is what is left of "the top's target is an entry of the
stack": the top's kills move with its target, which no other element the run will be at may see.  An unmarked element
with no register may share its target or be reached (the copies of a parked goal, a `%1`'s answer at a `%pick`
target, a sibling branch's result).  EXECUTED with `DFOrph` (clause `B` of `track-df2/mk3.py`). -/
def NoSide {Γ : Type} [GMark Γ] (bl : Map Blob) (e e' : GEl S Γ) : Prop :=
  UnM e → UnM e' → SideOf bl e e' ∧ SideOf bl e' e

theorem NoSide.symm {Γ : Type} [GMark Γ] {bl : Map Blob} {e e' : GEl S Γ} (h : NoSide bl e e') : NoSide bl e' e :=
  fun h1 h2 => (h h2 h1).symm

/-- `SideOf` at elements with fewer registers and targets, in blocks with fewer paths from the targets. -/
theorem SideOf.mono {Γ : Type} {bl bl' : Map Blob} {e e' f f' : GEl S Γ} (h : SideOf bl e e')
    (hv : ∀ x q, TW (elEs f) x q → ∃ x' q', TW (elEs e) x' q') (ht : ∀ x ∈ gTgts f.1, x ∈ gTgts e.1)
    (ht' : ∀ t ∈ gTgts f'.1, t ∈ gTgts e'.1)
    (hr : ∀ t ∈ gTgts f'.1, ∀ x ∈ gTgts f.1, RFrom bl' t x → RFrom bl t x) : SideOf bl' f f' :=
  fun ⟨x, q, hq⟩ x' hx' t ht0 hr0 => h (hv x q hq) x' (ht x' hx') t (ht' t ht0) (hr t ht0 x' hx' hr0)

/-- `NoSide` at elements with fewer registers and targets that are unmarked only if the old ones are, in blocks
with fewer paths between the targets. -/
theorem NoSide.mono {Γ : Type} [GMark Γ] {bl bl' : Map Blob} {e e' f f' : GEl S Γ} (h : NoSide bl e e')
    (hm : UnM f → UnM e) (hm' : UnM f' → UnM e')
    (hv : ∀ x q, TW (elEs f) x q → ∃ x' q', TW (elEs e) x' q') (hv' : ∀ x q, TW (elEs f') x q → ∃ x' q', TW (elEs e') x' q')
    (ht : ∀ x ∈ gTgts f.1, x ∈ gTgts e.1) (ht' : ∀ t ∈ gTgts f'.1, t ∈ gTgts e'.1)
    (hr : ∀ t x, (t ∈ gTgts f.1 ∨ t ∈ gTgts f'.1) → RFrom bl' t x → RFrom bl t x) : NoSide bl' f f' :=
  fun h1 h2 => ⟨(h (hm h1) (hm' h2)).1.mono hv ht ht' fun t ht0 x _ => hr t x (Or.inr ht0),
    (h (hm h1) (hm' h2)).2.mono hv' ht' ht fun t ht0 x _ => hr t x (Or.inl ht0)⟩

/-- An element with no register and no target is apart from every element (`enter`'s frame). -/
theorem noSide_nil {Γ : Type} [GMark Γ] {bl : Map Blob} {e e' : GEl S Γ} (hv : elEs e = []) (ht : gTgts e.1 = []) :
    NoSide bl e e' :=
  fun _ _ => by
    refine ⟨fun h => ?_, fun _ _ _ t ht0 => ?_⟩
    · obtain ⟨_, _, _, hx, _⟩ := h
      rw [hv] at hx; cases hx
    · rw [ht] at ht0; cases ht0

/-- **The targets of one unmarked element do not reach each other** (track DF5): the two targets of a `%pick y n`
the run is at or will be at (a `%next` has one target, `%done` none).  It is what `%1 0` / `%1 1` at `%pick` needs
besides `NoSide`: the kept target does not reach the dropped one, where the riders' roots are no longer killed.
EXECUTED before the proof (scratch `track-df5/mk7.py`, code `s` of `FM`, logs `t7r.log`, `t7s.log`, `t7h.log`): 0
failures at every family check of the registered compiles, the witnesses and 1500 random nomms. -/
def DFSelf {Γ : Type} [GMark Γ] (bl : Map Blob) (Gs : List (GEl S Γ)) : Prop :=
  ∀ e ∈ Gs, UnM e → ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts e.1, x ≠ t → ¬ RFrom bl t x

/-- **The elements the run will be at are apart** (track DF2): pairwise `NoSide`; track DF5: and each one's own
targets do not reach each other (`DFSelf`). -/
def DFApart {Γ : Type} [GMark Γ] (bl : Map Blob) (Gs : List (GEl S Γ)) : Prop := Gs.Pairwise (NoSide bl) ∧ DFSelf bl Gs

/-- An element with at most one target (a `%next`, `%done`) meets `DFSelf`'s clause. -/
theorem selfA_one {Γ : Type} {bl : Map Blob} {e : GEl S Γ} (h : ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts e.1, x = t) :
    ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts e.1, x ≠ t → ¬ RFrom bl t x := fun x hx t ht hne => absurd (h x hx t ht) hne

theorem selfA_next {Γ : Type} {bl : Map Blob} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} :
    ∀ x ∈ gTgts ((CGoalL.next laz th, R, γ) : GEl S Γ).1, ∀ t ∈ gTgts ((CGoalL.next laz th, R, γ) : GEl S Γ).1,
      x ≠ t → ¬ RFrom bl t x :=
  selfA_one fun x hx t ht => by
    simp only [gTgts, List.mem_singleton] at hx ht
    rw [hx, ht]

/-- `DFSelf` of a stack from its head and its tail. -/
theorem dfSelf_cons {Γ : Type} [GMark Γ] {bl : Map Blob} {e : GEl S Γ} {Gs : List (GEl S Γ)} :
    DFSelf bl (e :: Gs) ↔ (UnM e → ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts e.1, x ≠ t → ¬ RFrom bl t x) ∧ DFSelf bl Gs :=
  ⟨fun h => ⟨h e (List.mem_cons_self ..), fun a ha => h a (List.mem_cons_of_mem _ ha)⟩,
    fun h a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact h.2 a ha⟩

#check @DFSelf
#check @selfA_one
#check @selfA_next
#check @dfSelf_cons

theorem DFApart.perm {Γ : Type} [GMark Γ] {bl : Map Blob} {Gs Gs' : List (GEl S Γ)} (h : DFApart bl Gs)
    (hp : Gs.Perm Gs') : DFApart bl Gs' :=
  ⟨(hp.pairwise_iff fun h => h.symm).mp h.1, fun e he => h.2 e (hp.mem_iff.mpr he)⟩

theorem DFApart.blocks {Γ : Type} [GMark Γ] {bl bl' : Map Blob} {Gs : List (GEl S Γ)} (h : DFApart bl Gs)
    (hr : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ∀ x, RFrom bl' t x → RFrom bl t x) : DFApart bl' Gs := by
  refine ⟨?_, fun e he hu x hx t ht hne hrr => h.2 e he hu x hx t ht hne (hr e he t ht x hrr)⟩
  have hp := h.1
  clear h
  induction Gs with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    exact List.pairwise_cons.mpr ⟨fun e he => (h1 e he).mono id id (fun x q hq => ⟨x, q, hq⟩) (fun x q hq => ⟨x, q, hq⟩)
        (fun _ hx => hx) (fun _ ht => ht) fun t x ht => ht.elim (fun h => hr a (List.mem_cons_self ..) t h x)
          (fun h => hr e (List.mem_cons_of_mem _ he) t h x),
      ih (fun e he => hr e (List.mem_cons_of_mem _ he)) h2⟩

/-- **`DFApart` when only the top changes**, to one with registers only if the old top has some, targets among the
old top's, unmarked only if the old top is. -/
theorem DFApart.top {Γ : Type} [GMark Γ] {bl : Map Blob} {e e' : GEl S Γ} {Gs : List (GEl S Γ)}
    (h : DFApart bl (e :: Gs)) (hm : UnM e' → UnM e) (hv : ∀ x q, TW (elEs e') x q → ∃ x' q', TW (elEs e) x' q')
    (ht : ∀ x ∈ gTgts e'.1, x ∈ gTgts e.1) : DFApart bl (e' :: Gs) := by
  obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h.1
  exact ⟨List.pairwise_cons.mpr ⟨fun a ha => (h1 a ha).mono hm id hv (fun x q hq => ⟨x, q, hq⟩) ht (fun _ h => h)
    fun _ _ _ h => h, h2⟩, dfSelf_cons.mpr ⟨fun hu x hx t ht' hne => (dfSelf_cons.mp h.2).1 (hm hu) x (ht x hx) t (ht t ht') hne,
      (dfSelf_cons.mp h.2).2⟩⟩

/-- **A register the state has not used** (track DF4): below `re`, no key of `cond`, undefined modulo `unproxy`, of
no tree of the stack and of no req need (`DFOrph`'s first alternative at a register that is its own original). -/
def HoldAt {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) (z : Nat) : Prop :=
  z < s.g.re ∧ unproxy s.g.cond z = z ∧ ¬ Defd (unpM s.g) z ∧ ∀ x, z ∉ elsV Gs x ∧ z ∉ softV s.soft x

/-- **Every register a ghost of the stack holds is unused** (track DF4, CALC-HOP): the token of a dynamic hint and
the sub-need of `%mean` between the step that makes them and the epilogue's block that reads them first. -/
def DFHold {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop :=
  ∀ e ∈ Gs, ∀ z ∈ GMark.held e.2.2, HoldAt Gs s z

/-- `DFHold` at a stack whose trees are within the old one's and whose ghosts hold only what the old ones hold. -/
theorem DFHold.congr {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : DFHold Gs s)
    (hv : ∀ z r, r ∈ elsV Gs' z → r ∈ elsV Gs z)
    (hh : ∀ e' ∈ Gs', ∀ z ∈ GMark.held e'.2.2, ∃ e ∈ Gs, z ∈ GMark.held e.2.2) : DFHold Gs' s := fun e' he' z hz => by
  obtain ⟨e, he, hze⟩ := hh e' he' z hz
  obtain ⟨h1, h2, h3, h4⟩ := h e he z hze
  exact ⟨h1, h2, h3, fun x => ⟨fun hx => (h4 x).1 (hv x z hx), (h4 x).2⟩⟩

/-- **The family `DF` of `DFRunEnd`** (tracks O51, O51b; track DF2: `apart`, `top`): the state part `DFSt`, the orphan
part `DFOrph`, the unmarked elements pairwise apart, and the first element (the one the run is at) unmarked.  Its
laws: `gFam_DFG`; at the start: `dfG_gen0`; at the end: `dfCoEnd_of_DFG`.  Track DF4: `hold` (`DFHold`). -/
structure DFG {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop extends DFSt Gs s where
  orph : DFOrph Gs s
  apart : DFApart s.g.blocks Gs
  top : ∀ e, Gs.head? = some e → UnM e
  hold : DFHold Gs s

/-- The first element's ghost has no mark. -/
theorem DFG.mk0 {Γ : Type} [GMark Γ] {g : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (h : DFG ((g, R, γ) :: Gs) s) : GMark.mark γ = false := h.top _ rfl

/-- **`DFG` when only the top changes**, to one with the same trees per label, the same targets and no mark
(`swap`, `shelve`, and the steps that rewrite the top's trees in place: `+drop`, `+leap`, `+past-fork`, ...).
Track DF4: the new top's ghost holds registers that a ghost of the stack holds or that meet the clause already
(`hh`; the default: the same ghost). -/
theorem DFG.topEq {Γ : Type} [GMark Γ] {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : DFG (e :: Gs) s)
    (hv : ∀ z r, TW (elEs e') z r ↔ TW (elEs e) z r) (ht : gTgts e'.1 = gTgts e.1) (hm : UnM e')
    (hh : ∀ z ∈ GMark.held e'.2.2, (∃ a ∈ e :: Gs, z ∈ GMark.held a.2.2) ∨ HoldAt (e :: Gs) s z := by
      exact fun z hz => Or.inl ⟨_, List.mem_cons_self .., hz⟩) :
    DFG (e' :: Gs) s where
  toDFSt := h.toDFSt.sub (fun z r hr => ((StackEq.top hv ht).tw z r).mp hr)
    fun a ha t hta => ((StackEq.top (Gs := Gs) hv ht).tg t).mp ⟨a, ha, hta⟩
  orph := h.orph.congr (StackEq.top hv ht).tw
    (fun a ha hua t hta => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨e, List.mem_cons_self .., h.top _ rfl, ht ▸ hta⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, hua, hta⟩)
    (fun a ha hpa t hta => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd (h.top _ rfl) fun hu => hpa.not_unM hu
      · exact ⟨a, List.mem_cons_of_mem _ ha, hpa, hta⟩)
  apart := h.apart.top (fun _ => h.top _ rfl) (fun x q hq => ⟨x, q, (hv x q).mp hq⟩) fun x hx => ht ▸ hx
  top := fun _ he => by cases he; exact hm
  hold := fun a ha z hz => by
    have hc : ∀ {z}, HoldAt (e :: Gs) s z → HoldAt (e' :: Gs) s z := fun hH =>
      ⟨hH.1, hH.2.1, hH.2.2.1,
        fun x => ⟨fun hm => (hH.2.2.2 x).1 (((StackEq.top hv ht).tw x _).mp hm), (hH.2.2.2 x).2⟩⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases hh z hz with ⟨b, hb, hzb⟩ | hH
      · exact hc (h.hold b hb z hzb)
      · exact hc hH
    · exact hc (h.hold a (List.mem_cons_of_mem _ ha) z hz)

/-- **`DFG` with a frame element under the top** (`enter`, `leave`): `(%done, [], γ0)` has no tree and no target. -/
theorem dfG_frame {Γ : Type} [GMark Γ] {e : GEl S Γ} {γ0 : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (hh : ∀ z ∈ GMark.held γ0, ∃ a ∈ e :: Gs, z ∈ GMark.held a.2.2) :
    DFG (e :: ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0) :: Gs) s ↔ DFG (e :: Gs) s := by
  have hq : StackEq (e :: Gs) (e :: ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0) :: Gs) :=
    (StackEq.cons (e := ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0)) (Gs := e :: Gs) rfl
      fun t ht => by simp [gTgts] at ht).trans (StackEq.ofPerm (List.Perm.swap _ _ _))
  have hmem : ∀ a, a ∈ (e :: ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0) :: Gs) →
      a = ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0) ∨ a ∈ (e :: Gs) := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr (List.mem_cons_self ..)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ ha)
  have hin : ∀ a, a ∈ (e :: Gs) → a ∈ (e :: ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ0) :: Gs) := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
  constructor
  · intro h
    exact
      { toDFSt := h.toDFSt.sub (fun z r hr => (hq.tw z r).mpr hr) fun a ha t hta => ⟨a, hin a ha, hta⟩
        orph := h.orph.congr (fun z r => (hq.tw z r).symm) (fun a ha hu t hta => ⟨a, hin a ha, hu, hta⟩)
          fun a ha hpa t hta => by
            rcases hmem a ha with rfl | ha
            · simp [gTgts] at hta
            · exact ⟨a, ha, hpa, hta⟩
        apart := by
          obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h.apart.1
          exact ⟨List.pairwise_cons.mpr ⟨fun a ha => h1 a (List.mem_cons_of_mem _ ha), (List.pairwise_cons.mp h2).2⟩,
            fun a ha => h.apart.2 a (hin a ha)⟩
        top := fun _ he => by cases he; exact h.top _ rfl
        hold := h.hold.congr (fun z r hr => (hq.tw z r).mpr hr) fun a ha z hz => ⟨a, hin a ha, hz⟩ }
  · intro h
    exact
      { toDFSt := h.toDFSt.sub (fun z r hr => (hq.tw z r).mp hr) fun a ha t hta => by
          rcases hmem a ha with rfl | ha
          · simp [gTgts] at hta
          · exact ⟨a, ha, hta⟩
        orph := h.orph.congr hq.tw (fun a ha hu t hta => by
            rcases hmem a ha with rfl | ha
            · simp [gTgts] at hta
            · exact ⟨a, ha, hu, hta⟩) fun a ha hpa t hta => ⟨a, hin a ha, hpa, hta⟩
        apart := by
          obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h.apart.1
          exact ⟨List.pairwise_cons.mpr ⟨fun a ha => by
              rcases List.mem_cons.mp ha with rfl | ha
              · exact (noSide_nil rfl rfl).symm
              · exact h1 a ha,
            List.pairwise_cons.mpr ⟨fun a _ => noSide_nil rfl rfl, h2⟩⟩, fun a ha hu x hx => by
              rcases hmem a ha with rfl | ha
              · simp [gTgts] at hx
              · exact h.apart.2 a ha hu x hx⟩
        top := fun _ he => by cases he; exact h.top _ rfl
        hold := h.hold.congr (fun z r hr => (hq.tw z r).mp hr) fun a ha z hz => by
          rcases hmem a ha with rfl | ha
          · exact hh z hz
          · exact ⟨a, ha, hz⟩ }

/-- **`DFG` meets the laws** (`GFam`) under the top predicate "no mark" and the frame law "the caller's ghost has no
mark" (track DF2; it was a `gFam_of_stackEq` family: it read no ghost).  `perm` keeps the members; `swap` and
`shelve` keep the top's trees per label, its target and its ghost (`DFG.topEq`); `enter` pushes a frame element with
no tree and no target under the top; `leave` drops it; `dup0` is not asked under a top predicate (CALC-DF: the run
parks the goal by `KUStepsG.park`, `dfG_park`). -/
theorem gFam_DFG {Γ : Type} [GMark Γ] : GFam (S := S) (Γ := Γ) (DFG (Map := Map)) none
    (some fun γ0 _ => GMark.mark γ0 = false) (some fun γ => GMark.mark γ = false) where
  perm {Gs Gs'} s hp := ⟨fun h g R γ l e => by subst e; exact h.mk0, fun ht h =>
    { toDFSt := gFam_DFSt.perm s hp h.toDFSt
      orph := h.orph.congr (StackEq.ofPerm hp).tw (fun e he hu t hte => ⟨e, hp.mem_iff.mpr he, hu, hte⟩)
        fun e he hpe t hte => ⟨e, hp.mem_iff.mp he, hpe, hte⟩
      apart := h.apart.perm hp
      top := fun e he => by
        cases Gs' with
        | nil => cases he
        | cons a l =>
          obtain ⟨g, R, γ⟩ := a
          cases he
          exact ht g R γ l rfl
      hold := h.hold.congr (fun z r hr => ((StackEq.ofPerm hp).tw z r).mp hr)
        fun e he z hz => ⟨e, hp.mem_iff.mpr he, hz⟩ }⟩
  swap {a b th R γ Gs} s h := h.topEq (e := (CGoalL.next a th, b :: R, γ)) (fun z r => by
      simp only [TW, elEs_next, List.flatMap_cons, List.mem_append]
      exact ⟨fun ⟨x, hx, h1⟩ => ⟨x, or_left_comm.mp hx, h1⟩, fun ⟨x, hx, h1⟩ => ⟨x, or_left_comm.mp hx, h1⟩⟩) rfl h.mk0
  shelve {a th R γ Gs} s h := h.topEq (e := (CGoalL.next a th, R, γ)) (fun z r => by
      rw [elEs_next, elEs_next, List.flatMap_cons, tw_append, tw_append]
      exact ⟨fun h => h.elim (fun h => absurd h tw_bunt_nil) id, Or.inr⟩) rfl h.mk0
  dup0 _ _ _ := trivial
  enter {g R γ0 Gs} s h := ⟨γ0, h.mk0, (dfG_frame fun z hz => ⟨_, List.mem_cons_self .., hz⟩).mpr h⟩
  leave {x R γ γ0 Gs} s h := (dfG_frame (e := (x, R, γ0)) (γ0 := γ0) fun z hz => ⟨_, List.mem_cons_self .., hz⟩).mp
    (h.2.topEq (e := (x, R, γ)) (e' := (x, R, γ0)) (fun _ _ => Iff.rfl) rfl h.1
      fun z hz => Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hz⟩)
  reset {g R γ Gs} s h := ⟨γ, h⟩

theorem dfG_gen0 {Γ : Type} [GMark Γ] (γ : Γ) (hγ : GMark.mark γ = false) (hh : GMark.held γ = []) :
    DFG (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) :=
  ⟨dfSt_gen0 γ, dfOrph_gen0 γ, ⟨List.pairwise_singleton _ _, fun e he _ x hx => by
      rw [List.mem_singleton.mp he] at hx; simp [gTgts] at hx⟩, fun _ he => by cases he; exact hγ, fun e he z hz => by
    rw [List.mem_singleton.mp he, hh] at hz; cases hz⟩

/-- **`DFOrph` at the answer is the augmented form at the run's entry** (track DF2: the answer's one element has no
mark, so the stack has no pending element; was from "no cycle": the entry is an entry of the one-element stack). -/
theorem dfOrph_end {Γ : Type} [GMark Γ] {nex : NextL S} {g1 : GenSf Map} {γ : Γ}
    (h : DFOrph [(nex.goal, ([] : List (Lazy S)), γ)] g1) (hγ : GMark.mark γ = false) :
    ∀ bl, Post (vOpsL id ((softCalls g1.soft).map Prod.snd)) g1.g.blocks bl →
      ∀ z, LiveK (mapVals (augBlob (keysTo g1.g.cond)) bl)
        (fun x y => lazK nex.th.there nex.laz x (unproxy g1.g.cond y)) nex.th.there z →
        Orphan g1 nex (unproxy g1.g.cond z) := by
  intro bl hp z hl
  have ht : nex.th.there ∈ gTgts nex.goal := by simp [NextL.goal, gTgts]
  rcases h bl hp _ (List.mem_singleton_self _) _ ht hγ z
    (hl.mono fun x y hy => (mem_elsV_answer nex γ x _).mp hy) with ⟨h1, h2, h3⟩ | ⟨-, e2, he2, t2, ht2, hn, -⟩
  · exact ⟨h1, h2, fun x hk => hk.elim (fun hk => (h3 x).1 ((mem_elsV_answer nex γ x _).mpr hk)) (h3 x).2⟩
  · simp only [List.mem_singleton] at he2; subst he2
    exact (hn.not_unM hγ).elim

/-- **`DFCoEnd` from `DF` at the answer** (tracks O51b, O51c): the state part by `dfCoEnd_of`, the orphan
form by the augmented bridge `dfOrphan_aug` from `DFOrph` (`dfOrph_end`). -/
theorem dfCoEnd_of_DFG [MapKeys Map] {Γ : Type} [GMark Γ] {nex : NextL S} {g1 : GenSf Map} {γ : Γ}
    (h : DFG [(nex.goal, ([] : List (Lazy S)), γ)] g1) : DFCoEnd nex g1 :=
  dfCoEnd_of (dfOrphan_aug (keysTo_sound _) (dfOrph_end h.orph h.mk0)) h.toDFSt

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
#check @StackEq
#check @StackEq.top
#check @StackEq.cons
#check @StackEq.ofPerm
#check @gFam_of_stackEq
#check @GEntry
#check @HoldAt
#check @DFHold
#check @DFHold.congr
#check @DFOrph
#check @DFOrph.congr
#check @GMark
#check @UnM
#check @PendE
#check @PendE.not_unM
#check @SideOf
#check @NoSide
#check @NoSide.symm
#check @SideOf.mono
#check @NoSide.mono
#check @noSide_nil
#check @DFApart
#check @DFApart.perm
#check @DFApart.blocks
#check @DFApart.top
#check @DFG.mk0
#check @DFG.topEq
#check @dfG_frame
#check @dfOrph_gen0
#check @DFG
#check @gFam_DFG
#check @dfG_gen0
#check @blockRF_ren_back
#check @liveK_ren_back
#check @vOpsL_ren
#check @dfOrphan_unproxy
#check @dfOrph_end
#check @dfCoEnd_of_DFG
#print axioms gFam_DFG
#print axioms dfG_gen0
#print axioms dfOrphan_unproxy
#print axioms dfCoEnd_of_DFG
#check @post_unpM_ren
#check @pdef
#check @augOps
#check @augBlob
#check @keysTo
#check @keysTo_sound
#check @opsRF_pdefs
#check @mem_defsOf_augOps
#check @mem_blockDefs_aug
#check @opsRF_aug
#check @blockRF_aug
#check @liveK_aug
#check @dfOrphan_aug
#print axioms dfOrphan_aug

end Raw
end SkaModel
end Formalization
