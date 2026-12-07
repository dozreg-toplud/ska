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

/-- A register defined modulo `unproxy` is the image of one defined in the blocks as they are. -/
theorem defd_unpM_back {g : Comp.Gen Map} {r : Nat} (h : Defd (unpM g) r) :
    ∃ y, unproxy g.cond y = r ∧ Defd g.blocks y := by
  obtain ⟨⟨o, i⟩, hd⟩ := h
  cases i with
  | none =>
    obtain ⟨b, hb, hr⟩ := hd
    rw [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [renBlob, List.mem_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, rfl, ⟨(o, Option.none), b0, hb0, hy⟩⟩
  | some i =>
    obtain ⟨b, op, hb, hop, hr⟩ := hd
    rw [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [renBlob, List.getElem?_map, Option.map_eq_some_iff] at hop
    obtain ⟨op0, hop0, rfl⟩ := hop
    rw [dst_ren, Option.map_eq_some_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, rfl, ⟨(o, some i), b0, op0, hb0, hop0, hy⟩⟩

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

/-- **The orphan part of the family `DF`** (tracks O51b, O51c): at every ENTRY of the stack, in the raw
virtual blocks with the pseudo-definitions of the proxy keys (`augBlob (keysTo cond)`: after every
definition of `w`, every key with `w`'s original), every register `z` live with the kills of every stack
tree (read at `z`'s original) has an ORIGINAL below `re`, undefined modulo `unproxy`, of no stack tree and
of no req need; or `z` is a proxy key live at a target of the stack that is NO entry and that the entry
reaches (the join of a pending `+sect`, which threads the key there).  EXECUTED before and after every
sub-run with the calculus' stack (scratch `track-o51c/a4.lean`, the stack-aware runner): 0 failures at
the 501 registered compiles and the 396 witnesses of `MeanForkCheck`.  Without the second alternative
it fails at 11 of 501 and 24 of 396, every time at the start of a `%6`'s branch 0 (a key branch 1 made,
read past the join, whose original branch 1 defines); with the pending keys pseudo-defined at the
pending join instead (a ghost), 0 and 0.  O51b's RAW form (no pseudo-definitions, the claim at `z`
itself) also holds (0, 0) but says nothing of the originals.  It reads the stack only through `elsV`
and the targets, so it meets the seven laws (`gFam_DFOrph`); at the answer it is `DFCoEnd.orphan`
(`dfOrph_end`, `dfOrphan_aug`). -/
def DFOrph {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop :=
  ∀ bl, Post (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks bl →
    ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, GEntry s.g.blocks Gs t →
      ∀ z, LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t z →
        (unproxy s.g.cond z < s.g.re ∧ ¬ Defd (unpM s.g) (unproxy s.g.cond z) ∧
          ∀ x, unproxy s.g.cond z ∉ elsV Gs x ∧ unproxy s.g.cond z ∉ softV s.soft x) ∨
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ Gs, ∃ t' ∈ gTgts e'.1, ¬ GEntry s.g.blocks Gs t' ∧
          RFrom s.g.blocks t t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t' z)

/-- `DFOrph` at a stack with the same trees and targets. -/
theorem DFOrph.congr {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map}
    (h : DFOrph Gs s) (he : StackEq Gs Gs') : DFOrph Gs' s := by
  have hent : ∀ t, GEntry s.g.blocks Gs' t ↔ GEntry s.g.blocks Gs t := fun t =>
    ⟨fun h e2 he2 t2 ht2 b j hb hj => by
      obtain ⟨e3, he3, ht3⟩ := (he.tg t2).mpr ⟨e2, he2, ht2⟩
      exact h e3 he3 t2 ht3 b j hb hj,
     fun h e2 he2 t2 ht2 b j hb hj => by
      obtain ⟨e3, he3, ht3⟩ := (he.tg t2).mp ⟨e2, he2, ht2⟩
      exact h e3 he3 t2 ht3 b j hb hj⟩
  intro bl hp e' he' t ht' hent' z hl
  obtain ⟨e, he0, hte⟩ := (he.tg t).mp ⟨e', he', ht'⟩
  rcases h bl hp e he0 t hte ((hent t).mp hent') z (hl.mono fun x y hy => (he.tw x _).mpr hy) with
    h1 | ⟨hu, e2, he2, t2, ht2, hn, hr, hl2⟩
  · exact Or.inl ⟨h1.1, h1.2.1, fun x => ⟨fun hm => (h1.2.2 x).1 ((he.tw x _).mp hm), (h1.2.2 x).2⟩⟩
  · obtain ⟨e3, he3, ht3⟩ := (he.tg t2).mpr ⟨e2, he2, ht2⟩
    exact Or.inr ⟨hu, e3, he3, t2, ht3, fun h' => hn ((hent t2).mp h'), hr,
      hl2.mono fun x y hy => (he.tw x _).mp hy⟩

/-- **`DFOrph` meets the seven laws** (`gFam_of_stackEq`). -/
theorem gFam_DFOrph {Γ : Type} : GFam (S := S) (Γ := Γ) (DFOrph (Map := Map)) :=
  gFam_of_stackEq fun _ he h => h.congr he

/-- **`DFOrph` at the start of the top run**: the goal `%done` has no target. -/
theorem dfOrph_gen0 {Γ : Type} (γ : Γ) :
    DFOrph (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) := by
  intro bl _ e he t ht
  simp only [List.mem_singleton] at he; subst he; simp [gTgts] at ht

/-- **The family `DF` of `DFRunEnd`** (tracks O51, O51b): the state part `DFSt` and the orphan part
`DFOrph`.  Its laws: `gFam_DFG`; at the start: `dfG_gen0`; at the end: `dfCoEnd_of_DFG`. -/
structure DFG {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop extends DFSt Gs s where
  orph : DFOrph Gs s

theorem gFam_DFG {Γ : Type} : GFam (S := S) (Γ := Γ) (DFG (Map := Map)) :=
  gFam_of_stackEq fun _ he h =>
    ⟨h.toDFSt.sub (fun z r hr => (he.tw z r).mp hr) fun e' he' t ht => (he.tg t).mp ⟨e', he', ht⟩, h.orph.congr he⟩

theorem dfG_gen0 {Γ : Type} (γ : Γ) :
    DFG (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) :=
  ⟨dfSt_gen0 γ, dfOrph_gen0 γ⟩

/-- **`DFOrph` at the answer is the augmented form at the run's entry**, when the blocks have no cycle
(`DownRk`: the entry reaches itself by no non-empty path, so it is an entry of the answer's one-element
stack, and the stack has no other target). -/
theorem dfOrph_end {Γ : Type} {nex : NextL S} {g1 : GenSf Map} {γ : Γ}
    (h : DFOrph [(nex.goal, ([] : List (Lazy S)), γ)] g1) {ρ : Nat → Nat} (hρ : DownRk ρ g1.g.blocks) :
    ∀ bl, Post (vOpsL id ((softCalls g1.soft).map Prod.snd)) g1.g.blocks bl →
      ∀ z, LiveK (mapVals (augBlob (keysTo g1.g.cond)) bl)
        (fun x y => lazK nex.th.there nex.laz x (unproxy g1.g.cond y)) nex.th.there z →
        Orphan g1 nex (unproxy g1.g.cond z) := by
  intro bl hp z hl
  have ht : nex.th.there ∈ gTgts nex.goal := by simp [NextL.goal, gTgts]
  have hent : GEntry g1.g.blocks [(nex.goal, ([] : List (Lazy S)), γ)] nex.th.there := by
    intro e he t' ht' b j hb hj
    simp only [List.mem_singleton] at he; subst he
    simp only [NextL.goal, gTgts, List.mem_singleton] at ht'; subst ht'
    exact noCyc_of_rank hρ _ b j hb hj
  rcases h bl hp _ (List.mem_singleton_self _) _ ht hent z
    (hl.mono fun x y hy => (mem_elsV_answer nex γ x _).mp hy) with ⟨h1, h2, h3⟩ | ⟨-, e2, he2, t2, ht2, hn, -⟩
  · exact ⟨h1, h2, fun x hk => hk.elim (fun hk => (h3 x).1 ((mem_elsV_answer nex γ x _).mpr hk)) (h3 x).2⟩
  · simp only [List.mem_singleton] at he2; subst he2
    simp only [NextL.goal, gTgts, List.mem_singleton] at ht2; subst ht2
    exact absurd hent hn

/-- **`DFCoEnd` from `DF` at the answer** (tracks O51b, O51c): the state part by `dfCoEnd_of`, the orphan
form by the augmented bridge `dfOrphan_aug` from `DFOrph` (`dfOrph_end`), given no cycle (`hρ`). -/
theorem dfCoEnd_of_DFG [MapKeys Map] {Γ : Type} {nex : NextL S} {g1 : GenSf Map} {γ : Γ}
    (h : DFG [(nex.goal, ([] : List (Lazy S)), γ)] g1) {ρ : Nat → Nat} (hρ : DownRk ρ g1.g.blocks) :
    DFCoEnd nex g1 :=
  dfCoEnd_of (dfOrphan_aug (keysTo_sound _) (dfOrph_end h.orph hρ)) h.toDFSt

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
#check @DFOrph
#check @DFOrph.congr
#check @gFam_DFOrph
#check @dfOrph_gen0
#check @DFG
#check @gFam_DFG
#check @dfG_gen0
#check @blockRF_ren_back
#check @liveK_ren_back
#check @defd_unpM_back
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
