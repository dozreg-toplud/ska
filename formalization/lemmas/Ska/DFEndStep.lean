import lemmas.Ska.DFEnd
import lemmas.Ska.RunTreeFrame
import lemmas.Ska.DownParTreeLeap
import lemmas.Ska.DownParTreeLeaf
import lemmas.Ska.SccLoopSoft2Eq
import lemmas.Ska.MeanRunBond

/-! # The neutral step of the family `DFG` (track O51d)

`DFG` (`DFEnd.lean`) is `DFSt` (the state facts of `DFCoEnd`) and `DFOrph` (the augmented raw orphan
form at the stack's entries).  A neutral step keeps the stack and the soft map and changes the state
`g` to `g'` as track O51c's section 7.2 says (`DFNeu`, the facts (N1)-(N5), PREMISES here: the calculus
owner adds them to `NC`):

* (N1) every old label keeps its block up to ops `F k` put in front (`pre`), new blocks only from the old
  `bo` on;
* (N2) every definition of a new block is fresh (from the old `re`, below the new), every definition of
  an op put in front is fresh or a register of the stack's tree at that label (the walked need), and no
  new definition is a key of the new `cond`;
* (N3) every new or changed key of `cond` is fresh and was no key;
* (N4) every register an op put in front reads first is killed at its label (read at its original, a
  register of the stack's tree there: the walk's node clause);
* (N5) every jump of a new block targets a label from the old `bo` on, or a target of the stack.

`DFG`'s neutral step also reads facts of the state that `DFG` does not carry (`DFSide`): `LabLt`, `JmpLt`
(`RG`), the stack's targets below `bo` (`DI.fit`, `DI.el`), the trees' and req registers below `re`
(`DI.vlt`), and three OPEN state facts: the soft labels below `bo`, every register a virtual block reads
first or defines below `re`, every original of `cond` below `re`.

* Pseudo-definitions, more or fewer (`opsRF_augOps_mono`, `blockRF_aug_mono`, `blockDefs_aug_mono`),
  and ops put in front of an augmented block (`blockRF_aug_pre_inv`, `blockRF_aug_pre`,
  `mem_blockDefs_aug_pre`).
* **`liveK_neu_fwd`**, **`liveK_neu_back`**: liveness at old labels in the augmented blocks across ops put
  in front and more pseudo-definitions, both ways.
* `keysTo_grow`: the pseudo-definitions of an old register grow by fresh keys only.
* `SoftSese.grow`: the structural facts of a soft entry across new blocks that jump out of its region.
* **`dfG_neutral`**: `DFG` after a neutral step, from (N1)-(N5) and `DFSide`; track O51f: over a new stack
  with the same targets whose trees are the old ones, fresh unkeyed registers, or defined by the ops in front
  (`htg`, `W1`, `W2`; (N4) at the new trees: `DFNeu`'s `V'`).
* Track O51f: **`dfG_emitTop`** (a fresh block at `bo` that the new top targets: no definition, jumps to the
  old top's targets, its end reads only fresh registers the new trees kill at `bo`; `dfG_hop` is its
  instance), **`dfGS_simpleNext`** (track O51v: with `DFSide`) (`%done`, `%pick` by `dfG_emitTop`), **`dfG_fromL`** (a law),
  **`dfG_softBond`** (vacuous: the soft entry is keyed at the top's target).
* Track O51g: **`dfGS_merge`** (`DFG` and `DFSide` after a walk of ops in front; over `WalkR` since O51h),
  with `dfSide_walk`, `dfSide_hop`, `gEntry_hopPrep`; **`dfGS_copy`**, **`dfGS_copyAll`** (`mr_copyLazyL`,
  `MergeR.toWalkR`); **`wr_walkLoop`** (a two-halves walk is a `WalkR` when every node is: `NodeWR`),
  **`dfGS_split`**.
* Track O51h: `WalkR` (`MergeR` with its writes widened to fresh registers and its reads to reads first:
  `+into-need` writes a fresh register that a later op reads), `WalkR.seq`, `WalkR.sub`; `wk_intoRec` (the
  `%con` ops of `+into-need`, no `Distinct`), `nodeWR_intoSure`; **`dfGS_halves`** (hop, then a two-halves
  walk: `+split` and `+into` are its instances), **`dfGS_into`**; **`dfGS_hopWalk`** (a fresh hop, then any
  `WalkR` walk: the frame of `dfGS_copy`, `dfGS_halves`, `dfGS_mede`; `dfGS_merge` asks the OUTPUT's labels
  below `bo`); `MedeW`, `medeW_loop`, `NodeW1`, `nodeW1_mede`, `wk_walkList`, `wk_walkLazy` (a one-output walk),
  **`dfGS_mede`** (premise: every node `medeAt`, so the walk is a lift: `medeLS_lifts`).
* Track O51i: the soft-ask frame.  `ReqGrow` (the soft map grown by req pairs whose sources the ops in front
  of the entry's head define; the fixed map is `noAsk`); `liveK_neu_fwd` / `liveK_neu_back` with the virtual
  ops changing (forward: a register no longer killed at a soft key is defined by the new virtual ops of the
  head, the key's only predecessor; backward: the head hops to the key passing nothing, `DFSide.head`);
  **`dfG_neutral`**, `dfSide_walk`, `dfGS_merge`, `dfGS_hopWalk` over `ReqGrow`; `WalkR` with asks;
  `MedeW`, `medeW_loop`, `NodeW1`, `nodeW1_mede`, `wk_walkLazy` at `CMS`; **`dfGS_mede`** without `medeAt`.
* Track O51j: `HeadHop` (`DFSide.head` is `HeadNext` and `HeadHop`: `dfSide_of_DI`; `headHop_softBond`,
  `HeadHop.keep`); EXEMPT reads (`E`: `+kern`'s proxy at a walked label, whose original the new tree kills only
  at the kerf's hop) under **`CandC`** (candidate C, a run fact, EXECUTED): `RAv`, `liveK_neu_fwd` with stop
  labels, `DFNeu.read` widened, **`dfG_neutral`** (the pending-key alternative of `DFOrph` at the stop label).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Pseudo-definitions, more or fewer -/

theorem aliasReads_pdef (z : Nat) : aliasReads (pdef z) = [] := by
  simp [pdef, aliasReads, aliasDst, Opt.poleRegs]

theorem not_opsRF_pdefs {y : Nat} : ∀ zs : List Nat, ¬ OpsRF (zs.map pdef) y
  | [], h => h
  | z :: zs, h => by
    rcases h with h | ⟨-, h⟩
    · rw [aliasReads_pdef] at h; cases h
    · exact not_opsRF_pdefs zs h

theorem defsOf_pdefs (zs : List Nat) : defsOf (zs.map pdef) = zs := filterMap_pdefs zs

theorem opsRF_pdefs_iff {A : List Pole} {y : Nat} (zs : List Nat) :
    OpsRF (zs.map pdef ++ A) y ↔ y ∉ zs ∧ OpsRF A y := by
  rw [opsRF_append, defsOf_pdefs]
  exact ⟨fun h => h.elim (fun h => absurd h (not_opsRF_pdefs zs)) id, Or.inr⟩

theorem augOps_append (ks : Nat → List Nat) (A B : List Pole) : augOps ks (A ++ B) = augOps ks A ++ augOps ks B := by
  simp [augOps, List.flatMap_append]

/-- The definitions of augmented ops: the ops' and the pseudo-definitions after them. -/
theorem mem_defsOf_augOps_iff {ks : Nat → List Nat} {y : Nat} :
    ∀ A : List Pole, y ∈ defsOf (augOps ks A) ↔ y ∈ defsOf A ∨ ∃ w ∈ defsOf A, y ∈ ks w
  | [] => by simp [augOps, defsOf]
  | op :: A => by
    simp only [augOps_cons, defsOf_cons, defsOf_append, defsOf_pdefs, List.mem_append, mem_defsOf_augOps_iff A]
    cases aliasDst op <;> simp [or_assoc, or_left_comm, or_and_right, exists_or]

/-- Augmented ops read first what the ops read first (pseudo-definitions read nothing). -/
theorem opsRF_of_augOps {ks : Nat → List Nat} {y : Nat} : ∀ A : List Pole, OpsRF (augOps ks A) y → OpsRF A y
  | [], h => h
  | op :: A, h => by
    rw [augOps_cons] at h
    rcases h with h | ⟨hd, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hd, opsRF_of_augOps A ((opsRF_pdefs_iff _).mp h).2⟩

/-- **Other pseudo-definitions** that define `y` only where the first ones do keep the first reads of `y`. -/
theorem opsRF_augOps_mono {ks ks' : Nat → List Nat} {y : Nat} :
    ∀ A : List Pole, (∀ w ∈ defsOf A, y ∈ ks' w → y ∈ ks w) → OpsRF (augOps ks A) y → OpsRF (augOps ks' A) y
  | [], _, h => h
  | op :: A, hk, h => by
    rw [augOps_cons] at h ⊢
    rcases h with h | ⟨hd, h⟩
    · exact Or.inl h
    · obtain ⟨hn, h⟩ := (opsRF_pdefs_iff _).mp h
      refine Or.inr ⟨hd, (opsRF_pdefs_iff _).mpr ⟨fun hm => hn ?_, opsRF_augOps_mono A
        (fun w hw => hk w (by rw [defsOf_cons]; exact List.mem_append_right _ hw)) h⟩⟩
      obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hm
      exact List.mem_flatMap.mpr ⟨w, hw, hk w (by rw [defsOf_cons]; exact List.mem_append_left _ hw) hyw⟩

theorem defsOf_augOps_mono {ks ks' : Nat → List Nat} {y : Nat} {A : List Pole}
    (hk : ∀ w ∈ defsOf A, y ∈ ks' w → y ∈ ks w) (h : y ∈ defsOf (augOps ks' A)) : y ∈ defsOf (augOps ks A) := by
  rcases (mem_defsOf_augOps_iff A).mp h with h | ⟨w, hw, hy⟩
  · exact (mem_defsOf_augOps_iff A).mpr (Or.inl h)
  · exact (mem_defsOf_augOps_iff A).mpr (Or.inr ⟨w, hw, hk w hw hy⟩)

theorem mem_blockDefs_aug_iff {ks : Nat → List Nat} {b : Blob} {y : Nat} :
    y ∈ blockDefs (augBlob ks b) ↔ y ∈ b.par ∨ y ∈ b.par.flatMap ks ∨ y ∈ defsOf (augOps ks b.body) := by
  simp only [blockDefs, augBlob, List.filterMap_append, List.mem_append, filterMap_pdefs, defsOf]

theorem blockDefs_aug_mono {ks ks' : Nat → List Nat} {b : Blob} {y : Nat}
    (hk : ∀ w ∈ blockDefs b, y ∈ ks' w → y ∈ ks w) (h : y ∈ blockDefs (augBlob ks' b)) : y ∈ blockDefs (augBlob ks b) := by
  rcases mem_blockDefs_aug_iff.mp h with h | h | h
  · exact mem_blockDefs_aug_iff.mpr (Or.inl h)
  · obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp h
    exact mem_blockDefs_aug_iff.mpr (Or.inr (Or.inl (List.mem_flatMap.mpr
      ⟨w, hw, hk w (List.mem_append_left _ hw) hy⟩)))
  · exact mem_blockDefs_aug_iff.mpr (Or.inr (Or.inr (defsOf_augOps_mono
      (fun w hw => hk w (mem_blockDefs.mpr (Or.inr hw))) h)))

/-- **An augmented block with other pseudo-definitions** that define `y` only where the first ones do
reads `y` first where it did. -/
theorem blockRF_aug_mono {ks ks' : Nat → List Nat} {b : Blob} {y : Nat}
    (hk : ∀ w ∈ blockDefs b, y ∈ ks' w → y ∈ ks w) (h : BlockRF (augBlob ks b) y) : BlockRF (augBlob ks' b) y := by
  obtain ⟨hp, h | ⟨hd, hf⟩⟩ := h
  · obtain ⟨hn, h⟩ := (opsRF_pdefs_iff _).mp h
    refine ⟨hp, Or.inl ((opsRF_pdefs_iff _).mpr ⟨fun hm => hn ?_,
      opsRF_augOps_mono _ (fun w hw => hk w (mem_blockDefs.mpr (Or.inr hw))) h⟩)⟩
    obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp hm
    exact List.mem_flatMap.mpr ⟨w, hw, hk w (List.mem_append_left _ hw) hy⟩
  · refine ⟨hp, Or.inr ⟨fun hm => hd ?_, hf⟩⟩
    have hm' : y ∈ blockDefs (augBlob ks' b) := mem_blockDefs_aug_iff.mpr (Or.inr (by
      simpa only [augBlob, defsOf_append, defsOf_pdefs, List.mem_append] using hm))
    have := blockDefs_aug_mono hk hm'
    rcases mem_blockDefs_aug_iff.mp this with h1 | h1 | h1
    · exact absurd h1 hp
    · simp only [augBlob, defsOf_append, defsOf_pdefs, List.mem_append]; exact Or.inl h1
    · simp only [augBlob, defsOf_append, defsOf_pdefs, List.mem_append]; exact Or.inr h1

/-- An augmented block reads first what the block reads first. -/
theorem blockRF_of_aug {ks : Nat → List Nat} {b : Blob} {y : Nat} (h : BlockRF (augBlob ks b) y) : BlockRF b y := by
  obtain ⟨hp, h | ⟨hd, hf⟩⟩ := h
  · exact ⟨hp, Or.inl (opsRF_of_augOps _ ((opsRF_pdefs_iff _).mp h).2)⟩
  · refine ⟨hp, Or.inr ⟨fun hm => hd ?_, hf⟩⟩
    simp only [augBlob, defsOf_append, defsOf_pdefs, List.mem_append]
    exact Or.inr ((mem_defsOf_augOps_iff _).mpr (Or.inl hm))

/-! ## Ops put in front of an augmented block -/

theorem augBlob_pre_body (ks : Nat → List Nat) (A : List Pole) (b : Blob) :
    (augBlob ks (pre A b)).body = (b.par.flatMap ks).map pdef ++ (augOps ks A ++ augOps ks b.body) := by
  simp only [augBlob, pre, augOps_append]

theorem mem_blockDefs_aug_pre {ks : Nat → List Nat} {A : List Pole} {b : Blob} {y : Nat} :
    y ∈ blockDefs (augBlob ks (pre A b)) ↔ y ∈ blockDefs (augBlob ks b) ∨ y ∈ defsOf (augOps ks A) := by
  simp only [mem_blockDefs_aug_iff, pre, augOps_append, defsOf_append, List.mem_append]
  exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h], fun h => by rcases h with (h | h | h) | h <;> simp [h]⟩

/-- **A register read first by an augmented block with ops in front** is read first by those ops, or not
defined by them and read first by the augmented block. -/
theorem blockRF_aug_pre_inv {ks : Nat → List Nat} {A : List Pole} {b : Blob} {y : Nat}
    (h : BlockRF (augBlob ks (pre A b)) y) : OpsRF A y ∨ (y ∉ defsOf (augOps ks A) ∧ BlockRF (augBlob ks b) y) := by
  obtain ⟨hp, h | ⟨hd, hf⟩⟩ := h
  · rw [augBlob_pre_body] at h
    obtain ⟨hn, h⟩ := (opsRF_pdefs_iff _).mp h
    rcases opsRF_append.mp h with h | ⟨hd, h⟩
    · exact Or.inl (opsRF_of_augOps _ h)
    · exact Or.inr ⟨hd, hp, Or.inl ((opsRF_pdefs_iff _).mpr ⟨hn, h⟩)⟩
  · rw [augBlob_pre_body, defsOf_append, defsOf_append, defsOf_pdefs] at hd
    simp only [List.mem_append, not_or] at hd
    refine Or.inr ⟨hd.2.1, hp, Or.inr ⟨?_, hf⟩⟩
    simp only [augBlob, defsOf_append, defsOf_pdefs, List.mem_append, not_or]
    exact ⟨hd.1, hd.2.2⟩

/-- The converse: ops in front that do not define `y` keep its first read. -/
theorem blockRF_aug_pre {ks : Nat → List Nat} {A : List Pole} {b : Blob} {y : Nat}
    (hA : y ∉ defsOf (augOps ks A)) (h : BlockRF (augBlob ks b) y) : BlockRF (augBlob ks (pre A b)) y := by
  obtain ⟨hp, h | ⟨hd, hf⟩⟩ := h
  · obtain ⟨hn, h⟩ := (opsRF_pdefs_iff _).mp h
    refine ⟨hp, Or.inl ?_⟩
    rw [augBlob_pre_body]
    exact (opsRF_pdefs_iff _).mpr ⟨hn, opsRF_append.mpr (Or.inr ⟨hA, h⟩)⟩
  · refine ⟨hp, Or.inr ⟨?_, hf⟩⟩
    simp only [augBlob, defsOf_append, defsOf_pdefs, List.mem_append, not_or] at hd
    rw [augBlob_pre_body, defsOf_append, defsOf_append, defsOf_pdefs]
    simp only [List.mem_append, not_or]
    exact ⟨hd.1, hA, hd.2⟩

/-! ## Ops after a body (track O51i: the virtual ops of a grown soft map) -/

theorem augBlob_post (ks : Nat → List Nat) (A : List Pole) (b : Blob) :
    augBlob ks (post A b) = post (augOps ks A) (augBlob ks b) := by
  simp [augBlob, post, augOps_append, List.append_assoc]

theorem mem_blockDefs_post {A : List Pole} {b : Blob} {y : Nat} :
    y ∈ blockDefs (post A b) ↔ y ∈ blockDefs b ∨ y ∈ defsOf A := by
  simp only [mem_blockDefs, post, defsOf_append, List.mem_append, or_assoc]

/-- **Other ops after a body, backwards** (track O51i): what the block with `A'` after its body reads first,
the block with `A` reads first, or `A'` reads it first where `A` does not (`D`); `A` defines no more. -/
theorem blockRF_post_back {A A' : List Pole} {b : Blob} {y : Nat} {D : Prop} (hr : OpsRF A' y → OpsRF A y ∨ D)
    (hd : y ∈ defsOf A → y ∈ defsOf A') (h : BlockRF (post A' b) y) : BlockRF (post A b) y ∨ D := by
  obtain ⟨hp, h⟩ := h
  change OpsRF (b.body ++ A') y ∨ (y ∉ defsOf (b.body ++ A') ∧ y ∈ finRegs b.fin) at h
  rw [opsRF_append, defsOf_append] at h
  have e : BlockRF (post A b) y ↔ y ∉ b.par ∧ ((OpsRF b.body y ∨ (y ∉ defsOf b.body ∧ OpsRF A y)) ∨
      (y ∉ defsOf b.body ++ defsOf A ∧ y ∈ finRegs b.fin)) := by
    show y ∉ b.par ∧ (OpsRF (b.body ++ A) y ∨ (y ∉ defsOf (b.body ++ A) ∧ y ∈ finRegs b.fin)) ↔ _
    rw [opsRF_append, defsOf_append]
  rw [e]
  rcases h with (h | ⟨hb, h⟩) | ⟨hn, hf⟩
  · exact Or.inl ⟨hp, Or.inl (Or.inl h)⟩
  · exact (hr h).imp (fun h => ⟨hp, Or.inl (Or.inr ⟨hb, h⟩)⟩) id
  · refine Or.inl ⟨hp, Or.inr ⟨fun hm => hn ?_, hf⟩⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (hd hm)

/-- **Other ops after a body, forwards** (track O51i): `A'` reads first what `A` does, and defines a register
the end reads only where `A` does. -/
theorem blockRF_post_fwd {A A' : List Pole} {b : Blob} {y : Nat} (h : BlockRF (post A b) y)
    (hr : OpsRF A y → OpsRF A' y) (hd : y ∉ defsOf A → y ∈ finRegs b.fin → y ∉ defsOf A') :
    BlockRF (post A' b) y := by
  obtain ⟨hp, h⟩ := h
  change OpsRF (b.body ++ A) y ∨ (y ∉ defsOf (b.body ++ A) ∧ y ∈ finRegs b.fin) at h
  refine ⟨hp, ?_⟩
  change OpsRF (b.body ++ A') y ∨ (y ∉ defsOf (b.body ++ A') ∧ y ∈ finRegs b.fin)
  rw [opsRF_append, defsOf_append] at h ⊢
  rcases h with (h | ⟨hb, h⟩) | ⟨hn, hf⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨hb, hr h⟩)
  · refine Or.inr ⟨fun hm => ?_, hf⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hn (List.mem_append_left _ hm)
    · exact hd (fun h' => hn (List.mem_append_right _ h')) hf hm

/-- A register live with the kills `K` is not killed where it is live. -/
theorem LiveK.notK {bl : Map Blob} {K : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K k r) : ¬ K k r := by
  cases h <;> assumption

/-! ## Liveness at old labels across ops put in front, both ways -/

/-- **Reach avoiding `A`** (track O51j): a path from `x` to `k`, possibly empty, none of whose labels (`x` and `k`
included) has `A`. -/
inductive RAv (bl : Map Blob) (A : Nat → Prop) : Nat → Nat → Prop
  | refl {x : Nat} : ¬ A x → RAv bl A x x
  | step {x k : Nat} {b : Blob} {j : Jmp} : HoonMap.get bl x = some b → j ∈ getJmps b.fin → ¬ A x →
      RAv bl A j.there k → RAv bl A x k

/-- **Reach (avoiding) reads the blocks' ends only**: blocks with ops after their bodies (`Post`) reach the
same labels. -/
theorem RAv.of_post {V : Nat → List Pole} {bl bl' : Map Blob} (hp : Post V bl bl') {A : Nat → Prop} {x k : Nat}
    (h : RAv bl' A x k) : RAv bl A x k := by
  induction h with
  | refl ha => exact RAv.refl ha
  | step hb hj ha _ ih =>
    rw [hp] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact RAv.step hb0 hj ha ih

theorem RFrom.of_post {V : Nat → List Pole} {bl bl' : Map Blob} (hp : Post V bl bl') {x k : Nat}
    (h : RFrom bl' x k) : RFrom bl x k := by
  induction h with
  | refl => exact RFrom.refl _
  | step hb hj _ ih =>
    rw [hp] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact RFrom.step hb0 hj ih

/-- **Forward** (track O51d; track O51i: the virtual ops may change): a register live at an old label
`x < bo` in the augmented blocks `bl'` (the blocks `bl0` with the virtual ops `Vn x` after the body and the
ops `F x` in front) with the kills `K'` is live in the augmented blocks `bl` (`bl0` with `Vo x` after the
body) with the kills `K`, and has the property `P` that every register a block of `bl` reads first or
defines has; or it is newly unkilled there (`N`: a soft ask moved its definition to the virtual ops of
every block that jumps there, `hN`).  Premises: the ops in front read first only what `K'` kills there
(`hrd`), `Vn` reads first what `Vo` does or what the ops in front define, and defines more (`hVr`, `hVd`),
the pseudo-definitions `ks` of a `P` register are among `ks'`, and `K` kills a `P` register only where `K'`
does, the augmented ops in front define it (track O51f: a step that moves a tree register into the ops in
front), or `N` holds.  Track O51j: the ops in front and the new virtual ops may also read first an EXEMPT
register (`E x z`, `+kern`'s proxy of the new tree's register at a walked label); then (third and fourth
alternatives) the walk from `x` meets a stop label `t` (`A t`, where it is live) or reaches an exempt read
avoiding the stop labels and the kills (`RAv`).  The old statement is the instance `E := False`. -/
theorem liveK_neu_fwd {bo : Nat} {bl0 bl bl' : Map Blob} {F Vo Vn : Nat → List Pole} {ks ks' : Nat → List Nat}
    {K K' N : Nat → Nat → Prop} {P : Nat → Prop} {E : Nat → Nat → Prop} {A : Nat → Prop} (hB0 : Post Vo bl0 bl)
    (hB : ∀ x, x < bo → HoonMap.get bl' x = (HoonMap.get bl0 x).map fun b => pre (F x) (post (Vn x) b))
    (hVr : ∀ x z, OpsRF (augOps ks' (Vn x)) z → OpsRF (augOps ks' (Vo x)) z ∨ z ∈ defsOf (F x) ∨ E x z)
    (hVd : ∀ x z, z ∈ defsOf (augOps ks' (Vo x)) → z ∈ defsOf (augOps ks' (Vn x)))
    (hj : ∀ x b j, HoonMap.get bl x = some b → j ∈ getJmps b.fin → j.there < bo)
    (hP : ∀ x b z, HoonMap.get bl x = some b → BlockRF b z ∨ z ∈ blockDefs b → P z)
    (hks : ∀ w z, P w → z ∈ ks w → z ∈ ks' w)
    (hK : ∀ x z, P z → K x z → K' x z ∨ z ∈ defsOf (augOps ks' (F x)) ∨ N x z)
    (hN : ∀ x z y b j, N x z → HoonMap.get bl' y = some b → j ∈ getJmps b.fin → j.there = x →
      z ∈ blockDefs (augBlob ks' b))
    (hrd : ∀ x z, OpsRF (F x) z → K' x z ∨ E x z) {x z : Nat}
    (h : LiveK (mapVals (augBlob ks') bl') K' x z) :
    x < bo → (LiveK (mapVals (augBlob ks) bl) K x z ∧ P z) ∨ N x z ∨
      (∃ t k, A t ∧ E k z ∧ RFrom bl' x t ∧ LiveK (mapVals (augBlob ks') bl') K' t z) ∨
      ∃ k, E k z ∧ RAv bl' (fun y => A y ∨ K' y z) x k := by
  -- an exempt read at the label itself: there, or the stop label `x`
  have exHere : ∀ {x r : Nat}, LiveK (mapVals (augBlob ks') bl') K' x r → E x r →
      (∃ t k, A t ∧ E k r ∧ RFrom bl' x t ∧ LiveK (mapVals (augBlob ks') bl') K' t r) ∨
        ∃ k, E k r ∧ RAv bl' (fun y => A y ∨ K' y r) x k := fun {x r} hl he => by
    by_cases ha : A x
    · exact Or.inl ⟨x, x, ha, he, RFrom.refl x, hl⟩
    · exact Or.inr ⟨x, he, RAv.refl fun h => h.elim ha hl.notK⟩
  induction h with
  | @here x b r hb hr hk =>
    intro hx
    have hL : LiveK (mapVals (augBlob ks') bl') K' x r := LiveK.here hb hr hk
    rw [get_mapVals, hB x hx] at hb
    cases hb0 : HoonMap.get bl0 x with
    | none => rw [hb0] at hb; cases hb
    | some b0 =>
      rw [hb0] at hb; cases hb
      have hbo : HoonMap.get bl x = some (post (Vo x) b0) := by rw [hB0 x, hb0]; rfl
      rcases blockRF_aug_pre_inv hr with hr | ⟨hnd, hr⟩
      · rcases hrd x r hr with e | e
        · exact absurd e hk
        · exact Or.inr (Or.inr (exHere hL e))
      · rw [augBlob_post] at hr
        rcases blockRF_post_back (hVr x r) (hVd x r) hr with hr | hr | hr
        · rw [← augBlob_post] at hr
          have hr1 := blockRF_aug_mono (ks := ks') (ks' := ks)
            (fun w hw hz => hks w r (hP x _ w hbo (Or.inr hw)) hz) hr
          have hPr : P r := hP x _ r hbo (Or.inl (blockRF_of_aug hr1))
          by_cases hKx : K x r
          · rcases hK x r hPr hKx with e | e | e
            · exact absurd e hk
            · exact absurd e hnd
            · exact Or.inr (Or.inl e)
          · exact Or.inl ⟨LiveK.here (by rw [get_mapVals, hbo]; rfl) hr1 hKx, hPr⟩
        · exact absurd ((mem_defsOf_augOps_iff _).mpr (Or.inl hr)) hnd
        · exact Or.inr (Or.inr (exHere hL hr))
  | @next x b j r hb hjm hl' hd hk ih =>
    intro hx
    have hL : LiveK (mapVals (augBlob ks') bl') K' x r := LiveK.next hb hjm hl' hd hk
    rw [get_mapVals, hB x hx] at hb
    cases hb0 : HoonMap.get bl0 x with
    | none => rw [hb0] at hb; cases hb
    | some b0 =>
      rw [hb0] at hb; cases hb
      have hbo : HoonMap.get bl x = some (post (Vo x) b0) := by rw [hB0 x, hb0]; rfl
      have hraw : HoonMap.get bl' x = some (pre (F x) (post (Vn x) b0)) := by rw [hB x hx, hb0]; rfl
      have hjr : j ∈ getJmps (pre (F x) (post (Vn x) b0)).fin := hjm
      have hjm' : j ∈ getJmps (post (Vo x) b0).fin := hjm
      rcases ih (hj x _ j hbo hjm') with ⟨hl, hPr⟩ | hn | ⟨t, k, ha, he, hrt, hlt⟩ | ⟨k, he, hav⟩
      · have hnd : r ∉ blockDefs (augBlob ks (post (Vo x) b0)) := fun hm => by
          have hm1 := blockDefs_aug_mono (ks := ks') (ks' := ks)
            (fun w hw hz => hks w r (hP x _ w hbo (Or.inr hw)) hz) hm
          rw [augBlob_post, mem_blockDefs_post] at hm1
          exact hd (mem_blockDefs_aug_pre.mpr (Or.inl (by
            rw [augBlob_post, mem_blockDefs_post]; exact hm1.imp_right (hVd x r))))
        by_cases hKx : K x r
        · rcases hK x r hPr hKx with e | e | e
          · exact absurd e hk
          · exact absurd (mem_blockDefs_aug_pre.mpr (Or.inr e)) hd
          · exact Or.inr (Or.inl e)
        · exact Or.inl ⟨LiveK.next (b := augBlob ks (post (Vo x) b0)) (by rw [get_mapVals, hbo]; rfl) hjm hl hnd hKx, hPr⟩
      · exact absurd (hN _ r x (pre (F x) (post (Vn x) b0)) j hn (by rw [hB x hx, hb0]; rfl) hjm rfl) hd
      · exact Or.inr (Or.inr (Or.inl ⟨t, k, ha, he, RFrom.step hraw hjr hrt, hlt⟩))
      · by_cases ha : A x
        · exact Or.inr (Or.inr (Or.inl ⟨x, k, ha, he, RFrom.refl x, hL⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨k, he, RAv.step hraw hjr (fun h => h.elim ha hk) hav⟩))

/-- **Backward** (track O51d; track O51i: the virtual ops may change): a register `z` live in the
augmented blocks `bl` (`bl0` with `Vo x` after the body) with the kills `K` is live in the augmented blocks
`bl'` (`bl0` with `Vn x` after the body and `F x` in front) with the kills `K'`, when the ops in front define
`z` (or a register whose pseudo-definitions hold `z`) only where `K` kills it (`hfr`), `Vn` reads first what
`Vo` does (`hVr`), where `Vn` defines `z` and `Vo` does not the end reads nothing of it and jumps only where
`K` kills it (`hVd`: a soft ask's register at the head, which hops to the key), the pseudo-definitions `ks'`
of a `P` register hold `z` only where `ks` do, and `K'` kills `z` only where `K` does. -/
theorem liveK_neu_back {bo : Nat} {bl0 bl bl' : Map Blob} {F Vo Vn : Nat → List Pole} {ks ks' : Nat → List Nat}
    {K K' : Nat → Nat → Prop} {P : Nat → Prop} (hB0 : Post Vo bl0 bl)
    (hB : ∀ x, x < bo → HoonMap.get bl' x = (HoonMap.get bl0 x).map fun b => pre (F x) (post (Vn x) b))
    (hl : ∀ x b, HoonMap.get bl x = some b → x < bo)
    (hP : ∀ x b w, HoonMap.get bl x = some b → w ∈ blockDefs b → P w) {z : Nat}
    (hVr : ∀ x, OpsRF (augOps ks' (Vo x)) z → OpsRF (augOps ks' (Vn x)) z)
    (hVd : ∀ x b, HoonMap.get bl0 x = some b → ¬ K x z → z ∈ defsOf (augOps ks' (Vn x)) →
      z ∉ defsOf (augOps ks' (Vo x)) → z ∉ finRegs b.fin ∧ ∀ j ∈ getJmps b.fin, K j.there z)
    (hks : ∀ w, P w → z ∈ ks' w → z ∈ ks w) (hK : ∀ x, K' x z → K x z)
    (hfr : ∀ x, ¬ K x z → z ∉ defsOf (augOps ks' (F x))) {x : Nat}
    (h : LiveK (mapVals (augBlob ks) bl) K x z) : LiveK (mapVals (augBlob ks') bl') K' x z := by
  induction h with
  | @here x b r hb hr hk =>
    rw [get_mapVals, hB0 x] at hb
    obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    have hbo : HoonMap.get bl x = some (post (Vo x) b0) := by rw [hB0 x, hb0]; rfl
    have hr1 := blockRF_aug_mono (fun w hw hz => hks w (hP x _ w hbo hw) hz) hr
    rw [augBlob_post] at hr1
    have hr2 := blockRF_post_fwd hr1 (hVr x) fun hn hf hm => (hVd x b0 hb0 hk hm hn).1 hf
    rw [← augBlob_post] at hr2
    exact LiveK.here (b := augBlob ks' (pre (F x) (post (Vn x) b0)))
      (by rw [get_mapVals, hB x (hl x _ hbo), hb0]; rfl) (blockRF_aug_pre (hfr x hk) hr2) fun e => hk (hK x e)
  | @next x b j r hb hjm hl0 hd hk ih =>
    rw [get_mapVals, hB0 x] at hb
    obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    have hbo : HoonMap.get bl x = some (post (Vo x) b0) := by rw [hB0 x, hb0]; rfl
    have hold : r ∈ blockDefs (augBlob ks' (post (Vo x) b0)) → False := fun hy => hd
      (blockDefs_aug_mono (fun w hw hz => hks w (hP x _ w hbo hw) hz) hy)
    refine LiveK.next (b := augBlob ks' (pre (F x) (post (Vn x) b0)))
      (by rw [get_mapVals, hB x (hl x _ hbo), hb0]; rfl) hjm (ih hVr hVd hks hK hfr) (fun hm => ?_) fun e => hk (hK x e)
    rcases mem_blockDefs_aug_pre.mp hm with hm | hm
    · rw [augBlob_post, mem_blockDefs_post] at hm
      rcases hm with hm | hm
      · exact hold (by rw [augBlob_post, mem_blockDefs_post]; exact Or.inl hm)
      · by_cases ho : r ∈ defsOf (augOps ks' (Vo x))
        · exact hold (by rw [augBlob_post, mem_blockDefs_post]; exact Or.inr ho)
        · exact hl0.notK ((hVd x b0 hb0 hk hm ho).2 j hjm)
    · exact hfr x hk hm

/-! ## The keys of `cond` across a neutral step -/

theorem unproxy_of_get {c c' : Map (Nat × List Nat)} {r : Nat} (h : HoonMap.get c' r = HoonMap.get c r) :
    unproxy c' r = unproxy c r := by
  simp only [unproxy, h]

/-- **The pseudo-definitions of an old register grow by fresh keys only** (track O51d): when every new
or changed key of `cond` is from `R` on and was no key, the keys with the original of a register `w < R`
are the old ones and fresh ones. -/
theorem keysTo_grow {c c' : Map (Nat × List Nat)} {R : Nat}
    (hk : ∀ r, HoonMap.get c' r ≠ HoonMap.get c r → R ≤ r ∧ HoonMap.get c r = Option.none) {w z : Nat}
    (hw : w < R) : (z ∈ keysTo c w → z ∈ keysTo c' w) ∧ (z ∈ keysTo c' w → z ∉ keysTo c w → R ≤ z) := by
  have hgw : HoonMap.get c' w = HoonMap.get c w := Classical.byContradiction fun e => absurd hw (Nat.not_lt.mpr (hk w e).1)
  have huw := unproxy_of_get hgw
  refine ⟨fun h => ?_, fun h hn => ?_⟩
  · obtain ⟨hz, he⟩ := List.mem_filter.mp h
    have hs := (HoonMapKeys.mem_keys c z).mp hz
    have hgz : HoonMap.get c' z = HoonMap.get c z := Classical.byContradiction fun e => by
      rw [(hk z e).2] at hs; cases hs
    refine List.mem_filter.mpr ⟨(HoonMapKeys.mem_keys c' z).mpr (by rw [hgz]; exact hs), ?_⟩
    rw [unproxy_of_get hgz, huw]; exact he
  · refine Classical.byContradiction fun hz => hn ?_
    have hgz : HoonMap.get c' z = HoonMap.get c z := Classical.byContradiction fun e => hz (hk z e).1
    obtain ⟨hz', he⟩ := List.mem_filter.mp h
    refine List.mem_filter.mpr ⟨(HoonMapKeys.mem_keys c z).mpr (by rw [← hgz]; exact (HoonMapKeys.mem_keys c' z).mp hz'), ?_⟩
    rw [← unproxy_of_get hgz, ← huw]; exact he

#check @liveK_neu_fwd
#check @liveK_neu_back
#check @unproxy_of_get
#check @keysTo_grow

/-! ## The soft regions across new blocks -/

/-- A soft region starting below `bo` stays below `bo` when every jump does. -/
theorem softReg_lt {bl : Map Blob} {bo o las : Nat}
    (hj : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo) (ho : o < bo) {x : Nat}
    (h : SoftReg bl o las x) : x < bo := by
  induction h with
  | key _ => exact ho
  | step _ hb hjm _ _ => exact hj _ _ _ hb hjm

/-- **A soft region starting below `bo` is the same** in blocks that keep every block below `bo` up to
its body (`SameAt`), when the old blocks and jumps are below `bo`. -/
theorem softReg_sameAt {bo : Nat} {bl bl' : Map Blob} (hs : ∀ k, k < bo → SameAt k bl bl')
    (hl : ∀ k b, HoonMap.get bl k = some b → k < bo)
    (hj : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo) {o las x : Nat} (ho : o < bo) :
    SoftReg bl' o las x ↔ SoftReg bl o las x := by
  constructor
  · intro h
    induction h with
    | key hn => exact SoftReg.key hn
    | @step k b' j h hb' hjm hn ih =>
      obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs k (softReg_lt hj ho ih)) hb'
      exact SoftReg.step ih hb0 (by rw [← hf]; exact hjm) hn
  · intro h
    induction h with
    | key hn => exact SoftReg.key hn
    | @step k b j h hb hjm hn ih =>
      obtain ⟨b', hb', -, hf⟩ := (hs k (hl k b hb)).1 b hb
      exact SoftReg.step ih hb' (by rw [hf]; exact hjm) hn

/-- **The structural facts of a soft entry across new blocks** (track O51d): the blocks below `bo` keep
their ends (`SameAt`), the old blocks and jumps are below `bo`, the key is, and every jump of a block
from `bo` on targets no label of the region, not `last`, not `plain`. -/
theorem SoftSese.grow {bo : Nat} {bl bl' : Map Blob} {e o : Nat} {c : SoftCall} (h : SoftSese bl e o c)
    (hs : ∀ k, k < bo → SameAt k bl bl') (hl : ∀ k b, HoonMap.get bl k = some b → k < bo)
    (hj : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo) (ho : o < bo)
    (hn : ∀ k b j, bo ≤ k → HoonMap.get bl' k = some b → j ∈ getJmps b.fin →
      ¬ SoftReg bl o c.last j.there ∧ j.there ≠ c.last ∧ j.there ≠ c.plain) : SoftSese bl' e o c := by
  have hR : ∀ x, SoftReg bl' o c.last x ↔ SoftReg bl o c.last x := fun x => softReg_sameAt hs hl hj ho
  obtain ⟨⟨b, j, hb, ef, ej⟩, ⟨d1, d2⟩, ⟨n1, n2, n3⟩, hi, hpl⟩ := h
  refine ⟨?_, ⟨d1, fun r => d2 ((hR _).mp r)⟩, ⟨fun r => n1 ((hR _).mp r), n2, n3⟩, fun k b' j' hb' hj' r => ?_,
    fun k b' j' hb' hj' r => ?_⟩
  · obtain ⟨b', hb', -, hf⟩ := (hs _ (hl _ _ hb)).1 b hb
    exact ⟨b', j, hb', by rw [hf, ef], ej⟩
  · by_cases hk : k < bo
    · obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs k hk) hb'
      rcases hi k b0 j' hb0 (by rw [← hf]; exact hj') (r.imp_left (hR _).mp) with r' | r'
      · exact Or.inl ((hR _).mpr r')
      · exact Or.inr r'
    · obtain ⟨n1', n2', -⟩ := hn k b' j' (Nat.not_lt.mp hk) hb' hj'
      rcases r with r | r
      · exact absurd ((hR _).mp r) n1'
      · exact absurd r n2'
  · by_cases hk : k < bo
    · obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs k hk) hb'
      exact hpl k b0 j' hb0 (by rw [← hf]; exact hj') r
    · exact absurd r (hn k b' j' (Nat.not_lt.mp hk) hb' hj').2.2

/-! ## The soft map grown by req pairs (track O51i) -/

/-- **The soft map grows by req pairs** (track O51i; `+soft-ask` at the soft nodes of a walk): every entry
keeps its fields but gets the pairs `X k` in front of its `req`; pairs only at keys (`key`); the source of
each pair defined by the ops `F` in front of the entry's head (`src`: `+crash-need`'s `imm` into a fresh
register), or (track O51k) an EXEMPT source `E k` at the key (`+kern`'s proxy of the new tree's register; the
pair is read at the entry's head, which `CandC` covers).  A step that keeps the soft map is the instance
`X := noAsk` (`ReqGrow.refl`); the old statement is `E := False` (the default). -/
structure ReqGrow (X : Nat → List (Nat × Need)) (F : Nat → List Pole) (sf sf' : Map SoftCall)
    (E : Nat → Nat → Prop := fun _ _ => False) : Prop where
  grow : ∀ k, HoonMap.get sf' k = (HoonMap.get sf k).map fun c => { c with req := X k ++ c.req }
  key : ∀ k p, p ∈ X k → (HoonMap.get sf k).isSome
  src : ∀ k c p, HoonMap.get sf k = some c → p ∈ X k → p.1 ∈ defsOf (F c.head) ∨ E k p.1

/-- No req pair anywhere. -/
abbrev noAsk : Nat → List (Nat × Need) := fun _ => []

theorem ReqGrow.refl (F : Nat → List Pole) (sf : Map SoftCall) {E : Nat → Nat → Prop} : ReqGrow noAsk F sf sf E where
  grow k := by cases HoonMap.get sf k <;> rfl
  key _ _ h := absurd h List.not_mem_nil
  src _ _ _ _ h := absurd h List.not_mem_nil

/-- `ReqGrow` at a larger exempt set. -/
theorem ReqGrow.mono {X : Nat → List (Nat × Need)} {F : Nat → List Pole} {sf sf' : Map SoftCall}
    {E E' : Nat → Nat → Prop} (h : ReqGrow X F sf sf' E) (hE : ∀ k c p, HoonMap.get sf k = some c → p ∈ X k → E k p.1 →
      p.1 ∈ defsOf (F c.head) ∨ E' k p.1) : ReqGrow X F sf sf' E' where
  grow := h.grow
  key := h.key
  src k c p hc hp := (h.src k c p hc hp).elim Or.inl (hE k c p hc hp)

theorem ReqGrow.seq {X1 X2 : Nat → List (Nat × Need)} {F1 F2 : Nat → List Pole} {sf sf1 sf2 : Map SoftCall}
    {E : Nat → Nat → Prop} (h1 : ReqGrow X1 F1 sf sf1 E) (h2 : ReqGrow X2 F2 sf1 sf2 E) :
    ReqGrow (fun k => X2 k ++ X1 k) (fun k => F2 k ++ F1 k) sf sf2 E where
  grow k := by
    rw [h2.grow k, h1.grow k]
    cases HoonMap.get sf k <;> simp [List.append_assoc]
  key k p hp := by
    rcases List.mem_append.mp hp with hp | hp
    · have := h2.key k p hp
      rw [h1.grow k] at this
      simpa using this
    · exact h1.key k p hp
  src k c p hc hp := by
    rw [defsOf_append]
    rcases List.mem_append.mp hp with hp | hp
    · exact (h2.src k { c with req := X1 k ++ c.req } p (by rw [h1.grow k, hc]; rfl) hp).imp_left
        (List.mem_append_left _)
    · exact (h1.src k c p hc hp).imp_left (List.mem_append_right _)

/-- The virtual parameters of a grown soft map: the old ones, and the new pairs' at their entries' heads. -/
theorem softV_grow {X : Nat → List (Nat × Need)} {F : Nat → List Pole} {sf sf' : Map SoftCall}
    {Ex : Nat → Nat → Prop} (A : ReqGrow X F sf sf' Ex) {z q : Nat} (h : q ∈ softV sf' z) :
    q ∈ softV sf z ∨ ∃ k c, HoonMap.get sf k = some c ∧ c.head = z ∧ ∃ p ∈ X k, NMem p.2 q := by
  obtain ⟨k, c', hk, hz, p, hp, hq⟩ := softV_mem.mp h
  rw [A.grow k] at hk
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inr ⟨k, c, hc, hz, p, hp, (mem_flatten _ _).mp hq⟩
  · exact Or.inl (softV_mem.mpr ⟨k, c, hc, hz, p, hp, hq⟩)

theorem mem_softCalls_grow [MapKeys Map] {X : Nat → List (Nat × Need)} {F : Nat → List Pole} {sf sf' : Map SoftCall}
    {Ex : Nat → Nat → Prop} (A : ReqGrow X F sf sf' Ex) {c' : SoftCall} :
    c' ∈ (softCalls sf').map Prod.snd ↔ ∃ k c, HoonMap.get sf k = some c ∧ c' = { c with req := X k ++ c.req } := by
  rw [mem_softCalls_map]
  constructor
  · rintro ⟨k, hk⟩
    rw [A.grow k] at hk
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨k, c, hc, rfl⟩
  · rintro ⟨k, c, hc, rfl⟩
    exact ⟨k, by rw [A.grow k, hc]; rfl⟩

/-- **The virtual ops of a grown soft map read first** the old sources, or a new pair's source at its
entry's head. -/
theorem opsRF_vOpsL_grow [MapKeys Map] {X : Nat → List (Nat × Need)} {F : Nat → List Pole} {sf sf' : Map SoftCall}
    {Ex : Nat → Nat → Prop} (A : ReqGrow X F sf sf' Ex) {x z : Nat} (h : OpsRF (vOpsL id ((softCalls sf').map Prod.snd) x) z) :
    OpsRF (vOpsL id ((softCalls sf).map Prod.snd) x) z ∨
      ∃ k c p, HoonMap.get sf k = some c ∧ c.head = x ∧ p ∈ X k ∧ z = p.1 := by
  obtain ⟨c', hc', hx, p, hp, rfl⟩ := opsRF_vOpsL.mp h
  obtain ⟨k, c, hc, rfl⟩ := (mem_softCalls_grow A).mp hc'
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inr ⟨k, c, p, hc, hx, hp, rfl⟩
  · exact Or.inl (opsRF_vOpsL.mpr ⟨c, mem_softCalls_map.mpr ⟨k, hc⟩, hx, p, hp, rfl⟩)

theorem opsRF_vOpsL_grow_old [MapKeys Map] {X : Nat → List (Nat × Need)} {F : Nat → List Pole} {sf sf' : Map SoftCall}
    {Ex : Nat → Nat → Prop} (A : ReqGrow X F sf sf' Ex) {x z : Nat} (h : OpsRF (vOpsL id ((softCalls sf).map Prod.snd) x) z) :
    OpsRF (vOpsL id ((softCalls sf').map Prod.snd) x) z := by
  obtain ⟨c, hc, hx, p, hp, rfl⟩ := opsRF_vOpsL.mp h
  obtain ⟨k, hk⟩ := mem_softCalls_map.mp hc
  exact opsRF_vOpsL.mpr ⟨_, (mem_softCalls_grow A).mpr ⟨k, c, hk, rfl⟩, hx, p, List.mem_append_right _ hp, rfl⟩

/-- **The virtual ops of a grown soft map define** the old req registers and the new pairs' at their
entries' heads. -/
theorem defsOf_vOpsL_grow [MapKeys Map] {X : Nat → List (Nat × Need)} {F : Nat → List Pole} {sf sf' : Map SoftCall}
    {Ex : Nat → Nat → Prop} (A : ReqGrow X F sf sf' Ex) {x z : Nat} :
    z ∈ defsOf (vOpsL id ((softCalls sf').map Prod.snd) x) ↔ z ∈ defsOf (vOpsL id ((softCalls sf).map Prod.snd) x) ∨
      ∃ k c p, HoonMap.get sf k = some c ∧ c.head = x ∧ p ∈ X k ∧ NMem p.2 z := by
  constructor
  · intro h
    obtain ⟨c', hc', hx, p, hp, y, hy, e⟩ := mem_defsOf_vOpsL.mp h
    obtain ⟨k, c, hc, rfl⟩ := (mem_softCalls_grow A).mp hc'
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inr ⟨k, c, p, hc, hx, hp, by rw [e]; exact (mem_flatten _ _).mp hy⟩
    · exact Or.inl (mem_defsOf_vOpsL.mpr ⟨c, mem_softCalls_map.mpr ⟨k, hc⟩, hx, p, hp, y, hy, e⟩)
  · rintro (h | ⟨k, c, p, hc, hx, hp, hy⟩)
    · obtain ⟨c, hc, hx, p, hp, y, hy, e⟩ := mem_defsOf_vOpsL.mp h
      obtain ⟨k, hk⟩ := mem_softCalls_map.mp hc
      exact mem_defsOf_vOpsL.mpr ⟨_, (mem_softCalls_grow A).mpr ⟨k, c, hk, rfl⟩, hx, p, List.mem_append_right _ hp,
        y, hy, e⟩
    · exact mem_defsOf_vOpsL.mpr ⟨_, (mem_softCalls_grow A).mpr ⟨k, c, hc, rfl⟩, hx, p, List.mem_append_left _ hp,
        z, (mem_flatten _ _).mpr hy, rfl⟩

theorem augOps_nodef {ks : Nat → List Nat} : ∀ A : List Pole, (∀ op ∈ A, aliasDst op = Option.none) → augOps ks A = A
  | [], _ => rfl
  | op :: A, h => by
    rw [augOps_cons, h op List.mem_cons_self, augOps_nodef A fun o ho => h o (List.mem_cons_of_mem _ ho)]
    rfl

/-- The augmented virtual ops read first what the virtual ops do (their `%cel`s come before every
definition). -/
theorem opsRF_aug_vOpsL {ks : Nat → List Nat} {u : Nat → Nat} {cs : List SoftCall} {k z : Nat} :
    OpsRF (augOps ks (vOpsL u cs k)) z ↔ OpsRF (vOpsL u cs k) z := by
  refine ⟨opsRF_of_augOps _, fun h => ?_⟩
  unfold vOpsL at h ⊢
  rw [augOps_append, augOps_nodef _ (vCels_nodef _ _), opsRF_append]
  rw [opsRF_append] at h
  rcases h with h | ⟨-, h⟩
  · exact Or.inl h
  · exact absurd h (not_opsRF_vImms _ _ _)

/-- A proxy key is among the pseudo-definitions of its original. -/
theorem mem_keysTo_of {c : Map (Nat × List Nat)} {z w : Nat} (hz : unproxy c z = unproxy c w)
    (hne : unproxy c z ≠ z) : z ∈ keysTo c w := by
  refine List.mem_filter.mpr ⟨(HoonMapKeys.mem_keys c z).mpr ?_, by rw [hz]; exact beq_self_eq_true _⟩
  cases h : HoonMap.get c z with
  | none => exact absurd (unproxy_none h) hne
  | some _ => rfl

/-- **A register with the original `q`** is defined by augmented ops that define `q`, when `q` is its own
original. -/
theorem mem_defsOf_aug_orig {c : Map (Nat × List Nat)} {A : List Pole} {z q : Nat} (hq : q ∈ defsOf A)
    (hz : unproxy c z = q) (hqq : unproxy c q = q) : z ∈ defsOf (augOps (keysTo c) A) := by
  refine (mem_defsOf_augOps_iff A).mpr ?_
  by_cases e : z = q
  · subst e; exact Or.inl hq
  · exact Or.inr ⟨q, hq, mem_keysTo_of (by rw [hz, hqq]) (by rw [hz]; exact Ne.symm e)⟩

/-! ## The neutral step -/

/-- **The facts of the state that `DFG`'s steps read and `DFG` does not carry** (track O51d): `LabLt` and
`JmpLt` and no drop (`RG`), the stack's targets below `bo` (`DI.fit`, `DI.el`), the trees' and req
registers below `re` and at labels below `bo` (`DI.vlt`, `DI.vbo`): `dfSide_of_DI`.  OPEN state facts: the soft labels (key, `last`, `plain`) below `bo`
(`soft`); every register a virtual block reads first or defines below `re` (`ment`); every original of
`cond` below `re` (`cond`); track O51i: every soft entry's head hops to its key passing nothing (`head`;
`+soft-bond` emits it so, and blocks keep their ends; EXECUTED at the 91 `+mede` calls with a soft node of
the registered compiles, scratch `track-o51/i1.lean`; `SoftSese.head` has the target, not the arguments). -/
structure DFSide {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  drop : s.g.drop = false
  lab : LabLt s.g
  jmp : JmpLt s.g
  tgt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < s.g.bo
  vlt : ∀ z q, q ∈ softV s.soft z ∨ q ∈ elsV Gs z → q < s.g.re
  vbo : ∀ z q, s.g.bo ≤ z → q ∉ softV s.soft z ∧ q ∉ elsV Gs z
  soft : ∀ o c, HoonMap.get s.soft o = some c → o < s.g.bo ∧ c.last < s.g.bo ∧ c.plain < s.g.bo
  ment : ∀ x b z, HoonMap.get s.g.blocks x = some b →
    BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) z ∨
      z ∈ blockDefs (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) → z < s.g.re
  cond : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w < s.g.re
  head : ∀ o c, HoonMap.get s.soft o = some c → ∃ b, HoonMap.get s.g.blocks c.head = some b ∧
    b.fin = Termin.hop (jmp0 o)

/-- **The block after every soft key is `+soft-bond`'s third hop** (track O51j): a hop to the key passing
nothing.  With `HeadNext` (every entry's head is the hop after its key, carried by the calculus at `Nw = true`)
it is `DFSide.head` (`head_of_headHop`).  `+soft-bond` emits it so (`headHop_softBond`); a step keeps it
when it keeps the block after every soft key (`HeadHop.keep`). -/
def HeadHop (bl : Map Blob) (sf : Map SoftCall) : Prop :=
  ∀ k c, HoonMap.get sf k = some c → ∃ b, HoonMap.get bl (k + 1) = some b ∧ b.fin = Termin.hop (jmp0 k)

theorem head_of_headHop {bl : Map Blob} {sf : Map SoftCall} (hN : HeadNext sf) (h : HeadHop bl sf) :
    ∀ o c, HoonMap.get sf o = some c → ∃ b, HoonMap.get bl c.head = some b ∧ b.fin = Termin.hop (jmp0 o) :=
  fun o c hc => by rw [hN o c hc]; exact h o c hc

/-- **`HeadHop` is kept** where the block after every soft key keeps its end and the soft map keeps its keys
(`sf'` within `sf` by key). -/
theorem HeadHop.keep {bl bl' : Map Blob} {sf sf' : Map SoftCall} (h : HeadHop bl sf)
    (hk : ∀ k c', HoonMap.get sf' k = some c' → ∃ c, HoonMap.get sf k = some c)
    (hb : ∀ k c, HoonMap.get sf k = some c → ∀ b, HoonMap.get bl (k + 1) = some b →
      ∃ b', HoonMap.get bl' (k + 1) = some b' ∧ b'.fin = b.fin) : HeadHop bl' sf' := fun k c' hc' => by
  obtain ⟨c, hc⟩ := hk k c' hc'
  obtain ⟨b, hb1, hf⟩ := h k c hc
  obtain ⟨b', hb', hf'⟩ := hb k c hc b hb1
  exact ⟨b', hb', hf'.trans hf⟩

/-- **`+soft-bond` leaves `HeadHop`** (track O51j) when every key but its target had it, every block is below
`bo` (`LabLt`) and the state does not drop: its third hop `h = o + 1` hops to the moved entry's key `o`, and
the three new blocks are at fresh labels. -/
theorem headHop_softBond {nex : NextL S} {region : List Nat} {s : GenSf Map} {x : NextL S} {s' : GenSf Map}
    (e : Comp.softBond nex region s = some (x, s')) (hd : s.g.drop = false) (hl : LabLt s.g)
    (hB : ∀ k c, k ≠ nex.th.there → HoonMap.get s.soft k = some c →
      ∃ b, HoonMap.get s.g.blocks (k + 1) = some b ∧ b.fin = Termin.hop (jmp0 k)) :
    HeadHop s'.g.blocks s'.soft := by
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := sbind_some e
  obtain ⟨o, s2, e2, e⟩ := sbind_some e
  obtain ⟨h, s3, e3, e⟩ := sbind_some e
  obtain ⟨u, s4, e4, e⟩ := sbind_some e
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨g2, f2, rfl⟩ := liftS_some e2
  obtain ⟨g3, f3, rfl⟩ := liftS_some e3
  obtain ⟨g4, f4, rfl⟩ := liftS_some e4
  dsimp only at f2 f3 f4 hc
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := emit_lab f1
  obtain ⟨rfl, rfl⟩ := emit_lab f2
  obtain ⟨rfl, rfl⟩ := emit_lab f3
  obtain ⟨hb4, -, -, -⟩ := setTag_eq f4
  intro k c0 hc0
  dsimp only at hc0 ⊢
  rw [hb4]
  by_cases hko : k = (s.g.emitted ⟨[], [], Termin.hop nex.th⟩).bo
  · subst hko
    refine ⟨_, emitted_get_self _ _ (by simp only [emitted_drop]; exact hd), rfl⟩
  · rw [HoonMap.get_put, if_neg hko, HoonMap.get_del] at hc0
    split at hc0
    · cases hc0
    · rename_i hne
      obtain ⟨b, hb, hf⟩ := hB k c0 (fun h' => hne (by first | exact h' | exact h'.symm)) hc0
      have hlt := hl _ _ hb
      refine ⟨b, ?_, hf⟩
      rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_ne _ _ (by simp only [emitted_bo]; omega),
        emitted_get_ne _ _ (by omega)]
      exact hb

/-- **`DFSide` from `DI`** and the open state facts; track O51j: `head` from `HeadNext` and `HeadHop`. -/
theorem dfSide_of_DI {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DI Gs s)
    (hsoft : ∀ o c, HoonMap.get s.soft o = some c → o < s.g.bo ∧ c.last < s.g.bo ∧ c.plain < s.g.bo)
    (hment : ∀ x b z, HoonMap.get s.g.blocks x = some b →
      BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) z ∨
        z ∈ blockDefs (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) → z < s.g.re)
    (hcond : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w < s.g.re)
    (hN : HeadNext s.soft) (hhop : HeadHop s.g.blocks s.soft) : DFSide Gs s where
  drop := D.rg.drop
  lab := D.rg.lab
  jmp := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  tgt := fun e he t ht => by
    obtain ⟨G, R, γ⟩ := e
    cases G with
    | next laz th =>
      simp only [gTgts, List.mem_singleton] at ht; subst ht
      exact (D.fit _ he laz th rfl).2.1
    | pick y n =>
      simp only [gTgts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      obtain ⟨hy, hn⟩ := (D.el _ he).1 y n rfl
      rcases ht with rfl | rfl
      · exact hy.2.1
      · exact hn.2.1
    | done => simp [gTgts] at ht
  vlt := D.vlt
  vbo := D.vbo
  soft := hsoft
  ment := hment
  cond := hcond
  head := head_of_headHop hN hhop

/-- **A register the state does not touch** (track O51t): no key, the original of no key, read first by no
virtual block.  `tail`'s registers, allocated by `+re` just before the block that uses them, are such (below
`re`, so not fresh). -/
def Untouched (s : GenSf Map) (d : Nat) : Prop :=
  HoonMap.get s.g.cond d = Option.none ∧ (∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w ≠ d) ∧
    ∀ x b, HoonMap.get s.g.blocks x = some b → ¬ BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) d

/-- **A label outside every soft region and no soft key** (track O51t): where a new block may jump besides the
stack's targets (`TailJ`'s `LabNil` labels: `doneBlocks`', `+forl`'s, the bomb block). -/
def OutL (s : GenSf Map) (t : Nat) : Prop :=
  HoonMap.get s.soft t = Option.none ∧ ∀ o c, HoonMap.get s.soft o = some c →
    ¬ SoftReg s.g.blocks o c.last t ∧ t ≠ c.last ∧ t ≠ c.plain

/-- A live register is read first by a block reached from the label. -/
theorem LiveK.reads {bl : Map Blob} {K : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K k r) :
    ∃ x b, RFrom bl k x ∧ HoonMap.get bl x = some b ∧ BlockRF b r := by
  induction h with
  | here hb hr _ => exact ⟨_, _, RFrom.refl _, hb, hr⟩
  | next hb hj _ _ _ ih =>
    obtain ⟨x, b, hx, hb', hr⟩ := ih
    exact ⟨x, b, RFrom.step hb hj hx, hb', hr⟩

/-- **Liveness from a label reads only the blocks it reaches** (track O51t). -/
theorem LiveK.of_agree {bl bl' : Map Blob} {K : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K k r)
    (ha : ∀ x, RFrom bl k x → HoonMap.get bl' x = HoonMap.get bl x) : LiveK bl' K k r := by
  revert ha
  induction h with
  | here hb hr hk => intro ha; exact LiveK.here (by rw [ha _ (RFrom.refl _), hb]) hr hk
  | next hb hj _ hd hk ih =>
    intro ha
    exact LiveK.next (by rw [ha _ (RFrom.refl _), hb]) hj (ih fun x hx => ha x (RFrom.step hb hj hx)) hd hk

/-- **No live register has an untouched original** (track O51t): a register live in the augmented virtual
blocks, read first at a label whose block is an old one (`hold`), is not `d`, and it is no key whose original
is `d`. -/
theorem Untouched.ne_live {s : GenSf Map} {d : Nat} (hU : Untouched s d) {bl bl' : Map Blob}
    (hp : Post (vOpsL id ((softCalls s.soft).map Prod.snd)) bl bl') {ks : Nat → List Nat} {K : Nat → Nat → Prop}
    {t z : Nat} (hl : LiveK (mapVals (augBlob ks) bl') K t z)
    (hold : ∀ x b, RFrom (mapVals (augBlob ks) bl') t x → HoonMap.get bl x = some b →
      HoonMap.get s.g.blocks x = some b) :
    unproxy s.g.cond z ≠ d := by
  obtain ⟨x, b, hx, hb, hr⟩ := hl.reads
  rw [get_mapVals, hp x] at hb
  obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
  have hr' := blockRF_of_aug hr
  intro he
  cases hc : HoonMap.get s.g.cond z with
  | none => rw [unproxy_none hc] at he; subst he; exact hU.2.2 x b0 (hold x b0 hx hb0) hr'
  | some p =>
    have : unproxy s.g.cond z = p.1 := by simp [unproxy, hc]
    exact hU.2.1 z p.1 p.2 hc (this ▸ he)

/-- **The facts (N1)-(N5) of a neutral step** from `g` to `g'` (track O51c section 7.2, as `DFG` reads
them; PREMISES until the calculus adds them to `NC`), at the stack's tree registers `V` (per label) and
targets `T`, with the ops `F k` put in front of the block at every old label `k`:
* (N1) `body`: every label below the old `bo` keeps its block (or its lack of one) up to `F k` in front;
* (N2) `newDef`: every definition of a block from the old `bo` on is fresh (`re ≤ d < re'`) and no key of
  the new `cond`; `frontDef`: every definition of `F k` is fresh or a tree register at `k` (the walked
  need: `+collapse-gate`'s `mov`, `+kern`'s `kernNeed`, `+copy`'s moves), and its own original in the new
  `cond` (track O51g: was "no key"; a tree register has it by `DFSt.unp`);
* (N3) `key`: every new or changed key of `cond` is fresh and was no key (old keys keep their values);
* (N4) `read`: every register `F k` reads first is killed at `k` after the step (its original a register of
  the new stack's tree there, `V'`: the walk's node clause covers the fresh proxy keys and sources `F k`
  reads; track O51f: `V'` is `V` at a step that keeps the stack);
* (N5) `jmp`: every jump of a block from the old `bo` on targets a label from the old `bo` on or a target
  of the stack (with `FreshNJ` and `JmpLt`, no old label reaches a new block).
Track O51j: (N4) may also be an EXEMPT read `E k z` (`+kern`'s proxy at a walked label `k`, whose original the
new tree kills only at the kerf's hop); `dfG_neutral` then asks `CandC`.  The old statement is `E := False`. -/
structure DFNeu (V V' : Nat → List Nat) (T : Nat → Prop) (F : Nat → List Pole) (g g' : Comp.Gen Map)
    (E : Nat → Nat → Prop) : Prop where
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  body : ∀ k, k < g.bo → HoonMap.get g'.blocks k = (HoonMap.get g.blocks k).map (pre (F k))
  newDef : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ d ∈ blockDefs b,
    g.re ≤ d ∧ d < g'.re ∧ HoonMap.get g'.cond d = Option.none
  frontDef : ∀ k d, d ∈ defsOf (F k) → ((g.re ≤ d ∧ d < g'.re) ∨ d ∈ V k) ∧ unproxy g'.cond d = d
  key : ∀ r, HoonMap.get g'.cond r ≠ HoonMap.get g.cond r →
    g.re ≤ r ∧ r < g'.re ∧ HoonMap.get g.cond r = Option.none
  read : ∀ k z, OpsRF (F k) z → unproxy g'.cond z ∈ V' k ∨ E k z
  jmp : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ j ∈ getJmps b.fin, g.bo ≤ j.there ∨ T j.there

/-- A register defined in the blocks has its original defined modulo `unproxy`. -/
theorem defd_unpM_of {g : Comp.Gen Map} {y : Nat} (h : Defd g.blocks y) : Defd (unpM g) (unproxy g.cond y) := by
  obtain ⟨o, b, hb, hm⟩ := defd_iff.mp h
  exact defd_iff.mpr ⟨o, renBlob (unproxy g.cond) b, by rw [unpM, get_mapVals, hb]; rfl,
    by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hm⟩

/-- **An orphan** (track CU2: the notion of `DFOrph`'s first alternative, taken out of `OrphA` so that `CondFam`
reads the same one, `Ska/CondFam.lean`): a register below `re` that no block of `bl` defines, of no tree of the
stack `Gs` and in none of the lists `W` (the req needs' registers).  `OrphA` is the instance at the blocks modulo
`unproxy` and the original of `z`; `CondWhy`'s third reason is the instance at the blocks themselves and the req
potential. -/
abbrev Orph {Γ : Type} (Gs : List (GEl S Γ)) (bl : Map Blob) (re : Nat) (W : Nat → List Nat) (u : Nat) : Prop :=
  u < re ∧ ¬ Defd bl u ∧ ∀ x, u ∉ elsV Gs x ∧ u ∉ W x

/-- **A register whose original is an orphan** (track O51l): `DFOrph`'s first alternative at `z`: the original
below `re`, undefined modulo `unproxy`, of no tree of the stack and of no req need.  Track CU2: `Orph` at the blocks
modulo `unproxy` and the soft map's req needs (the same proposition, unfolded as before). -/
def OrphA {Γ : Type} (Gs : List (GEl S Γ)) (g : Comp.Gen Map) (sf : Map SoftCall) (z : Nat) : Prop :=
  Orph Gs (unpM g) g.re (softV sf) (unproxy g.cond z)

/-- **A held register is an orphan** (track DF4): `DFG.hold`'s clause is `OrphA` at a register that is its own
original. -/
theorem orphA_of_holdAt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {z : Nat} (h : HoldAt Gs s z) :
    OrphA Gs s.g s.soft z := by
  unfold OrphA
  rw [h.2.1]
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- **An exempt read at a label or at the head of a soft key with one** (track O51k): a req pair asked at the
key `k` is read at the head of `k`'s entry. -/
def HeadC (sf : Map SoftCall) (E : Nat → Nat → Prop) (k z : Nat) : Prop :=
  E k z ∨ ∃ k' c, HoonMap.get sf k' = some c ∧ c.head = k ∧ E k' z

/-- **Candidate C** (track O51j; C9s's reach fact as `DFG` reads it; KIND: run fact; EXECUTED, scratch
`track-o51/j2.lean` (`candL`): 646 of 646 walked `+kerf` / `+lazy-shut` / `+collapse-lazy-atom` calls of the
registered compiles and the 396 witnesses of `MeanForkCheck`, the exempt labels being the walked labels other
than the walk's root and the heads of the soft ones): from no ENTRY of the stack `Gs` is an exempt read `E k z`
reached by a path that avoids the targets of the stack that are no entry (the join of a pending `+fork`
element, reached from the sibling kid's target) and the labels where the stack's trees kill `z` (the kerf's
hop).  C9s's reach fact (no lower target reaches a walked label) is FALSE at 47 of those calls, all in branch 1
of a `%6`; there every path passes the pending element's join first.  Track O51k: `E` names the exempt reads
at the walked labels; the soft map `sf` adds the head of every soft one (`HeadC`, where `+soft-ask`'s pair is
read), as `candL` tested.  Track O51l: only at a read whose original is no orphan (`OrphA`, `DFOrph`'s first
alternative; `+collapse-lazy-atom`'s fresh register, undefined, has every exempt read an orphan's): weaker
than O51k's form, which `candL` tested. -/
def CandC {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (g : Comp.Gen Map) (sf : Map SoftCall) (E : Nat → Nat → Prop) : Prop :=
  ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, UnM e → ∀ k z, HeadC sf E k z → ¬ OrphA Gs g sf z →
    ¬ RAv g.blocks (fun y => (∃ e' ∈ Gs, PendE e' ∧ y ∈ gTgts e'.1) ∨ unproxy g.cond z ∈ elsV Gs y) t k

/-- `CandC` holds with no exempt read. -/
theorem candC_false {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (g : Comp.Gen Map) (sf : Map SoftCall) :
    CandC (Map := Map) Gs g sf (fun _ _ => False) :=
  fun _ _ _ _ _ _ _ h => by rcases h with h | ⟨_, _, _, _, h⟩ <;> exact h.elim

/-- `CandC` at a smaller exempt set, or one larger by orphans' reads only. -/
theorem CandC.mono {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {g : Comp.Gen Map} {sf : Map SoftCall} {E E' : Nat → Nat → Prop}
    (h : CandC Gs g sf E) (hE : ∀ k z, E' k z → E k z ∨ OrphA Gs g sf z) : CandC Gs g sf E' :=
  fun e he t ht hen k z hk ho => h e he t ht hen k z (by
    rcases hk with hk | ⟨k', c, hc, hh, hk⟩
    · exact (hE k z hk).elim Or.inl fun h => absurd h ho
    · exact (hE k' z hk).elim (fun h => Or.inr ⟨k', c, hc, hh, h⟩) fun h => absurd h ho) ho

/-- **The marks of the stack `Gs'` are those of `Gs`** (track DF2; what a step that replaces the stack hands
`dfG_neutral` besides the targets): every target of an unmarked element of `Gs'` is one of an unmarked element of `Gs`,
the targets of the pending elements are kept, and the first element stays unmarked. -/
structure MarkSub {Γ : Type} [GMark Γ] (Gs Gs' : List (GEl S Γ)) : Prop where
  un : ∀ e' ∈ Gs', ∀ t ∈ gTgts e'.1, UnM e' → ∃ e ∈ Gs, UnM e ∧ t ∈ gTgts e.1
  pe : ∀ e ∈ Gs, PendE e → ∀ t ∈ gTgts e.1, ∃ e' ∈ Gs', PendE e' ∧ t ∈ gTgts e'.1
  top : (∀ e, Gs.head? = some e → UnM e) → ∀ e, Gs'.head? = some e → UnM e
  /-- Track DF4: a ghost of `Gs'` holds only registers a ghost of `Gs` holds (`DFG.hold`). -/
  held : ∀ e' ∈ Gs', ∀ z ∈ GMark.held e'.2.2, ∃ e ∈ Gs, z ∈ GMark.held e.2.2

theorem MarkSub.refl {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) : MarkSub Gs Gs :=
  ⟨fun e he t ht hu => ⟨e, he, hu, ht⟩, fun e he hp t ht => ⟨e, he, hp, ht⟩, fun h => h, fun e he z hz => ⟨e, he, hz⟩⟩

/-- `MarkSub` when only the top changes, between unmarked elements, to one with targets among the old top's. -/
theorem MarkSub.top1 {Γ : Type} [GMark Γ] {e e' : GEl S Γ} {Gs : List (GEl S Γ)} (hm : UnM e) (hm' : UnM e')
    (ht : ∀ t ∈ gTgts e'.1, t ∈ gTgts e.1)
    (hh : ∀ z ∈ GMark.held e'.2.2, ∃ a ∈ e :: Gs, z ∈ GMark.held a.2.2 := by
      exact fun z hz => ⟨_, List.mem_cons_self .., hz⟩) : MarkSub (e :: Gs) (e' :: Gs) where
  held a ha z hz := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hh z hz
    · exact ⟨a, List.mem_cons_of_mem _ ha, hz⟩
  un a ha t hta hu := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨e, List.mem_cons_self .., hm, ht t hta⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, hu, hta⟩
  pe a ha hp t hta := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (hp.not_unM hm).elim
    · exact ⟨a, List.mem_cons_of_mem _ ha, hp, hta⟩
  top _ _ h := by cases h; exact hm'

/-- **`DFApart` when only the top changes, to one at targets of the old top that may gain registers** (track DF2):
if the old top has no register, no target of an unmarked element of the rest is or reaches a target of the new top
(`hf`; with a register of the old top this is the old `DFApart`).  `DFApart.top` is the case where the new top has a
register only if the old one has, `DFApart.topFresh` the one where `hf` holds outright. -/
theorem DFApart.topGain {Γ : Type} [GMark Γ] {bl : Map Blob} {e e' : GEl S Γ} {Gs : List (GEl S Γ)}
    (h : DFApart bl (e :: Gs)) (hm : UnM e' → UnM e) (ht : ∀ x ∈ gTgts e'.1, x ∈ gTgts e.1)
    (hf : (¬ ∃ x q, TW (elEs e) x q) → ∀ a ∈ Gs, UnM a → ∀ t ∈ gTgts a.1, ∀ x ∈ gTgts e'.1, ¬ RFrom bl t x) :
    DFApart bl (e' :: Gs) := by
  obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h.1
  refine ⟨List.pairwise_cons.mpr ⟨fun a ha hu' hua => ⟨fun _ x hx t hta => ?_,
    fun hr x hx t hta => (h1 a ha (hm hu') hua).2 hr x hx t (ht t hta)⟩, h2⟩,
    dfSelf_cons.mpr ⟨fun hu x hx t ht' hne => (dfSelf_cons.mp h.2).1 (hm hu) x (ht x hx) t (ht t ht') hne,
      (dfSelf_cons.mp h.2).2⟩⟩
  by_cases hreg : ∃ x q, TW (elEs e) x q
  · exact (h1 a ha (hm hu') hua).1 hreg x (ht x hx) t hta
  · exact hf hreg a ha hua t hta x hx

/-- **`DFApart` when the top changes to one at targets no target of the rest is or reaches** (the fresh hop of the
two-stage steps: the new top may gain registers there). -/
theorem DFApart.topFresh {Γ : Type} [GMark Γ] {bl : Map Blob} {e e' : GEl S Γ} {Gs : List (GEl S Γ)}
    (h : DFApart bl (e :: Gs)) (hm : UnM e' → UnM e) (ht : ∀ x ∈ gTgts e'.1, x ∈ gTgts e.1)
    (hf : ∀ a ∈ Gs, ∀ t ∈ gTgts a.1, ∀ x ∈ gTgts e'.1, ¬ RFrom bl t x) : DFApart bl (e' :: Gs) :=
  h.topGain hm ht fun _ a ha _ => hf a ha

/-- **`DFG` after a neutral step** (track O51d): from (N1)-(N5) (`DFNeu` at the stack's tree registers
and targets) and the state facts `DFSide`.  The state part: old definitions keep their originals (none
is a fresh key), new ones are fresh or tree registers and no key; new jumps leave every soft region
(`SoftSese.grow`).  The orphan part: the entries are the old ones (old labels keep their ends and jump
below the old `bo`); a register live at an entry after the step is live before it with the same
original (`liveK_neu_fwd`: the ops in front read first only what is killed there, the pseudo-definitions
grow by fresh keys only), so the old alternatives give the new ones: an orphan stays undefined (new
definitions are fresh or tree registers), and a key live at a pending join stays live there
(`liveK_neu_back`: the ops in front define neither it nor its original, which no tree kills there).
Track O51f: the step may also replace the stack by `Gs'` with the same targets (`htg`), whose trees per label
are old tree registers or fresh registers that are no key (`W1`), and which keeps every old tree register at
its label or has the ops in front define it there (`W2`: `+copy`'s moves, `+mede`'s constants); (N4) is then
read at the new trees.  The step that keeps the stack is `Gs' := Gs`.  Track O51j: (N4) may also be an exempt
read `E k z` of a proxy key (`hEp`) under `CandC`: at an entry that reaches it, the walk first meets a target
that is no entry, where `z` is live, so `DFOrph`'s second alternative (the pending-key form) holds.  The old
statement is `E := False` (`candC_false`). -/
theorem dfG_neutral [MapKeys Map] {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map}
    {F : Nat → List Pole} {X : Nat → List (Nat × Need)} {sf' : Map SoftCall} {E : Nat → Nat → Prop}
    (D : DFG Gs s) (St : DFSide Gs s)
    (N : DFNeu (elsV Gs) (elsV Gs') (fun t => ∃ e ∈ Gs, t ∈ gTgts e.1) F s.g g' E)
    (A : ReqGrow X F s.soft sf' E)
    (hX : ∀ k p y, p ∈ X k → NMem p.2 y → y ∈ elsV Gs k ∨ (s.g.re ≤ y ∧ y < g'.re ∧ unproxy g'.cond y = y))
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (W1 : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x ∨ (s.g.re ≤ q ∧ unproxy g'.cond q = q))
    (W2 : ∀ x q, q ∈ elsV Gs x → q ∈ elsV Gs' x ∨ q ∈ defsOf (F x) ∨ ∃ p ∈ X x, NMem p.2 q)
    (hEp : ∀ k z, E k z → OrphA Gs' g' sf' z ∨ unproxy g'.cond z ≠ z) (hC : CandC Gs' g' sf' E)
    (hM : MarkSub Gs Gs') (hap : DFApart s.g.blocks Gs') :
    DFG Gs' ⟨g', sf'⟩ := by
  have hEp' : ∀ k z, HeadC sf' E k z → OrphA Gs' g' sf' z ∨ unproxy g'.cond z ≠ z := fun k z h =>
    h.elim (hEp k z) fun ⟨k', _, _, _, h⟩ => hEp k' z h
  have hsame : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks := fun k hk =>
    ⟨fun b hb => ⟨pre (F k) b, by rw [N.body k hk, hb]; rfl, rfl, rfl⟩, fun hn => by rw [N.body k hk, hn]; rfl⟩
  have hold : ∀ r, r < s.g.re → HoonMap.get g'.cond r = HoonMap.get s.g.cond r := fun r hr =>
    Classical.byContradiction fun e => absurd hr (Nat.not_lt.mpr (N.key r e).1)
  have huo : ∀ r, r < s.g.re → unproxy g'.cond r = unproxy s.g.cond r := fun r hr => unproxy_of_get (hold r hr)
  have hkey : ∀ r, HoonMap.get g'.cond r ≠ HoonMap.get s.g.cond r → s.g.re ≤ r ∧ HoonMap.get s.g.cond r = Option.none :=
    fun r e => ⟨(N.key r e).1, (N.key r e).2.2⟩
  have hrp : RPres s.g.blocks g'.blocks := rpres_sameAt fun x b hb => hsame x (St.lab x b hb)
  have hdef : ∀ y, Defd g'.blocks y → Defd s.g.blocks y ∨
      (((s.g.re ≤ y ∧ y < g'.re) ∨ ∃ k, y ∈ elsV Gs k) ∧ unproxy g'.cond y = y) := fun y h => by
    obtain ⟨o, b, hb, hm⟩ := defd_iff.mp h
    by_cases ho : o < s.g.bo
    · rw [N.body o ho] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      rcases mem_blockDefs_pre.mp hm with hm | hm
      · exact Or.inl (defd_iff.mpr ⟨o, b0, hb0, hm⟩)
      · obtain ⟨hf, hn⟩ := N.frontDef o y hm
        exact Or.inr ⟨hf.imp_right fun h => ⟨o, h⟩, hn⟩
    · obtain ⟨h1, h2, h3⟩ := N.newDef o b (Nat.not_lt.mp ho) hb y hm
      exact Or.inr ⟨Or.inl ⟨h1, h2⟩, unproxy_none h3⟩
  have hodef : ∀ y, Defd s.g.blocks y → unproxy g'.cond y = unproxy s.g.cond y ∧ unproxy s.g.cond y < s.g.re :=
    fun y h => by
      have h1 : unproxy s.g.cond y < s.g.re := D.defLt _ (defd_unpM_of h)
      refine ⟨unproxy_of_get (Classical.byContradiction fun e => ?_), h1⟩
      obtain ⟨h2, -, h3⟩ := N.key y e
      rw [unproxy_none h3] at h1
      exact absurd h1 (Nat.not_lt.mpr h2)
  have hH : DFHold Gs' ⟨g', sf'⟩ := fun e' he' z hz => by
    obtain ⟨e0, he0, hz0⟩ := hM.held e' he' z hz
    obtain ⟨h1, hu, h2, h3⟩ := D.hold e0 he0 z hz0
    refine ⟨Nat.lt_of_lt_of_le h1 N.re, (huo z h1).trans hu, fun hd => ?_, fun x => ?_⟩
    · obtain ⟨y0, hy0, hd0⟩ := defd_unpM_back hd
      rcases hdef y0 hd0 with hd1 | ⟨hf, hn⟩
      · obtain ⟨e1, -⟩ := hodef y0 hd1
        exact h2 (by rw [← hy0, e1]; exact defd_unpM_of hd1)
      · have hy1 : y0 = z := hn.symm.trans hy0
        rw [hy1] at hf
        rcases hf with ⟨hf1, -⟩ | ⟨k, hk⟩
        · exact absurd h1 (Nat.not_lt.mpr hf1)
        · exact (h3 k).1 hk
    · refine ⟨fun hm => (W1 x _ hm).elim (h3 x).1 fun h => absurd h1 (Nat.not_lt.mpr h.1), fun hm => ?_⟩
      rcases softV_grow A hm with hm | ⟨k, c, -, -, p, hp, hy⟩
      · exact (h3 x).2 hm
      · rcases hX k p _ hp hy with h | h
        · exact (h3 k).1 h
        · exact absurd h1 (Nat.not_lt.mpr h.1)
  refine ⟨⟨?_, ?_, ?_, fun e he t ht => ?_, ?_⟩, ?_, hap.blocks fun e he t ht x hr => ?_, hM.top D.top, hH⟩
  rotate_right
  · obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    exact (rfrom_sameAt (fun y b j hb hj => hsame _ (St.jmp y b j hb hj)) t x hr (hsame t (St.tgt e0 he0 t ht0))).1
  · -- defLt
    intro y hy
    obtain ⟨y0, rfl, hd⟩ := defd_unpM_back hy
    rcases hdef y0 hd with hd | ⟨hf, hn⟩
    · obtain ⟨e1, e2⟩ := hodef y0 hd
      show unproxy g'.cond y0 < g'.re
      rw [e1]; exact Nat.lt_of_lt_of_le e2 N.re
    · show unproxy g'.cond y0 < g'.re
      rw [hn]
      rcases hf with ⟨-, h⟩ | ⟨k, hk⟩
      · exact h
      · exact Nat.lt_of_lt_of_le (St.vlt k y0 (Or.inr hk)) N.re
  · -- unp
    intro y hy
    show unproxy g'.cond y = y
    rcases hy with hy | ⟨z, hz⟩
    · have : HoonMap.get g'.cond y = HoonMap.get s.g.cond y := Classical.byContradiction fun e =>
        absurd (N.key y e).2.1 (Nat.not_lt.mpr hy)
      rw [unproxy_of_get this]
      exact D.unp y (Or.inl (Nat.le_trans N.re hy))
    · rcases hz with hz | hz
      · rcases W1 z y hz with hz | ⟨-, h⟩
        · rw [huo y (St.vlt z y (Or.inr hz))]; exact D.unp y (Or.inr ⟨z, Or.inl hz⟩)
        · exact h
      · rcases softV_grow A hz with hz | ⟨k, c, -, -, p, hp, hy⟩
        · rw [huo y (St.vlt z y (Or.inl hz))]; exact D.unp y (Or.inr ⟨z, Or.inr hz⟩)
        · rcases hX k p y hp hy with hy | hy
          · rw [huo y (St.vlt k y (Or.inr hy))]; exact D.unp y (Or.inr ⟨k, Or.inl hy⟩)
          · exact hy.2.2
  · -- into
    intro k b j c' hb hj hc'
    change HoonMap.get sf' j.there = some c' at hc'
    rw [A.grow] at hc'
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
    rw [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    by_cases hk : k < s.g.bo
    · rw [N.body k hk] at hb0
      obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb0
      exact D.into k (renBlob (unproxy s.g.cond) b1) (renJmp (unproxy s.g.cond) j0) c
        (by rw [unpM, get_mapVals, hb1]; rfl) (by simp only [renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj0) hc
    · rcases N.jmp k b0 (Nat.not_lt.mp hk) hb0 j0 hj0 with h1 | ⟨e, he, ht⟩
      · exact absurd (St.soft _ c hc).1 (Nat.not_lt.mpr h1)
      · have := D.ent e he _ ht
        change HoonMap.get s.soft j0.there = some c at hc
        rw [this] at hc; cases hc
  · -- ent
    obtain ⟨e', he', ht'⟩ := (htg t).mp ⟨e, he, ht⟩
    change HoonMap.get sf' t = Option.none
    rw [A.grow, D.ent e' he' t ht']; rfl
  · -- sese
    intro e0 he0 t ht0 o c' hc'
    change HoonMap.get sf' o = some c' at hc'
    rw [A.grow] at hc'
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
    obtain ⟨e, he, ht⟩ := (htg t).mp ⟨e0, he0, ht0⟩
    obtain ⟨ho, hla, hpl⟩ := St.soft o c hc
    refine SoftSese.transfer (c := c) (fun _ => rfl) rfl rfl rfl
      ((D.sese e he t ht o c hc).grow hsame St.lab St.jmp ho fun k b j hk hb hj => ?_)
    rcases N.jmp k b hk hb j hj with h1 | ⟨e', he', ht'⟩
    · exact ⟨fun r => absurd (softReg_lt St.jmp ho r) (Nat.not_lt.mpr h1), fun e => by omega, fun e => by omega⟩
    · exact (D.sese e' he' _ ht' o c hc).ent
  · -- orph
    intro bl' hp' e0 he0 t ht0 hen z hl
    obtain ⟨e, he, hue, ht⟩ := hM.un e0 he0 t ht0 hen
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    have hB : ∀ x, x < s.g.bo → HoonMap.get bl' x = (HoonMap.get s.g.blocks x).map
        (fun b => pre (F x) (post (vOpsL id ((softCalls sf').map Prod.snd) x) b)) := fun x hx => by
      rw [hp' x]
      show (HoonMap.get g'.blocks x).map _ = _
      rw [N.body x hx]
      cases HoonMap.get s.g.blocks x <;> simp [post, pre, List.append_assoc]
    -- the new virtual ops read first the old sources and the asked sources (defined in front at the head)
    have hVr : ∀ (ks : Nat → List Nat) x z, OpsRF (augOps ks (vOpsL id ((softCalls sf').map Prod.snd) x)) z →
        OpsRF (augOps ks (vOpsL id ((softCalls s.soft).map Prod.snd) x)) z ∨ z ∈ defsOf (F x) ∨ HeadC sf' E x z :=
        fun ks x z h => by
      rcases opsRF_vOpsL_grow A (opsRF_aug_vOpsL.mp h) with h | ⟨k, c, p, hc, hx, hp, rfl⟩
      · exact Or.inl (opsRF_aug_vOpsL.mpr h)
      · rcases A.src k c p hc hp with h | h
        · exact Or.inr (Or.inl (hx ▸ h))
        · exact Or.inr (Or.inr (Or.inr ⟨k, { c with req := X k ++ c.req }, by rw [A.grow k, hc]; rfl, hx, h⟩))
    have hVd : ∀ (ks : Nat → List Nat) x z, z ∈ defsOf (augOps ks (vOpsL id ((softCalls s.soft).map Prod.snd) x)) →
        z ∈ defsOf (augOps ks (vOpsL id ((softCalls sf').map Prod.snd) x)) := fun ks x z h => by
      rcases (mem_defsOf_augOps_iff _).mp h with h | ⟨w, hw, hz⟩
      · exact (mem_defsOf_augOps_iff _).mpr (Or.inl ((defsOf_vOpsL_grow A).mpr (Or.inl h)))
      · exact (mem_defsOf_augOps_iff _).mpr (Or.inr ⟨w, (defsOf_vOpsL_grow A).mpr (Or.inl hw), hz⟩)
    have hlab : ∀ x b, HoonMap.get bl x = some b → x < s.g.bo := fun x b hb => by
      rw [hp x] at hb
      obtain ⟨b0, hb0, -⟩ := Option.map_eq_some_iff.mp hb
      exact St.lab x b0 hb0
    have hjb : ∀ x b j, HoonMap.get bl x = some b → j ∈ getJmps b.fin → j.there < s.g.bo := fun x b j hb hj => by
      rw [hp x] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact St.jmp x b0 j hb0 hj
    have hP : ∀ x b z, HoonMap.get bl x = some b → BlockRF b z ∨ z ∈ blockDefs b → z < s.g.re := fun x b z hb h => by
      rw [hp x] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact St.ment x b0 z hb0 h
    have hF := liveK_neu_fwd (K := fun x y => unproxy s.g.cond y ∈ elsV Gs x)
      (N := fun x y => y < s.g.re ∧ (HoonMap.get s.soft x).isSome ∧ ∃ p ∈ X x, NMem p.2 (unproxy s.g.cond y))
      (A := fun y => ∃ e' ∈ Gs', PendE e' ∧ y ∈ gTgts e'.1) hp hB
      (hVr _) (hVd _) hjb hP (fun w z hw => (keysTo_grow hkey hw).1)
      (fun x z hz hk => by
        rcases W2 x _ hk with h | h | ⟨p, hpX, hpn⟩
        · exact Or.inl (show unproxy g'.cond z ∈ elsV Gs' x by rw [huo z hz]; exact h)
        · refine Or.inr (Or.inl ((mem_defsOf_augOps_iff _).mpr ?_))
          have hw := (N.frontDef x _ h).2
          cases hc : HoonMap.get g'.cond z with
          | none =>
            have e1 := unproxy_none hc
            rw [huo z hz] at e1
            exact Or.inl (e1 ▸ h)
          | some p =>
            refine Or.inr ⟨_, h, List.mem_filter.mpr ⟨(HoonMapKeys.mem_keys _ _).mpr (by rw [hc]; rfl), ?_⟩⟩
            rw [beq_iff_eq, hw, huo z hz]
        · exact Or.inr (Or.inr ⟨hz, A.key x p hpX, p, hpX, hpn⟩))
      (fun x z y b j ⟨hzr, hks, p, hpX, hpn⟩ hb hj hjx => by
        -- the only jump into a soft key is the head's, whose virtual ops now define the asked register
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hks
        have hqe : unproxy s.g.cond (unproxy s.g.cond z) = unproxy s.g.cond z := by
          rcases hX x p _ hpX hpn with h | h
          · exact D.unp _ (Or.inr ⟨x, Or.inl h⟩)
          · exact D.unp _ (Or.inl h.1)
        rw [hp' y] at hb
        obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
        by_cases hy : y < s.g.bo
        · rw [N.body y hy] at hb1
          obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
          have hj0 : j ∈ getJmps b0.fin := hj
          have hyh : y = c.head := D.into y (renBlob (unproxy s.g.cond) b0) (renJmp (unproxy s.g.cond) j) c
            (by rw [unpM, get_mapVals, hb0]; rfl)
            (by simp only [renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj0) (by rw [← hjx] at hc; exact hc)
          subst hyh
          have hq : unproxy s.g.cond z ∈ defsOf (vOpsL id ((softCalls sf').map Prod.snd) c.head) :=
            (defsOf_vOpsL_grow A).mpr (Or.inr ⟨x, c, p, hc, rfl, hpX, hpn⟩)
          have hcl : unproxy s.g.cond z < s.g.re := by
            cases hcz : HoonMap.get s.g.cond z with
            | none => rw [unproxy_none hcz]; exact hzr
            | some w =>
              have : unproxy s.g.cond z = w.1 := by simp [unproxy, hcz]
              rw [this]; exact St.cond z w.1 w.2 hcz
          show z ∈ blockDefs (augBlob (keysTo g'.cond) (post _ (pre (F c.head) b0)))
          rw [augBlob_post, mem_blockDefs_post]
          exact Or.inr (mem_defsOf_aug_orig hq (huo z hzr) (by rw [huo _ hcl]; exact hqe))
        · rcases N.jmp y b1 (Nat.not_lt.mp hy) hb1 j hj with h | ⟨e', he', ht'⟩
          · exact absurd (St.soft x c hc).1 (by rw [← hjx]; exact Nat.not_lt.mpr h)
          · have := D.ent e' he' _ ht'
            rw [hjx, hc] at this; cases this)
      (fun x z hr => (N.read x z hr).imp_right Or.inl) hl (St.tgt e he t ht)
    rcases hF with hF | ⟨_, hks, _⟩ | ⟨t2, k, ⟨e2, he2, hn2, ht2⟩, hek, hr2, hl2⟩ | ⟨k, hek, hav⟩
    rotate_left
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hks
      rw [D.ent e he t ht] at hc; cases hc
    · -- an exempt read reached through a target that is no entry: the pending-key alternative
      rcases hEp' k z hek with ho | hk
      · exact Or.inl ho
      · exact Or.inr ⟨hk, e2, he2, t2, ht2, hn2, RFrom.of_post hp' hr2, hl2⟩
    · -- an exempt read reached avoiding them: excluded by `CandC`
      by_cases ho : OrphA Gs' g' sf' z
      · exact Or.inl ho
      · exact absurd (RAv.of_post hp' hav) (hC e0 he0 t ht0 hen k z hek ho)
    obtain ⟨hl0, hz⟩ := hF
    rcases D.orph bl hp e he t ht hue z hl0 with ⟨h1, h2, h3⟩ | ⟨hne, e2, he2, t2, ht2, hn2, hr2, hl2⟩
    · refine Or.inl ⟨?_, fun hd => ?_, fun x => ?_⟩
      · show unproxy g'.cond z < g'.re
        rw [huo z hz]; exact Nat.lt_of_lt_of_le h1 N.re
      · change Defd (unpM g') (unproxy g'.cond z) at hd
        rw [huo z hz] at hd
        obtain ⟨y0, hy0, hd0⟩ := defd_unpM_back hd
        rcases hdef y0 hd0 with hd1 | ⟨hf, hn⟩
        · obtain ⟨e1, -⟩ := hodef y0 hd1
          exact h2 (by rw [← hy0, e1]; exact defd_unpM_of hd1)
        · rw [hn] at hy0
          subst hy0
          rcases hf with ⟨hf1, -⟩ | ⟨k, hk⟩
          · exact absurd h1 (Nat.not_lt.mpr hf1)
          · exact (h3 k).1 hk
      · show unproxy g'.cond z ∉ elsV Gs' x ∧ unproxy g'.cond z ∉ softV sf' x
        rw [huo z hz]
        refine ⟨fun hm => (W1 x _ hm).elim (h3 x).1 fun h => absurd h1 (Nat.not_lt.mpr h.1), fun hm => ?_⟩
        rcases softV_grow A hm with hm | ⟨k, c, -, -, p, hp, hy⟩
        · exact (h3 x).2 hm
        · rcases hX k p _ hp hy with h | h
          · exact (h3 k).1 h
          · exact absurd h1 (Nat.not_lt.mpr h.1)
    · have hcl : unproxy s.g.cond z < s.g.re := by
        cases hc : HoonMap.get s.g.cond z with
        | none => exact absurd (unproxy_none hc) hne
        | some p =>
          have : unproxy s.g.cond z = p.1 := by simp [unproxy, hc]
          rw [this]; exact St.cond z p.1 p.2 hc
      obtain ⟨e3, he3, hp3, ht3⟩ := hM.pe e2 he2 hn2 t2 ht2
      refine Or.inr ⟨?_, e3, he3, t2, ht3, hp3, hrp _ _ hr2, ?_⟩
      · show unproxy g'.cond z ≠ z
        rw [huo z hz]; exact hne
      · -- a new virtual definition of `z` (or of its original) is at the head of an asked entry, whose hop to
        -- the key passes nothing and lands where the original is a tree register (`DFSide.head`)
        have hnew : ∀ x b w, HoonMap.get s.g.blocks x = some b →
            w ∈ defsOf (vOpsL id ((softCalls sf').map Prod.snd) x) →
            w ∉ defsOf (vOpsL id ((softCalls s.soft).map Prod.snd) x) → (w = z ∨ z ∈ keysTo g'.cond w) →
            z ∉ finRegs b.fin ∧ ∀ j ∈ getJmps b.fin, unproxy s.g.cond z ∈ elsV Gs j.there := by
          intro x b w hb hw hwo hzw
          rcases (defsOf_vOpsL_grow A).mp hw with h | ⟨k, c, p, hc, hx, hpX, hpn⟩
          · exact absurd h hwo
          · have hwk : w ∈ elsV Gs k := by
              rcases hX k p w hpX hpn with h | h
              · exact h
              · exfalso
                rcases hzw with rfl | hzw
                · exact absurd hz (Nat.not_lt.mpr h.1)
                · have e1 := keysTo_sound _ w z hzw
                  rw [huo z hz, h.2.2] at e1
                  exact absurd hcl (by rw [e1]; exact Nat.not_lt.mpr h.1)
            have hzw' : unproxy s.g.cond z = w := by
              rcases hzw with rfl | hzw
              · exact absurd (D.unp _ (Or.inr ⟨k, Or.inl hwk⟩)) hne
              · have e1 := keysTo_sound _ w z hzw
                rw [huo z hz, huo w (St.vlt k w (Or.inr hwk)), D.unp w (Or.inr ⟨k, Or.inl hwk⟩)] at e1
                exact e1
            obtain ⟨bh, hbh, hf⟩ := St.head k c hc
            rw [hx, hb] at hbh
            cases hbh
            rw [hf]
            refine ⟨by simp [finRegs, jmpRegs, jmp0], fun j hj => ?_⟩
            simp only [getJmps, List.mem_singleton] at hj
            subst hj
            rw [hzw']; exact hwk
        refine liveK_neu_back (P := fun w => w < s.g.re) hp hB hlab (fun x b w hb hw => hP x b w hb (Or.inr hw))
          (fun x h => opsRF_aug_vOpsL.mpr (opsRF_vOpsL_grow_old A (opsRF_aug_vOpsL.mp h)))
          (fun x b hb _ hm hn => by
            rcases (mem_defsOf_augOps_iff _).mp hm with hm | ⟨w, hw, hzw⟩
            · exact hnew x b z hb hm (fun h => hn ((mem_defsOf_augOps_iff _).mpr (Or.inl h))) (Or.inl rfl)
            · exact hnew x b w hb hw (fun h => hn ((mem_defsOf_augOps_iff _).mpr (Or.inr ⟨w, h, hzw⟩))) (Or.inr hzw))
          (fun w hw hm => Classical.byContradiction fun hn => absurd hz (Nat.not_lt.mpr ((keysTo_grow hkey hw).2 hm hn)))
          (fun x hk => by
            rcases W1 x _ hk with h | h
            · show unproxy s.g.cond z ∈ elsV Gs x
              rw [← huo z hz]; exact h
            · rw [huo z hz] at h; exact absurd hcl (Nat.not_lt.mpr h.1)) (fun x hk hm => ?_) hl2
        rcases (mem_defsOf_augOps_iff _).mp hm with hm | ⟨w, hw, hzw⟩
        · rcases (N.frontDef x z hm).1 with ⟨h, -⟩ | h
          · exact absurd hz (Nat.not_lt.mpr h)
          · exact hne (D.unp z (Or.inr ⟨x, Or.inl h⟩))
        · obtain ⟨hf, hn⟩ := N.frontDef x w hw
          have hzw' : unproxy s.g.cond z = w := by
            rw [← huo z hz, keysTo_sound _ w z hzw, hn]
          rcases hf with ⟨h, -⟩ | h
          · exact absurd hcl (by rw [hzw']; exact Nat.not_lt.mpr h)
          · exact hk (by rw [hzw']; exact h)

#check @softReg_lt
#check @softReg_sameAt
#check @SoftSese.grow
#check @DFSide
#check @dfSide_of_DI
#check @HeadHop
#check @head_of_headHop
#check @HeadHop.keep
#check @headHop_softBond
#check @DFNeu
#check @defd_unpM_of
#check @RAv
#check @RAv.of_post
#check @RFrom.of_post
#check @CandC
#check @candC_false
#check @dfG_neutral
#check @MarkSub
#check @MarkSub.top1
#check @DFApart.topGain
#check @DFApart.topFresh
#print axioms dfG_neutral

/-! ## `+soft-new` alone (track O51d: a finding) -/

/-- **No structural facts for an entry whose head is its `last`** (`SoftSese.hd`). -/
theorem not_softSese_headLast {bl : Map Blob} {e o : Nat} {c : SoftCall} (h : c.head = c.last) : ¬ SoftSese bl e o c :=
  fun hs => hs.hd.1 h

/-- **`DFSt` is FALSE right after `+soft-new`** while the stack has a target (track O51d): the new entry's
head, `last` and `plain` are all its key, so `SoftSese.hd` fails.  `DFG` cannot meet `KUStepsIS.new`
(`sameS`) alone; in the run `+soft-new` is always followed by its `+soft-bond` (the call path of
`SccLoopSoft.lean` and `meanBondS`), which gives the entry three distinct labels. -/
theorem not_dfSt_softNew {Γ : Type} {Gs : List (GEl S Γ)} {e : GEl S Γ} (he : e ∈ Gs) {t : Nat} (ht : t ∈ gTgts e.1)
    (g : Comp.Gen Map) (sf : Map SoftCall) (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    (pro out : Nat) (aux : Option (Nat × Noun)) :
    ¬ DFSt Gs ⟨g, HoonMap.put sf o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, []⟩⟩ :=
  fun h => not_softSese_headLast rfl (h.sese e he t ht o _ (by rw [HoonMap.get_put, if_pos rfl]))

/-! ## The hop step: the top's tree moved to a fresh hop to its target -/

/-- **Fewer kills of `r` along the paths from `k`**: `r` stays live. -/
theorem LiveK.mono_on {bl : Map Blob} {K K' : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K' k r)
    (hK : ∀ x, RFrom bl k x → K x r → K' x r) : LiveK bl K k r := by
  induction h with
  | here hb hr hk => exact LiveK.here hb hr fun e => hk (hK _ (RFrom.refl _) e)
  | next hb hj _ hd hk ih =>
    exact LiveK.next hb hj (ih fun x hx e => hK x (RFrom.step hb hj hx) e) hd fun e => hk (hK _ (RFrom.refl _) e)

/-- **More kills where `r` is not live anyway** (track DF5): `LiveK.mono_on` asking the new kill only at the labels
where `r` is live with the new kills. -/
theorem LiveK.mono_live {bl : Map Blob} {K K' : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K' k r)
    (hK : ∀ x, RFrom bl k x → LiveK bl K' x r → K x r → K' x r) : LiveK bl K k r := by
  induction h with
  | here hb hr hk => exact LiveK.here hb hr fun e => hk (hK _ (RFrom.refl _) (LiveK.here hb hr hk) e)
  | next hb hj hl hd hk ih =>
    exact LiveK.next hb hj (ih fun x hx hlx e => hK x (RFrom.step hb hj hx) hlx e) hd
      fun e => hk (hK _ (RFrom.refl _) (LiveK.next hb hj hl hd hk) e)

/-- Paths depend on the blocks' ends only. -/
theorem rFrom_of_fin {bl bl' : Map Blob} (hf : ∀ k, (HoonMap.get bl' k).map Blob.fin = (HoonMap.get bl k).map Blob.fin)
    {x y : Nat} (h : RFrom bl x y) : RFrom bl' x y := by
  induction h with
  | refl => exact RFrom.refl _
  | @step x z b j hb hj _ ih =>
    have e := hf x
    rw [hb] at e
    obtain ⟨b', hb', ef⟩ := Option.map_eq_some_iff.mp e
    exact RFrom.step hb' (by rw [ef]; exact hj) ih

/-- Augmented virtual blocks have the blocks' ends. -/
theorem fin_augPost {bl bl' : Map Blob} {T : Nat → List Pole} {ks : Nat → List Nat} (hp : Post T bl bl') (k : Nat) :
    (HoonMap.get (mapVals (augBlob ks) bl') k).map Blob.fin = (HoonMap.get bl k).map Blob.fin := by
  rw [get_mapVals, hp k]; cases HoonMap.get bl k <;> rfl

/-- Ops with no register: no first read, no definition, also augmented. -/
theorem augOps_quiet {ks : Nat → List Nat} {z : Nat} : ∀ {A : List Pole},
    (∀ op ∈ A, aliasDst op = Option.none ∧ aliasReads op = []) → ¬ OpsRF (augOps ks A) z ∧ z ∉ defsOf (augOps ks A)
  | [], _ => ⟨fun h => h, by simp [augOps, defsOf]⟩
  | op :: A, h => by
    obtain ⟨h1, h2⟩ := h op (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ := augOps_quiet (A := A) fun o ho => h o (List.mem_cons_of_mem _ ho)
    rw [augOps_cons, h1]
    simp only [Option.toList_none, List.flatMap_nil, List.map_nil, List.nil_append]
    refine ⟨fun hr => ?_, ?_⟩
    · rcases hr with hr | ⟨-, hr⟩
      · rw [h2] at hr; cases hr
      · exact i1 hr
    · rw [defsOf_cons, h1]; simpa using i2

/-- Every soft entry's head has a block, from its structural facts. -/
theorem headBlk_of_sese {s : GenSf Map}
    (hss : ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c) :
    ∀ p c, HoonMap.get s.soft p = some c → ∃ b, HoonMap.get s.g.blocks c.head = some b := fun p c h => by
  obtain ⟨t0, h0⟩ := hss p c h
  obtain ⟨b0, j0, hb0, -, -⟩ := h0.head
  exact ⟨b0, hb0⟩

/-- **No virtual op at the fresh label** (track O51f): every soft entry's head has a block (`SoftSese.head`,
at some label), so it is below `bo`.  Track O51l: at every label from `bo` on (`hx`), from heads with blocks (`hh`;
`headBlk_of_sese`); the old statement is `x := bo`. -/
theorem vOpsL_bo [MapKeys Map] {s : GenSf Map} (hl : LabLt s.g)
    (hh : ∀ p c, HoonMap.get s.soft p = some c → ∃ b, HoonMap.get s.g.blocks c.head = some b) {x : Nat}
    (hx : s.g.bo ≤ x) : vOpsL id ((softCalls s.soft).map Prod.snd) x = [] := by
  have hfl : ((softCalls s.soft).map Prod.snd).filter (fun c => decide (c.head = x)) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by
      obtain ⟨⟨k, c'⟩, hm, rfl⟩ := List.mem_map.mp hc
      obtain ⟨b0, hb0⟩ := hh k c' (mem_softCalls.mp hm)
      have := hl _ _ hb0
      simp only [decide_eq_true_eq]; omega
  simp only [vOpsL, hfl, vCels, vImms, List.flatMap_nil, List.append_nil]

/-- **`DFOrph`'s pending-key alternative at `t`** (track O51u: named): `z` is a proxy key, live (in the augmented
virtual blocks `bl`, with the stack's kills) at a target of the stack that is no entry and that `t` reaches. -/
def PendK {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) (bl : Map Blob) (t z : Nat) : Prop :=
  unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ Gs, ∃ t' ∈ gTgts e'.1, PendE e' ∧ RFrom s.g.blocks t t' ∧
    LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t' z

/-- **No register live at an entry of the rest of the stack has the original `d`, but a pending key**
(track O51u): in the augmented virtual blocks with the stack's kills, at every target of `Gs` that is an entry of
`E :: Gs`, a register whose original is `d` is a key live at a non-entry target that the entry reaches
(`PendK`).  `dfG_emitBlk` asks it of the block's definitions (`hdl`) and of the new top's registers at `bo` that
are no old tree register (`hU`: `+re`'s registers, `%11`'s token and `%mean`'s sub-need, which the epilogue reads,
`+fork`'s test register; EXECUTED, `track-o51/u/u4.lean`; without `PendK` it fails at 47 of 2682 blocks, a key
of the call block's product or of `+fork`'s test register live at a kid's target of an outer `+fork`,
`u3.lean`). -/
def NoLiveGs {Γ : Type} [GMark Γ] (E : GEl S Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (d : Nat) : Prop :=
  ∀ bl, Post (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks bl →
    ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, UnM e → ∀ z,
      LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV (E :: Gs) x) t z →
      unproxy s.g.cond z ≠ d ∨ PendK (E :: Gs) s bl t z

/-- An untouched register is the original of no live register. -/
theorem Untouched.noLive {Γ : Type} [GMark Γ] {E : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {d : Nat}
    (hU : Untouched s d) : NoLiveGs E Gs s d :=
  fun _ hp _ _ _ _ _ _ hl => Or.inl (hU.ne_live hp hl fun _ _ _ h => h)

/-- **What is live at a jump target outside the old top's targets is live at one of them** (track O51t; the
liveness half of `dfG_emitBlk`'s premise at `TailJ`'s `LabNil` labels): in the virtual blocks after the new
block `b` is put at `bo`, a register live at `x` with the new stack's kills is live, with the old stack's
kills, at a target of the old top that `x` reaches, unless the new top kills it at `bo` (`+forl`'s blocks reach
the goal's target through the join that defines the loobean; `doneBlocks`' read nothing; at an old top's target
whose trees the new top keeps or moves to `bo`, `liveOut_tgt`).  Track O51u: only at a register `b` does not
define (modulo the pseudo-definitions of the keys): the call block and `%4`'s block define the product `pro`
that the target they hop to reads (EXECUTED, `track-o51/u/u1.lean`: 424 `callG` and 243 `%4` sites fail
without it). -/
def LiveOut {Γ : Type} (E E' : GEl S Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (b : Blob) (x : Nat) : Prop :=
  ∀ bl', Post (vOpsL id ((softCalls s.soft).map Prod.snd)) (HoonMap.put s.g.blocks s.g.bo b) bl' → ∀ z,
    unproxy s.g.cond z ∉ elsV (E' :: Gs) s.g.bo → z ∉ blockDefs (augBlob (keysTo s.g.cond) b) →
    LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈ elsV (E' :: Gs) x) x z →
    ∃ t ∈ gTgts E.1, RFrom s.g.blocks x t ∧
      LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈ elsV (E :: Gs) x) t z

/-- **`LiveOut` at an old top's target whose trees the new top keeps or moves to `bo`** (`dfG_emitTop`'s `V3`). -/
theorem liveOut_tgt {Γ : Type} {E E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {b : Blob} {x : Nat}
    (hx : x ∈ gTgts E.1)
    (V3 : ∀ x q, TW (elEs E) x q → TW (elEs E') x q ∨ (x ∈ gTgts E.1 ∧ TW (elEs E') s.g.bo q)) :
    LiveOut E E' Gs s b x := fun _ _ z hz _ hl => ⟨x, hx, RFrom.refl _, hl.mono_on fun x' _ hk0 => by
      rcases mem_elsV_cons.mp hk0 with h | h
      · rcases V3 x' _ h with h | ⟨-, h⟩
        · exact mem_elsV_cons.mpr (Or.inl h)
        · exact absurd (mem_elsV_cons.mpr (Or.inl h)) hz
      · exact mem_elsV_cons.mpr (Or.inr h)⟩

/-- **The block at `x` defines `q` before any read of it** (track DF5; the fourth alternative of `TailRun.drop` and
of `dfG_emitBlk`'s `V3`): the block at `x` defines `q` and, with the soft calls' virtual ops after its body, reads
first no register whose original is `q`.  It is what `+collapse-lazy-atom`'s walk leaves at a walked label: the ops
it puts in front define the tree's registers there from the proxy, so the tree's kill of `q` at `x` is the block's
own definition, and dropping the tree changes no liveness.  EXECUTED (scratch `track-df5/mk7.py`, lines `Q7`): at
every pair where `TailRun.drop`'s three older alternatives fail (80 pairs at 34 blocks of 1500 random nomms, at `%3`,
`%4`, `%5` on `%next`) it holds. -/
def DefAt (s : GenSf Map) (x q : Nat) : Prop :=
  ∃ bx, HoonMap.get s.g.blocks x = some bx ∧ q ∈ blockDefs bx ∧
    ∀ z, unproxy s.g.cond z = q → ¬ BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) bx) z

/-- A register whose original the block at `x` defines before any read (`DefAt`) is not live at `x`, whatever the
kills, in the virtual blocks with the keys' definitions. -/
theorem DefAt.not_live {s : GenSf Map} {x q z : Nat} (h : DefAt s x q) (hq : unproxy s.g.cond q = q)
    (hz : unproxy s.g.cond z = q) {bl : Map Blob}
    (hp : Post (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks bl) {K : Nat → Nat → Prop} :
    ¬ LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) K x z := by
  obtain ⟨bx, hb, hd, hr⟩ := h
  have hg : HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) x =
      some (augBlob (keysTo s.g.cond) (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) bx)) := by
    rw [get_mapVals, hp x, hb]; rfl
  have hdz : z ∈ blockDefs (augBlob (keysTo s.g.cond) (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) bx)) := by
    rw [mem_blockDefs_aug_iff]
    have hbody : ∀ w, w ∈ defsOf bx.body →
        w ∈ defsOf (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) bx).body := fun w hw => by
      show w ∈ defsOf (bx.body ++ _)
      rw [defsOf_append]; exact List.mem_append_left _ hw
    by_cases hzz : z = q
    · rw [hzz]
      rcases mem_blockDefs.mp hd with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ((mem_defsOf_augOps_iff _).mpr (Or.inl (hbody q h))))
    · have hk : z ∈ keysTo s.g.cond q := mem_keysTo_of (by rw [hz, hq]) (by rw [hz]; exact fun e => hzz e.symm)
      rcases mem_blockDefs.mp hd with h | h
      · exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨q, h, hk⟩))
      · exact Or.inr (Or.inr ((mem_defsOf_augOps_iff _).mpr (Or.inr ⟨q, hbody q h, hk⟩)))
  intro hl
  cases hl with
  | here hb' hr' _ =>
    rw [hg] at hb'; cases hb'
    exact hr z hz (blockRF_of_aug hr')
  | next hb' _ _ hd' _ =>
    rw [hg] at hb'; cases hb'
    exact hd' hdz

/-- **A target of the rest that is no entry of the stack after a new block `b`** (track O51v): a jump of `b`
reaches it, or another target of `Gs` reaches it by a non-empty path.  What `dfG_emitBlk` asks of the targets of
`Gs` that a dropped target reaches (`hjt`) and of those that reach a dropped tree label (`V3`): the bomb block of
`%0 0` drops a `+fork` kid's target, which hops to the join whose target the pending element has (EXECUTED,
scratch `track-o51/v/v2.lean`). -/
def NotEntry {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) (b : Blob) (t : Nat) : Prop :=
  (∃ j ∈ getJmps b.fin, RFrom s.g.blocks j.there t) ∨ ¬ GEntry s.g.blocks Gs t

/-- **A new block at `bo` that the new top targets keeps `DFG`** (track O51f: `dfG_emitTop`, O51d's `dfG_hop`
generalized over the block, the old top's goal and the new top's trees; track O51t: over the block's body and
jumps, from `DFG` before the step directly).  `+emit` of a block `b` with no parameter whose definitions are
below `re'`, no key (`hdf`) and the originals of no register live at an entry of the rest of the stack (`hdl`:
fresh ones, untouched ones (`Untouched.ne_live`), or one live only at the old top's targets, as `+collapse-lazy-atom`'s
loobean that `%4`'s block defines), which reads first only registers whose originals the new top's trees kill at
`bo` or orphans after the step (`hrd`), whose jumps pass nothing and go to the old top's targets or to a label
below `bo` outside every soft region (`OutL`), from each of which what is live and not killed at `bo` is live at
an old top's target with the old kills (`hjb`, `LiveOut`), every target of `Gs` that a target of the old top reaches
no entry after the step (`hjt`, `NotEntry`: the dropped targets), after `re` grew to `re'`.  The new top `E'` targets `bo`; its trees per label: away from
`bo` within the old top's (`V1`), at `bo` the old top's somewhere, fresh or untouched (`V2`, `U`, `hU`), and every
old top's register stays at its label, or sits at a target of the old top, or at a label that only targets of `Gs`
that are no entry after the step reach (`V3`: the old top's dropped trees, `tail`'s).  A register live at
`bo` is read first by `b` (killed or an orphan) or live at a jump target, hence at an old top's target with the
old kills, where `DFOrph` before the step gives its alternatives (`b` does not define it); a register live at
another entry is live there with the old kills (no path from it meets the old top's targets).  `hss`: every soft
entry has its structural facts at some label.  `dfG_emitTop` is the instance with a quiet body and direct jumps
to every old target. -/
theorem dfG_emitBlk [MapKeys Map] {Γ : Type} [GMark Γ] {b : Blob} {E E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {re' : Nat} {U : Nat → Prop} (hp : b.par = [])
    (hdf : ∀ d ∈ blockDefs b, d < re' ∧ HoonMap.get s.g.cond d = Option.none)
    (hdl : ∀ d ∈ blockDefs b, NoLiveGs E Gs s d)
    (hrd : ∀ z, BlockRF b z → TW (elEs E') s.g.bo (unproxy s.g.cond z) ∨
      OrphA (E' :: Gs) { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft z ∨
      ∃ a ∈ E' :: Gs, z ∈ GMark.held a.2.2)
    (hjb : ∀ j ∈ getJmps b.fin, j.args = [] ∧ (j.there ∈ gTgts E.1 ∨ (j.there < s.g.bo ∧ OutL s j.there)) ∧
      LiveOut E E' Gs s b j.there)
    (hjo : ∀ j ∈ getJmps b.fin, j.there ∉ gTgts E.1 → ∀ e ∈ Gs, UnM e → (∃ x q, TW (elEs e) x q) →
      ∀ x ∈ gTgts e.1, ¬ RFrom s.g.blocks j.there x)
    (hE' : gTgts E'.1 = [s.g.bo]) (hre : s.g.re ≤ re')
    (D : DFG (E :: Gs) s) (St : DFSide (E :: Gs) s)
    (hmk' : UnM E')
    (hss : ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c)
    (hU : ∀ d, U d → TW (elEs E') s.g.bo d ∧ HoonMap.get s.g.cond d = Option.none ∧ NoLiveGs E Gs s d)
    (V1 : ∀ x q, x ≠ s.g.bo → TW (elEs E') x q → TW (elEs E) x q)
    (V2 : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨ ((s.g.re ≤ q ∨ U q) ∧ q < re'))
    (V3 : ∀ x q, TW (elEs E) x q → TW (elEs E') x q ∨ x ∈ gTgts E.1 ∨
      (∀ e ∈ Gs, UnM e → ∀ t ∈ gTgts e.1, ¬ RFrom s.g.blocks t x) ∨
      OrphA (E' :: Gs) { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft q ∨
      DefAt s x q)
    (hdh : ∀ d, d ∈ blockDefs b ∨ U d → ∀ a ∈ E :: Gs, d ∉ GMark.held a.2.2)
    (hHe : ∀ z ∈ GMark.held E'.2.2, ∃ a ∈ E :: Gs, z ∈ GMark.held a.2.2 := by
      exact fun z hz => ⟨_, List.mem_cons_self .., hz⟩) :
    DFG (E' :: Gs) ⟨{ s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft⟩ := by
  have hdd : ∀ d ∈ blockDefs b, unproxy s.g.cond d = d := fun d hd => unproxy_none (hdf d hd).2
  -- the trees, per label
  have V1' : ∀ x q, q ∈ elsV (E' :: Gs) x → x ≠ s.g.bo → q ∈ elsV (E :: Gs) x := fun x q hq hx => by
    rcases mem_elsV_cons.mp hq with hq | hq
    · exact mem_elsV_cons.mpr (Or.inl (V1 x q hx hq))
    · exact mem_elsV_cons.mpr (Or.inr hq)
  have V3' : ∀ x q, q ∈ elsV (E :: Gs) x → q ∈ elsV (E' :: Gs) x ∨ (x ∈ gTgts E.1 ∧ ∃ x' q', TW (elEs E) x' q') ∨
      (∀ e ∈ Gs, UnM e → ∀ t ∈ gTgts e.1, ¬ RFrom s.g.blocks t x) ∨
      OrphA (E' :: Gs) { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft q ∨
      DefAt s x q := fun x q hq => by
    rcases mem_elsV_cons.mp hq with hq | hq
    · exact (V3 x q hq).elim (fun h => Or.inl (mem_elsV_cons.mpr (Or.inl h)))
        fun h => Or.inr (h.imp_left fun h => ⟨h, x, q, hq⟩)
    · exact Or.inl (mem_elsV_cons.mpr (Or.inr hq))
  have V4 : ∀ x q, q ∈ elsV (E' :: Gs) x → (∃ x', q ∈ elsV (E :: Gs) x') ∨ ((s.g.re ≤ q ∨ U q) ∧ q < re') :=
    fun x q hq => by
      by_cases hx : x = s.g.bo
      · subst hx
        rcases mem_elsV_cons.mp hq with hq | hq
        · rcases V2 q hq with ⟨x', h⟩ | h
          · exact Or.inl ⟨x', mem_elsV_cons.mpr (Or.inl h)⟩
          · exact Or.inr h
        · exact Or.inl ⟨_, mem_elsV_cons.mpr (Or.inr hq)⟩
      · exact Or.inl ⟨x, V1' x q hq hx⟩
  -- the blocks: one new block at `bo`
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks (HoonMap.put s.g.blocks s.g.bo b) := fun k hk =>
    sameAt_of_get (get_put_ne (Nat.ne_of_lt hk))
  have hrb : ∀ x y, RFrom (HoonMap.put s.g.blocks s.g.bo b) x y → x < s.g.bo → RFrom s.g.blocks x y ∧ y < s.g.bo :=
    fun x y h hx => by
      have := rfrom_sameAt (fun y b j hb hj => hs _ (St.jmp y b j hb hj)) x y h (hs x hx)
      exact ⟨this.1, rfrom_lt St.jmp this.1 hx⟩
  have hRp : RPres s.g.blocks (HoonMap.put s.g.blocks s.g.bo b) := rpres_sameAt fun x b' hb' => hs x (St.lab x b' hb')
  have hbo : s.g.bo ∈ gTgts E'.1 := by rw [hE']; exact List.mem_singleton_self _
  have hmk : UnM E := D.top _ rfl
  -- no target of an unmarked element of the rest is or reaches a target of the old top, if that has a register
  have hEr : ∀ e ∈ Gs, UnM e → ∀ t ∈ gTgts e.1, ∀ x ∈ gTgts E.1, (∃ x' q, TW (elEs E) x' q) → ¬ RFrom s.g.blocks t x :=
    fun e he hu t ht x hx hreg => ((List.pairwise_cons.mp D.apart.1).1 e he hmk hu).1 hreg x hx t ht
  have hdefd : ∀ y, Defd (HoonMap.put s.g.blocks s.g.bo b) y → y ∈ blockDefs b ∨ Defd s.g.blocks y := fun y h => by
    obtain ⟨o, b', hb', hm⟩ := defd_iff.mp h
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
    · exact Or.inl hm
    · exact Or.inr (defd_iff.mpr ⟨o, b', hb0, hm⟩)
  have hgrow : ∀ p c, HoonMap.get s.soft p = some c → ∀ t0, SoftSese s.g.blocks t0 p c →
      SoftSese (HoonMap.put s.g.blocks s.g.bo b) t0 p c := fun p c hc t0 h =>
    h.grow hs St.lab St.jmp (St.soft p c hc).1 fun k b' j hk hb' hj => by
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
      · rcases (hjb j hj).2.1 with h | ⟨-, ⟨-, h⟩⟩
        · exact (D.sese E (List.mem_cons_self ..) j.there h p c hc).ent
        · exact h p c hc
      · exact absurd (St.lab k b' hb0) (Nat.not_lt.mpr hk)
  have hH : DFHold (E' :: Gs)
      ⟨{ s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft⟩ := by
    have hsrc : ∀ a' ∈ E' :: Gs, ∀ z ∈ GMark.held a'.2.2, ∃ a ∈ E :: Gs, z ∈ GMark.held a.2.2 := fun a' ha' z hz => by
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact hHe z hz
      · exact ⟨a', List.mem_cons_of_mem _ ha', hz⟩
    intro a' ha' z hz
    obtain ⟨a, ha, hza⟩ := hsrc a' ha' z hz
    obtain ⟨h1, hu, h2, h3⟩ := D.hold a ha z hza
    refine ⟨Nat.lt_of_lt_of_le h1 hre, hu, fun hd => ?_, fun x => ⟨fun hm => ?_, (h3 x).2⟩⟩
    · obtain ⟨y0, hy0, hd0⟩ := defd_unpM_back hd
      rcases hdefd y0 hd0 with hd1 | hd1
      · have hy1 : y0 = z := (hdd y0 hd1).symm.trans hy0
        exact hdh y0 (Or.inl hd1) a ha (hy1 ▸ hza)
      · exact h2 (hy0 ▸ defd_unpM_of hd1)
    · rcases mem_elsV_cons.mp hm with hm | hm
      · by_cases hx : x = s.g.bo
        · subst hx
          rcases V2 z hm with ⟨x', hx'⟩ | ⟨h | h, -⟩
          · exact (h3 x').1 (mem_elsV_cons.mpr (Or.inl hx'))
          · exact absurd h1 (Nat.not_lt.mpr h)
          · exact hdh z (Or.inr h) a ha hza
        · exact (h3 x).1 (mem_elsV_cons.mpr (Or.inl (V1 x z hx hm)))
      · exact (h3 x).1 (mem_elsV_cons.mpr (Or.inr hm))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ h => by cases h; exact hmk', hH⟩
  · -- defLt
    intro y hy
    obtain ⟨y0, rfl, hd⟩ := defd_unpM_back hy
    show unproxy s.g.cond y0 < re'
    rcases hdefd y0 hd with hd | hd
    · rw [hdd y0 hd]; exact (hdf y0 hd).1
    · exact Nat.lt_of_lt_of_le (D.defLt _ (defd_unpM_of hd)) hre
  · -- unp
    intro y hy
    show unproxy s.g.cond y = y
    rcases hy with hy | ⟨z, hz | hz⟩
    · exact D.unp y (Or.inl (Nat.le_trans hre hy))
    · rcases V4 z y hz with ⟨x', hx'⟩ | ⟨h1 | h1, -⟩
      · exact D.unp y (Or.inr ⟨x', Or.inl hx'⟩)
      · exact D.unp y (Or.inl h1)
      · exact unproxy_none (hU y h1).2.1
    · exact D.unp y (Or.inr ⟨z, Or.inr hz⟩)
  · -- into
    intro k b' j c hb' hj hc
    rw [unpM, get_mapVals] at hb'
    obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb'
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    change HoonMap.get s.soft j0.there = some c at hc
    rcases get_put_cases hb1 with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
    · exfalso
      rcases (hjb j0 hj0).2.1 with h | ⟨-, ⟨hn, -⟩⟩
      · rw [D.ent E (List.mem_cons_self ..) _ h] at hc; cases hc
      · rw [hn] at hc; cases hc
    · exact D.into k (renBlob (unproxy s.g.cond) b1) (renJmp (unproxy s.g.cond) j0) c
        (by rw [unpM, get_mapVals, hb0]; rfl) (by simp only [renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj0) hc
  · -- ent
    intro e he t ht
    rcases List.mem_cons.mp he with rfl | he
    · rw [hE', List.mem_singleton] at ht; subst ht
      cases hc : HoonMap.get s.soft s.g.bo with
      | none => rfl
      | some c => exact absurd (St.soft _ c hc).1 (Nat.lt_irrefl _)
    · exact D.ent e (List.mem_cons_of_mem _ he) t ht
  · -- sese
    intro e he t ht p c hc
    rcases List.mem_cons.mp he with rfl | he
    · rw [hE', List.mem_singleton] at ht; subst ht
      obtain ⟨hp0, hla, hpl⟩ := St.soft p c hc
      obtain ⟨t0, h0⟩ := hss p c hc
      have h0 := hgrow p c hc t0 h0
      refine ⟨h0.head, h0.hd, ⟨fun r => ?_, ?_, ?_⟩, h0.into, h0.plain⟩
      · have r' := (softReg_sameAt hs St.lab St.jmp hp0).mp r
        exact absurd (softReg_lt St.jmp hp0 r') (Nat.lt_irrefl _)
      · show s.g.bo ≠ c.last; omega
      · show s.g.bo ≠ c.plain; omega
    · exact hgrow p c hc t (D.sese e (List.mem_cons_of_mem _ he) t ht p c hc)
  · -- orph
    intro bl' hp' e he t ht hen z hl
    change Post (vOpsL id ((softCalls s.soft).map Prod.snd)) (HoonMap.put s.g.blocks s.g.bo b) bl' at hp'
    change LiveK (mapVals (augBlob (keysTo s.g.cond)) bl')
      (fun x y => unproxy s.g.cond y ∈ elsV (E' :: Gs) x) t z at hl
    obtain ⟨bl0, hp0⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    have hT : vOpsL id ((softCalls s.soft).map Prod.snd) s.g.bo = [] := vOpsL_bo St.lab (headBlk_of_sese hss) (Nat.le_refl _)
    have hpost : ∀ c : Blob, post [] c = c := fun c => by cases c; simp [post]
    have hBo : HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') s.g.bo = some (augBlob (keysTo s.g.cond) b) := by
      rw [get_mapVals, hp' s.g.bo, get_put_self, hT]
      exact congrArg (fun c => some (augBlob (keysTo s.g.cond) c)) (hpost b)
    have hBlt : ∀ x y, RFrom (mapVals (augBlob (keysTo s.g.cond)) bl') x y → x < s.g.bo → y < s.g.bo :=
      fun x y h hx => (hrb x y (rFrom_of_fin (fun k => (fin_augPost hp' k).symm) h) hx).2
    have hB0lt : ∀ x y, RFrom (mapVals (augBlob (keysTo s.g.cond)) bl0) x y → x < s.g.bo → y < s.g.bo :=
      fun x y h hx => rfrom_lt St.jmp (rFrom_of_fin (fun k => (fin_augPost hp0 k).symm) h) hx
    have hag : ∀ x, x < s.g.bo → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') x =
        HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl0) x := fun x hx => by
      rw [get_mapVals, get_mapVals, hp' x, hp0 x, get_put_ne (Nat.ne_of_lt hx)]
    have toOld : ∀ {K : Nat → Nat → Prop} {t1 : Nat}, t1 < s.g.bo →
        LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') K t1 z → LiveK (mapVals (augBlob (keysTo s.g.cond)) bl0) K t1 z :=
      fun ht1 h => h.of_agree fun x hx => (hag x (hBlt _ x hx ht1)).symm
    have toNew : ∀ {K : Nat → Nat → Prop} {t1 : Nat}, t1 < s.g.bo →
        LiveK (mapVals (augBlob (keysTo s.g.cond)) bl0) K t1 z → LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') K t1 z :=
      fun ht1 h => h.of_agree fun x hx => hag x (hB0lt _ x hx ht1)
    have alt1 : (unproxy s.g.cond z < s.g.re ∧ ¬ Defd (unpM s.g) (unproxy s.g.cond z) ∧
          ∀ x, unproxy s.g.cond z ∉ elsV (E :: Gs) x ∧ unproxy s.g.cond z ∉ softV s.soft x) →
        (∀ q, U q → unproxy s.g.cond z ≠ q) → (∀ d ∈ blockDefs b, unproxy s.g.cond z ≠ d) →
        OrphA (E' :: Gs) { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft z :=
      fun ⟨h1, h2, h3⟩ hu hd => by
        refine ⟨Nat.lt_of_lt_of_le h1 hre, fun hy => ?_, fun x => ⟨fun hm => ?_, (h3 x).2⟩⟩
        · obtain ⟨y0, hy0, hd0⟩ := defd_unpM_back hy
          change unproxy s.g.cond y0 = unproxy s.g.cond z at hy0
          rcases hdefd y0 hd0 with hm | hm
          · exact hd y0 hm (hy0.symm.trans (hdd y0 hm))
          · have := defd_unpM_of hm
            rw [hy0] at this
            exact h2 this
        · rcases V4 x _ hm with ⟨x', hx'⟩ | ⟨h2 | h2, -⟩
          · exact (h3 x').1 hx'
          · exact absurd h1 (Nat.not_lt.mpr h2)
          · exact hu _ h2 rfl
    -- a pending-key alternative before the step is one after it (the pending element is in the rest)
    have pend : ∀ t1, RFrom (HoonMap.put s.g.blocks s.g.bo b) t t1 → PendK (E :: Gs) s bl0 t1 z →
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ (E' :: Gs), ∃ t' ∈ gTgts e'.1,
          PendE e' ∧ RFrom (HoonMap.put s.g.blocks s.g.bo b) t t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈ elsV (E' :: Gs) x) t' z) :=
      fun t1 hr1 ⟨hne, e2, he2, t2, ht2, hn2, hr2, hl2⟩ => by
        have ht20 : t2 < s.g.bo := St.tgt e2 he2 t2 ht2
        rcases List.mem_cons.mp he2 with rfl | he2
        · exact (hn2.not_unM hmk).elim
        · refine ⟨hne, e2, List.mem_cons_of_mem _ he2, t2, ht2, hn2, hr1.trans (hRp _ _ hr2),
            (toNew ht20 hl2).mono_on fun x hx hk => ?_⟩
          by_cases hxo : x = s.g.bo
          · exact absurd (hBlt t2 x hx ht20) (by rw [hxo]; exact Nat.lt_irrefl _)
          · exact V1' x _ hk hxo
    -- the alternatives at a target `t1` of an unmarked element before the step that `t` reaches
    have atOld : ∀ e1 ∈ (E :: Gs), ∀ t1 ∈ gTgts e1.1, UnM e1 →
        LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈ elsV (E :: Gs) x) t1 z →
        (∀ q, (U q ∨ q ∈ blockDefs b) → unproxy s.g.cond z ≠ q ∨ PendK (E :: Gs) s bl0 t1 z) →
        RFrom (HoonMap.put s.g.blocks s.g.bo b) t t1 →
        OrphA (E' :: Gs) { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft z ∨
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ (E' :: Gs), ∃ t' ∈ gTgts e'.1,
          PendE e' ∧ RFrom (HoonMap.put s.g.blocks s.g.bo b) t t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈ elsV (E' :: Gs) x) t' z) :=
      fun e1 he1 t1 ht1 hu1 hl1 hu hr1 => by
        have ht10 : t1 < s.g.bo := St.tgt e1 he1 t1 ht1
        have hl0 := toOld ht10 hl1
        by_cases hq : ∃ q, (U q ∨ q ∈ blockDefs b) ∧ unproxy s.g.cond z = q
        · obtain ⟨q, hq, he⟩ := hq
          exact Or.inr (pend t1 hr1 ((hu q hq).resolve_left fun h => h he))
        · rcases D.orph bl0 hp0 e1 he1 t1 ht1 hu1 z hl0 with h1 | h2
          · exact Or.inl (alt1 h1 (fun q hu1 he => hq ⟨q, Or.inl hu1, he⟩) (fun d hd he => hq ⟨d, Or.inr hd, he⟩))
          · exact Or.inr (pend t1 hr1 h2)
    rcases List.mem_cons.mp he with rfl | he
    · -- the new entry `bo`
      rw [hE', List.mem_singleton] at ht
      cases hl with
      | here hb hr hk =>
        rw [ht, hBo] at hb; cases hb
        rcases hrd z (blockRF_of_aug hr) with h | h | ⟨a, ha, hza⟩
        · exact absurd (mem_elsV_cons.mpr (Or.inl h)) (by rw [ht] at hk; exact hk)
        · exact Or.inl h
        · exact Or.inl (orphA_of_holdAt (hH a ha z hza))
      | next hb hj hl' hd hk =>
        rw [ht, hBo] at hb; cases hb
        have hj' : _ ∈ getJmps b.fin := hj
        have hdz : ∀ d ∈ blockDefs b, unproxy s.g.cond z ≠ d := fun d hdm he' => by
          have hdb : d ∈ defsOf b.body := by
            rcases mem_blockDefs.mp hdm with h | h
            · rw [hp] at h; cases h
            · exact h
          by_cases hz : unproxy s.g.cond z = z
          · have hzd : z = d := hz.symm.trans he'
            refine hd (mem_blockDefs_aug_iff.mpr (Or.inr (Or.inr ((mem_defsOf_augOps_iff _).mpr (Or.inl ?_)))))
            rw [hzd]; exact hdb
          · exact hd (mem_blockDefs_aug_iff.mpr (Or.inr (Or.inr ((mem_defsOf_augOps_iff _).mpr
              (Or.inr ⟨d, hdb, mem_keysTo_of (by rw [he', hdd d hdm]) hz⟩)))))
        have hk' := hk; rw [ht] at hk'
        obtain ⟨t1, ht1, hr1, hl1⟩ := (hjb _ hj').2.2 bl' hp' z hk' hd hl'
        exact atOld _ (List.mem_cons_self ..) t1 ht1 hmk hl1
          (fun q hq => Or.inl (hq.elim (fun hq he' => hk' (he' ▸ mem_elsV_cons.mpr (Or.inl (hU q hq).1))) (hdz q)))
          (by rw [ht]; exact RFrom.step get_put_self hj' (hRp _ _ hr1))
    · -- a target of an unmarked element of the rest
      have ht0 : t < s.g.bo := St.tgt e (List.mem_cons_of_mem _ he) t ht
      by_cases ho : OrphA (E' :: Gs) { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft z
      · exact Or.inl ho
      have hl0 : LiveK (mapVals (augBlob (keysTo s.g.cond)) bl')
          (fun x y => unproxy s.g.cond y ∈ elsV (E :: Gs) x) t z :=
        hl.mono_live fun x hx hlx hk0 => by
          have hx' := (hrb _ _ (rFrom_of_fin (fun k => (fin_augPost hp' k).symm) hx) ht0).1
          rcases V3' x _ hk0 with h | ⟨hxg, hq⟩ | hno | hor | hdf
          · exact h
          · exact absurd hx' (hEr e he hen t ht x hxg hq)
          · exact absurd hx' (hno e he hen t ht)
          · exfalso
            apply ho
            have hq : unproxy s.g.cond (unproxy s.g.cond z) = unproxy s.g.cond z :=
              D.unp _ (Or.inr ⟨x, Or.inl hk0⟩)
            unfold OrphA at hor ⊢
            dsimp only at hor ⊢
            rw [hq] at hor
            exact hor
          · -- the block at `x` defines the original before any read: not live at `x`
            exact absurd (toOld (hrb _ _ (rFrom_of_fin (fun k => (fin_augPost hp' k).symm) hx) ht0).2 hlx)
              (hdf.not_live (D.unp _ (Or.inr ⟨x, Or.inl hk0⟩)) rfl hp0)
      exact atOld e (List.mem_cons_of_mem _ he) t ht hen hl0
        (fun q hq => hq.elim (fun hq => (hU q hq).2.2 bl0 hp0 e he t ht hen z (toOld ht0 hl0))
          (fun hd => hdl q hd bl0 hp0 e he t ht hen z (toOld ht0 hl0))) (RFrom.refl _)
  · -- apart: no target of the rest reaches the fresh `bo`; `bo` reaches a target of the rest only through a jump of `b`
    show DFApart (HoonMap.put s.g.blocks s.g.bo b) (E' :: Gs)
    obtain ⟨hA1, hA2⟩ := List.pairwise_cons.mp D.apart.1
    have hA3 : DFApart (HoonMap.put s.g.blocks s.g.bo b) Gs :=
      DFApart.blocks ⟨hA2, (dfSelf_cons.mp D.apart.2).2⟩ fun a ha t hta x hr =>
        (hrb t x hr (St.tgt a (List.mem_cons_of_mem _ ha) t hta)).1
    refine ⟨List.pairwise_cons.mpr ⟨fun a ha hu' hua => ⟨fun _ x hx t hta hr => ?_, fun hreg x hx t hta hr => ?_⟩,
      hA3.1⟩, dfSelf_cons.mpr ⟨fun _ => selfA_one fun x hx t ht => by
        rw [hE', List.mem_singleton] at hx ht; rw [hx, ht], hA3.2⟩⟩
    · rw [hE', List.mem_singleton] at hx; subst hx
      exact Nat.lt_irrefl _ (hrb t _ hr (St.tgt a (List.mem_cons_of_mem _ ha) t hta)).2
    · rw [hE', List.mem_singleton] at hta; subst hta
      have hx0 : x < s.g.bo := St.tgt a (List.mem_cons_of_mem _ ha) x hx
      obtain ⟨b', j, hb', hj, hr'⟩ := rfrom_inv hr (Nat.ne_of_gt hx0)
      rw [get_put_self] at hb'; cases hb'
      have hjl : j.there < s.g.bo :=
        (hjb j hj).2.1.elim (fun h => St.tgt _ (List.mem_cons_self ..) _ h) fun h => h.1
      have hr0 := (hrb _ _ hr' hjl).1
      by_cases hjt : j.there ∈ gTgts E.1
      · exact (hA1 a ha hmk hua).2 hreg x hx _ hjt hr0
      · exact hjo j hj hjt a ha hua hreg x hx hr0

/-- **`dfG_emitBlk` at a quiet block that jumps to every old target** (track O51f's statement; the instance
with no definition and the end reading fresh registers the new top kills at `bo`).  Track O51x: a body that defines
nothing and reads first only registers that are orphans after the step (`hro`; was a quiet body: the hint epilogues
`%hde tag toke`, `%hme b subV` read the fresh token, the fresh sub-need); track DF4: or registers a ghost of the
new stack holds (`DFG.hold` keeps them orphans through the step). -/
theorem dfG_emitTop [MapKeys Map] {Γ : Type} [GMark Γ] {b : Blob} {E E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {re' : Nat} (hp : b.par = []) (hbd : ∀ op ∈ b.body, aliasDst op = Option.none)
    (hro : ∀ z, OpsRF b.body z → OrphA (E' :: Gs)
      { s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft z ∨
      ∃ a ∈ E' :: Gs, z ∈ GMark.held a.2.2)
    (hjb : ∀ j ∈ getJmps b.fin, j.args = [] ∧ j.there ∈ gTgts E.1)
    (hE' : gTgts E'.1 = [s.g.bo])
    (hre : s.g.re ≤ re') (hrd : ∀ z ∈ finRegs b.fin, s.g.re ≤ z ∧ TW (elEs E') s.g.bo z)
    (D : DFG (E :: Gs) s) (St : DFSide (E :: Gs) s)
    (hmk' : UnM E')
    (hss : ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c)
    (V1 : ∀ x q, x ≠ s.g.bo → TW (elEs E') x q → TW (elEs E) x q)
    (V2 : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨ (s.g.re ≤ q ∧ q < re'))
    (V3 : ∀ x q, TW (elEs E) x q → TW (elEs E') x q ∨ (x ∈ gTgts E.1 ∧ TW (elEs E') s.g.bo q))
    (hHe : ∀ z ∈ GMark.held E'.2.2, ∃ a ∈ E :: Gs, z ∈ GMark.held a.2.2 := by
      exact fun z hz => ⟨_, List.mem_cons_self .., hz⟩) :
    DFG (E' :: Gs) ⟨{ s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft⟩ := by
  have hnd : ∀ d, d ∉ blockDefs b := fun d hd => by
    rcases mem_blockDefs.mp hd with hd | hd
    · rw [hp] at hd; cases hd
    · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp hd
      rw [hbd op hop] at hd; cases hd
  refine dfG_emitBlk (U := fun _ => False) (hdh := fun d hd => hd.elim (fun h => absurd h (hnd d)) False.elim)
    (hHe := hHe) hp (fun d hd => absurd hd (hnd d)) (fun d hd => absurd hd (hnd d))
    (fun z hz => ?_) (fun j hj => ⟨(hjb j hj).1, Or.inl (hjb j hj).2, liveOut_tgt (hjb j hj).2 V3⟩)
    (fun j hj hn => absurd (hjb j hj).2 hn) hE' hre D St
    hmk' hss (fun _ h => h.elim) V1 (fun q hq => (V2 q hq).imp_right fun h => ⟨Or.inl h.1, h.2⟩)
    fun x q h => (V3 x q h).imp_right fun h => Or.inl h.1
  rcases hz with ⟨-, hz | ⟨-, hz⟩⟩
  · exact Or.inr (hro z hz)
  · obtain ⟨h1, h2⟩ := hrd z hz
    left; rw [D.unp z (Or.inl h1)]; exact h2

/-- **`DFSide` after `dfG_emitBlk`'s step** (track O51f; track O51t: any body): the state facts at the new stack
and state, from the old ones and the step's premises (the block's reads and definitions below `re'`, its jumps
below `bo`, the new trees below `re'`).  The first stage of the two-stage steps (`+copy`, `+split`, `+into`,
`+mede`: a hop, then a walk of ops in front with `dfG_neutral` over the new stack) reads it. -/
theorem dfSide_emitBlk [MapKeys Map] {Γ : Type} {b : Blob} {E E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {re' : Nat} (hp : b.par = []) (hdf : ∀ d ∈ blockDefs b, d < re') (hrd : ∀ z, BlockRF b z → z < re')
    (hjb : ∀ j ∈ getJmps b.fin, j.there < s.g.bo) (hE' : gTgts E'.1 = [s.g.bo]) (hre : s.g.re ≤ re')
    (St : DFSide (E :: Gs) s) (hss : ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c)
    (V1 : ∀ x q, x ≠ s.g.bo → TW (elEs E') x q → TW (elEs E) x q)
    (V2 : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨ q < re') :
    DFSide (E' :: Gs)
      ⟨{ s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft⟩ := by
  have hV : ∀ x q, TW (elEs E') x q → q < re' := fun x q h => by
    by_cases hx : x = s.g.bo
    · subst hx
      rcases V2 q h with ⟨x', hx'⟩ | h2
      · exact Nat.lt_of_lt_of_le (St.vlt x' q (Or.inr (mem_elsV_cons.mpr (Or.inl hx')))) hre
      · exact h2
    · exact Nat.lt_of_lt_of_le (St.vlt x q (Or.inr (mem_elsV_cons.mpr (Or.inl (V1 x q hx h))))) hre
  refine ⟨St.drop, fun k b' hb' => ?_, fun k b' j hb' hj => ?_, fun e he t ht => ?_, fun z q h => ?_,
    fun z q hz => ?_, fun o c hc => ?_, fun x b' z hb' h => ?_, fun r w l hc => Nat.lt_of_lt_of_le (St.cond r w l hc) hre,
    fun o c hc => ?_⟩
  · rcases get_put_cases hb' with ⟨rfl, -⟩ | ⟨-, hb0⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (St.lab k b' hb0)
  · rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
    · exact Nat.lt_succ_of_lt (hjb j hj)
    · exact Nat.lt_succ_of_lt (St.jmp k b' j hb0 hj)
  · rcases List.mem_cons.mp he with rfl | he
    · rw [hE', List.mem_singleton] at ht; subst ht; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (St.tgt e (List.mem_cons_of_mem _ he) t ht)
  · rcases h with h | h
    · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inl h)) hre
    · rcases mem_elsV_cons.mp h with h | h
      · exact hV z q h
      · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inr (mem_elsV_cons.mpr (Or.inr h)))) hre
  · have hz' : s.g.bo + 1 ≤ z := hz
    have hz0 : s.g.bo ≤ z := Nat.le_of_succ_le hz'
    have hne : z ≠ s.g.bo := by omega
    refine ⟨(St.vbo z q hz0).1, fun h => ?_⟩
    rcases mem_elsV_cons.mp h with h | h
    · exact (St.vbo z q hz0).2 (mem_elsV_cons.mpr (Or.inl (V1 z q hne h)))
    · exact (St.vbo z q hz0).2 (mem_elsV_cons.mpr (Or.inr h))
  · obtain ⟨h1, h2, h3⟩ := St.soft o c hc
    exact ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, Nat.lt_succ_of_lt h3⟩
  · rcases get_put_cases hb' with ⟨rfl, hbb⟩ | ⟨-, hb0⟩
    · rw [hbb] at h
      change BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) s.g.bo) b) z ∨
        z ∈ blockDefs (post (vOpsL id ((softCalls s.soft).map Prod.snd) s.g.bo) b) at h
      rw [vOpsL_bo St.lab (headBlk_of_sese hss) (Nat.le_refl _)] at h
      simp only [post, List.append_nil] at h
      rcases h with h | h
      · exact hrd z h
      · exact hdf z h
    · exact Nat.lt_of_lt_of_le (St.ment x b' z hb0 h) hre
  · obtain ⟨b0, hb0, hf⟩ := St.head o c hc
    refine ⟨b0, ?_, hf⟩
    show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) c.head = some b0
    rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (St.lab _ _ hb0))]; exact hb0

/-- **`DFSide` after `dfG_emitTop`'s step** (track O51f's statement): `dfSide_emitBlk` at a block that defines nothing
and reads first below `re'` (track O51x: was a quiet block). -/
theorem dfSide_emitTop [MapKeys Map] {Γ : Type} {b : Blob} {E E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {re' : Nat} (hp : b.par = []) (hbd : ∀ op ∈ b.body, aliasDst op = Option.none) (hro : ∀ z, OpsRF b.body z → z < re')
    (hjb : ∀ j ∈ getJmps b.fin, j.args = [] ∧ j.there ∈ gTgts E.1) (hE' : gTgts E'.1 = [s.g.bo])
    (hre : s.g.re ≤ re') (hrd : ∀ z ∈ finRegs b.fin, s.g.re ≤ z ∧ TW (elEs E') s.g.bo z)
    (St : DFSide (E :: Gs) s) (hss : ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c)
    (V1 : ∀ x q, x ≠ s.g.bo → TW (elEs E') x q → TW (elEs E) x q)
    (V2 : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨ (s.g.re ≤ q ∧ q < re')) :
    DFSide (E' :: Gs)
      ⟨{ s.g with re := re', bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft⟩ := by
  have V2' : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨ q < re' := fun q hq => (V2 q hq).imp_right And.right
  refine dfSide_emitBlk hp (fun d hd => ?_) (fun z hz => ?_)
    (fun j hj => St.tgt _ (List.mem_cons_self ..) _ (hjb j hj).2) hE' hre St hss V1 V2'
  · exfalso
    rcases mem_blockDefs.mp hd with hd | hd
    · rw [hp] at hd; cases hd
    · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp hd
      rw [hbd op hop] at hd; cases hd
  · rcases hz with ⟨-, hz | ⟨-, hz⟩⟩
    · exact hro z hz
    · obtain ⟨-, h2⟩ := hrd z hz
      rcases V2' z h2 with ⟨x, hx⟩ | h
      · exact Nat.lt_of_lt_of_le (St.vlt x z (Or.inr (mem_elsV_cons.mpr (Or.inl hx)))) hre
      · exact h

/-- **The trees of a forest moved from `th` to a fresh `o`** (track O51g; factored out of `dfG_hop`):
`dfG_emitTop`'s `V1`-`V3` at `E := (next laz th, R)`, `E' := (next laz' (jmp0 o), R')`, when the new
forest has the old one's registers at every label when both are rooted at `o` (`hfe`). -/
theorem hopV {Γ : Type} {laz laz' : Lazy S} {th : Jmp} {R R' : List (Lazy S)} {γ : Γ} {o : Nat}
    (hfe : ∀ z q, TW (fEs (laz' :: R') o) z q ↔ TW (fEs (laz :: R) o) z q) :
    (∀ x q, x ≠ o → TW (elEs ((CGoalL.next laz' (jmp0 o), R', γ) : GEl S Γ)) x q →
      TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) x q) ∧
    (∀ q, TW (elEs ((CGoalL.next laz' (jmp0 o), R', γ) : GEl S Γ)) o q →
      ∃ x, TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) x q) ∧
    (∀ x q, TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) x q →
      TW (elEs ((CGoalL.next laz' (jmp0 o), R', γ) : GEl S Γ)) x q ∨
        (x ∈ gTgts (CGoalL.next laz th : CGoalL S) ∧ TW (elEs ((CGoalL.next laz' (jmp0 o), R', γ) : GEl S Γ)) o q)) := by
  refine ⟨fun x q hx hq => ?_, fun q hq => ?_, fun x q hq => ?_⟩
  · rw [elEs_nextF] at hq ⊢
    rcases tw_fEs_move (t := th.there) ((hfe _ _).mp hq) with hq | ⟨rfl, -⟩
    · exact hq
    · exact absurd rfl hx
  · rw [elEs_nextF] at hq
    rcases tw_fEs_move (t := th.there) ((hfe _ _).mp hq) with hq | ⟨-, hq⟩
    · exact ⟨_, by rw [elEs_nextF]; exact hq⟩
    · exact ⟨_, by rw [elEs_nextF]; exact hq⟩
  · rw [elEs_nextF] at hq
    rcases tw_fEs_move (t := o) hq with hq1 | ⟨rfl, hq2⟩
    · exact Or.inl (by rw [elEs_nextF]; exact (hfe _ _).mpr hq1)
    · exact Or.inr ⟨List.mem_singleton_self _, by rw [elEs_nextF]; exact (hfe _ _).mpr hq2⟩

/-- **`+emit` of a hop block to the top's target keeps `DFG`** with the tree moved to the new label
(track O51d; `kuStepsGS_of`'s `hhop`): `dfG_emitTop` at a hop block (track O51f), the top's forest moved
from the target `th` to the new label `o`, which hops to `th`.  Track O51e: the new top's forest
`laz' :: R'` is any forest with the old one's registers at every label when both are rooted at `o`
(`hfe`; the hop keeps the forest, `+lazy-bound`, `+past-if`, `+past` wrap it).  Premises beyond
`DFSide`: the hop block's body defines nothing and reads first only orphans after the step (`hbd`, `hro`;
track O51x: was "no register", false at the hint epilogues `%hde tag toke` and `%hme b subV`; the field `hop` admits any
body).  Track DF2: the run fact `hent` (the top's target an entry of the stack) is gone. -/
theorem dfG_hop [MapKeys Map] {Γ : Type} [GMark Γ] {b : Blob} {laz laz' : Lazy S} {th : Jmp} {R R' : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {s' : GenSf Map}
    (hp : b.par = []) (hbd : ∀ op ∈ b.body, aliasDst op = Option.none)
    (hro : ∀ z, OpsRF b.body z → OrphA ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) s'.g s'.soft z ∨
      ∃ a ∈ (CGoalL.next laz' (jmp0 o), R', γ) :: Gs, z ∈ GMark.held a.2.2)
    (hth : NoA th) (hf : b.fin = Termin.hop th) (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hfe : ∀ z q, TW (fEs (laz' :: R') o) z q ↔ TW (fEs (laz :: R) o) z q) :
    DFG ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨rfl, rfl⟩ := emit_eq e' St.drop
  have hth' : th.args = [] := hth
  have hj1 : ∀ j ∈ getJmps b.fin, j = th := fun j hj => by
    rw [hf] at hj; simpa [getJmps] using hj
  exact dfG_emitTop (E := (CGoalL.next laz th, R, γ)) (re' := s.g.re) hp hbd hro
    (fun j hj => by rw [hj1 j hj]; exact ⟨hth', List.mem_singleton_self _⟩) rfl
    (Nat.le_refl _) (fun z hz => by rw [hf] at hz; simp [finRegs, jmpRegs, hth'] at hz) D St
    D.mk0
    (fun p c hc => ⟨th.there, D.sese _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _) p c hc⟩)
    (hopV (γ := γ) hfe).1 (fun q hq => Or.inl ((hopV (γ := γ) hfe).2.1 q hq)) (hopV (γ := γ) hfe).2.2


/-- **`DFSide` after `dfG_hop`'s step** (track O51g): `dfSide_emitTop` at a hop block (`hopV`); `hss` from
`DFSt.sese` at the old top's target. -/
theorem dfSide_hop [MapKeys Map] {Γ : Type} [GMark Γ] {b : Blob} {laz laz' : Lazy S} {th : Jmp} {R R' : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {s' : GenSf Map}
    (hp : b.par = []) (hbd : ∀ op ∈ b.body, aliasDst op = Option.none) (hro : ∀ z, OpsRF b.body z → z < s.g.re)
    (hth : NoA th) (hf : b.fin = Termin.hop th) (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hfe : ∀ z q, TW (fEs (laz' :: R') o) z q ↔ TW (fEs (laz :: R) o) z q) :
    DFSide ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨rfl, rfl⟩ := emit_eq e' St.drop
  have hth' : th.args = [] := hth
  exact dfSide_emitTop (E := (CGoalL.next laz th, R, γ)) (re' := s.g.re) hp hbd hro
    (fun j hj => by rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
                    exact ⟨hth', List.mem_singleton_self _⟩) rfl
    (Nat.le_refl _) (fun z hz => by rw [hf] at hz; simp [finRegs, jmpRegs, hth'] at hz) St
    (fun p c hc => ⟨th.there, D.sese _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _) p c hc⟩)
    (hopV (γ := γ) hfe).1 (fun q hq => Or.inl ((hopV (γ := γ) hfe).2.1 q hq))

#check @not_softSese_headLast
#check @not_dfSt_softNew
#check @LiveK.mono_on
#check @LiveK.mono_live
#check @DefAt
#check @DefAt.not_live
#check @rFrom_of_fin
#check @fin_augPost
#check @augOps_quiet
#check @vOpsL_bo
#check @dfG_emitTop
#check @dfSide_emitTop
#check @Untouched
#check @OutL
#check @LiveK.reads
#check @LiveK.of_agree
#check @Untouched.ne_live
#check @LiveOut
#check @liveOut_tgt
#check @dfG_emitBlk
#check @dfSide_emitBlk
#print axioms dfG_emitBlk
#print axioms dfSide_emitBlk
#check @dfG_hop
#check @hopV
#check @dfSide_hop
#print axioms dfG_hop

/-! ## The wrapped tree steps: `+lazy-bound`, `+past-if`, `+past` (track O51e) -/

/-- **`DFG` at a state with the same blocks, `cond` and soft map and `re` grown** (track O51v: `DFG.of_same`
generalized over `re`; `+re` grows it, the `%1` constant at `%done`). -/
theorem DFG.of_reLe {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} (h : DFG Gs s) (hs : s'.soft = s.soft)
    (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hr : s.g.re ≤ s'.g.re) : DFG Gs s' := by
  have hu : unpM s'.g = unpM s.g := by simp only [unpM, hb, hc]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, by rw [hb]; exact h7, h8, fun e he z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := h9 e he z hz
    exact ⟨Nat.lt_of_lt_of_le a1 hr, by rw [hc]; exact a2, by rw [hu]; exact a3, by rw [hs]; exact a4⟩⟩
  · rw [hu]; exact fun y hy => Nat.lt_of_lt_of_le (h1 y hy) hr
  · rw [hc, hs]; exact fun y hy => h2 y (hy.imp_left (Nat.le_trans hr))
  · rw [hu, hs]; exact h3
  · rw [hs]; exact h4
  · rw [hs, hb]; exact h5
  · unfold DFOrph; rw [hs, hu, hb, hc]
    intro bl hp e he t ht hen z hl
    exact (h6 bl hp e he t ht hen z hl).imp_left fun h => ⟨Nat.lt_of_lt_of_le h.1 hr, h.2⟩

/-- **`DFG` at a state with the same blocks, `cond`, `re` and soft map** (`+set-tag` changes the tags
only): `DFG.of_reLe` at the same `re` (kept by name: O51q's `DFEndForkLoop.lean` calls it). -/
theorem DFG.of_same {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} (h : DFG Gs s) (hs : s'.soft = s.soft)
    (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hr : s'.g.re = s.g.re) : DFG Gs s' :=
  h.of_reLe hs hb hc (Nat.le_of_eq hr.symm)

/-- **`DFSide` at a state with the same blocks, `cond`, `bo`, drop and soft map, `re` grown** (`+set-tag` changes
the tags only; `DFG.of_reLe` for `DFSide`; track O51v: over `re`, `+re` grows it). -/
theorem DFSide.of_same {Γ : Type} {Gs : List (GEl S Γ)} {s s' : GenSf Map} (h : DFSide Gs s)
    (hs : s'.soft = s.soft) (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hr : s.g.re ≤ s'.g.re)
    (hbo : s'.g.bo = s.g.bo) (hd : s'.g.drop = s.g.drop) : DFSide Gs s' where
  drop := hd.trans h.drop
  lab k b hk := by rw [hbo]; rw [hb] at hk; exact h.lab k b hk
  jmp k b j hk hj := by rw [hbo]; rw [hb] at hk; exact h.jmp k b j hk hj
  tgt e he t ht := by rw [hbo]; exact h.tgt e he t ht
  vlt z q hq := by rw [hs] at hq; exact Nat.lt_of_lt_of_le (h.vlt z q hq) hr
  vbo z q hz := by rw [hs]; rw [hbo] at hz; exact h.vbo z q hz
  soft o c hc' := by rw [hbo]; rw [hs] at hc'; exact h.soft o c hc'
  ment x b z hx hz := by rw [hb] at hx; rw [hs] at hz; exact Nat.lt_of_lt_of_le (h.ment x b z hx hz) hr
  cond r w l hrl := by rw [hc] at hrl; exact Nat.lt_of_lt_of_le (h.cond r w l hrl) hr
  head o c hc' := by rw [hb]; rw [hs] at hc'; exact h.head o c hc'

theorem setTag_cond {o : Nat} {region : List Nat} {g g' : Comp.Gen Map} {u : Unit}
    (e : (setTag o region : CM Map Unit) g = some (u, g')) : g'.cond = g.cond := by
  simp only [setTag, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  split <;> rfl

/-- **A wrapped root has the old registers at every label, both ways** (track O51e; `tw_wrap` is one
way): a bunt root at `o` over a bond at `o` with the old sure need, whose entries with the other bonds'
and forks' are the old entries. -/
theorem tw_wrap_iff {laz Y : Lazy S} {o : Nat} {F : List (ForkE S)} {B : List (Nat × Lazy S)} (hY : Y.sure = laz.sure)
    (hs : ∀ e, e ∈ entries Y ++ bondEntries B ++ forkEntries F ↔ e ∈ entries laz) (R : List (Lazy S)) (z q : Nat) :
    TW (fEs (mk Sure.bunt F ((o, Y) :: B) :: R) o) z q ↔ TW (fEs (laz :: R) o) z q := by
  refine ⟨fun hw => tw_wrap (wrapEs_tw (wrapEs hY fun e he => (hs e).mp he)) hw, fun hw => ?_⟩
  obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
  rcases List.mem_cons.mp hl with rfl | hl
  · refine tw_fEs.mpr ⟨_, List.mem_cons_self .., ?_⟩
    rcases tw_treeEs.mp hwl with ⟨rfl, hq⟩ | ⟨e, he, h1, h2⟩
    · refine ⟨(z, Y), ?_, rfl, by rw [hY]; exact hq⟩
      rw [mem_treeEs_mk]; exact Or.inr (Or.inl (by simp [bondEntries]))
    · have he' := (hs e).mpr he
      refine ⟨e, ?_, h1, h2⟩
      rw [mem_treeEs_mk]
      simp only [List.mem_append] at he'
      rcases he' with (h | h) | h
      · exact Or.inr (Or.inl (by simp [bondEntries, h]))
      · exact Or.inr (Or.inl (by simp [bondEntries, h]))
      · exact Or.inr (Or.inr h)
  · exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩

/-- **A hop block to the top's target, then `+set-tag`**, keeps `DFG` and `DFSide` with the top's forest replaced
by one with the same registers at every label at the new label (`dfG_hop`, `dfSide_hop` with no body, then
`DFG.of_same`, `DFSide.of_same`): the shared step of `+lazy-bound`, `+past-if`, `+past` (track O51x: with `DFSide`). -/
theorem dfGS_hopTag [MapKeys Map] {Γ : Type} [GMark Γ] {laz laz' : Lazy S} {th : Jmp} {R R' : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} {region : List Nat} {o : Nat} {u : Unit} {g1 g2 : Comp.Gen Map}
    (hth : NoA th) (e1 : (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) s.g = some (o, g1))
    (e2 : (setTag o region : CM Map Unit) g1 = some (u, g2))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hfe : ∀ z q, TW (fEs (laz' :: R') o) z q ↔ TW (fEs (laz :: R) o) z q) :
    DFG ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) ⟨g2, s.soft⟩ ∧
      DFSide ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) ⟨g2, s.soft⟩ := by
  have e1' : liftS (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) s = some (o, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [e1]; rfl
  have D1 := dfG_hop rfl (fun _ h => by cases h) (fun _ h => by cases h) hth rfl e1' D St hfe
  have St1 := dfSide_hop rfl (fun _ h => by cases h) (fun _ h => by cases h) hth rfl e1' D St hfe
  obtain ⟨hb, hbo, hre, hdr⟩ := setTag_eq e2
  exact ⟨D1.of_same rfl hb (setTag_cond e2) hre,
    St1.of_same (s' := ⟨g2, s.soft⟩) rfl hb (setTag_cond e2) (Nat.le_of_eq hre.symm) hbo hdr⟩

/-- **`hlazyBound` of `kuStepsGS_of` at `DFG`, with `DFSide`** (track O51e; O51x: `DFSide`): the goal's tree under a bunt root at the
fresh hop `o` (`tw_wrap_iff`), the riders moved to `o`.  Premise beyond the field: `DFSide`. -/
theorem dfGS_lazyBound [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (Comp.lazyBound nex region) s = some (x, s')) (D : DFG ((nex.goal, R, γ) :: Gs) s)
    (St : DFSide ((nex.goal, R, γ) :: Gs) s) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold Comp.lazyBound at e'
  obtain ⟨o, g1, e1, e0⟩ := bind_some e'
  obtain ⟨u, g2, e2, e0⟩ := bind_some e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact dfGS_hopTag (laz := nex.laz) (th := nex.th) hn e1 e2 D St
      (tw_wrap_iff (laz := nex.laz) (Y := nex.laz) (F := []) (B := []) rfl
        (fun e => by simp [bondEntries, forkEntries]) R)
  · rename_i hne; exact absurd hn hne

/-- **`hpastIf` of `kuStepsGS_of` at `DFG`, with `DFSide`** (track O51e; O51x: `DFSide`): the goal kept, or its sure need moved to the
bond entry at the fresh hop (forks and bonds kept), the riders moved there.  Premises as
`dfGS_lazyBound`. -/
theorem dfGS_pastIf [MapKeys Map] {Γ : Type} [GMark Γ] (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map)
    (x : NextL S) (s' : GenSf Map) (e : liftS (pastIfL snd nex nom region) s = some (x, s'))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold pastIfL at e'
  split at e'
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨D, St⟩
  · obtain ⟨o, g1, e1, e0⟩ := bind_some e'
    obtain ⟨u, g2, e2, e0⟩ := bind_some e0
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact dfGS_hopTag (laz := nex.laz) (th := nex.th) hn e1 e2 D St
      (tw_wrap_iff (laz := nex.laz) (Y := mk nex.laz.sure [] []) (F := nex.laz.fork) (B := nex.laz.bond) rfl
        (fun e => by simp [entries_parts nex.laz, entries, bondEntries, forkEntries]) R)

/-- **`hpast` of `kuStepsGS_of` at `DFG`, with `DFSide`** (track O51e; O51x: `DFSide`): the goal kept, or its sure need and forks moved
to the bond entry at the fresh hop (bonds kept), the riders moved there.  Premises as `dfGS_lazyBound`. -/
theorem dfGS_past [MapKeys Map] {Γ : Type} [GMark Γ] (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map)
    (x : NextL S) (s' : GenSf Map) (e : liftS (pastL cod nex nom region) s = some (x, s'))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold pastL at e'
  split at e'
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨D, St⟩
  · cases hh : hinted cod nom with
    | none => simp [hh] at e'
    | some b =>
    cases b with
    | false =>
      simp only [hh, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨D, St⟩
    | true =>
      simp only [hh] at e'
      obtain ⟨o, g1, e1, e0⟩ := bind_some e'
      obtain ⟨u, g2, e2, e0⟩ := bind_some e0
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact dfGS_hopTag (laz := nex.laz) (th := nex.th) hn e1 e2 D St
        (tw_wrap_iff (laz := nex.laz) (Y := mk nex.laz.sure nex.laz.fork []) (F := []) (B := nex.laz.bond) rfl
          (fun e => by simp [entries_parts nex.laz, entries, bondEntries, forkEntries, or_comm]) R)

#check @DFG.of_same
#check @setTag_cond
#check @tw_wrap_iff
#check @dfGS_hopTag
#check @dfGS_lazyBound
#check @dfGS_pastIf
#check @dfGS_past
#print axioms dfGS_past


/-! ## `+simple-next` (track O51f) -/

/-- **The registers of an element per label** (track O51f): the goal's tree's, and every rider's root at
each target of the goal and its entries. -/
theorem tw_elEs_iff {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {z q : Nat} :
    TW (elEs ((G, R, γ) : GEl S Γ)) z q ↔ TW (gTree G) z q ∨
      ∃ l ∈ R, (z ∈ gTgts G ∧ q ∈ flattenNeed l.sure.ned) ∨ TW (entries l) z q := by
  simp only [elEs, tw_append]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
    refine ⟨l, hl, ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      have h1' : t = z := h1
      subst h1'
      exact Or.inl ⟨ht, h2⟩
    · exact Or.inr ⟨p, hp, h1, h2⟩
  · rintro ⟨l, hl, ⟨hz, hq⟩ | ⟨p, hp, h1, h2⟩⟩
    · exact ⟨(z, l), List.mem_flatMap.mpr ⟨l, hl, List.mem_append_left _ (List.mem_map_of_mem hz)⟩, rfl, hq⟩
    · exact ⟨p, List.mem_flatMap.mpr ⟨l, hl, List.mem_append_right _ hp⟩, h1, h2⟩

/-- **What `dfGS_simpleNext` asks beyond the field** (track O51x; O51v's `LeafRun.axis`): a `%done` goal has no
rider, and at `%done` every soft entry has its structural facts at some label.  Track DF2: the middle component
(the top's targets are entries of the stack) is gone. -/
abbrev SimpleRun {Γ : Type} (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop :=
  (goal = CGoalL.done → R = []) ∧
    (goal = CGoalL.done → ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c)

/-- **`hsimpleNext` of `kuStepsGS_of` at `DFG`** (track O51f): a `%next` goal is kept; `%done` (no rider)
becomes a `%next` goal at a fresh `%don` block that reads the fresh register, the goal's one register;
`%pick` becomes a `%next` goal at a fresh `%brn` block that reads the fresh register and jumps to both
targets, the riders moved from the targets to it.  Both are `dfG_emitTop` at `re' := re + 1`.  Premises
beyond `DFSide`: a `%done` goal has no rider (`hR`: `DI.el`'s `ElOK`), and at `%done` every soft entry has its
structural facts at some label (`hss`:
`DFSt.sese` gives them only at the stack's targets, and the stack may have none). -/
theorem dfGS_simpleNext [MapKeys Map] {Γ : Type} [GMark Γ] (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hg : GoalJ NoA goal) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (simpleNextL goal) s = some (x, s')) (D : DFG ((goal, R, γ) :: Gs) s)
    (St : DFSide ((goal, R, γ) :: Gs) s) (hR : goal = CGoalL.done → R = [])
    (hss : goal = CGoalL.done → ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hr1 : s.g.re ≤ s.g.re + 1 := Nat.le_succ _
  have hstate : ∀ b : Blob, ({ s.g with re := s.g.re + 1 } : Comp.Gen Map).emitted b =
      { s.g with re := s.g.re + 1, bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } := fun b => by
    simp only [Gen.emitted, St.drop, Bool.false_eq_true, if_false]
  have hroot : ∀ R0 : List (Lazy S), TW (elEs ((CGoalL.next (ofSure (lazyReg (S := S) s.g.re)) (jmp0 s.g.bo), R0, γ) :
      GEl S Γ)) s.g.bo s.g.re := fun R0 => by
    rw [elEs_nextF]
    exact tw_fEs.mpr ⟨_, List.mem_cons_self .., tw_treeEs.mpr (Or.inl ⟨rfl, by simp [ofSure, lazyReg, flattenNeed]⟩)⟩
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨D, St⟩
  | done =>
    have hR0 := hR rfl; subst hR0
    rw [simpleNextL_done, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [hstate]
    refine ⟨dfG_emitTop (E := ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ))
      (E' := (CGoalL.next (ofSure (lazyReg s.g.re)) (jmp0 s.g.bo), [], γ)) rfl (fun _ h => by cases h) (fun _ h => by cases h)
      (fun j hj => by simp [getJmps] at hj) rfl hr1
      ?hrd D St D.mk0 (hss rfl) ?V1 ?V2 ?V3,
      dfSide_emitTop (E := ((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ))
      (E' := (CGoalL.next (ofSure (lazyReg s.g.re)) (jmp0 s.g.bo), [], γ)) rfl (fun _ h => by cases h) (fun _ h => by cases h)
      (fun j hj => by simp [getJmps] at hj) rfl hr1 ?hrd St (hss rfl) ?V1 ?V2⟩
    · intro z hz
      simp only [finRegs, List.mem_singleton] at hz; subst hz
      exact ⟨Nat.le_refl _, hroot []⟩
    · intro x q hx hq
      rw [elEs_nextF] at hq
      obtain ⟨l, hl, hw⟩ := tw_fEs.mp hq
      rcases List.mem_singleton.mp hl with rfl
      exact absurd (tw_lazyReg hw).1 hx
    · intro q hq
      rw [elEs_nextF] at hq
      obtain ⟨l, hl, hw⟩ := tw_fEs.mp hq
      rcases List.mem_singleton.mp hl with rfl
      obtain ⟨-, rfl⟩ := tw_lazyReg hw
      exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · intro x q hq
      exact absurd hq (by simp [elEs, gTree, TW])
  | pick y n =>
    obtain ⟨hy, hn⟩ := goalJ_pick_iff.mp hg
    have hy' : y.args = [] := hy
    have hn' : n.args = [] := hn
    rw [simpleNextL_pick, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [hstate]
    refine ⟨dfG_emitTop (E := (CGoalL.pick y n, R, γ)) (E' := (CGoalL.next (ofSure (lazyReg s.g.re)) (jmp0 s.g.bo), R, γ))
      rfl (fun _ h => by cases h) (fun _ h => by cases h) ?pjb rfl hr1 ?prd D St D.mk0
      (fun p c hc => ⟨y.there, D.sese _ (List.mem_cons_self ..) y.there (by simp [gTgts]) p c hc⟩) ?pV1 ?pV2 ?pV3,
      dfSide_emitTop (E := (CGoalL.pick y n, R, γ)) (E' := (CGoalL.next (ofSure (lazyReg s.g.re)) (jmp0 s.g.bo), R, γ))
      rfl (fun _ h => by cases h) (fun _ h => by cases h) ?pjb rfl hr1 ?prd St
      (fun p c hc => ⟨y.there, D.sese _ (List.mem_cons_self ..) y.there (by simp [gTgts]) p c hc⟩) ?pV1 ?pV2⟩
    · intro j hj
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨hy', by simp [gTgts]⟩
      · exact ⟨hn', by simp [gTgts]⟩
    · intro z hz
      simp only [finRegs, jmpRegs, hy', hn', List.filterMap_nil, List.append_nil, List.mem_singleton] at hz
      subst hz
      exact ⟨Nat.le_refl _, hroot R⟩
    · intro x q hx hq
      rw [elEs_nextF] at hq
      obtain ⟨l, hl, hw⟩ := tw_fEs.mp hq
      rcases List.mem_cons.mp hl with rfl | hl
      · exact absurd (tw_lazyReg hw).1 hx
      · rcases tw_treeEs.mp hw with ⟨h1, -⟩ | hw
        · exact absurd h1 hx
        · exact tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inr hw⟩)
    · intro q hq
      rw [elEs_nextF] at hq
      obtain ⟨l, hl, hw⟩ := tw_fEs.mp hq
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨-, rfl⟩ := tw_lazyReg hw
        exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hw
        · exact Or.inl ⟨y.there, tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inl ⟨by simp [gTgts], hq⟩⟩)⟩
        · exact Or.inl ⟨_, tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inr hw⟩)⟩
    · intro x q hq
      rcases tw_elEs_iff.mp hq with hq | ⟨l, hl, ⟨hx, hq⟩ | hw⟩
      · exact absurd hq (by simp [gTree, TW])
      · exact Or.inr ⟨hx, by
          rw [elEs_nextF]
          exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩)⟩⟩
      · exact Or.inl (by
          rw [elEs_nextF]
          exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, tw_treeEs.mpr (Or.inr hw)⟩)

#check @tw_elEs_iff
#check @dfGS_simpleNext
#print axioms dfGS_simpleNext


/-! ## The law `drop`: a tree with no need -/

mutual
/-- **A tree that `+none-equivalent` accepts has no register** (track O51d): every entry's sure need is
`~`. -/
theorem allE_noneL : ∀ (l : Lazy S) (t : Nat), noneEquivalentL l = true →
    AllE (fun _ sur => flattenNeed sur.ned = []) ((t, l) :: entries l)
  | mk sur fk bd, t, h => by
    simp only [noneEquivalentL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, -⟩, hf⟩, hb⟩ := h
    rw [AllE.cons, entries_parts, AllE.append]
    exact ⟨by simp [hn, flattenNeed], allE_noneBonds bd hb, allE_noneForks fk hf⟩

theorem allE_noneForks : ∀ (fk : List (ForkE S)), noneForks fk = true →
    AllE (fun _ sur => flattenNeed sur.ned = []) (forkEntries fk)
  | [], _ => fun e he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, h => by
    simp only [noneForks, Bool.and_eq_true] at h
    simp only [forkEntries, AllE.append]
    exact ⟨⟨allE_noneL y oy h.1.1, allE_noneL n on h.1.2⟩, allE_noneForks rest h.2⟩

theorem allE_noneBonds : ∀ (bd : List (Nat × Lazy S)), noneBonds bd = true →
    AllE (fun _ sur => flattenNeed sur.ned = []) (bondEntries bd)
  | [], _ => fun e he => by simp [bondEntries] at he
  | (o, l) :: rest, h => by
    simp only [noneBonds, Bool.and_eq_true] at h
    simp only [bondEntries, AllE.append]
    exact ⟨allE_noneL l o h.1, allE_noneBonds rest h.2⟩
end

/-- **`DFG` at a stack with the same trees and targets** (`StackEq`), the same marks (`MarkSub`: track DF2, the
family reads the marks of the ghosts) and its unmarked elements apart (`hap`).  When only the top changes, to one
with the same trees per label: `DFG.topEq`. -/
theorem DFG.congr {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : DFG Gs s)
    (he : StackEq Gs Gs') (hM : MarkSub Gs Gs') (hap : DFApart s.g.blocks Gs') : DFG Gs' s where
  toDFSt := h.toDFSt.sub (fun z r hr => (he.tw z r).mp hr) fun e' he' t ht => (he.tg t).mp ⟨e', he', ht⟩
  orph := h.orph.congr he.tw (fun e' he' hu t ht => hM.un e' he' t ht hu) hM.pe
  apart := hap
  top := hM.top h.top
  hold := h.hold.congr (fun z r hr => (he.tw z r).mp hr) hM.held

/-- **`DFSide` at a stack with the same trees and targets** (`DFG.congr` for `DFSide`). -/
theorem DFSide.congr {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : DFSide Gs s)
    (he : StackEq Gs Gs') : DFSide Gs' s where
  drop := h.drop
  lab := h.lab
  jmp := h.jmp
  tgt e he' t ht := by
    obtain ⟨e0, he0, ht0⟩ := (he.tg t).mp ⟨e, he', ht⟩
    exact h.tgt e0 he0 t ht0
  vlt z q hq := h.vlt z q (hq.imp_right (he.tw z q).mp)
  vbo z q hz := ⟨(h.vbo z q hz).1, fun hm => (h.vbo z q hz).2 ((he.tw z q).mp hm)⟩
  soft := h.soft
  ment := h.ment
  cond := h.cond
  head := h.head

/-- **The law `drop` at `DFG` and `DFSide`** (track O51d; `kuStepsGS_of`'s `hdrop`; O51x: `DFSide`): a tree that
`+none-equivalent` accepts has no register, so the top keeps its trees per label and its targets with the bunt tree
in its place (`tw_dropEl`: `DFG.topEq`; `stackEq_drop`: `DFSide.congr`). -/
theorem tw_dropEl {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (hn : noneEquivalentL laz = true) (z r : Nat) :
    TW (elEs ((CGoalL.next (ofSure Sure.bunt) th, R, γ) : GEl S Γ)) z r ↔ TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) z r := by
  rw [elEs_next, elEs_next, tw_append, tw_append]
  refine ⟨fun h => h.elim (fun h => absurd h tw_bunt_nil) Or.inr, fun h => h.elim (fun h => ?_) Or.inr⟩
  obtain ⟨e, he, -, hr⟩ := h
  rw [allE_noneL laz th.there hn e he] at hr
  cases hr

theorem stackEq_drop {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : noneEquivalentL laz = true) :
    StackEq ((CGoalL.next laz th, R, γ) :: Gs) ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) :=
  StackEq.top (tw_dropEl laz th R γ hn) rfl

theorem dfGS_drop {Γ : Type} [GMark Γ] (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (hn : noneEquivalentL laz = true) (h : DFG ((CGoalL.next laz th, R, γ) :: Gs) s ∧ DFSide ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DFG ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s ∧ DFSide ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  ⟨h.1.topEq (tw_dropEl laz th R γ hn) rfl h.1.mk0, h.2.congr (stackEq_drop laz th R γ Gs hn)⟩

#check @allE_noneL
#check @DFG.congr
#check @stackEq_drop
#check @tw_dropEl
#check @dfGS_drop
#print axioms dfGS_drop

#check @aliasReads_pdef
#check @not_opsRF_pdefs
#check @opsRF_pdefs_iff
#check @augOps_append
#check @mem_defsOf_augOps_iff
#check @opsRF_of_augOps
#check @opsRF_augOps_mono
#check @defsOf_augOps_mono
#check @mem_blockDefs_aug_iff
#check @blockDefs_aug_mono
#check @blockRF_aug_mono
#check @blockRF_of_aug
#check @augBlob_pre_body
#check @mem_blockDefs_aug_pre
#check @blockRF_aug_pre_inv
#check @blockRF_aug_pre

/-! ## The law-like steps at one state: `+past-fork` (track O51e) -/

/-- **The forks of `+past-fork`'s rider keep every old fork entry** (the converse of
`forkEntries_wrap_bunt`). -/
theorem forkEntries_sub_wrap :
    ∀ (F : List (ForkE S)) (e : Nat × Lazy S), e ∈ forkEntries F → e ∈ forkEntries (F.map fun e =>
      ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)])))
  | [], e, he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, e, he => by
    simp only [List.map_cons, forkEntries, bondEntries, entries, List.mem_append, List.mem_cons, List.append_nil,
      List.nil_append] at he ⊢
    rcases he with ((rfl | he) | (rfl | he)) | he
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr he)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr he)))
    · exact Or.inr (forkEntries_sub_wrap rest e he)

/-- **`+past-fork`'s rider has the old rider's entry registers at every label, both ways**
(`pastFork_entries` one way: a bunt entry has no register; `forkEntries_sub_wrap` the other). -/
theorem tw_pastFork_entries {cod : Bell → Option Bool} {laz y : Lazy S} {nom : Nomm}
    (hy : pastFork cod laz nom = some y) (z r : Nat) : TW (entries y) z r ↔ TW (entries laz) z r := by
  refine ⟨fun ⟨e, he, h1, h2⟩ => ?_, fun ⟨e, he, h1, h2⟩ => ?_⟩
  · rcases (pastFork_entries hy).2 e he with he' | hb
    · exact ⟨e, he', h1, h2⟩
    · have h0 : flattenNeed e.2.sure.ned = [] := by rw [hb]; rfl
      rw [h0] at h2; cases h2
  · unfold pastFork at hy
    cases hh : hinted cod nom with
    | none => simp [hh] at hy
    | some b =>
    cases b with
    | false =>
      simp only [hh, Option.some.injEq] at hy; subst hy; exact ⟨e, he, h1, h2⟩
    | true =>
      simp only [hh, Option.some.injEq] at hy; subst hy
      refine ⟨e, ?_, h1, h2⟩
      rw [entries_parts] at he ⊢
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (forkEntries_sub_wrap laz.fork e he)

/-- A rider with the same sure need and the same entry registers per label has the same registers per
label at every target of its goal. -/
theorem tw_riderEs_congr {G : CGoalL S} {l l' : Lazy S} (hs : l'.sure = l.sure)
    (he : ∀ z r, TW (entries l') z r ↔ TW (entries l) z r) (z r : Nat) :
    TW (riderEs G l') z r ↔ TW (riderEs G l) z r := by
  have hm : TW ((gTgts G).map fun t => (t, l')) z r ↔ TW ((gTgts G).map fun t => (t, l)) z r := by
    constructor <;> rintro ⟨e, he, h1, h2⟩ <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    · exact ⟨(t, l), List.mem_map_of_mem ht, h1, by show r ∈ flattenNeed l.sure.ned; rw [← hs]; exact h2⟩
    · exact ⟨(t, l'), List.mem_map_of_mem ht, h1, by show r ∈ flattenNeed l'.sure.ned; rw [hs]; exact h2⟩
  simp only [riderEs, tw_append, hm, he z r]

/-- The first rider of an element replaced by one with the same registers per label. -/
theorem tw_elEs_rider {Γ : Type} {G : CGoalL S} {l l' : Lazy S} {R : List (Lazy S)} {γ : Γ}
    (h : ∀ z r, TW (riderEs G l') z r ↔ TW (riderEs G l) z r) (z r : Nat) :
    TW (elEs ((G, l' :: R, γ) : GEl S Γ)) z r ↔ TW (elEs ((G, l :: R, γ) : GEl S Γ)) z r := by
  simp only [elEs, List.flatMap_cons, tw_append, h]

/-- **`hpastFork` of `kuStepsGS_of` at `DFG` and `DFSide`** (track O51e; O51x: `DFSide`; the state is kept): the rider's registers per
label are the old ones (`tw_pastFork_entries`), so the top keeps its trees per label, its targets and its ghost
(`DFG.topEq`; `DFSide.congr` at the `StackEq` stack).  No premise beyond the field. -/
theorem dfGS_pastFork {Γ : Type} [GMark Γ] (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map)
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s'))
    (D : DFG ((G, laz :: R, γ) :: Gs) s ∧ DFSide ((G, laz :: R, γ) :: Gs) s) :
    DFG ((G, x :: R, γ) :: Gs) s' ∧ DFSide ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold liftO at e'
  obtain ⟨y, hy, e2⟩ := Option.map_eq_some_iff.mp e'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have hv : ∀ z r, TW (elEs ((G, y :: R, γ) : GEl S Γ)) z r ↔ TW (elEs ((G, laz :: R, γ) : GEl S Γ)) z r :=
    tw_elEs_rider (tw_riderEs_congr (pastFork_entries hy).1 (tw_pastFork_entries hy))
  exact ⟨D.1.topEq hv rfl D.1.mk0, D.2.congr (StackEq.top (Gs := Gs) hv rfl)⟩

#check @forkEntries_sub_wrap
#check @tw_pastFork_entries
#check @tw_riderEs_congr
#check @tw_elEs_rider
#check @dfGS_pastFork
#print axioms dfGS_pastFork

/-! ## The law `leap`: the registers per label both ways (track O51e) -/

/-- **`+need-cut` keeps every register** (the converse of `needCut_regs`'s inclusion): a register of the
need is one of the cut part's or of the rest's. -/
theorem nmem_needCut_back : ∀ (ned : Need) (axe : Nat) (d c : Need), needCut axe ned = some (some (d, c)) →
    ∀ y, NMem ned y → NMem d y ∨ NMem c y
  | Need.none, _, _, _, _, _, hy => hy.elim
  | Need.this r, axe, d, c, h, y, hy => by
    simp only [needCut] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hy
    · cases h
  | Need.both r a b, axe, d, c, h, y, hy => by
    simp only [needCut] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hy
    · cases h
  | Need.pair a b, axe, d, c, h, y, hy => by
    simp only [needCut] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hy
    · split at h
      · cases h
      · split at h
        · obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨d', c'⟩, rfl, h⟩ := Option.map_eq_some_iff.mp h
          try dsimp only at h
          cases h
          rcases hy with hy | hy
          · rcases nmem_needCut_back a _ d' c' hk y hy with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (nmem_consNeed_iff.mpr (Or.inl h1))
          · exact Or.inr (nmem_consNeed_iff.mpr (Or.inr hy))
        · obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨d', c'⟩, rfl, h⟩ := Option.map_eq_some_iff.mp h
          try dsimp only at h
          cases h
          rcases hy with hy | hy
          · exact Or.inr (nmem_consNeed_iff.mpr (Or.inl hy))
          · rcases nmem_needCut_back b _ d' c' hk y hy with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (nmem_consNeed_iff.mpr (Or.inr h1))

/-- **`+lazy-leap` at one node keeps every register** (the converse of `lzS_regs`). -/
theorem lzS_regs_back {p s : Nat} {sur sb sr : Sure S} {cut : Option (Need × Need)} (hc : needCut p sur.ned = some cut)
    (h : lzS p s sur cut = some (sb, sr)) : ∀ y, NMem sur.ned y → NMem sb.ned y ∨ NMem sr.ned y := by
  intro y hy
  cases cut with
  | none =>
    simp only [lzS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr hy
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    simp only [lzS] at h
    obtain ⟨⟨lb, lr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    obtain ⟨nf, ef, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases nmem_needCut_back _ _ _ _ hc y hy with hd | hr
    · refine Or.inl ?_
      show NMem nf y
      unfold needFrom at ef
      split at ef
      · cases ef; exact hd
      · split at ef
        · cases ef
        · cases ef; exact nmem_fromPath_of don s y hd
    · exact Or.inr hr

/-- An empty lazy need (`+lazy-empty`) has no register at any label. -/
theorem not_tw_lazyEmpty {l : Lazy S} (h : lazyEmpty l = true) (o z q : Nat) : ¬ TW ((o, l) :: entries l) z q := by
  rcases l with ⟨sur, f, b⟩
  simp only [lazyEmpty, sure_mk, fork_mk, bond_mk, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hn, -⟩, rfl⟩, rfl⟩ := h
  rintro ⟨e, he, -, hq⟩
  simp only [entries, bondEntries, forkEntries, List.append_nil, List.mem_singleton] at he
  subst he
  have hq' : q ∈ flattenNeed sur.ned := hq
  rw [of_decide_eq_true hn] at hq'; simp [flattenNeed] at hq'

theorem tw_bondFilter_back : ∀ (B : List (Nat × Lazy S)) (z q : Nat), TW (bondEntries B) z q →
    TW (bondEntries (B.filter fun e => !(lazyEmpty e.2))) z q
  | [], _, _, h => h
  | (o, l) :: rest, z, q, h => by
    simp only [bondEntries, tw_append] at h
    by_cases hl : lazyEmpty l = true
    · rcases h with h | h
      · exact absurd h (not_tw_lazyEmpty hl o z q)
      · have := tw_bondFilter_back rest z q h
        simpa [List.filter_cons, hl] using this
    · rw [List.filter_cons, if_pos (by simpa using hl)]
      simp only [bondEntries, tw_append]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (tw_bondFilter_back rest z q h)

theorem tw_forkFilter_back : ∀ (F : List (ForkE S)) (z q : Nat), TW (forkEntries F) z q →
    TW (forkEntries (F.filter fun e => !(lazyEmpty e.1.2 && lazyEmpty e.2.2))) z q
  | [], _, _, h => h
  | ((oy, y), (on, n)) :: rest, z, q, h => by
    simp only [forkEntries, tw_append] at h
    by_cases hl : (lazyEmpty y && lazyEmpty n) = true
    · simp only [Bool.and_eq_true] at hl
      rcases h with (h | h) | h
      · exact absurd h (not_tw_lazyEmpty hl.1 oy z q)
      · exact absurd h (not_tw_lazyEmpty hl.2 on z q)
      · have := tw_forkFilter_back rest z q h
        simpa [List.filter_cons, hl] using this
    · have hl' : (lazyEmpty y && lazyEmpty n) = false := by simpa using hl
      rw [List.filter_cons, if_pos (by simp [hl'])]
      simp only [forkEntries, tw_append]
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (tw_forkFilter_back rest z q h)

/-- **`+lazy-prune` keeps every register** (the converse of `tw_prune`): it drops empty needs only. -/
theorem tw_prune_back (l : Lazy S) {z q : Nat} (h : TW (entries l) z q) : TW (entries (lazyPrune l)) z q := by
  rcases l with ⟨sur, f, b⟩
  simp only [lazyPrune, sure_mk, fork_mk, bond_mk, entries, tw_append] at h ⊢
  exact h.imp (tw_bondFilter_back b z q) (tw_forkFilter_back f z q)

/-- A register of the entries of a pruned node's parts is one of the pruned node's. -/
theorem tw_prune_parts {sb : Sure S} {F : List (ForkE S)} {B : List (Nat × Lazy S)} {t z q : Nat}
    (h : TW (bondEntries B) z q ∨ TW (forkEntries F) z q) :
    TW ((t, lazyPrune (mk sb F B)) :: entries (lazyPrune (mk sb F B))) z q := by
  have h1 : TW (entries (lazyPrune (mk sb F B))) z q := tw_prune_back _ (by simp only [entries, tw_append]; exact h)
  obtain ⟨e, he, h2, h3⟩ := h1
  exact ⟨e, List.mem_cons_of_mem _ he, h2, h3⟩

mutual
/-- **`+lazy-leap` keeps every register at its label** (the converse of `tw_lazyLeap`): a register of the
tree (rooted at `t`) is one of the two results' at the same label. -/
theorem tw_lazyLeap_back {p s : Nat} :
    ∀ (l b r : Lazy S) (t : Nat), lazyLeap p s l = some (b, r) → ∀ z q, TW ((t, l) :: entries l) z q →
      TW (((t, b) :: entries b) ++ ((t, r) :: entries r)) z q
  | mk sur fk bd, b, r, t, h, z, q, hw => by
    obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    rw [tw_append]
    rcases tw_treeEs.mp (show TW (treeEs (mk sur fk bd) t) z q from hw) with ⟨rfl, hq⟩ | hq
    · rcases lzS_regs_back hc hs q ((mem_flatten _ _).mp hq) with h1 | h1
      · exact Or.inl ⟨_, List.mem_cons_self .., rfl, (mem_flatten _ _).mpr h1⟩
      · exact Or.inr ⟨_, List.mem_cons_self .., rfl, (mem_flatten _ _).mpr h1⟩
    · simp only [entries, tw_append] at hq
      rcases hq with hq | hq
      · rcases tw_append.mp (tw_leapBonds_back bd bs hb z q hq) with h1 | h1
        · exact Or.inl (tw_prune_parts (Or.inl h1))
        · exact Or.inr (tw_prune_parts (Or.inl h1))
      · rcases tw_append.mp (tw_leapForks_back fk fs hf z q hq) with h1 | h1
        · exact Or.inl (tw_prune_parts (Or.inr h1))
        · exact Or.inr (tw_prune_parts (Or.inr h1))

theorem tw_leapForks_back {p s : Nat} :
    ∀ (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)), leapForks p s fk = some fs → ∀ z q,
      TW (forkEntries fk) z q → TW (forkEntries (fs.map Prod.fst) ++ forkEntries (fs.map Prod.snd)) z q
  | [], fs, h, z, q, hw => by simp [forkEntries, TW] at hw
  | ((oy, y), (on, n)) :: rest, fs, h, z, q, hw => by
    obtain ⟨yb, yr, nb, nr, rs, hy, hn, hr, rfl⟩ := leapForks_cons h
    simp only [forkEntries, tw_append] at hw
    simp only [List.map_cons, forkEntries, tw_append]
    rcases hw with (hw | hw) | hw
    · rcases tw_append.mp (tw_lazyLeap_back y yb yr oy hy z q hw) with h1 | h1
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inr (Or.inl (Or.inl h1))
    · rcases tw_append.mp (tw_lazyLeap_back n nb nr on hn z q hw) with h1 | h1
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inr (Or.inl (Or.inr h1))
    · rcases tw_append.mp (tw_leapForks_back rest rs hr z q hw) with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h1)

theorem tw_leapBonds_back {p s : Nat} :
    ∀ (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S))), leapBonds p s bd = some bs →
      ∀ z q, TW (bondEntries bd) z q → TW (bondEntries (bs.map Prod.fst) ++ bondEntries (bs.map Prod.snd)) z q
  | [], bs, h, z, q, hw => by simp [bondEntries, TW] at hw
  | (o, l) :: rest, bs, h, z, q, hw => by
    obtain ⟨lb, lr, rs, hl, hr, rfl⟩ := leapBonds_cons h
    simp only [bondEntries, tw_append] at hw
    simp only [List.map_cons, bondEntries, tw_append]
    rcases hw with hw | hw
    · rcases tw_append.mp (tw_lazyLeap_back l lb lr o hl z q hw) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h1)
    · rcases tw_append.mp (tw_leapBonds_back rest rs hr z q hw) with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h1)
end

/-- **The loop of `+leap` keeps every register** (the converse of `tw_leapLoop`): over a label tree whose
root has no register, a register of the label tree and the parts so far is one of the rest's entries or
of the parts' at the same label. -/
theorem tw_leapLoop_back (sur : Sure S) (t : Nat) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S)) (rest : Lazy S) (bys' : List (Lazy S)),
      leapLoop sur pas lab bys = some (some (rest, bys')) → flattenNeed lab.sure.ned = [] →
      ∀ z q, TW (fEs (lab :: bys) t) z q → TW (entries rest) z q ∨ TW (fEs bys' t) z q
  | [], lab, bys, rest, bys', h, h0, z, q, hw => by
    simp only [leapLoop] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [fEs, List.flatMap_cons, tw_append] at hw
      rcases hw with hw | hw
      · rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hq
        · rw [h0] at hq; cases hq
        · left; rw [entries_parts] at hq ⊢; exact hq
      · exact Or.inr hw
  | (p, s) :: ps, lab, bys, rest, bys', h, h0, z, q, hw => by
    simp only [leapLoop] at h
    obtain ⟨⟨b, r⟩, hbr, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    split at h
    · exact tw_leapLoop_back sur t ps lab bys rest bys' h h0 z q hw
    · have hr0 : flattenNeed r.sure.ned = [] := by
        rcases lab with ⟨sl, fk, bd⟩
        simp only [sure_mk] at h0
        obtain ⟨cut, sb, sr, fs, bs, hc, hs, -, -, -, rfl⟩ := lazyLeap_some hbr
        refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
        rcases lzS_regs hc hs y (Or.inr ((mem_flatten _ _).mp hy)) with h1 | h1
        · have := (mem_flatten _ _).mpr h1; rw [h0] at this; cases this
        · exact absurd h1.2 (Nat.not_lt_zero _)
      refine tw_leapLoop_back sur t ps r (b :: bys) rest bys' h hr0 z q ?_
      rw [fEs, List.flatMap_cons, tw_append] at hw
      simp only [fEs, List.flatMap_cons, tw_append]
      rcases hw with hw | hw
      · rcases tw_append.mp (tw_lazyLeap_back lab b r t hbr z q hw) with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
      · exact Or.inr (Or.inr hw)

/-- **`+leap` keeps every register of the goal's tree** (the converse of `allE_leap` at `regsIn`): rooted at
`t`, a register of the tree is one of the rest's or the parts' at the same label. -/
theorem tw_leap_back {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} (h : leap laz q r = some (some (rest, bys)))
    (t z y : Nat) (hw : TW (treeEs laz t) z y) : TW (fEs (rest :: bys) t) z y := by
  unfold leap at h
  split at h
  · cases h
  obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
  have hs : rest.sure = laz.sure :=
    (tw_leapLoop laz.sure t (mk Sure.bunt laz.fork laz.bond) pas _ [] rest bys h fun _ _ h => by
      simpa [fEs] using h).1
  rw [fEs, List.flatMap_cons, tw_append]
  rcases tw_treeEs.mp hw with ⟨rfl, hq⟩ | hq
  · exact Or.inl (tw_treeEs.mpr (Or.inl ⟨rfl, by rw [hs]; exact hq⟩))
  · have hq' : TW (fEs [mk Sure.bunt laz.fork laz.bond] t) z y := by
      simp only [fEs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine tw_treeEs.mpr (Or.inr ?_)
      rw [entries_parts] at hq; simpa [entries] using hq
    rcases tw_leapLoop_back laz.sure t pas _ [] rest bys h rfl z y hq' with h1 | h1
    · exact Or.inl (tw_treeEs.mpr (Or.inr h1))
    · exact Or.inr h1

/-- **The stack of `hleap` of `kuStepsGS_of`** (track O51e; a law at one state; O51x: the `StackEq` part, `dfGS_leap`): the rest is the goal, the parts
new riders at the same target, with the goal's tree's registers at every label both ways (`allE_leap` at
`regsIn` one way, `tw_leap_back` the other: `tw_leapEl`), so the stack is `StackEq` to the old one (`stackEq_leap`;
`DFG.topEq` reads `tw_leapEl`). -/
theorem tw_leapEl {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (h : leap laz q r = some (some (rest, bys))) (z q : Nat) :
    TW (elEs ((CGoalL.next rest th, bys ++ R, γ) : GEl S Γ)) z q ↔ TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) z q := by
  have A := allE_leap (Q := regsIn (fEs (laz :: R) th.there)) (fun _ _ => leapKeeps_regsIn)
    (fun q hq => by simp [Sure.bunt, flattenNeed] at hq) h
    (allE_regsIn.mpr fun z q hw => tw_fEs.mpr ⟨laz, List.mem_cons_self .., hw⟩)
  rw [elEs_nextF, elEs_nextF, ← List.cons_append, fEs, List.flatMap_append, tw_append]
  constructor
  · rintro (hw | hw)
    · exact allE_regsIn.mp A z q hw
    · obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩
  · intro hw
    obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inl (tw_leap_back h th.there z q hwl)
    · exact Or.inr (tw_fEs.mpr ⟨l, hl, hwl⟩)

theorem stackEq_leap {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (h : leap laz q r = some (some (rest, bys))) :
    StackEq ((CGoalL.next laz th, R, γ) :: Gs) ((CGoalL.next rest th, bys ++ R, γ) :: Gs) :=
  StackEq.top (tw_leapEl laz rest q r bys th R γ h) rfl

/-- **`hleap` at `DFG` and `DFSide`** (O51x: `DFSide`): `tw_leapEl`, `DFG.topEq`, `DFSide.congr`. -/
theorem dfGS_leap {Γ : Type} [GMark Γ] (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (h : leap laz q r = some (some (rest, bys)))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s ∧ DFSide ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DFG ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s ∧ DFSide ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s :=
  ⟨D.1.topEq (tw_leapEl laz rest q r bys th R γ h) rfl D.1.mk0, D.2.congr (stackEq_leap laz rest q r bys th R γ Gs h)⟩

#check @nmem_needCut_back
#check @lzS_regs_back
#check @not_tw_lazyEmpty
#check @tw_prune_back
#check @tw_lazyLeap_back
#check @tw_leapLoop_back
#check @tw_leap_back
#check @stackEq_leap
#check @tw_leapEl
#check @dfGS_leap
#print axioms dfGS_leap

/-! ## The law `+from` (track O51f; the `%0` leaf) -/

/-- **`+from-sure` keeps every register** (the converse of `flat_fromSure`): `fromPath` only wraps. -/
theorem flat_fromSure_back {axe : Nat} {s s' : Sure S} (h : fromSure axe s = some s') {q : Nat}
    (hq : q ∈ flattenNeed s.ned) : q ∈ flattenNeed s'.ned := by
  unfold fromSure at h
  split at h
  · cases h
  split at h
  · rename_i hn; rw [hn] at hq; simp [flattenNeed] at hq
  · cases h
    exact (mem_flatten _ _).mpr (nmem_fromPath_of _ axe q ((mem_flatten _ _).mp hq))

mutual
/-- **`+from` per label, the converse of `tw_fromL`**: every register of the old tree is one of the new
tree's at the same label. -/
theorem tw_fromL_back (axe : Nat) : ∀ (l l' : Lazy S) (t : Nat), fromL axe l = some l' →
    ∀ z q, TW (treeEs l t) z q → TW (treeEs l' t) z q
  | mk s f b, l', t, h, z, q, hw => by
    unfold fromL at h
    split at h
    · rename_i hfb
      obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases tw_treeEs.mp hw with ⟨hz, hq⟩ | hw
      · exact tw_treeEs.mpr (Or.inl ⟨hz, flat_fromSure_back hs hq⟩)
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
        obtain ⟨rfl, rfl⟩ := hfb
        exact absurd hw (by simp [entries, bondEntries, forkEntries, TW])
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases tw_treeEs.mp hw with ⟨hz, hq⟩ | hw
      · exact tw_treeEs.mpr (Or.inl ⟨hz, flat_fromSure_back hs hq⟩)
      · refine tw_treeEs.mpr (Or.inr ?_)
        simp only [entries] at hw ⊢
        rcases tw_append.mp hw with hw | hw
        · exact tw_append.mpr (Or.inl (tw_fromBonds_back axe b b' hb z q hw))
        · exact tw_append.mpr (Or.inr (tw_fromForks_back axe f f' hf z q hw))

theorem tw_fromForks_back (axe : Nat) : ∀ (f f' : List (ForkE S)), fromForks axe f = some f' →
    ∀ z q, TW (forkEntries f) z q → TW (forkEntries f') z q
  | [], f', h, z, q, hw => by
    simp only [fromForks, Option.some.injEq] at h
    subst h; exact hw
  | ((oy, y), (on, n)) :: rest, f', h, z, q, hw => by
    simp only [fromForks] at h
    obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n', hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [forkEntries] at hw ⊢
    rcases tw_append.mp hw with hw | hw
    · rcases tw_append.mp hw with hw | hw
      · exact tw_append.mpr (Or.inl (tw_append.mpr (Or.inl (tw_fromL_back axe y y' oy hy z q hw))))
      · exact tw_append.mpr (Or.inl (tw_append.mpr (Or.inr (tw_fromL_back axe n n' on hn z q hw))))
    · exact tw_append.mpr (Or.inr (tw_fromForks_back axe rest r' hr z q hw))

theorem tw_fromBonds_back (axe : Nat) : ∀ (b b' : List (Nat × Lazy S)), fromBonds axe b = some b' →
    ∀ z q, TW (bondEntries b) z q → TW (bondEntries b') z q
  | [], b', h, z, q, hw => by
    simp only [fromBonds, Option.some.injEq] at h
    subst h; exact hw
  | (o, l) :: rest, b', h, z, q, hw => by
    simp only [fromBonds] at h
    obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [bondEntries] at hw ⊢
    rcases tw_append.mp hw with hw | hw
    · exact tw_append.mpr (Or.inl (tw_fromL_back axe l l' o hl z q hw))
    · exact tw_append.mpr (Or.inr (tw_fromBonds_back axe rest r' hr z q hw))
end

/-- **`+from` at `DFG`** (track O51f; a law, the `%0` leaf after `+simple-next`): the goal's tree replaced
by its `+from` has the same registers per label both ways (`tw_fromL`, `tw_fromL_back`), so the stack is
`StackEq` to the old one (`tw_fromEl`, `stackEq_fromL`; `DFG.topEq`).  No premise. -/
theorem tw_fromEl {Γ : Type} {axe : Nat} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ}
    (h : fromL axe laz = some laz') (z q : Nat) :
    TW (elEs ((CGoalL.next laz' th, R, γ) : GEl S Γ)) z q ↔ TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) z q := by
  simp only [elEs, gTree, tw_append]
  exact or_congr ⟨tw_fromL axe laz laz' th.there h z q, tw_fromL_back axe laz laz' th.there h z q⟩ Iff.rfl

theorem stackEq_fromL {Γ : Type} {axe : Nat} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} (h : fromL axe laz = some laz') :
    StackEq ((CGoalL.next laz th, R, γ) :: Gs) ((CGoalL.next laz' th, R, γ) :: Gs) :=
  StackEq.top (tw_fromEl h) rfl

theorem dfG_fromL {Γ : Type} [GMark Γ] {axe : Nat} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} (h : fromL axe laz = some laz')
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) : DFG ((CGoalL.next laz' th, R, γ) :: Gs) s :=
  D.topEq (tw_fromEl h) rfl D.mk0

#check @flat_fromSure_back
#check @tw_fromL_back
#check @dfG_fromL
#check @tw_fromEl
#print axioms dfG_fromL

/-! ## `+soft-bond` alone never starts from `DFG` (track O51f) -/

/-- **`hsoftBond` of `kuStepsGS_of` at `DFG` holds vacuously** (track O51f): `+soft-bond` moves the soft
entry keyed at the top's target `nex.th.there`, and `DFSt.ent` says no target of the stack is a soft key, so
the step fails at every state of `DFG`.  In the run the entry is made there by `+soft-new` just before
(O51d: `DFSt` is false right after `+soft-new`, `not_dfSt_softNew`): the pair is one step at `DFG`
(`meanBond`'s `meanBondS`; the call path's pair is O51d's calculus ask). -/
theorem dfG_softBond {Γ : Type} [GMark Γ] (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : Comp.softBond nex region s = some (x, s')) (D : DFG ((nex.goal, R, γ) :: Gs) s) :
    DFG ((x.goal, R, γ) :: Gs) s' := by
  exfalso
  have hn : HoonMap.get s.soft nex.th.there = Option.none :=
    D.ent _ (List.mem_cons_self ..) nex.th.there (List.mem_singleton_self _)
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨g1, -, rfl⟩ := liftS_some e1
  obtain ⟨o, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨g2, -, rfl⟩ := liftS_some e2
  obtain ⟨h, s3, e3, e⟩ := stateT_bind_some e
  obtain ⟨g3, -, rfl⟩ := liftS_some e3
  obtain ⟨u, s4, e4, e⟩ := stateT_bind_some e
  obtain ⟨g4, -, rfl⟩ := liftS_some e4
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp e
  exact absurd (hc.symm.trans hn) (by simp)

#check @dfG_softBond
#print axioms dfG_softBond

/-! ## `+copy` and `+copy-all` (track O51g) -/

/-- **A label above every jump is an entry** (track O51g): when every jump of every block targets a label
below `t`, no label below `t` reaches `t` (`RFrom`), so `t` is an entry of any stack (the fresh hop of
`+copy` after the merge). -/
theorem gEntry_of_jmpBelow {Γ : Type} {bl : Map Blob} {Gs : List (GEl S Γ)} {t : Nat}
    (hj : ∀ x b (j : Jmp), HoonMap.get bl x = some b → j ∈ getJmps b.fin → j.there < t) : GEntry bl Gs t := by
  have key : ∀ a z, RFrom bl a z → a < t → z < t := fun a z h => by
    induction h with
    | refl x => exact id
    | step hb hj' _ ih => exact fun _ => ih (hj _ _ _ hb hj')
  intro e he t' ht' b j hb hjj hr
  exact absurd (key _ _ hr (hj _ _ _ hb hjj)) (Nat.lt_irrefl _)

/-- **No label below `bo` reaches the fresh label `bo`** (track DF2; what is left of "the fresh hop is an entry"):
after a block is put at `bo`, every path from a label below `bo` stays below it (`JmpLt`). -/
theorem not_rFrom_bo {g : Comp.Gen Map} (hj : JmpLt g) (b : Blob) {t : Nat} (ht : t < g.bo) :
    ¬ RFrom (HoonMap.put g.blocks g.bo b) t g.bo := fun h => by
  have hs : ∀ k, k < g.bo → SameAt k g.blocks (HoonMap.put g.blocks g.bo b) := fun k hk =>
    sameAt_of_get (get_put_ne (Nat.ne_of_lt hk))
  have h1 := rfrom_sameAt (fun y b' j hb hj' => hs _ (hj y b' j hb hj')) t g.bo h (hs t ht)
  exact Nat.lt_irrefl _ (rfrom_lt hj h1.1 ht)

/-- The targets of a stack whose top changed into one with the same targets. -/
theorem tgts_top_iff {Γ : Type} {E E' : GEl S Γ} {Gs : List (GEl S Γ)} (h : gTgts E'.1 = gTgts E.1) (t : Nat) :
    (∃ e ∈ E' :: Gs, t ∈ gTgts e.1) ↔ (∃ e ∈ E :: Gs, t ∈ gTgts e.1) := by
  simp only [List.mem_cons, exists_eq_or_imp, h]

/-- **`DFSide` after a walk of ops in front** (track O51g): the blocks are the old ones with `F k` in front
at every label (`Prep`), `cond` and the soft map are kept, `bo` and `re` grow; the new stack has the old
targets (`htg`), its trees are old tree registers or fresh below the new `re` (`W1`) and none at a label
from the new `bo` on (`hvbo`); every register the ops in front read first or define is below the new `re`
(`hrd`).  The second stage of `+copy`.  Track O51k: `cond` may gain keys whose originals are below the new
`re` (`hc`), and the asks may have exempt sources below it (`hE`); the old statement is `hc` from equality and
`E := False`.  Track O51l (`+collapse-lazy-atom`'s bomb block): the ops in front only below the old `bo` (`hP`), and
new blocks from it on, each below the new `bo`, jumping below it, reading and defining registers below the new
`re` (`hnew`); the old statement is `Prep` (no new block). -/
theorem dfSide_walk [MapKeys Map] {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map}
    {F : Nat → List Pole} {X : Nat → List (Nat × Need)} {sf' : Map SoftCall} {E : Nat → Nat → Prop} (St : DFSide Gs s)
    (hP : ∀ k, k < s.g.bo → HoonMap.get g'.blocks k = (HoonMap.get s.g.blocks k).map (pre (F k)))
    (hnew : ∀ k b, s.g.bo ≤ k → HoonMap.get g'.blocks k = some b → k < g'.bo ∧ (∀ j ∈ getJmps b.fin, j.there < g'.bo) ∧
      ∀ z, BlockRF b z ∨ z ∈ blockDefs b → z < g'.re) (hbo : s.g.bo ≤ g'.bo)
    (hre : s.g.re ≤ g'.re) (hd : g'.drop = false)
    (hc : ∀ r w l, HoonMap.get g'.cond r = some (w, l) → HoonMap.get s.g.cond r = some (w, l) ∨ w < g'.re)
    (A : ReqGrow X F s.soft sf' E) (hE : ∀ k z, E k z → z < g'.re)
    (hX : ∀ k p y, p ∈ X k → NMem p.2 y → y ∈ elsV Gs k ∨ (s.g.re ≤ y ∧ y < g'.re))
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (W1 : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x ∨ (s.g.re ≤ q ∧ q < g'.re))
    (hvbo : ∀ z q, g'.bo ≤ z → q ∉ elsV Gs' z)
    (hrd : ∀ k z, OpsRF (F k) z ∨ z ∈ defsOf (F k) → z < g'.re) :
    DFSide Gs' ⟨g', sf'⟩ := by
  have hXl : ∀ k p y, p ∈ X k → NMem p.2 y → y < g'.re := fun k p y hp hy =>
    (hX k p y hp hy).elim (fun h => Nat.lt_of_lt_of_le (St.vlt k y (Or.inr h)) hre) And.right
  refine ⟨hd, fun k b hb => ?_, fun k b j hb hj => ?_, fun e he t ht => ?_, fun z q h => ?_,
    fun z q hz => ⟨fun h => ?_, hvbo z q hz⟩, fun o c' h => ?_, fun x b z hb h => ?_,
    fun r w l h => ?_, fun o c' h => ?_⟩
  · change HoonMap.get g'.blocks k = some b at hb
    by_cases hk : k < s.g.bo
    · rw [hP k hk] at hb
      obtain ⟨b0, hb0, -⟩ := Option.map_eq_some_iff.mp hb
      exact Nat.lt_of_lt_of_le (St.lab k b0 hb0) hbo
    · exact (hnew k b (Nat.not_lt.mp hk) hb).1
  · change HoonMap.get g'.blocks k = some b at hb
    by_cases hk : k < s.g.bo
    · rw [hP k hk] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact Nat.lt_of_lt_of_le (St.jmp k b0 j hb0 hj) hbo
    · exact (hnew k b (Nat.not_lt.mp hk) hb).2.1 j hj
  · obtain ⟨e', he', ht'⟩ := (htg t).mp ⟨e, he, ht⟩
    exact Nat.lt_of_lt_of_le (St.tgt e' he' t ht') hbo
  · rcases h with h | h
    · rcases softV_grow A h with h | ⟨k, c, -, -, p, hp, hy⟩
      · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inl h)) hre
      · exact hXl k p q hp hy
    · rcases W1 z q h with h | h
      · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inr h)) hre
      · exact h.2
  · rcases softV_grow A h with h | ⟨k, c, hc, rfl, -⟩
    · exact (St.vbo z q (Nat.le_trans hbo hz)).1 h
    · obtain ⟨b0, hb0, -⟩ := St.head k c hc
      exact absurd (Nat.lt_of_lt_of_le (St.lab _ b0 hb0) hbo) (Nat.not_lt.mpr hz)
  · change HoonMap.get sf' o = some c' at h
    rw [A.grow] at h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2, h3⟩ := St.soft o c hc
    exact ⟨Nat.lt_of_lt_of_le h1 hbo, Nat.lt_of_lt_of_le h2 hbo, Nat.lt_of_lt_of_le h3 hbo⟩
  · change HoonMap.get g'.blocks x = some b at hb
    by_cases hx' : s.g.bo ≤ x
    · have hv : vOpsL id ((softCalls sf').map Prod.snd) x = [] :=
        vOpsL_bo (s := ⟨s.g, sf'⟩) St.lab (fun p c h => by
          change HoonMap.get sf' p = some c at h
          rw [A.grow] at h
          obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨b0, hb0, -⟩ := St.head p c0 hc0
          exact ⟨b0, hb0⟩) hx'
      change BlockRF (post (vOpsL id ((softCalls sf').map Prod.snd) x) b) z ∨
        z ∈ blockDefs (post (vOpsL id ((softCalls sf').map Prod.snd) x) b) at h
      rw [hv] at h
      simp only [post, List.append_nil] at h
      exact (hnew x b hx' hb).2.2 z h
    have hx := Nat.lt_of_not_le hx'
    rw [hP x hx] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    change BlockRF (post (vOpsL id ((softCalls sf').map Prod.snd) x) (pre (F x) b0)) z ∨
      z ∈ blockDefs (post (vOpsL id ((softCalls sf').map Prod.snd) x) (pre (F x) b0)) at h
    rw [← pre_post] at h
    rcases h with h | h
    · rcases blockRF_pre h with h | ⟨-, h⟩
      · exact hrd x z (Or.inl h)
      · rcases blockRF_post_back (A := vOpsL id ((softCalls s.soft).map Prod.snd) x) (opsRF_vOpsL_grow A)
          (fun h => (defsOf_vOpsL_grow A).mpr (Or.inl h)) h with h | ⟨k, c, p, hc, hx, hp, rfl⟩
        · exact Nat.lt_of_lt_of_le (St.ment x b0 z hb0 (Or.inl h)) hre
        · rcases A.src k c p hc hp with h | h
          · exact hrd x _ (Or.inr (hx ▸ h))
          · exact hE k _ h
    · rcases mem_blockDefs_pre.mp h with h | h
      · rcases mem_blockDefs_post.mp h with h | h
        · exact Nat.lt_of_lt_of_le (St.ment x b0 z hb0 (Or.inr (mem_blockDefs_post.mpr (Or.inl h)))) hre
        · rcases (defsOf_vOpsL_grow A).mp h with h | ⟨k, c, p, -, -, hp, hy⟩
          · exact Nat.lt_of_lt_of_le (St.ment x b0 z hb0 (Or.inr (mem_blockDefs_post.mpr (Or.inr h)))) hre
          · exact hXl k p z hp hy
      · exact hrd x z (Or.inr h)
  · change HoonMap.get g'.cond r = some (w, l) at h
    exact (hc r w l h).elim (fun h => Nat.lt_of_lt_of_le (St.cond r w l h) hre) id
  · change HoonMap.get sf' o = some c' at h
    rw [A.grow] at h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b0, hb0, hf⟩ := St.head o c hc
    exact ⟨pre (F c.head) b0, by change HoonMap.get g'.blocks c.head = _; rw [hP _ (St.lab _ b0 hb0), hb0]; rfl, hf⟩
/-- **The keys of `c` stay in `c'`** (track O51k): a walk only adds keys. -/
def CExt (c c' : Map (Nat × List Nat)) : Prop := ∀ y v, HoonMap.get c y = some v → HoonMap.get c' y = some v

theorem CExt.trans {c1 c2 c3 : Map (Nat × List Nat)} (h1 : CExt c1 c2) (h2 : CExt c2 c3) : CExt c1 c3 :=
  fun y v h => h2 y v (h1 y v h)

/-- **A key new in a walk** (track O51k, `+kern`'s proxies): fresh, no key before, its original below the new
`re`, and no register the walk reads from (`Src`), defines (`P`), outputs (`Lc`) or asks (`X`). -/
def WKey (Src : Nat × Lazy S → Prop) (Lc : List (Nat × Lazy S)) (P : Nat → List Pole) (X : Nat → List (Nat × Need))
    (g g' : Comp.Gen Map) (y : Nat) : Prop :=
  g.re ≤ y ∧ y < g'.re ∧ HoonMap.get g.cond y = Option.none ∧
    (∀ w l, HoonMap.get g'.cond y = some (w, l) → w < g'.re) ∧ (∀ e, Src e → ¬ NMem e.2.sure.ned y) ∧
    (∀ k, y ∉ defsOf (P k)) ∧ (∀ e ∈ Lc, ¬ NMem e.2.sure.ned y) ∧ ∀ k p, p ∈ X k → ¬ NMem p.2 y

/-- **What a walk of ops in front does to the state** (track O51h): `MergeR` with two fields weaker, the
ones `+into` breaks: the ops at `k` define registers of a source entry at `k` or fresh ones (`wr`), and
what they read FIRST is a register of an output entry at `k` (`rd`).  `+into-need` writes a fresh
intermediate register and reads it in a later op of the same list.  Every `MergeR` is one
(`MergeR.toWalkR`).  Track O51k (`+kern`): `cond` may gain keys (`WKey`), and the ops may read first an EXEMPT
register `E k y` (a proxy at a walked label; the root's own register at the root, moved into the output by
`WalkR.rdMove`).  The old statement is `cond` kept and `E := False` (the default). -/
structure WalkR (Src : Nat × Lazy S → Prop) (La Lc : List (Nat × Lazy S)) (P : Nat → List Pole)
    (X : Nat → List (Nat × Need)) (g g' : Comp.Gen Map) (E : Nat → Nat → Prop := fun _ _ => False) : Prop where
  le : g.re ≤ g'.re
  cond : ∀ y, HoonMap.get g'.cond y ≠ HoonMap.get g.cond y → WKey Src Lc P X g g' y
  bo : g'.bo = g.bo
  drop : g'.drop = g.drop
  prep : Prep P g.blocks g'.blocks
  wr : ∀ k, ∀ d ∈ defsOf (P k), (∃ e, Src e ∧ e.1 = k ∧ NMem e.2.sure.ned d) ∨ (g.re ≤ d ∧ d < g'.re)
  rd : ∀ k y, OpsRF (P k) y → LK Lc k y ∨ E k y
  cov : ∀ e ∈ La, ∀ y, NMem e.2.sure.ned y → y ∈ defsOf (P e.1) ∨ LK Lc e.1 y ∨ ∃ p ∈ X e.1, NMem p.2 y
  ent : ∀ e ∈ Lc, (∃ e', Src e' ∧ e'.1 = e.1) ∧ ∀ y, NMem e.2.sure.ned y →
    (∃ e', Src e' ∧ e'.1 = e.1 ∧ NMem e'.2.sure.ned y) ∨ (g.re ≤ y ∧ y < g'.re)
  ask : ∀ k p y, p ∈ X k → NMem p.2 y → (∃ e, Src e ∧ e.1 = k ∧ NMem e.2.sure.ned y) ∨ (g.re ≤ y ∧ y < g'.re)

theorem MergeR.toWalkR {Src : Nat × Lazy S → Prop} {La Lc : List (Nat × Lazy S)} {P : Nat → List Pole}
    {g g' : Comp.Gen Map} {E : Nat → Nat → Prop} (h : MergeR Src La Lc P g g') : WalkR Src La Lc P noAsk g g' E where
  le := h.le
  cond y hy := absurd (by rw [h.cond]) hy
  bo := h.bo
  drop := h.drop
  prep := h.prep
  wr k d hd := by
    obtain ⟨op, hop, hd⟩ := mem_defsOf.mp hd
    exact Or.inl (h.wr k op hop d (aliasDst_poleWr hd))
  rd k y hy := by
    obtain ⟨op, hop, hy⟩ := opsRF_mem hy
    exact Or.inl (h.rd k op hop y hy)
  cov e he y hy := (h.cov e he y hy).imp_right Or.inl
  ent := h.ent
  ask _ _ _ hp := absurd hp List.not_mem_nil

/-- A walk only adds keys. -/
theorem WalkR.ext {Src : Nat × Lazy S → Prop} {La Lc : List (Nat × Lazy S)} {P : Nat → List Pole}
    {X : Nat → List (Nat × Need)} {g g' : Comp.Gen Map} {E : Nat → Nat → Prop} (h : WalkR Src La Lc P X g g' E) :
    CExt g.cond g'.cond := fun y v hy => Classical.byContradiction fun e => by
  have := (h.cond y fun e' => e (e'.trans hy)).2.2.1
  rw [hy] at this; cases this

/-- `WalkR` with the exempt reads moved into the output or another exempt set. -/
theorem WalkR.rdMove {Src : Nat × Lazy S → Prop} {La Lc : List (Nat × Lazy S)} {P : Nat → List Pole}
    {X : Nat → List (Nat × Need)} {g g' : Comp.Gen Map} {E E' : Nat → Nat → Prop} (h : WalkR Src La Lc P X g g' E)
    (hE : ∀ k y, OpsRF (P k) y → E k y → LK Lc k y ∨ E' k y) : WalkR Src La Lc P X g g' E' :=
  { h with rd := fun k y hy => (h.rd k y hy).elim Or.inl (hE k y hy) }

theorem WalkR.seq {Src : Nat × Lazy S → Prop} {La1 Lc1 La2 Lc2 : List (Nat × Lazy S)} {P1 P2 : Nat → List Pole}
    {X1 X2 : Nat → List (Nat × Need)} {g g1 g2 : Comp.Gen Map} {E : Nat → Nat → Prop}
    (h1 : WalkR Src La1 Lc1 P1 X1 g g1 E) (h2 : WalkR Src La2 Lc2 P2 X2 g1 g2 E) :
    WalkR Src (La1 ++ La2) (Lc1 ++ Lc2) (fun k => P2 k ++ P1 k) (fun k => X2 k ++ X1 k) g g2 E where
  le := Nat.le_trans h1.le h2.le
  cond y hy := by
    have l1 := h1.le
    have l2 := h2.le
    by_cases e2 : HoonMap.get g2.cond y = HoonMap.get g1.cond y
    · -- a key of the first walk
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1.cond y fun e => hy (e2.trans e)
      refine ⟨a1, Nat.lt_of_lt_of_le a2 l2, a3, fun w l h => Nat.lt_of_lt_of_le (a4 w l (by rw [← e2]; exact h)) l2,
        a5, fun k hk => ?_, fun e he hn => ?_, fun k p hp hn => ?_⟩
      · rw [defsOf_append] at hk
        rcases List.mem_append.mp hk with hk | hk
        · rcases h2.wr k y hk with ⟨e, he, -, hn⟩ | hf
          · exact a5 e he hn
          · omega
        · exact a6 k hk
      · rcases List.mem_append.mp he with he | he
        · exact a7 e he hn
        · rcases (h2.ent e he).2 y hn with ⟨e', he', -, hn'⟩ | hf
          · exact a5 e' he' hn'
          · omega
      · rcases List.mem_append.mp hp with hp | hp
        · rcases h2.ask k p y hp hn with ⟨e, he, -, hn⟩ | hf
          · exact a5 e he hn
          · omega
        · exact a8 k p hp hn
    · -- a key of the second walk
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2.cond y e2
      have e1 : HoonMap.get g1.cond y = HoonMap.get g.cond y := Classical.byContradiction fun e => by
        have := (h1.cond y e).2.1; omega
      refine ⟨Nat.le_trans l1 b1, b2, by rw [← e1]; exact b3, b4, b5, fun k hk => ?_, fun e he hn => ?_,
        fun k p hp hn => ?_⟩
      · rw [defsOf_append] at hk
        rcases List.mem_append.mp hk with hk | hk
        · exact b6 k hk
        · rcases h1.wr k y hk with ⟨e, he, -, hn⟩ | hf
          · exact b5 e he hn
          · omega
      · rcases List.mem_append.mp he with he | he
        · rcases (h1.ent e he).2 y hn with ⟨e', he', -, hn'⟩ | hf
          · exact b5 e' he' hn'
          · omega
        · exact b7 e he hn
      · rcases List.mem_append.mp hp with hp | hp
        · exact b8 k p hp hn
        · rcases h1.ask k p y hp hn with ⟨e, he, -, hn⟩ | hf
          · exact b5 e he hn
          · omega
  bo := h2.bo.trans h1.bo
  drop := h2.drop.trans h1.drop
  prep := prep_trans h1.prep h2.prep
  wr k d hd := by
    rw [defsOf_append] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact (h2.wr k d hd).imp_right fun h => ⟨Nat.le_trans h1.le h.1, h.2⟩
    · exact (h1.wr k d hd).imp_right fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 h2.le⟩
  rd k y hy := by
    rcases opsRF_append.mp hy with hy | ⟨-, hy⟩
    · exact (h2.rd k y hy).imp_left fun h => h.mono fun _ he => List.mem_append_right _ he
    · exact (h1.rd k y hy).imp_left fun h => h.mono fun _ he => List.mem_append_left _ he
  cov e he y hy := by
    rcases List.mem_append.mp he with he | he
    · rcases h1.cov e he y hy with h | h | ⟨p, hp, hq⟩
      · exact Or.inl (by rw [defsOf_append]; exact List.mem_append_right _ h)
      · exact Or.inr (Or.inl (h.mono fun _ he => List.mem_append_left _ he))
      · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ hp, hq⟩)
    · rcases h2.cov e he y hy with h | h | ⟨p, hp, hq⟩
      · exact Or.inl (by rw [defsOf_append]; exact List.mem_append_left _ h)
      · exact Or.inr (Or.inl (h.mono fun _ he => List.mem_append_right _ he))
      · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ hp, hq⟩)
  ent e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨l1, l2⟩ := h1.ent e he
      exact ⟨l1, fun y hy => (l2 y hy).imp_right fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 h2.le⟩⟩
    · obtain ⟨l1, l2⟩ := h2.ent e he
      exact ⟨l1, fun y hy => (l2 y hy).imp_right fun h => ⟨Nat.le_trans h1.le h.1, h.2⟩⟩
  ask k p y hp hy := by
    rcases List.mem_append.mp hp with hp | hp
    · exact (h2.ask k p y hp hy).imp_right fun h => ⟨Nat.le_trans h1.le h.1, h.2⟩
    · exact (h1.ask k p y hp hy).imp_right fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 h2.le⟩

/-- **`WalkR` at a smaller input and a smaller output with the same registers per label** (track O51g as
`MergeR.sub`; `+lazy-prune` drops only entries with no register; the same entries in another order is the
case `hk` from `Lc ⊆ Lc'`). -/
theorem WalkR.sub {Src : Nat × Lazy S → Prop} {La Lc La' Lc' : List (Nat × Lazy S)} {P : Nat → List Pole}
    {X : Nat → List (Nat × Need)} {g g' : Comp.Gen Map} {E : Nat → Nat → Prop} (h : WalkR Src La Lc P X g g' E)
    (ha : ∀ e ∈ La', e ∈ La) (hc : ∀ e ∈ Lc', e ∈ Lc) (hk : ∀ k y, LK Lc k y → LK Lc' k y) :
    WalkR Src La' Lc' P X g g' E where
  le := h.le
  cond y hy := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.cond y hy
    exact ⟨a1, a2, a3, a4, a5, a6, fun e he => a7 e (hc e he), a8⟩
  bo := h.bo
  drop := h.drop
  prep := h.prep
  wr := h.wr
  rd k y hy := (h.rd k y hy).imp_left (hk k y)
  cov e he y hy := (h.cov e (ha e he) y hy).imp_right (Or.imp_left (hk e.1 y))
  ent e he := h.ent e (hc e he)
  ask := h.ask

theorem WalkR.congr {Src : Nat × Lazy S → Prop} {La Lc La' Lc' : List (Nat × Lazy S)} {P : Nat → List Pole}
    {X : Nat → List (Nat × Need)} {g g' : Comp.Gen Map} {E : Nat → Nat → Prop} (h : WalkR Src La Lc P X g g' E)
    (ha : ∀ e ∈ La', e ∈ La) (hc : ∀ e, e ∈ Lc ↔ e ∈ Lc') : WalkR Src La' Lc' P X g g' E :=
  h.sub ha (fun e he => (hc e).mpr he) fun _ _ hk => hk.mono fun e he => (hc e).mp he

/-- **`DFG` and `DFSide` after a walk of ops in front** (track O51g; the second stage of `+copy`, `+split`
and, over `WalkR` since track O51h, `+into`): the top `E1` changes into `E'` with the same targets; its
trees are `La` (the walked trees) and `Rest` before, `Lc` (the walk's output) and `Rest` after (`h1`, `h'`);
the walk is a `WalkR` from `La` to `Lc` (`P k` in front at every label, `cond` kept, defines `La`'s
registers at `k` or fresh ones, reads first `Lc`'s at `k`, every `La` register at its label in `Lc` there
or written there, every `Lc` register one of `La`'s at its label or fresh); `Lc`'s labels are below `bo`
(track O51h: was `La`'s, from which it follows by `WalkR.ent`).
`dfG_neutral` over the new stack (`W1` from `WalkR.ent`, `W2` from `WalkR.cov`, (N4) from `WalkR.rd`, (N2)
from `WalkR.wr` and `DFSt.unp`), and `dfSide_walk`.  Track O51k (`+kern`): the walk may add keys (`WKey`) and
read first, or ask from, exempt registers `E k z`, each a key below the new `re` (`hEp`), under `CandC`.
The old statement is `E := False` (`candC_false`).  Track DF2: the new top is unmarked (`hmk'`) and apart from the
rest in the old blocks (`hap`, as `dfG_neutral` asks: at a fresh hop `DFApart.topFresh`, at an old top with a
register `DFApart.top`). -/
theorem dfGS_merge [MapKeys Map] {Γ : Type} [GMark Γ] {E1 E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {g' : Comp.Gen Map} {La Lc Rest : List (Nat × Lazy S)} {P : Nat → List Pole} {X : Nat → List (Nat × Need)}
    {sf' : Map SoftCall} {E : Nat → Nat → Prop} (D : DFG (E1 :: Gs) s) (St : DFSide (E1 :: Gs) s)
    (M : WalkR (fun e => e ∈ La) La Lc P X s.g g' E) (A : ReqGrow X P s.soft sf' E)
    (h1 : ∀ z q, TW (elEs E1) z q ↔ TW La z q ∨ TW Rest z q)
    (h' : ∀ z q, TW (elEs E') z q ↔ TW Lc z q ∨ TW Rest z q)
    (hlab : ∀ e ∈ Lc, e.1 < s.g.bo) (htg0 : gTgts E'.1 = gTgts E1.1)
    (hEp : ∀ k z, E k z → unproxy g'.cond z ≠ z ∧ z < g'.re) (hC : CandC (E' :: Gs) g' sf' E)
    (hmk' : UnM E') (hap : DFApart s.g.blocks (E' :: Gs))
    (hh : ∀ z ∈ GMark.held E'.2.2, ∃ a ∈ E1 :: Gs, z ∈ GMark.held a.2.2 := by
      exact fun z hz => ⟨_, List.mem_cons_self .., hz⟩) :
    DFG (E' :: Gs) ⟨g', sf'⟩ ∧ DFSide (E' :: Gs) ⟨g', sf'⟩ := by
  have hV1 : ∀ z q, q ∈ elsV (E1 :: Gs) z ↔ TW La z q ∨ TW Rest z q ∨ q ∈ elsV Gs z := fun z q => by
    rw [mem_elsV_cons, h1, or_assoc]
  have hV' : ∀ z q, q ∈ elsV (E' :: Gs) z ↔ TW Lc z q ∨ TW Rest z q ∨ q ∈ elsV Gs z := fun z q => by
    rw [mem_elsV_cons, h', or_assoc]
  have hkeep : ∀ q, ¬ WKey (fun e => e ∈ La) Lc P X s.g g' q → HoonMap.get g'.cond q = HoonMap.get s.g.cond q :=
    fun q h => Classical.byContradiction fun e => h (M.cond q e)
  have hunp : ∀ q, ¬ WKey (fun e => e ∈ La) Lc P X s.g g' q → (s.g.re ≤ q ∨ ∃ z, q ∈ elsV (E1 :: Gs) z) →
      unproxy g'.cond q = q := fun q hk h => by
    rw [unproxy_of_get (hkeep q hk)]; exact D.unp q (h.imp_right fun ⟨z, hz⟩ => ⟨z, Or.inl hz⟩)
  have hold : ∀ q z, q ∈ elsV (E1 :: Gs) z → ¬ WKey (fun e => e ∈ La) Lc P X s.g g' q := fun q z hz hk =>
    absurd (St.vlt z q (Or.inr hz)) (Nat.not_lt.mpr hk.1)
  have hLK : ∀ k y, LK Lc k y → TW Lc k y := fun k y ⟨e, he, h1, h2⟩ => ⟨e, he, h1, (mem_flatten _ _).mpr h2⟩
  have hE : ∀ x q, TW Lc x q → TW La x q ∨ (s.g.re ≤ q ∧ q < g'.re ∧ ¬ WKey (fun e => e ∈ La) Lc P X s.g g' q) :=
    fun x q ⟨e, he, h1, h2⟩ => by
      rcases (M.ent e he).2 q ((mem_flatten _ _).mp h2) with ⟨e', he', h3, h4⟩ | hf
      · exact Or.inl ⟨e', he', h3.trans h1, (mem_flatten _ _).mpr h4⟩
      · exact Or.inr ⟨hf.1, hf.2, fun hk => hk.2.2.2.2.2.2.1 e he ((mem_flatten _ _).mp h2)⟩
  have hW1 : ∀ x q, q ∈ elsV (E' :: Gs) x → q ∈ elsV (E1 :: Gs) x ∨
      (s.g.re ≤ q ∧ q < g'.re ∧ ¬ WKey (fun e => e ∈ La) Lc P X s.g g' q) := fun x q h => by
    rcases (hV' x q).mp h with h | h
    · rcases hE x q h with h | h
      · exact Or.inl ((hV1 x q).mpr (Or.inl h))
      · exact Or.inr h
    · exact Or.inl ((hV1 x q).mpr (Or.inr h))
  have hW1u : ∀ x q, q ∈ elsV (E' :: Gs) x → unproxy g'.cond q = q := fun x q h => by
    rcases hW1 x q h with h | h
    · exact hunp q (hold q x h) (Or.inr ⟨x, h⟩)
    · exact hunp q h.2.2 (Or.inl h.1)
  have hrd : ∀ k z, OpsRF (P k) z → z ∈ elsV (E' :: Gs) k ∨ E k z := fun k z h =>
    (M.rd k z h).imp_left fun h => (hV' k z).mpr (Or.inl (hLK _ _ h))
  have hwr : ∀ k d, d ∈ defsOf (P k) → TW La k d ∨ (s.g.re ≤ d ∧ d < g'.re) := fun k d hd =>
    (M.wr k d hd).imp_left fun ⟨e, he, h1, h2⟩ => ⟨e, he, h1, (mem_flatten _ _).mpr h2⟩
  have htg := tgts_top_iff (E := E1) (E' := E') (Gs := Gs) htg0
  have N : DFNeu (elsV (E1 :: Gs)) (elsV (E' :: Gs)) (fun t => ∃ e ∈ E1 :: Gs, t ∈ gTgts e.1) P s.g g' E := {
    bo := Nat.le_of_eq M.bo.symm
    re := M.le
    body := fun k _ => M.prep k
    newDef := fun k b hk hb => by
      rw [M.prep k] at hb
      obtain ⟨b0, hb0, -⟩ := Option.map_eq_some_iff.mp hb
      exact absurd (St.lab k b0 hb0) (Nat.not_lt.mpr hk)
    frontDef := fun k d hd => by
      rcases hwr k d hd with h | h
      · have hm := (hV1 k d).mpr (Or.inl h)
        exact ⟨Or.inr hm, hunp d (hold d k hm) (Or.inr ⟨k, hm⟩)⟩
      · exact ⟨Or.inl h, hunp d (fun hk => hk.2.2.2.2.2.1 k hd) (Or.inl h.1)⟩
    key := fun r h => let w := M.cond r h; ⟨w.1, w.2.1, w.2.2.1⟩
    read := fun k z h => (hrd k z h).imp_left fun hm => by rw [hW1u k z hm]; exact hm
    jmp := fun k b hk hb => by
      rw [M.prep k] at hb
      obtain ⟨b0, hb0, -⟩ := Option.map_eq_some_iff.mp hb
      exact absurd (St.lab k b0 hb0) (Nat.not_lt.mpr hk) }
  have hX : ∀ k p y, p ∈ X k → NMem p.2 y → y ∈ elsV (E1 :: Gs) k ∨ (s.g.re ≤ y ∧ y < g'.re) :=
    fun k p y hp hy => (M.ask k p y hp hy).imp_left fun ⟨e, he, h1, h2⟩ =>
      (hV1 k y).mpr (Or.inl ⟨e, he, h1, (mem_flatten _ _).mpr h2⟩)
  have hgD := dfG_neutral (g' := g') D St N A
    (fun k p y hp hy => (hX k p y hp hy).imp_right fun h =>
      ⟨h.1, h.2, hunp y (fun hk => hk.2.2.2.2.2.2.2 k p hp hy) (Or.inl h.1)⟩) htg
    (fun x q h => (hW1 x q h).imp_right fun h1 => ⟨h1.1, hW1u x q h⟩)
    (fun x q h => by
      rcases (hV1 x q).mp h with h | h
      · obtain ⟨e, he, h1, h2⟩ := h
        rcases M.cov e he q ((mem_flatten _ _).mp h2) with h3 | h3 | h3
        · exact Or.inr (Or.inl (h1 ▸ h3))
        · exact Or.inl ((hV' x q).mpr (Or.inl (h1 ▸ hLK _ _ h3)))
        · exact Or.inr (Or.inr (h1 ▸ h3))
      · exact Or.inl ((hV' x q).mpr (Or.inr h))) (fun k z h => Or.inr (hEp k z h).1) hC
    (MarkSub.top1 (D.top _ rfl) hmk' (fun t ht => htg0 ▸ ht) hh) hap
  have hvbo : ∀ z q, g'.bo ≤ z → q ∉ elsV (E' :: Gs) z := fun z q hz hq => by
    rw [M.bo] at hz
    rcases (hV' z q).mp hq with h | h
    · obtain ⟨e, he, h1, -⟩ := h
      have := hlab e he
      omega
    · exact (St.vbo z q hz).2 ((hV1 z q).mpr (Or.inr h))
  have hrd2 : ∀ k z, OpsRF (P k) z ∨ z ∈ defsOf (P k) → z < g'.re := fun k z h => by
    rcases h with h | h
    · rcases hrd k z h with h | h
      · rcases hW1 k z h with h1 | h1
        · exact Nat.lt_of_lt_of_le (St.vlt k z (Or.inr h1)) M.le
        · exact h1.2.1
      · exact (hEp k z h).2
    · rcases hwr k z h with h | h
      · exact Nat.lt_of_lt_of_le (St.vlt k z (Or.inr ((hV1 k z).mpr (Or.inl h)))) M.le
      · exact h.2
  have hc : ∀ r w l, HoonMap.get g'.cond r = some (w, l) → HoonMap.get s.g.cond r = some (w, l) ∨ w < g'.re :=
    fun r w l h => by
      by_cases e : HoonMap.get g'.cond r = HoonMap.get s.g.cond r
      · exact Or.inl (e ▸ h)
      · exact Or.inr ((M.cond r e).2.2.2.1 w l h)
  exact ⟨hgD, dfSide_walk St (fun k _ => M.prep k) (fun k b hk hb => by
      rw [M.prep k] at hb
      obtain ⟨b0, hb0, -⟩ := Option.map_eq_some_iff.mp hb
      exact absurd (St.lab k b0 hb0) (Nat.not_lt.mpr hk)) (Nat.le_of_eq M.bo.symm) M.le (M.drop.trans St.drop) hc A
    (fun k z h => (hEp k z h).2) hX htg (fun x q h => (hW1 x q h).imp_right fun h => ⟨h.1, h.2.1⟩) hvbo hrd2⟩

/-- **The fresh hop is an entry after the walk** (track O51g): the blocks are `+emit` of a hop to `th` (a
target below `bo`) at `bo`, then ops in front (`Prep`): every jump targets a label below `bo`
(`gEntry_of_jmpBelow`). -/
theorem gEntry_hopPrep {Γ : Type} {g : Comp.Gen Map} {bl : Map Blob} {th : Jmp} {Gs : List (GEl S Γ)}
    {P : Nat → List Pole} (hj : JmpLt g) (ht : th.there < g.bo)
    (hP : Prep P (HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop th⟩) bl) : GEntry bl Gs g.bo := by
  refine gEntry_of_jmpBelow fun k b j hb hjj => ?_
  rw [hP k] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases get_put_cases hb0 with ⟨rfl, rfl⟩ | ⟨-, hb1⟩
  · simp only [getJmps, List.mem_singleton] at hjj; subst hjj; exact ht
  · exact hj k b0 j hb1 hjj

/-- **A fresh hop, then a walk of ops in front** (track O51h; the shared frame of `+copy`, `+split`, `+into`,
`+mede`): `dfG_hop` to the fresh `o` (the goal's tree and the riders `R0` moved there), then a `WalkR` from the trees `La`
at the hop's state (`h1`) to `Lc`, which with `Rest` are the new top's trees (`h'`), its labels below the hop's
`bo` (`dfGS_merge`; the new top is apart from the rest because no label below the fresh `o` reaches it,
`not_rFrom_bo`).  Track O51k: with `dfGS_merge`'s exempt reads (`hEp`, `hC`).  Track DF2: no `hent`, and no entry
in the conclusion. -/
theorem dfGS_hopWalk [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (R0 R' : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) {o : Nat} {g1 g2 : Comp.Gen Map} {u : Lazy S}
    {La Lc Rest : List (Nat × Lazy S)} {P : Nat → List Pole} {X : Nat → List (Nat × Need)} {sf' : Map SoftCall}
    {E : Nat → Nat → Prop}
    (e1 : (emit ⟨[], [], Termin.hop nex.th⟩ : CM Map Nat) s.g = some (o, g1))
    (M : WalkR (fun e => e ∈ La) La Lc P X g1 g2 E) (A : ReqGrow X P s.soft sf' E)
    (h1 : ∀ z q, TW (elEs ((CGoalL.next nex.laz (jmp0 o), R0, γ) : GEl S Γ)) z q ↔ TW La z q ∨ TW Rest z q)
    (h' : ∀ z q, TW (elEs ((CGoalL.next u (jmp0 o), R', γ) : GEl S Γ)) z q ↔ TW Lc z q ∨ TW Rest z q)
    (hlab : ∀ e ∈ Lc, e.1 < g1.bo) (D : DFG ((nex.goal, R0, γ) :: Gs) s)
    (St : DFSide ((nex.goal, R0, γ) :: Gs) s)
    (hEp : ∀ k z, E k z → unproxy g2.cond z ≠ z ∧ z < g2.re)
    (hC : CandC ((CGoalL.next u (jmp0 o), R', γ) :: Gs) g2 sf' E) :
    DFG ((CGoalL.next u (jmp0 o), R', γ) :: Gs) ⟨g2, sf'⟩ ∧
      DFSide ((CGoalL.next u (jmp0 o), R', γ) :: Gs) ⟨g2, sf'⟩ := by
  have e1' : liftS (emit ⟨[], [], Termin.hop nex.th⟩ : CM Map Nat) s = some (o, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [e1]; rfl
  have D1 := dfG_hop (laz := nex.laz) (laz' := nex.laz) (R := R0) (R' := R0) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) hn rfl e1' D St (fun _ _ => Iff.rfl)
  have St1 := dfSide_hop (laz := nex.laz) (laz' := nex.laz) (R := R0) (R' := R0) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) hn rfl e1' D St (fun _ _ => Iff.rfl)
  obtain ⟨rfl, rfl⟩ := emit_eq e1 St.drop
  obtain ⟨hgD, hgS⟩ := dfGS_merge (E1 := ((CGoalL.next nex.laz (jmp0 s.g.bo), R0, γ) : GEl S Γ))
    (E' := ((CGoalL.next u (jmp0 s.g.bo), R', γ) : GEl S Γ)) (Rest := Rest) D1 St1 M A h1 h' hlab rfl hEp hC
    D.mk0 (D1.apart.topFresh (fun _ => D1.top _ rfl) (fun _ h => h) fun a ha t hta x hx => by
      rw [List.mem_singleton.mp hx]
      exact not_rFrom_bo St.jmp _ (St.tgt a (List.mem_cons_of_mem _ ha) t hta))
  exact ⟨hgD, hgS⟩

/-- **`hcopy` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51g):
`+copy` is `dfG_hop` (the goal's tree and the riders moved to the fresh hop `o`) and then the merge `+copy-lazy`
at `o` (`mr_copyLazyL`, `dfGS_merge`).  No premise beyond `DFSide`: `LabUniq second` (the field's `LL`;
`mergeForks` and `mergeBonds` index `second`'s forks and bonds by label, and a repeated label would drop registers)
is what `MergeR.cov` rests on.  Track DF2: no `hent`, and no entry in the conclusion. -/
theorem dfGS_copy [MapKeys Map] {Γ : Type} [GMark Γ] (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA first.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL first.laz s.g ∧ LL second s.g) (e : liftS (copyL first second) s = some (x, s'))
    (D : DFG ((first.goal, second :: R, γ) :: Gs) s) (St : DFSide ((first.goal, second :: R, γ) :: Gs) s) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold copyL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨laz, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨rfl, rfl⟩ := emit_eq e1 St.drop
  have hd1 : ({ s.g with bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop first.th⟩ } :
    Comp.Gen Map).drop = false := St.drop
  obtain ⟨P, M⟩ := mr_copyLazyL (fun e => e ∈ ((s.g.bo, first.laz) :: entries first.laz) ++ ((s.g.bo, second) :: entries second))
    s.g.bo first.laz second _ g2 laz e2 hd1 (fun e he => List.mem_append_left _ he)
    (fun e he => List.mem_append_right _ he) hL.2.1
  exact dfGS_hopWalk (E := fun _ _ => False) (hEp := fun _ _ h => h.elim) (hC := candC_false _ _ _)
    first (second :: R) R γ Gs hn s (Rest := fEs R s.g.bo) e1 M.toWalkR (ReqGrow.refl _ s.soft)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, tw_append, ← fEs]
      simp only [treeEs, or_assoc]
      exact Iff.rfl)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs]
      exact Iff.rfl)
    (fun e he => by
      obtain ⟨⟨e', he', h⟩, -⟩ := M.ent e he
      rw [← h]
      rcases List.mem_append.mp he' with he | he <;> rcases List.mem_cons.mp he with rfl | he
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hL.1.2 _ he)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hL.2.2 _ he)) D St

/-- **`hcopyAll` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51g): `dfGS_copy` of each rider
in turn (the induction of `di_copyAllAux`).  Track DF2: no `hent`, and no entry in the conclusion. -/
theorem dfGS_copyAll [MapKeys Map] {Γ : Type} [GMark Γ] (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (s' : GenSf Map), NoA nex.th →
      LL nex.laz s.g → (∀ b ∈ bys, LL b s.g) → liftS (copyAll nex bys) s = some (x, s') →
      DFG ((nex.goal, bys ++ R, γ) :: Gs) s → DFSide ((nex.goal, bys ++ R, γ) :: Gs) s →
      DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s'
  | [], nex, s, x, s', hn, hL, hB, e, D, St => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨D, St⟩
  | b :: rest, nex, s, x, s', hn, hL, hB, e, D, St => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll] at e'
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e'
    have hbo : s.g.bo ≤ g1.bo := ((nc_copyL nex b hn).fnj s.g nex1 g1 St.lab e1).1
    have hLb := hB b (List.mem_cons_self ..)
    obtain ⟨D1, St1⟩ := dfGS_copy nex b (rest ++ R) γ Gs hn s nex1 ⟨g1, s.soft⟩ ⟨hL, hLb⟩
      (by simp [liftS, e1]) D St
    have hL1 := lab_copyL (Q := fun k => k < g1.bo) e1 hL.1 hLb.1 (fun y hy => Nat.lt_of_lt_of_le (hL.2 y hy) hbo)
      (fun y hy => Nat.lt_of_lt_of_le (hLb.2 y hy) hbo)
    exact dfGS_copyAll R γ Gs rest nex1 ⟨g1, s.soft⟩ x ⟨g', s.soft⟩ (noA_copyL e1) hL1
      (fun b' hb' => ⟨(hB b' (List.mem_cons_of_mem _ hb')).1,
        fun y hy => Nat.lt_of_lt_of_le ((hB b' (List.mem_cons_of_mem _ hb')).2 y hy) hbo⟩)
      (by simp [liftS, e2]) D1 St1

#check @gEntry_of_jmpBelow
#check @tgts_top_iff
#check @dfSide_walk
#check @dfGS_merge
#check @gEntry_hopPrep
#check @not_rFrom_bo
#check @dfGS_copy
#check @dfGS_copyAll
#print axioms dfGS_copyAll

/-! ## The walks of `+split` and `+into` as merges (track O51g) -/

theorem lk_iff_tw {L : List (Nat × Lazy S)} {k y : Nat} : LK L k y ↔ TW L k y :=
  ⟨fun ⟨e, he, h1, h2⟩ => ⟨e, he, h1, (mem_flatten _ _).mpr h2⟩,
   fun ⟨e, he, h1, h2⟩ => ⟨e, he, h1, (mem_flatten _ _).mp h2⟩⟩

/-- **A node of a two-halves walk is a walk relation** (track O51g as `NodeMR`; track O51h: `WalkR`): from
the node's entry `(o, l)` to its halves' `(o, lh)`, `(o, lt)` (any lazies with the node's sure needs), with
ops in front at `o`. -/
def NodeWR (node : Sure S → Nat → CM Map (Sure S × Sure S)) : Prop :=
  ∀ (Src : Nat × Lazy S → Prop) (s : Sure S) (o : Nat) (g g' : Comp.Gen Map) (sh st : Sure S) (l lh lt : Lazy S),
    node s o g = some ((sh, st), g') → g.drop = false → Src (o, l) → l.sure = s → lh.sure = sh → lt.sure = st →
    ∃ P, WalkR Src [(o, l)] [(o, lh), (o, lt)] P noAsk g g'

/-- **A node's walk relation from its ops** (track O51g as `mr_node`; track O51h: `WalkR`): `A` put in front
at `o`, `cond`, `bo`, `drop` kept; `A` defines registers of the node or fresh ones and reads first registers
of the halves; every register of the node is in a half or defined by `A`; every register of a half is the
node's or fresh. -/
theorem wr_node {Src : Nat × Lazy S → Prop} {o : Nat} {l lh lt : Lazy S} {A : List Pole} {g g' : Comp.Gen Map}
    (hS : Src (o, l)) (hre : g.re ≤ g'.re) (hc : g'.cond = g.cond) (hbo : g'.bo = g.bo) (hd : g'.drop = g.drop)
    (hP : Prep (fun k => if k = o then A else []) g.blocks g'.blocks)
    (hw : ∀ x ∈ defsOf A, NMem l.sure.ned x ∨ (g.re ≤ x ∧ x < g'.re))
    (hr : ∀ y, OpsRF A y → NMem lh.sure.ned y ∨ NMem lt.sure.ned y)
    (hcov : ∀ y, NMem l.sure.ned y → y ∈ defsOf A ∨ NMem lh.sure.ned y ∨ NMem lt.sure.ned y)
    (hent : ∀ y, NMem lh.sure.ned y ∨ NMem lt.sure.ned y → NMem l.sure.ned y ∨ (g.re ≤ y ∧ y < g'.re)) :
    WalkR Src [(o, l)] [(o, lh), (o, lt)] (fun k => if k = o then A else []) noAsk g g' where
  le := hre
  cond y hy := absurd (by rw [hc]) hy
  bo := hbo
  drop := hd
  prep := hP
  wr k x hx := by
    by_cases hk : k = o
    · rw [if_pos hk] at hx; exact (hw x hx).imp_left fun h => ⟨(o, l), hS, hk.symm, h⟩
    · rw [if_neg hk] at hx; cases hx
  rd k y hy := by
    by_cases hk : k = o
    · rw [if_pos hk] at hy
      rcases hr y hy with h | h
      · exact Or.inl ⟨(o, lh), List.mem_cons_self .., hk.symm, h⟩
      · exact Or.inl ⟨(o, lt), List.mem_cons_of_mem _ (List.mem_singleton_self _), hk.symm, h⟩
    · rw [if_neg hk] at hy; exact hy.elim
  cov e he y hy := by
    rw [List.mem_singleton] at he; subst he
    rcases hcov y hy with h | h | h
    · exact Or.inl (by rw [if_pos rfl]; exact h)
    · exact Or.inr (Or.inl ⟨(o, lh), List.mem_cons_self .., rfl, h⟩)
    · exact Or.inr (Or.inl ⟨(o, lt), List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, h⟩)
  ent e he := by
    have he' : e = (o, lh) ∨ e = (o, lt) := by
      simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using he
    rcases he' with rfl | rfl
    · refine ⟨⟨(o, l), hS, rfl⟩, fun y hy => ?_⟩
      rcases hent y (Or.inl hy) with h | h
      · exact Or.inl ⟨(o, l), hS, rfl, h⟩
      · exact Or.inr h
    · refine ⟨⟨(o, l), hS, rfl⟩, fun y hy => ?_⟩
      rcases hent y (Or.inr hy) with h | h
      · exact Or.inl ⟨(o, l), hS, rfl, h⟩
      · exact Or.inr h
  ask _ _ _ hp := absurd hp List.not_mem_nil

section WalkWR
variable {node : Sure S → Nat → CM Map (Sure S × Sure S)} {loop : Lazy S → Nat → CM Map (Lazy S × Lazy S)}
  {forks : List (ForkE S) → CM Map (List (ForkE S) × List (ForkE S))}
  {bonds : List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))}

mutual
/-- **A two-halves walk is a walk relation** (track O51g as `wr_walkLoop`; track O51h: `WalkR`; `+split`'s and
`+into`'s `split-loop`): from the tree rooted at `o` to its two halves rooted at `o`, when every node is
(`NodeWR`); the walk lemma of the shape of `allE_walkLoop` (`WalkR.seq` along the walk, `WalkR.sub` at
`+lazy-prune`). -/
theorem wr_walkLoop (W : Walk2 node loop forks bonds) (hN : NodeWR node) (Src : Nat × Lazy S → Prop) :
    ∀ (l : Lazy S) (o : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S),
    loop l o g = some (x, g') → g.drop = false → (∀ e ∈ (o, l) :: entries l, Src e) →
    ∃ P, WalkR Src ((o, l) :: entries l) (((o, x.1) :: entries x.1) ++ ((o, x.2) :: entries x.2)) P noAsk g g'
  | mk s f b, o, g, g', x, h, hd, hS => by
    rw [W.eqLoop] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    by_cases hfb : (f.isEmpty && b.isEmpty) = true
    · rw [if_pos hfb] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨hf, hb⟩ := hfb
      obtain ⟨P, M⟩ := hN Src s o g _ sh st (mk s f b) (ofSure sh) (ofSure st) h1 hd
        (hS _ (List.mem_cons_self ..)) rfl rfl rfl
      refine ⟨P, M.congr (fun e he => ?_) (fun e => ?_)⟩
      · rw [hf, hb] at he ⊢; simpa [entries, bondEntries, forkEntries] using he
      · simp [entries_ofSure]
    · rw [if_neg hfb] at h
      obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      dsimp only at h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      dsimp only at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨P1, M1⟩ := hN Src s o g g1 sh st (mk s f b) (lazyPrune (mk sh fh bh)) (lazyPrune (mk st ft bt)) h1 hd
        (hS _ (List.mem_cons_self ..)) rfl rfl rfl
      have hS' : ∀ e, e ∈ bondEntries b ∨ e ∈ forkEntries f → Src e := fun e he =>
        hS e (List.mem_cons_of_mem _ (by simp only [entries, List.mem_append]; exact he))
      obtain ⟨P2, M2⟩ := wr_walkForks W hN Src f g1 g2 _ h2 (M1.drop.trans hd) (fun e he => hS' e (Or.inr he))
      obtain ⟨P3, M3⟩ := wr_walkBonds W hN Src b g2 g3 _ h3 (M2.drop.trans (M1.drop.trans hd))
        (fun e he => hS' e (Or.inl he))
      refine ⟨_, ((M1.seq M2).seq M3).sub (fun e he => ?_) (fun e he => ?_) (fun k y hk => ?_)⟩
      · simp only [entries, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he ⊢
        rcases he with he | he | he
        · exact Or.inl (Or.inl he)
        · exact Or.inr he
        · exact Or.inl (Or.inr he)
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with (he | he) | (he | he)
        · exact Or.inl (Or.inl (Or.inl he))
        · have := entries_prune_sub _ e he
          simp only [entries, List.mem_append] at this
          rcases this with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr he))
        · have := entries_prune_sub _ e he
          simp only [entries, List.mem_append] at this
          rcases this with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr (Or.inr h))
      · rw [lk_iff_tw] at hk ⊢
        simp only [tw_append, tw_cons] at hk
        rw [tw_append]
        rcases hk with ((h | h | h) | (h | h)) | (h | h)
        · exact Or.inl (tw_cons.mpr (Or.inl h))
        · exact Or.inr (tw_cons.mpr (Or.inl h))
        · exact absurd h tw_nil
        · exact Or.inl (tw_prune_parts (Or.inr h))
        · exact Or.inr (tw_prune_parts (Or.inr h))
        · exact Or.inl (tw_prune_parts (Or.inl h))
        · exact Or.inr (tw_prune_parts (Or.inl h))

theorem wr_walkForks (W : Walk2 node loop forks bonds) (hN : NodeWR node) (Src : Nat × Lazy S → Prop) :
    ∀ (f : List (ForkE S)) (g g' : Comp.Gen Map) (x : List (ForkE S) × List (ForkE S)),
    forks f g = some (x, g') → g.drop = false → (∀ e ∈ forkEntries f, Src e) →
    ∃ P, WalkR Src (forkEntries f) (forkEntries x.1 ++ forkEntries x.2) P noAsk g g'
  | [], g, g', x, h, _, _ => by
    rw [W.eqForks0] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, (MergeR.keep (L := []) (fun e he => absurd he List.not_mem_nil) g).toWalkR⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, h, hd, hS => by
    rw [W.eqForks1] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [forkEntries, List.mem_append] at hS
    obtain ⟨P1, M1⟩ := wr_walkLoop W hN Src y oy g g1 _ h1 hd (fun e he => hS e (Or.inl (Or.inl he)))
    obtain ⟨P2, M2⟩ := wr_walkLoop W hN Src n on g1 g2 _ h2 (M1.drop.trans hd) (fun e he => hS e (Or.inl (Or.inr he)))
    obtain ⟨P3, M3⟩ := wr_walkForks W hN Src rest g2 g3 _ h3 (M2.drop.trans (M1.drop.trans hd))
      (fun e he => hS e (Or.inr he))
    refine ⟨_, ((M1.seq M2).seq M3).congr (fun e he => ?_) (fun e => ?_)⟩
    · simpa only [forkEntries, List.mem_append] using he
    · simp only [forkEntries, List.mem_append, or_assoc, or_left_comm, or_comm]

theorem wr_walkBonds (W : Walk2 node loop forks bonds) (hN : NodeWR node) (Src : Nat × Lazy S → Prop) :
    ∀ (b : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    bonds b g = some (x, g') → g.drop = false → (∀ e ∈ bondEntries b, Src e) →
    ∃ P, WalkR Src (bondEntries b) (bondEntries x.1 ++ bondEntries x.2) P noAsk g g'
  | [], g, g', x, h, _, _ => by
    rw [W.eqBonds0] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, (MergeR.keep (L := []) (fun e he => absurd he List.not_mem_nil) g).toWalkR⟩
  | (o, l) :: rest, g, g', x, h, hd, hS => by
    rw [W.eqBonds1] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [bondEntries, List.mem_append] at hS
    obtain ⟨P1, M1⟩ := wr_walkLoop W hN Src l o g g1 _ h1 hd (fun e he => hS e (Or.inl he))
    obtain ⟨P2, M2⟩ := wr_walkBonds W hN Src rest g1 g2 _ h2 (M1.drop.trans hd) (fun e he => hS e (Or.inr he))
    refine ⟨_, (M1.seq M2).congr (fun e he => ?_) (fun e => ?_)⟩
    · simpa only [bondEntries, List.mem_append] using he
    · simp only [bondEntries, List.mem_append, or_assoc, or_left_comm, or_comm]
end
end WalkWR

/-- **A node of `+split` is a walk relation** (track O51g; `WalkR` since O51h): `+split-need` puts `con h t r` at `o` for a `%this` /
`%both` need (`r` the node's root, `h`, `t` the halves' roots), nothing for `%pair` / `%none`. -/
theorem nodeWR_splitSure : NodeWR (Map := Map) (splitSure (S := S)) := by
  intro Src s o g g' sh st l lh lt h hd hS hl hh ht
  unfold splitSure at h
  obtain ⟨⟨lk1, lk2⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nh, nt⟩, g2⟩, h2, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  have hh' : lh.sure.ned = nh := by rw [hh]
  have ht' : lt.sure.ned = nt := by rw [ht]
  have hl' : l.sure.ned = s.ned := by rw [hl]
  have hP0 : Prep (fun k => if k = o then ([] : List Pole) else []) g.blocks g.blocks := by
    simp only [ite_self]; exact prep_nil _
  cases hn : s.ned with
  | pair p q =>
    rw [hn] at h2
    simp only [splitNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    exact ⟨_, wr_node (A := []) (lh := lh) (lt := lt) hS (Nat.le_refl _) rfl rfl rfl hP0
      (fun x hx => by simp [defsOf] at hx) (fun y hy => by simp [OpsRF] at hy) (fun y hy => by rw [hl', hn] at hy; rw [hh', ht']; exact Or.inr hy)
      (fun y hy => by rw [hh', ht'] at hy; rw [hl', hn]; exact Or.inl hy)⟩
  | none =>
    rw [hn] at h2
    simp only [splitNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    exact ⟨_, wr_node (A := []) (lh := lh) (lt := lt) hS (Nat.le_refl _) rfl rfl rfl hP0
      (fun x hx => by simp [defsOf] at hx) (fun y hy => by simp [OpsRF] at hy) (fun y hy => by rw [hl', hn] at hy; exact hy.elim)
      (fun y hy => by rw [hh', ht'] at hy; rcases hy with hy | hy <;> exact hy.elim)⟩
  | this r =>
    rw [hn] at h2
    simp only [splitNeed, bind_apply, re_apply, Option.bind_some] at h2
    obtain ⟨⟨_, g3⟩, h3, h2⟩ := Option.bind_eq_some_iff.mp h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    obtain ⟨e1, e2, e3, -⟩ := addOps_gen h3
    obtain ⟨-, hc, hP⟩ := addOps_step (g := { g with re := g.re + 1 + 1 }) hd h3
    refine ⟨_, wr_node (lh := lh) (lt := lt) hS (by rw [e1]; show g.re ≤ g.re + 1 + 1; omega) hc e2 e3 hP
      (fun x hx => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)⟩
    · rw [defsOf_con, List.mem_singleton] at hx; subst hx
      rw [hl', hn]; exact Or.inl rfl
    · rw [hh', ht']; simpa [NMem] using opsRF_con.mp hy
    · rw [hl', hn] at hy
      exact Or.inl (by simp only [NMem] at hy; subst hy; simp [defsOf, aliasDst])
    · rw [hh', ht'] at hy
      simp only [NMem] at hy
      rw [e1]
      rcases hy with rfl | rfl
      · exact Or.inr ⟨Nat.le_refl _, by show _ < g.re + 1 + 1; omega⟩
      · exact Or.inr ⟨Nat.le_succ _, by show _ < g.re + 1 + 1; omega⟩
  | both r p q =>
    rw [hn] at h2
    simp only [splitNeed] at h2
    obtain ⟨⟨r1, n1⟩, g4, h4, h2⟩ := bind_some h2
    obtain ⟨⟨r2, n2⟩, g5, h5, h2⟩ := bind_some h2
    obtain ⟨_, g6, h6, h2⟩ := bind_some h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    obtain ⟨G1, L1, M1, -⟩ := must_spec h4
    obtain ⟨G2, L2, M2, -⟩ := must_spec h5
    have K1 := must_top h4
    have K2 := must_top h5
    have k1 : g4.blocks = g.blocks := by rw [G1]
    have k2 : g5.blocks = g4.blocks := by rw [G2]
    have c1 : g4.cond = g.cond := by rw [G1]
    have c2 : g5.cond = g4.cond := by rw [G2]
    have b1 : g4.bo = g.bo := by rw [G1]
    have b2 : g5.bo = g4.bo := by rw [G2]
    have d1 : g4.drop = g.drop := by rw [G1]
    have d2 : g5.drop = g4.drop := by rw [G2]
    obtain ⟨e1, e2, e3, -⟩ := addOps_gen h6
    obtain ⟨-, hc, hP⟩ := addOps_step (by rw [d2, d1]; exact hd) h6
    rw [k2, k1] at hP
    refine ⟨_, wr_node (lh := lh) (lt := lt) hS (by omega) (by rw [hc, c2, c1]) (by rw [e2, b2, b1])
      (by rw [e3, d2, d1]) hP (fun x hx => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)⟩
    · rw [defsOf_con, List.mem_singleton] at hx; subst hx
      rw [hl', hn]; exact Or.inl (Or.inl rfl)
    · rw [hh', ht']
      rcases opsRF_con.mp hy with rfl | rfl
      · exact Or.inl K1
      · exact Or.inr K2
    · rw [hl', hn] at hy
      rcases hy with rfl | hy | hy
      · exact Or.inl (by simp [defsOf, aliasDst])
      · exact Or.inr (Or.inl (by rw [hh']; exact must_keep h4 hy))
      · exact Or.inr (Or.inr (by rw [ht']; exact must_keep h5 hy))
    · rw [hh', ht'] at hy
      rw [hl', hn]
      rcases hy with hy | hy
      · rcases M1 y hy with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr ⟨h.1, by omega⟩
      · rcases M2 y hy with h | h
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr ⟨by omega, by omega⟩

/-- **The registers of `+into-need`'s recursion** (track O51h): what the `%con` ops read first is the donor's
or the recipient's, every register of the need is defined by them or in a half, and they define registers
of the need or fresh ones.  `intoRec_raw` and `intoRec_wr` ask the need `Distinct` and below `re` for their
other conclusions; these three need neither. -/
theorem wk_intoRec : ∀ (axe : Nat) (ned : Need) (g g' : Comp.Gen Map) (d r : Need) (ops : List Pole),
    1 ≤ axe → intoRec axe ned g = some ((d, r, ops), g') →
    (∀ y, OpsRF ops y → NMem d y ∨ NMem r y) ∧ (∀ y, NMem ned y → y ∈ defsOf ops ∨ NMem d y ∨ NMem r y) ∧
    (∀ y ∈ defsOf ops, NMem ned y ∨ (g.re ≤ y ∧ y < g'.re)) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
  intro ned g g' d r ops ha h
  rw [intoRec] at h
  by_cases h1 : axe ≤ 1
  · rw [dif_pos h1] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨fun y hy => by simp [OpsRF] at hy, fun y hy => Or.inr (Or.inl hy), fun y hy => by simp [defsOf] at hy⟩
  rw [dif_neg h1] at h
  have lt := mas_lt axe (by omega)
  have m1 : 1 ≤ mas axe := mas_pos axe (by omega)
  generalize decide (cap axe = 2) = b at h
  cases ned with
  | none =>
    obtain ⟨⟨d0, r0, ops0⟩, g1, e1, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨rf1, -, wr1⟩ := ih _ lt _ _ _ _ _ _ m1 e1
    exact ⟨fun y hy => (rf1 y hy).imp_right fun e => (nmem_side b _ _ y).mpr (Or.inl e), fun y hy => hy.elim, wr1⟩
  | this x0 =>
    obtain ⟨l, g1, e1, h⟩ := bind_some h
    rw [re_apply] at e1; simp only [Option.some.injEq, Prod.mk.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨r', g2, e2, h⟩ := bind_some h
    rw [re_apply] at e2; simp only [Option.some.injEq, Prod.mk.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
    obtain ⟨⟨d0, r0, ops0⟩, g3, e3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    have I3 := intoRec_ok _ _ _ _ _ _ _ m1 e3
    have hle : g.re + 1 + 1 ≤ g3.re := by have := I3.le; simpa using this
    obtain ⟨rf1, cv1, wr1⟩ := ih _ lt _ _ _ _ _ _ m1 e3
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rcases opsRF_append.mp hy with e | ⟨hn, e⟩
      · exact (rf1 y e).imp_right fun e => (nmem_side b _ _ y).mpr (Or.inl e)
      · rw [opsRF_con] at e
        cases b
        · rcases e with rfl | rfl
          · exact Or.inr ((nmem_side false _ _ _).mpr (Or.inr (by simp [NMem])))
          · rcases cv1 (g.re + 1) (by simp [NMem]) with e | e | e
            · exact absurd e hn
            · exact Or.inl e
            · exact Or.inr ((nmem_side false _ _ _).mpr (Or.inl e))
        · rcases e with rfl | rfl
          · rcases cv1 g.re (by simp [NMem]) with e | e | e
            · exact absurd e hn
            · exact Or.inl e
            · exact Or.inr ((nmem_side true _ _ _).mpr (Or.inl e))
          · exact Or.inr ((nmem_side true _ _ _).mpr (Or.inr (by simp [NMem])))
    · simp only [NMem] at hy; subst hy
      left; rw [defsOf_append, defsOf_con]; simp
    · rw [defsOf_append, defsOf_con] at hy
      rcases List.mem_append.mp hy with hy | hy
      · rcases wr1 y hy with e | e
        · right; cases b <;> simp [NMem] at e <;> subst e <;> simp <;> omega
        · right; simp at e ⊢; omega
      · rw [List.mem_singleton] at hy; exact Or.inl hy
  | pair p q =>
    obtain ⟨⟨d0, r0, ops0⟩, g1, e1, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨rf1, cv1, wr1⟩ := ih _ lt _ _ _ _ _ _ m1 e1
    refine ⟨fun y hy => (rf1 y hy).imp_right fun e => (nmem_side b _ _ y).mpr (Or.inl e), fun y hy => ?_,
      fun y hy => (wr1 y hy).imp_left fun e => ?_⟩
    · cases b
      · rcases hy with e | e
        · exact Or.inr (Or.inr ((nmem_side false _ _ y).mpr (Or.inr (by simpa using e))))
        · rcases cv1 y (by simpa using e) with e' | e' | e'
          · exact Or.inl e'
          · exact Or.inr (Or.inl e')
          · exact Or.inr (Or.inr ((nmem_side false _ _ y).mpr (Or.inl e')))
      · rcases hy with e | e
        · rcases cv1 y (by simpa using e) with e' | e' | e'
          · exact Or.inl e'
          · exact Or.inr (Or.inl e')
          · exact Or.inr (Or.inr ((nmem_side true _ _ y).mpr (Or.inl e')))
        · exact Or.inr (Or.inr ((nmem_side true _ _ y).mpr (Or.inr (by simpa using e))))
    · cases b
      · exact Or.inr (by simpa using e)
      · exact Or.inl (by simpa using e)
  | both x0 hh tt =>
    obtain ⟨⟨l1, l2⟩, g1, e1, h⟩ := bind_some h
    obtain ⟨⟨r1, r2⟩, g2, e2, h⟩ := bind_some h
    obtain ⟨⟨d0, r0, ops0⟩, g3, e3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨-, le1, m1', -⟩ := must_spec e1
    obtain ⟨-, le2, m2', -⟩ := must_spec e2
    have le3 := (intoRec_ok _ _ _ _ _ _ _ m1 e3).le
    have k1 := must_top e1
    have k2 := must_top e2
    obtain ⟨rf1, cv1, wr1⟩ := ih _ lt _ _ _ _ _ _ m1 e3
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rcases opsRF_append.mp hy with e | ⟨hn, e⟩
      · exact (rf1 y e).imp_right fun e => (nmem_side b _ _ y).mpr (Or.inl e)
      · rw [opsRF_con] at e
        cases b
        · rcases e with rfl | rfl
          · exact Or.inr ((nmem_side false _ _ _).mpr (Or.inr (by simpa using k1)))
          · rcases cv1 _ (by simpa using k2) with e | e | e
            · exact absurd e hn
            · exact Or.inl e
            · exact Or.inr ((nmem_side false _ _ _).mpr (Or.inl e))
        · rcases e with rfl | rfl
          · rcases cv1 _ (by simpa using k1) with e | e | e
            · exact absurd e hn
            · exact Or.inl e
            · exact Or.inr ((nmem_side true _ _ _).mpr (Or.inl e))
          · exact Or.inr ((nmem_side true _ _ _).mpr (Or.inr (by simpa using k2)))
    · rcases hy with rfl | hy | hy
      · left; rw [defsOf_append, defsOf_con]; simp
      · have hl := must_keep e1 hy
        cases b
        · exact Or.inr (Or.inr ((nmem_side false _ _ _).mpr (Or.inr (by simpa using hl))))
        · rcases cv1 y (by simpa using hl) with e | e | e
          · exact Or.inl (by rw [defsOf_append]; exact List.mem_append_left _ e)
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr ((nmem_side true _ _ _).mpr (Or.inl e)))
      · have hr := must_keep e2 hy
        cases b
        · rcases cv1 y (by simpa using hr) with e | e | e
          · exact Or.inl (by rw [defsOf_append]; exact List.mem_append_left _ e)
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr ((nmem_side false _ _ _).mpr (Or.inl e)))
        · exact Or.inr (Or.inr ((nmem_side true _ _ _).mpr (Or.inr (by simpa using hr))))
    · rw [defsOf_append, defsOf_con] at hy
      rcases List.mem_append.mp hy with hy | hy
      · rcases wr1 y hy with e | e
        · cases b
          · rcases m2' y (by simpa using e) with e | e
            · exact Or.inl (Or.inr (Or.inr e))
            · exact Or.inr ⟨by omega, by omega⟩
          · rcases m1' y (by simpa using e) with e | e
            · exact Or.inl (Or.inr (Or.inl e))
            · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, e.2⟩
      · rw [List.mem_singleton] at hy; exact Or.inl (Or.inl hy)

/-- **A node of `+into` is a walk relation** (track O51h): `+into-need`'s `%con` ops at `o` (`wk_intoRec`; the
halves' registers the need's or fresh: `intoRec_ok`), none at the axis `1`. -/
theorem nodeWR_intoSure (axe : Nat) : NodeWR (Map := Map) (intoSure (S := S) axe) := by
  intro Src s o g g' sh st l lh lt h hd hS hl hh ht
  unfold intoSure at h
  obtain ⟨⟨ld, lr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nd, nr⟩, g2⟩, h2, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  have hh' : lh.sure.ned = nd := by rw [hh]
  have ht' : lt.sure.ned = nr := by rw [ht]
  have hl' : l.sure.ned = s.ned := by rw [hl]
  unfold intoNeed at h2
  by_cases a0 : axe = 0
  · rw [if_pos a0] at h2; cases h2
  rw [if_neg a0] at h2
  by_cases a1 : axe = 1
  · rw [if_pos a1] at h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    exact ⟨_, wr_node (A := []) (lh := lh) (lt := lt) hS (Nat.le_refl _) rfl rfl rfl prep_same
      (fun x hx => by simp [defsOf] at hx) (fun y hy => by simp [OpsRF] at hy)
      (fun y hy => Or.inr (Or.inl (by rw [hh', ← hl']; exact hy)))
      (fun y hy => by
        rw [hh', ht'] at hy
        rcases hy with hy | hy
        · exact Or.inl (by rw [hl']; exact hy)
        · exact hy.elim)⟩
  rw [if_neg a1] at h2
  obtain ⟨d, r, ops, g1, e1, e2, ex⟩ := intoLoop_rec _ _ _ _ _ _ _ h2
  simp only [List.foldl_nil, Prod.mk.injEq] at ex
  obtain ⟨rfl, rfl⟩ := ex
  rw [List.append_nil] at e2
  have I := intoRec_ok axe s.ned g g1 nd nr ops (by omega) e1
  obtain ⟨rf, cv, wr⟩ := wk_intoRec axe s.ned g g1 nd nr ops (by omega) e1
  obtain ⟨q1, q2, q3, -⟩ := addOps_gen e2
  have k1 : g1.blocks = g.blocks := by rw [I.gen]
  have c1 : g1.cond = g.cond := by rw [I.gen]
  have b1 : g1.bo = g.bo := by rw [I.gen]
  have d1 : g1.drop = g.drop := by rw [I.gen]
  obtain ⟨-, hc, hP⟩ := addOps_step (by rw [d1]; exact hd) e2
  rw [k1] at hP
  exact ⟨_, wr_node (lh := lh) (lt := lt) hS (by rw [q1]; exact I.le) (by rw [hc, c1]) (by rw [q2, b1])
    (by rw [q3, d1]) hP (fun x hx => by rw [hl', q1]; exact wr x hx) (fun y hy => by rw [hh', ht']; exact rf y hy)
    (fun y hy => by rw [hh', ht']; rw [hl'] at hy; exact cv y hy)
    (fun y hy => by
      rw [hh', ht'] at hy
      rw [hl', q1]
      rcases hy with hy | hy
      · exact I.md y hy
      · exact I.mr y hy)⟩

/-- **A fresh hop, then a two-halves walk** (track O51h; the shared proof of `+split` and `+into`): `dfG_hop`
to the fresh `o`, then the walk at `o` (`wr_walkLoop` at a `NodeWR` node, `dfGS_merge`): one half (`u`) is
the new goal's tree, the other (`v`) a new rider.  No premise beyond `DFSide`. -/
theorem dfGS_halves [MapKeys Map] {Γ : Type} [GMark Γ] {node : Sure S → Nat → CM Map (Sure S × Sure S)}
    {loop : Lazy S → Nat → CM Map (Lazy S × Lazy S)} {forks : List (ForkE S) → CM Map (List (ForkE S) × List (ForkE S))}
    {bonds : List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))}
    (W : Walk2 node loop forks bonds) (hN : NodeWR node) (nex : NextL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) {o : Nat} {g1 g2 : Comp.Gen Map} {a b u v : Lazy S}
    (hL : LL nex.laz s.g) (e1 : (emit ⟨[], [], Termin.hop nex.th⟩ : CM Map Nat) s.g = some (o, g1))
    (e2 : loop nex.laz o g1 = some ((a, b), g2)) (huv : (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s) :
    DFG ((CGoalL.next u (jmp0 o), v :: R, γ) :: Gs) ⟨g2, s.soft⟩ ∧
      DFSide ((CGoalL.next u (jmp0 o), v :: R, γ) :: Gs) ⟨g2, s.soft⟩ := by
  obtain ⟨rfl, rfl⟩ := emit_eq e1 St.drop
  obtain ⟨P, M⟩ := wr_walkLoop W hN (fun e => e ∈ (s.g.bo, nex.laz) :: entries nex.laz)
    nex.laz s.g.bo _ g2 _ e2 St.drop (fun e he => he)
  exact dfGS_hopWalk (E := fun _ _ => False) (hEp := fun _ _ h => h.elim) (hC := candC_false _ _ _)
    nex R (v :: R) γ Gs hn s (Rest := fEs R s.g.bo) e1 M (ReqGrow.refl _ s.soft)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs]
      exact Iff.rfl)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, tw_append, ← fEs]
      simp only [treeEs, or_assoc]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact or_left_comm)
    (fun e he => by
      obtain ⟨⟨e', he', h⟩, -⟩ := M.ent e he
      rw [← h]
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hL.2 e' he')) D St

/-- **`hsplit` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51g;
since O51h the instance of `dfGS_halves` at `split-loop`): the head half is the new goal's tree, the tail
half a new rider.  No premise beyond `DFSide`. -/
theorem dfGS_split [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (splitL nex) s = some (x, s')) (D : DFG ((nex.goal, R, γ) :: Gs) s)
    (St : DFSide ((nex.goal, R, γ) :: Gs) s) :
    DFG ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold splitL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨⟨hd, tl⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  exact dfGS_halves walk2_split nodeWR_splitSure nex R γ Gs hn s hL e1 e2 (Or.inl ⟨rfl, rfl⟩) D St

/-- **`hinto` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51h; the
instance of `dfGS_halves` at `+into`'s walk, `nodeWR_intoSure`): the recipient half is the new goal's tree,
the donor half a new rider (`di_into`'s shape).  No premise beyond `DFSide`. -/
theorem dfGS_into [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (intoL nex axe) s = some (x, s')) (D : DFG ((nex.goal, R, γ) :: Gs) s)
    (St : DFSide ((nex.goal, R, γ) :: Gs) s) :
    DFG ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold intoL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨⟨dn, rs⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  exact dfGS_halves (walk2_into axe) (nodeWR_intoSure axe) nex R γ Gs hn s hL e1 e2 (Or.inr ⟨rfl, rfl⟩) D St

#check @lk_iff_tw
#check @WalkR
#check @MergeR.toWalkR
#check @WalkR.seq
#check @WalkR.sub
#check @WalkR.congr
#check @NodeWR
#check @wr_node
#check @wr_walkLoop
#check @nodeWR_splitSure
#check @dfGS_split
#check @wk_intoRec
#check @nodeWR_intoSure
#check @dfGS_halves
#check @dfGS_into
#print axioms dfGS_split
#print axioms dfGS_into

/-! ## `+mede` (track O51h; track O51i: with the soft asks) -/

/-- **What `+mede`'s loop does** (track O51h at `CM`; track O51i: at `CMS`, with `+crash-need`'s soft asks):
ops `P` in front (at `o`, and `+crash-need`'s `imm` at the head of a soft `o`) that read nothing first and
define registers of the need at `o` or fresh ones; the soft map grows by req pairs at `o` only, each a part
of the need (`ReqGrow`); every register of the need is defined at `o` or asked there. -/
def MedeW (o : Nat) (ned : Need) (s s' : GenSf Map) : Prop :=
  s.g.re ≤ s'.g.re ∧ s'.g.drop = s.g.drop ∧ s'.g.cond = s.g.cond ∧ s'.g.bo = s.g.bo ∧
    ∃ P X, Prep P s.g.blocks s'.g.blocks ∧ ReqGrow X P s.soft s'.soft ∧
      (∀ r, NMem ned r → r ∈ defsOf (P o) ∨ ∃ p ∈ X o, NMem p.2 r) ∧ (∀ k y, ¬ OpsRF (P k) y) ∧
      (∀ k d, d ∈ defsOf (P k) → (k = o ∧ NMem ned d) ∨ (s.g.re ≤ d ∧ d < s'.g.re)) ∧
      ∀ k p y, p ∈ X k → NMem p.2 y → k = o ∧ NMem ned y

theorem medeW_trans {o : Nat} {n1 n2 n : Need} {a b c : GenSf Map} (h1 : MedeW o n1 a b) (h2 : MedeW o n2 b c)
    (hn : ∀ r, NMem n r → NMem n1 r ∨ NMem n2 r) (hb : ∀ r, NMem n1 r ∨ NMem n2 r → NMem n r) :
    MedeW o n a c := by
  obtain ⟨l1, d1, c1, b1, P1, X1, pP1, A1, kA1, rA1, wA1, xA1⟩ := h1
  obtain ⟨l2, d2, c2, b2, P2, X2, pP2, A2, kA2, rA2, wA2, xA2⟩ := h2
  refine ⟨Nat.le_trans l1 l2, d2.trans d1, c2.trans c1, b2.trans b1, _, _, prep_trans pP1 pP2, A1.seq A2,
    fun r hr => ?_, fun k y hy => ?_, fun k d hd => ?_, fun k p y hp hy => ?_⟩
  · rw [defsOf_append]
    rcases hn r hr with h | h
    · rcases kA1 r h with h | ⟨p, hp, hq⟩
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr ⟨p, List.mem_append_right _ hp, hq⟩
    · rcases kA2 r h with h | ⟨p, hp, hq⟩
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr ⟨p, List.mem_append_left _ hp, hq⟩
  · rcases opsRF_append.mp hy with h | ⟨-, h⟩
    · exact rA2 k y h
    · exact rA1 k y h
  · rw [defsOf_append] at hd
    rcases List.mem_append.mp hd with hd | hd
    · rcases wA2 k d hd with h | h
      · exact Or.inl ⟨h.1, hb d (Or.inr h.2)⟩
      · exact Or.inr ⟨Nat.le_trans l1 h.1, h.2⟩
    · rcases wA1 k d hd with h | h
      · exact Or.inl ⟨h.1, hb d (Or.inl h.2)⟩
      · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 l2⟩
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨e1, e2⟩ := xA2 k p y hp hy; exact ⟨e1, hb y (Or.inr e2)⟩
    · obtain ⟨e1, e2⟩ := xA1 k p y hp hy; exact ⟨e1, hb y (Or.inl e2)⟩

/-- Ops put in front at `o` only, no req pair, after `re` grew to `k0`. -/
theorem medeW_ops {o k0 : Nat} {A : List Pole} {ned : Need} {s s' : GenSf Map} (hd : s.g.drop = false)
    (hk0 : s.g.re ≤ k0) (h : liftS (addOps o A) ⟨{ s.g with re := k0 }, s.soft⟩ = some ((), s'))
    (hk : ∀ r, NMem ned r → r ∈ defsOf A) (hr : ∀ y, ¬ OpsRF A y)
    (hw : ∀ d ∈ defsOf A, NMem ned d ∨ (s.g.re ≤ d ∧ d < k0)) : MedeW o ned s s' := by
  obtain ⟨g', h', rfl⟩ := liftS_some h
  obtain ⟨⟨b1, d1, -, r1, -⟩, c1, p⟩ := addOps_step (g := { s.g with re := k0 }) hd h'
  have r1' : k0 ≤ g'.re := r1
  refine ⟨Nat.le_trans hk0 r1', d1, c1, b1, _, noAsk, p, ReqGrow.refl _ s.soft, fun y hy => Or.inl ?_, fun k y hy => ?_,
    fun k d hd => ?_, fun _ _ _ hp => absurd hp List.not_mem_nil⟩
  · rw [if_pos rfl]; exact hk y hy
  · by_cases e : k = o
    · rw [if_pos e] at hy; exact hr y hy
    · rw [if_neg e] at hy; exact hy
  · by_cases e : k = o
    · rw [if_pos e] at hd
      exact (hw d hd).imp (fun h => ⟨e, h⟩) fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 r1'⟩
    · rw [if_neg e] at hd; simp [defsOf] at hd

theorem medeW_imm {o : Nat} {som : Noun} {r : Nat} {ned : Need} {s s' : GenSf Map} (hd : s.g.drop = false)
    (hn : ∀ y, NMem ned y ↔ y = r) (h : liftS (addOps o [Pole.imm som r]) s = some ((), s')) : MedeW o ned s s' :=
  medeW_ops (k0 := s.g.re) hd (Nat.le_refl _) h (fun y hy => by rw [(hn y).mp hy]; simp [defsOf, aliasDst])
    (fun y hy => by
      rcases hy with hy | ⟨-, hy⟩
      · simp [aliasReads, aliasDst, Opt.poleRegs] at hy
      · exact hy)
    (fun y hy => by simp [defsOf, aliasDst] at hy; exact Or.inl ((hn y).mpr hy))

/-- **`+crash-need` at a constant that does not fit** (track O51i: both cases of `crashNeedS`): at a soft `o`
the fresh atom register in front of the entry's head and the need asked at `o` (`+soft-ask`); elsewhere the
old ops at `o`. -/
theorem medeW_crash {o n : Nat} {ned : Need} {s s' : GenSf Map} (hd : s.g.drop = false)
    (h : crashNeedS o (Sum.inl n) ned s = some ((), s')) : MedeW o ned s s' := by
  simp only [crashNeedS] at h
  obtain ⟨r, s1, h1, h⟩ := cms_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  rw [re_apply] at h1'
  simp only [Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  simp only [withSoft] at h
  have hd1 : ({ s.g with re := s.g.re + 1 } : Comp.Gen Map).drop = false := hd
  split at h
  · rename_i hso0
    have hso : (HoonMap.get s.soft o).isSome = true := hso0
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hso
    obtain ⟨hh, s2, h2, h⟩ := cms_bind_some h
    simp only [softHead, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨u, s3, h3, h4⟩ := cms_bind_some h
    obtain ⟨g3, h3', rfl⟩ := liftS_some h3
    obtain ⟨⟨b3, d3, -, r3, -⟩, c3, p3⟩ := addOps_step hd1 h3'
    have r3' : s.g.re + 1 ≤ g3.re := r3
    have hd3 : g3.drop = false := d3.trans hd1
    simp only [softAsk, hd3, Bool.false_eq_true, if_false, hc, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    refine ⟨Nat.le_trans (Nat.le_succ _) r3', d3, c3, b3, _, fun k => if k = o then [(s.g.re, ned)] else [], p3,
      ⟨fun k => ?_, fun k p hp => ?_, fun k c0 p hc0 hp => ?_⟩, fun y hy => Or.inr ⟨(s.g.re, ned), ?_, hy⟩,
      fun k y hy => ?_, fun k d hd => ?_, fun k p y hp hy => ?_⟩
    · try dsimp only
      rw [HoonMap.get_put]
      by_cases e : k = o
      · subst e; rw [if_pos rfl, if_pos rfl, hc]; rfl
      · rw [if_neg e, if_neg e]; cases HoonMap.get s.soft k <;> rfl
    · by_cases e : k = o
      · subst e; exact hso
      · (try dsimp only at hp); rw [if_neg e] at hp; cases hp
    · by_cases e : k = o
      · subst e
        rw [hc] at hc0; cases hc0
        try dsimp only at hp ⊢
        rw [if_pos rfl, List.mem_singleton] at hp
        subst hp
        rw [if_pos rfl]; simp [defsOf, aliasDst]
      · (try dsimp only at hp); rw [if_neg e] at hp; cases hp
    · (try dsimp only); rw [if_pos rfl]; exact List.mem_singleton_self _
    · try dsimp only at hy
      by_cases e : k = c.head
      · rw [if_pos e] at hy
        rcases hy with hy | ⟨-, hy⟩
        · simp [aliasReads, aliasDst, Opt.poleRegs] at hy
        · exact hy
      · rw [if_neg e] at hy; exact hy
    · try dsimp only at hd
      by_cases e : k = c.head
      · rw [if_pos e] at hd
        simp [defsOf, aliasDst] at hd
        subst hd
        exact Or.inr ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) r3'⟩
      · rw [if_neg e] at hd; simp [defsOf] at hd
    · by_cases e : k = o
      · subst e
        try dsimp only at hp
        rw [if_pos rfl, List.mem_singleton] at hp
        subst hp
        exact ⟨rfl, hy⟩
      · (try dsimp only at hp); rw [if_neg e] at hp; cases hp
  · refine medeW_ops hd (Nat.le_succ _) h (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_fill]
      exact List.mem_cons_of_mem _ ((mem_flatten ned y).mpr hy)
    · rcases hy with hy | ⟨hne, hy⟩
      · simp [aliasReads, aliasDst, Opt.poleRegs] at hy
      · rcases hy with hy | ⟨-, hy⟩
        · rw [reads_cel] at hy; subst hy; exact hne rfl
        · exact opsRF_fill _ hy
    · have hy' : y = s.g.re ∨ y ∈ flattenNeed ned := by
        simpa [defsOf_cons, aliasDst, defsOf_fill] using hy
      rcases hy' with rfl | hy
      · exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · exact Or.inl ((mem_flatten ned y).mp hy)

/-- **The loop of `+mede`** at `MedeW` (track O51h; track O51i: `medeLoopS`). -/
theorem medeW_loop {o : Nat} : ∀ (ned : Need) (som : Noun) (s s' : GenSf Map),
    s.g.drop = false → medeLoopS o som ned s = some ((), s') → MedeW o ned s s'
  | Need.none, som, s, s', _, h => by
    have e : s' = s := by
      cases som <;> simp only [medeLoopS] at h <;> exact (Prod.mk.inj (Option.some.inj h)).2.symm
    subst e
    exact ⟨Nat.le_refl _, rfl, rfl, rfl, fun _ => [], noAsk, prep_nil _, ReqGrow.refl _ s'.soft, fun r hr => hr.elim,
      fun k y hy => hy, fun k d hd => by simp [defsOf] at hd, fun _ _ _ hp => absurd hp List.not_mem_nil⟩
  | Need.this r, som, s, s', hd, h => by
    simp only [medeLoopS] at h; exact medeW_imm hd (fun y => Iff.rfl) h
  | Need.pair p q, Noun.atom n, s, s', hd, h => by simp only [medeLoopS] at h; exact medeW_crash hd h
  | Need.both r p q, Noun.atom n, s, s', hd, h => by simp only [medeLoopS] at h; exact medeW_crash hd h
  | Need.pair p q, Noun.cell a b, s, s', hd, h => by
    simp only [medeLoopS] at h
    obtain ⟨u, s1, h1, h2⟩ := cms_bind_some h
    have s1' := medeW_loop p a s s1 hd h1
    have s2' := medeW_loop q b s1 s' (s1'.2.1.trans hd) h2
    exact medeW_trans s1' s2' (fun r hr => hr) (fun r hr => hr)
  | Need.both r p q, Noun.cell a b, s, s', hd, h => by
    simp only [medeLoopS] at h
    obtain ⟨u, s1, h1, h2⟩ := cms_bind_some h
    obtain ⟨u', s2, h2, h3⟩ := cms_bind_some h2
    have s1' : MedeW o (Need.this r) s s1 := medeW_imm hd (fun y => Iff.rfl) h1
    have s2' := medeW_loop p a s1 s2 (s1'.2.1.trans hd) h2
    have s3' := medeW_loop q b s2 s' (s2'.2.1.trans (s1'.2.1.trans hd)) h3
    exact medeW_trans (medeW_trans s1' s2' (n := Need.pair (Need.this r) p) (fun y hy => hy) (fun y hy => hy)) s3'
      (fun y hy => by
        rcases hy with hy | hy | hy
        · exact Or.inl (Or.inl hy)
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hy)
      (fun y hy => by
        rcases hy with (hy | hy) | hy
        · exact Or.inl hy
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr hy))

#check @MedeW
#check @medeW_crash
#check @medeW_loop

/-- **No key at or above `re`** (`CondLt`, track O51k here): `DFSide.cond` and `DFSt.unp` give it
(`condLt_of`); a walk keeps it (`WalkR.condLt`). -/
theorem condLt_of {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DFSt Gs s) (St : DFSide Gs s) :
    CondLt s.g := fun y v hc => Nat.lt_of_not_le fun hy => by
  obtain ⟨w, l⟩ := v
  have h1 := St.cond y w l hc
  have h2 := D.unp y (Or.inl hy)
  have : unproxy s.g.cond y = w := by simp [unproxy, hc]
  omega

theorem CondLt.none {g : Comp.Gen Map} (h : CondLt g) {y : Nat} (hy : g.re ≤ y) :
    HoonMap.get g.cond y = Option.none := by
  cases hc : HoonMap.get g.cond y with
  | none => rfl
  | some v => exact absurd (h y v hc) (Nat.not_lt.mpr hy)

theorem WalkR.condLt {Src : Nat × Lazy S → Prop} {La Lc : List (Nat × Lazy S)} {P : Nat → List Pole}
    {X : Nat → List (Nat × Need)} {g g' : Comp.Gen Map} {E : Nat → Nat → Prop} (h : WalkR Src La Lc P X g g' E)
    (hc : CondLt g) : CondLt g' := fun y v hy => by
  by_cases e : HoonMap.get g'.cond y = HoonMap.get g.cond y
  · rw [e] at hy; exact Nat.lt_of_lt_of_le (hc y v hy) h.le
  · exact (h.cond y e).2.1

/-- **A node of a one-output walk** (track O51h; track O51i: at `CMS`, with req pairs; `+walk-lazy`'s gate):
from the node's entry `(o, l)` to no entry, with ops in front and the soft map grown (`ReqGrow`).  Track
O51k (`+kern`): the source predicate `Src` and the exempt reads `EF` are parameters, `EF` read at the node's
final `cond` (`wk_walkLazy` moves it to the walk's final one by `CExt`); at the node `re` is at least `lo` and
no key is at or above it.  Track O51l (`+collapse-lazy-atom`, whose walk keeps the stack's trees): the flag
`cv` says whether the node's tree is covered (`WalkR.cov` at `[(o, l)]`); at `cv = false` the walk claims no
cover (input `[]`).  The old statement is `cv = true` (the default). -/
def NodeW1 (f : Nat → Sure S → CMS Map Unit) (Src : Nat × Lazy S → Prop)
    (EF : Map (Nat × List Nat) → Nat → Nat → Prop) (lo : Nat) (cv : Bool := true) : Prop :=
  ∀ (o : Nat) (l : Lazy S) (s s' : GenSf Map),
    f o l.sure s = some ((), s') → s.g.drop = false → Src (o, l) → lo ≤ s.g.re → CondLt s.g →
    ∃ P X, WalkR Src (if cv then [(o, l)] else []) [] P X s.g s'.g (EF s'.g.cond) ∧
      ReqGrow X P s.soft s'.soft (EF s'.g.cond)

/-- **`+mede`'s gate is a one-output node** (track O51h; track O51i: with the soft asks): `+sure-require-look`
keeps the registers and adds fresh ones (`SureOK`), then `medeW_loop`. -/
theorem nodeW1_mede (som : Noun) (Src : Nat × Lazy S → Prop) (lo : Nat) :
    NodeW1 (S := S) (Map := Map) (fun o sur => do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned)
      Src (fun _ _ _ => False) lo := by
  intro o l s s' h hd hS _ _
  obtain ⟨ned, s1, h1, h2⟩ := cms_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  have L := sureRequireLook_spec h1'
  obtain ⟨k, rfl⟩ := L.gen
  have hd1 : ({ s.g with re := k } : Comp.Gen Map).drop = false := hd
  obtain ⟨r2, d2, c2, b2, P, X, pP, A, kA, rA, wA, xA⟩ := medeW_loop ned som ⟨{ s.g with re := k }, s.soft⟩ s' hd1 h2
  have le1 : s.g.re ≤ k := L.le
  have r2' : k ≤ s'.g.re := r2
  refine ⟨P, X, ⟨Nat.le_trans le1 r2', fun y hy => absurd (by rw [c2]) hy, b2, d2,
    pP, fun k' d hd' => ?_, fun k' y hy => absurd hy (rA k' y), fun e he y hy => ?_,
    fun e he => absurd he List.not_mem_nil, fun k' p y hp hy => ?_⟩, A⟩
  · rcases wA k' d hd' with ⟨e1, h⟩ | h
    · rcases L.mem d h with h | h
      · exact Or.inl ⟨(o, l), hS, e1.symm, h⟩
      · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 r2'⟩
    · exact Or.inr ⟨Nat.le_trans le1 h.1, h.2⟩
  · rw [if_pos rfl, List.mem_singleton] at he; subst he
    exact (kA y (L.old y hy)).imp_right Or.inr
  · obtain ⟨e1, h⟩ := xA k' p y hp hy
    rcases L.mem y h with h | h
    · exact Or.inl ⟨(o, l), hS, e1.symm, h⟩
    · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 r2'⟩

/-- **The exempt reads at a later `cond`**: a `WalkR` and a `ReqGrow` at `EF c` hold at `EF c'` for `c'` with
the keys of `c` (`EF` monotone along `CExt`). -/
theorem walkR_lift {Src : Nat × Lazy S → Prop} {La Lc : List (Nat × Lazy S)} {P : Nat → List Pole}
    {X : Nat → List (Nat × Need)} {g g' : Comp.Gen Map} {sf sf' : Map SoftCall}
    {EF : Map (Nat × List Nat) → Nat → Nat → Prop} (hEF : ∀ c c', CExt c c' → ∀ k y, EF c k y → EF c' k y)
    {c c' : Map (Nat × List Nat)} (hc : CExt c c') (M : WalkR Src La Lc P X g g' (EF c))
    (A : ReqGrow X P sf sf' (EF c)) : WalkR Src La Lc P X g g' (EF c') ∧ ReqGrow X P sf sf' (EF c') :=
  ⟨M.rdMove fun k y _ h => Or.inr (hEF c c' hc k y h), A.mono fun k _ p _ _ h => Or.inr (hEF c c' hc k p.1 h)⟩

section WalkW1
variable {f : Nat → Sure S → CMS Map Unit} {Src : Nat × Lazy S → Prop}
  {EF : Map (Nat × List Nat) → Nat → Nat → Prop} {lo : Nat} {cv : Bool}

/-- The covered entries of two walks at the flag `cv` (track O51l). -/
theorem cv_app {α : Type} (cv : Bool) (A B : List α) :
    (if cv then A else []) ++ (if cv then B else []) = if cv then A ++ B else [] := by cases cv <;> rfl

theorem cv_sub {α : Type} {cv : Bool} {L L' : List α} (h : ∀ e ∈ L', e ∈ L) :
    ∀ e ∈ (if cv then L' else []), e ∈ (if cv then L else []) := by
  cases cv
  · intro e he; simp at he
  · exact h

mutual
/-- **A one-output walk of a lazy tree** (track O51h over `walkList`; track O51i: `walkLazyS` itself, by
`WalkR.seq` along the walk and `ReqGrow.seq`; track O51k: over `NodeW1`'s parameters, each node's exempt
reads moved to the walk's final `cond` by `walkR_lift`; track O51l: at the cover flag `cv`). -/
theorem wk_walkLazy (hN : NodeW1 f Src EF lo cv) (hEF : ∀ c c', CExt c c' → ∀ k y, EF c k y → EF c' k y) :
    ∀ (o : Nat) (l : Lazy S) (s s' : GenSf Map), walkLazyS f o l s = some ((), s') → s.g.drop = false →
      (∀ e ∈ (o, l) :: entries l, Src e) → lo ≤ s.g.re → CondLt s.g →
      ∃ P X, WalkR Src (if cv then (o, l) :: entries l else []) [] P X s.g s'.g (EF s'.g.cond) ∧
        ReqGrow X P s.soft s'.soft (EF s'.g.cond)
  | o, mk sr fk bd, s, s', h, hd, hS, hlo, hcl => by
    unfold walkLazyS at h
    obtain ⟨u, s1, h1, h⟩ := cms_bind_some h
    obtain ⟨P1, X1, M1, A1⟩ := hN o (mk sr fk bd) s s1 h1 hd (hS _ List.mem_cons_self) hlo hcl
    have hd1 : s1.g.drop = false := M1.drop.trans hd
    by_cases hfb : (fk.isEmpty && bd.isEmpty) = true
    · rw [if_pos hfb] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      exact ⟨P1, X1, M1.congr (cv_sub fun e he => by simpa [entries, bondEntries, forkEntries] using he)
        fun _ => Iff.rfl, A1⟩
    · rw [if_neg hfb] at h
      obtain ⟨u2, s2, h2, h3⟩ := cms_bind_some h
      have hS' : ∀ e, e ∈ bondEntries bd ∨ e ∈ forkEntries fk → Src e := fun e he =>
        hS e (List.mem_cons_of_mem _ (by simp only [entries, List.mem_append]; exact he))
      obtain ⟨P2, X2, M2, A2⟩ := wk_walkForks hN hEF fk s1 s2 h2 hd1 (fun e he => hS' e (Or.inr he))
        (Nat.le_trans hlo M1.le) (M1.condLt hcl)
      obtain ⟨P3, X3, M3, A3⟩ := wk_walkBonds hN hEF bd s2 s' h3 (M2.drop.trans hd1) (fun e he => hS' e (Or.inl he))
        (Nat.le_trans (Nat.le_trans hlo M1.le) M2.le) (M2.condLt (M1.condLt hcl))
      obtain ⟨M1', A1'⟩ := walkR_lift hEF (M2.ext.trans M3.ext) M1 A1
      obtain ⟨M2', A2'⟩ := walkR_lift hEF M3.ext M2 A2
      have hs := (M1'.seq M2').seq M3
      rw [cv_app, cv_app] at hs
      refine ⟨_, _, hs.congr (cv_sub fun e he => ?_) (fun e => by simp), (A1'.seq A2').seq A3⟩
      simp only [entries, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at he ⊢
      rcases he with he | he | he
      · exact Or.inl (Or.inl he)
      · exact Or.inr he
      · exact Or.inl (Or.inr he)

theorem wk_walkForks (hN : NodeW1 f Src EF lo cv) (hEF : ∀ c c', CExt c c' → ∀ k y, EF c k y → EF c' k y) :
    ∀ (fk : List (ForkE S)) (s s' : GenSf Map), walkForksS f fk s = some ((), s') → s.g.drop = false →
      (∀ e ∈ forkEntries fk, Src e) → lo ≤ s.g.re → CondLt s.g →
      ∃ P X, WalkR Src (if cv then forkEntries fk else []) [] P X s.g s'.g (EF s'.g.cond) ∧
        ReqGrow X P s.soft s'.soft (EF s'.g.cond)
  | [], s, s', h, _, _, _, _ => by
    unfold walkForksS at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_, _, (MergeR.keep (L := []) (fun e he => absurd he List.not_mem_nil) s.g).toWalkR.congr
      (fun e he => by cases cv <;> simp [forkEntries] at he) (fun _ => Iff.rfl), ReqGrow.refl _ s.soft⟩
  | ((oy, y), (on, n)) :: rest, s, s', h, hd, hS, hlo, hcl => by
    unfold walkForksS at h
    obtain ⟨u1, s1, h1, h⟩ := cms_bind_some h
    obtain ⟨u2, s2, h2, h3⟩ := cms_bind_some h
    simp only [forkEntries, List.mem_append] at hS
    obtain ⟨P1, X1, M1, A1⟩ := wk_walkLazy hN hEF oy y s s1 h1 hd (fun e he => hS e (Or.inl (Or.inl he))) hlo hcl
    obtain ⟨P2, X2, M2, A2⟩ := wk_walkLazy hN hEF on n s1 s2 h2 (M1.drop.trans hd)
      (fun e he => hS e (Or.inl (Or.inr he))) (Nat.le_trans hlo M1.le) (M1.condLt hcl)
    obtain ⟨P3, X3, M3, A3⟩ := wk_walkForks hN hEF rest s2 s' h3 (M2.drop.trans (M1.drop.trans hd))
      (fun e he => hS e (Or.inr he)) (Nat.le_trans (Nat.le_trans hlo M1.le) M2.le) (M2.condLt (M1.condLt hcl))
    obtain ⟨M1', A1'⟩ := walkR_lift hEF (M2.ext.trans M3.ext) M1 A1
    obtain ⟨M2', A2'⟩ := walkR_lift hEF M3.ext M2 A2
    have hs := (M1'.seq M2').seq M3
    rw [cv_app, cv_app] at hs
    refine ⟨_, _, hs.congr (cv_sub fun e he => ?_) (fun e => by simp), (A1'.seq A2').seq A3⟩
    simpa only [forkEntries, List.mem_append] using he

theorem wk_walkBonds (hN : NodeW1 f Src EF lo cv) (hEF : ∀ c c', CExt c c' → ∀ k y, EF c k y → EF c' k y) :
    ∀ (bd : List (Nat × Lazy S)) (s s' : GenSf Map), walkBondsS f bd s = some ((), s') → s.g.drop = false →
      (∀ e ∈ bondEntries bd, Src e) → lo ≤ s.g.re → CondLt s.g →
      ∃ P X, WalkR Src (if cv then bondEntries bd else []) [] P X s.g s'.g (EF s'.g.cond) ∧
        ReqGrow X P s.soft s'.soft (EF s'.g.cond)
  | [], s, s', h, _, _, _, _ => by
    unfold walkBondsS at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_, _, (MergeR.keep (L := []) (fun e he => absurd he List.not_mem_nil) s.g).toWalkR.congr
      (fun e he => by cases cv <;> simp [bondEntries] at he) (fun _ => Iff.rfl), ReqGrow.refl _ s.soft⟩
  | (o, l) :: rest, s, s', h, hd, hS, hlo, hcl => by
    unfold walkBondsS at h
    obtain ⟨u1, s1, h1, h2⟩ := cms_bind_some h
    simp only [bondEntries, List.mem_append] at hS
    obtain ⟨P1, X1, M1, A1⟩ := wk_walkLazy hN hEF o l s s1 h1 hd (fun e he => hS e (Or.inl he)) hlo hcl
    obtain ⟨P2, X2, M2, A2⟩ := wk_walkBonds hN hEF rest s1 s' h2 (M1.drop.trans hd) (fun e he => hS e (Or.inr he))
      (Nat.le_trans hlo M1.le) (M1.condLt hcl)
    obtain ⟨M1', A1'⟩ := walkR_lift hEF M2.ext M1 A1
    have hs := M1'.seq M2
    rw [cv_app] at hs
    refine ⟨_, _, hs.congr (cv_sub fun e he => ?_) (fun e => by simp), A1'.seq A2⟩
    simpa only [bondEntries, List.mem_append] using he
end
end WalkW1

/-- **`hmede` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51h under
`medeAt`; track O51i: without it): `+mede` is `dfG_hop` and then a one-output walk (`wk_walkLazy` at
`nodeW1_mede`; every register of the goal's tree gets a constant in front of its block or, at a soft node
whose need does not fit the constant, is asked of the soft map with the atom register in front of the
entry's head; the new tree is `Sure.bunt`): `dfGS_hopWalk` over the grown soft map.  No premise beyond
`DFSide`. -/
theorem dfGS_mede [MapKeys Map] {Γ : Type} [GMark Γ] (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA th) (s : GenSf Map) (o : Nat) (s' : GenSf Map)
    (e : medeLS th som laz s = some (o, s'))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DFG ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' := by
  unfold medeLS at e
  obtain ⟨o1, s1, e1', e0⟩ := cms_bind_some e
  obtain ⟨g1, e1, rfl⟩ := liftS_some e1'
  obtain ⟨ss, s2, hg, e0⟩ := cms_bind_some e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  have hd1 : g1.drop = false := by rw [(emit_eq e1 St.drop).2]; exact St.drop
  simp only [hd1, Bool.false_eq_true, if_false] at e0
  obtain ⟨u, s3, e2, e0⟩ := cms_bind_some e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e0)
  have hcl1 : CondLt g1 := by rw [(emit_eq e1 St.drop).2]; exact condLt_of D.toDFSt St
  obtain ⟨P, X, M, A⟩ := wk_walkLazy (nodeW1_mede som (fun e => e ∈ (o1, laz) :: entries laz) 0)
    (fun _ _ _ _ _ h => h) o1 laz ⟨g1, s.soft⟩ s3 e2 hd1 (fun e he => he) (Nat.zero_le _) hcl1
  have hb : ∀ z q, ¬ TW (treeEs (ofSure (Sure.bunt : Sure S)) o1) z q := fun z q h => by
    obtain ⟨e, he, -, hq⟩ := h
    simp only [treeEs, entries_ofSure, List.mem_singleton] at he
    subst he
    simp [ofSure, Sure.bunt, flattenNeed] at hq
  exact dfGS_hopWalk (E := fun _ _ => False) (hEp := fun _ _ h => h.elim) (hC := candC_false _ _ _)
    ⟨laz, th⟩ R R γ Gs hn s (Rest := fEs R o1) e1 M A
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs]
      exact Iff.rfl)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      exact ⟨fun h => h.imp (fun h => absurd h (hb z q)) id, fun h => h.imp (fun h => absurd h tw_nil) id⟩)
    (fun e he => absurd he List.not_mem_nil) D St

#check @NodeW1
#check @nodeW1_mede
#check @wk_walkLazy
#check @dfGS_hopWalk
#check @dfGS_mede
#print axioms dfGS_mede
#check @OrphA
#check @orphA_of_holdAt
#check @Orph
#check @CandC.mono
#check @headBlk_of_sese
#check @cv_app
#check @cv_sub
#check @dfSide_walk
#check @vOpsL_bo

end Raw
end SkaModel
end Formalization
