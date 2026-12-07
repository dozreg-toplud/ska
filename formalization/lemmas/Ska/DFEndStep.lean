import lemmas.Ska.DFEnd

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
* **`dfG_neutral`**: `DFG` after a neutral step, from (N1)-(N5) and `DFSide`.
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

/-! ## Liveness at old labels across ops put in front, both ways -/

/-- **Forward** (track O51d): a register live at an old label `x < bo` in the augmented blocks `bl'` (`bl`
with the ops `F k` in front at every old label) with the kills `K'` is live in the augmented blocks `bl` with
the kills `K`, and has the property `P` that every register a block of `bl` reads first or defines has;
when the ops in front read first only what `K'` kills there (`hrd`), the pseudo-definitions `ks` of a
`P` register are among `ks'`, and `K` kills a `P` register only where `K'` does. -/
theorem liveK_neu_fwd {bo : Nat} {bl bl' : Map Blob} {F : Nat → List Pole} {ks ks' : Nat → List Nat}
    {K K' : Nat → Nat → Prop} {P : Nat → Prop}
    (hB : ∀ x, x < bo → HoonMap.get bl' x = (HoonMap.get bl x).map (pre (F x)))
    (hj : ∀ x b j, HoonMap.get bl x = some b → j ∈ getJmps b.fin → j.there < bo)
    (hP : ∀ x b z, HoonMap.get bl x = some b → BlockRF b z ∨ z ∈ blockDefs b → P z)
    (hks : ∀ w z, P w → z ∈ ks w → z ∈ ks' w) (hK : ∀ x z, P z → K x z → K' x z)
    (hrd : ∀ x z, OpsRF (F x) z → K' x z) {x z : Nat}
    (h : LiveK (mapVals (augBlob ks') bl') K' x z) : x < bo → LiveK (mapVals (augBlob ks) bl) K x z ∧ P z := by
  induction h with
  | @here x b r hb hr hk =>
    intro hx
    rw [get_mapVals, hB x hx] at hb
    cases hb0 : HoonMap.get bl x with
    | none => rw [hb0] at hb; cases hb
    | some b0 =>
      rw [hb0] at hb; cases hb
      rcases blockRF_aug_pre_inv hr with hr | ⟨-, hr⟩
      · exact absurd (hrd x r hr) hk
      · have hr1 := blockRF_aug_mono (ks := ks') (ks' := ks)
          (fun w hw hz => hks w r (hP x b0 w hb0 (Or.inr hw)) hz) hr
        have hPr : P r := hP x b0 r hb0 (Or.inl (blockRF_of_aug hr1))
        exact ⟨LiveK.here (by rw [get_mapVals, hb0]; rfl) hr1 fun e => hk (hK x r hPr e), hPr⟩
  | @next x b j r hb hjm _ hd hk ih =>
    intro hx
    rw [get_mapVals, hB x hx] at hb
    cases hb0 : HoonMap.get bl x with
    | none => rw [hb0] at hb; cases hb
    | some b0 =>
      rw [hb0] at hb; cases hb
      obtain ⟨hl, hPr⟩ := ih (hj x b0 j hb0 hjm)
      refine ⟨LiveK.next (b := augBlob ks b0) (by rw [get_mapVals, hb0]; rfl) hjm hl (fun hm => hd ?_)
        fun e => hk (hK x r hPr e), hPr⟩
      exact mem_blockDefs_aug_pre.mpr (Or.inl (blockDefs_aug_mono (ks := ks') (ks' := ks)
        (fun w hw hz => hks w r (hP x b0 w hb0 (Or.inr hw)) hz) hm))

/-- **Backward** (track O51d): a register `z` live in the augmented blocks `bl` with the kills `K` is live
in the augmented blocks `bl'` with the kills `K'`, when the ops in front define `z` (or a register whose
pseudo-definitions hold `z`) only where `K` kills it (`hfr`), the pseudo-definitions `ks'` of a `P` register
hold `z` only where `ks` do, and `K'` kills `z` only where `K` does. -/
theorem liveK_neu_back {bo : Nat} {bl bl' : Map Blob} {F : Nat → List Pole} {ks ks' : Nat → List Nat}
    {K K' : Nat → Nat → Prop} {P : Nat → Prop}
    (hB : ∀ x, x < bo → HoonMap.get bl' x = (HoonMap.get bl x).map (pre (F x)))
    (hl : ∀ x b, HoonMap.get bl x = some b → x < bo)
    (hP : ∀ x b w, HoonMap.get bl x = some b → w ∈ blockDefs b → P w) {z : Nat}
    (hks : ∀ w, P w → z ∈ ks' w → z ∈ ks w) (hK : ∀ x, K' x z → K x z)
    (hfr : ∀ x, ¬ K x z → z ∉ defsOf (augOps ks' (F x))) {x : Nat}
    (h : LiveK (mapVals (augBlob ks) bl) K x z) : LiveK (mapVals (augBlob ks') bl') K' x z := by
  induction h with
  | @here x b r hb hr hk =>
    rw [get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine LiveK.here (b := augBlob ks' (pre (F x) b0)) (by rw [get_mapVals, hB x (hl x b0 hb0), hb0]; rfl)
      (blockRF_aug_pre (hfr x hk) (blockRF_aug_mono (fun w hw hz => hks w (hP x b0 w hb0 hw) hz) hr))
      fun e => hk (hK x e)
  | @next x b j r hb hjm _ hd hk ih =>
    rw [get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine LiveK.next (b := augBlob ks' (pre (F x) b0)) (by rw [get_mapVals, hB x (hl x b0 hb0), hb0]; rfl)
      hjm (ih hks hK hfr) (fun hm => ?_) fun e => hk (hK x e)
    rcases mem_blockDefs_aug_pre.mp hm with hm | hm
    · exact hd (blockDefs_aug_mono (fun w hw hz => hks w (hP x b0 w hb0 hw) hz) hm)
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

/-! ## The neutral step -/

/-- **The facts of the state that `DFG`'s steps read and `DFG` does not carry** (track O51d): `LabLt` and
`JmpLt` (`RG`), the stack's targets below `bo` (`DI.fit`, `DI.el`), the trees' and req registers below
`re` (`DI.vlt`): `dfSide_of_DI`.  OPEN state facts: the soft labels (key, `last`, `plain`) below `bo`
(`soft`); every register a virtual block reads first or defines below `re` (`ment`); every original of
`cond` below `re` (`cond`). -/
structure DFSide {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  lab : LabLt s.g
  jmp : JmpLt s.g
  tgt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < s.g.bo
  vlt : ∀ z q, q ∈ softV s.soft z ∨ q ∈ elsV Gs z → q < s.g.re
  soft : ∀ o c, HoonMap.get s.soft o = some c → o < s.g.bo ∧ c.last < s.g.bo ∧ c.plain < s.g.bo
  ment : ∀ x b z, HoonMap.get s.g.blocks x = some b →
    BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) z ∨
      z ∈ blockDefs (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) → z < s.g.re
  cond : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w < s.g.re

/-- **`DFSide` from `DI`** and the three open state facts. -/
theorem dfSide_of_DI {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DI Gs s)
    (hsoft : ∀ o c, HoonMap.get s.soft o = some c → o < s.g.bo ∧ c.last < s.g.bo ∧ c.plain < s.g.bo)
    (hment : ∀ x b z, HoonMap.get s.g.blocks x = some b →
      BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) z ∨
        z ∈ blockDefs (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) → z < s.g.re)
    (hcond : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w < s.g.re) : DFSide Gs s where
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
  soft := hsoft
  ment := hment
  cond := hcond

/-- **The facts (N1)-(N5) of a neutral step** from `g` to `g'` (track O51c section 7.2, as `DFG` reads
them; PREMISES until the calculus adds them to `NC`), at the stack's tree registers `V` (per label) and
targets `T`, with the ops `F k` put in front of the block at every old label `k`:
* (N1) `body`: every label below the old `bo` keeps its block (or its lack of one) up to `F k` in front;
* (N2) `newDef`: every definition of a block from the old `bo` on is fresh (`re ≤ d < re'`) and no key of
  the new `cond`; `frontDef`: every definition of `F k` is fresh or a tree register at `k` (the walked
  need: `+collapse-gate`'s `mov`, `+kern`'s `kernNeed`), and no key of the new `cond`;
* (N3) `key`: every new or changed key of `cond` is fresh and was no key (old keys keep their values);
* (N4) `read`: every register `F k` reads first is killed at `k` (its original a tree register there:
  the walk's node clause covers the fresh proxy keys and sources `F k` reads);
* (N5) `jmp`: every jump of a block from the old `bo` on targets a label from the old `bo` on or a target
  of the stack (with `FreshNJ` and `JmpLt`, no old label reaches a new block). -/
structure DFNeu (V : Nat → List Nat) (T : Nat → Prop) (F : Nat → List Pole) (g g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  body : ∀ k, k < g.bo → HoonMap.get g'.blocks k = (HoonMap.get g.blocks k).map (pre (F k))
  newDef : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ d ∈ blockDefs b,
    g.re ≤ d ∧ d < g'.re ∧ HoonMap.get g'.cond d = Option.none
  frontDef : ∀ k d, d ∈ defsOf (F k) → ((g.re ≤ d ∧ d < g'.re) ∨ d ∈ V k) ∧ HoonMap.get g'.cond d = Option.none
  key : ∀ r, HoonMap.get g'.cond r ≠ HoonMap.get g.cond r →
    g.re ≤ r ∧ r < g'.re ∧ HoonMap.get g.cond r = Option.none
  read : ∀ k z, OpsRF (F k) z → unproxy g'.cond z ∈ V k
  jmp : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ j ∈ getJmps b.fin, g.bo ≤ j.there ∨ T j.there

/-- A register defined in the blocks has its original defined modulo `unproxy`. -/
theorem defd_unpM_of {g : Comp.Gen Map} {y : Nat} (h : Defd g.blocks y) : Defd (unpM g) (unproxy g.cond y) := by
  obtain ⟨o, b, hb, hm⟩ := defd_iff.mp h
  exact defd_iff.mpr ⟨o, renBlob (unproxy g.cond) b, by rw [unpM, get_mapVals, hb]; rfl,
    by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hm⟩

/-- **`DFG` after a neutral step** (track O51d): from (N1)-(N5) (`DFNeu` at the stack's tree registers
and targets) and the state facts `DFSide`.  The state part: old definitions keep their originals (none
is a fresh key), new ones are fresh or tree registers and no key; new jumps leave every soft region
(`SoftSese.grow`).  The orphan part: the entries are the old ones (old labels keep their ends and jump
below the old `bo`); a register live at an entry after the step is live before it with the same
original (`liveK_neu_fwd`: the ops in front read first only what is killed there, the pseudo-definitions
grow by fresh keys only), so the old alternatives give the new ones: an orphan stays undefined (new
definitions are fresh or tree registers), and a key live at a pending join stays live there
(`liveK_neu_back`: the ops in front define neither it nor its original, which no tree kills there). -/
theorem dfG_neutral [MapKeys Map] {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map} {F : Nat → List Pole}
    (D : DFG Gs s) (St : DFSide Gs s) (N : DFNeu (elsV Gs) (fun t => ∃ e ∈ Gs, t ∈ gTgts e.1) F s.g g') :
    DFG Gs ⟨g', s.soft⟩ := by
  have hsame : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks := fun k hk =>
    ⟨fun b hb => ⟨pre (F k) b, by rw [N.body k hk, hb]; rfl, rfl, rfl⟩, fun hn => by rw [N.body k hk, hn]; rfl⟩
  have hold : ∀ r, r < s.g.re → HoonMap.get g'.cond r = HoonMap.get s.g.cond r := fun r hr =>
    Classical.byContradiction fun e => absurd hr (Nat.not_lt.mpr (N.key r e).1)
  have huo : ∀ r, r < s.g.re → unproxy g'.cond r = unproxy s.g.cond r := fun r hr => unproxy_of_get (hold r hr)
  have hkey : ∀ r, HoonMap.get g'.cond r ≠ HoonMap.get s.g.cond r → s.g.re ≤ r ∧ HoonMap.get s.g.cond r = Option.none :=
    fun r e => ⟨(N.key r e).1, (N.key r e).2.2⟩
  have hrp : RPres s.g.blocks g'.blocks := rpres_sameAt fun x b hb => hsame x (St.lab x b hb)
  have hent : ∀ t, GEntry g'.blocks Gs t → GEntry s.g.blocks Gs t := fun t h e he t' ht' b j hb hj hr =>
    h e he t' ht' (pre (F t') b) j (by rw [N.body t' (St.lab t' b hb), hb]; rfl) hj (hrp _ _ hr)
  have hdef : ∀ y, Defd g'.blocks y → Defd s.g.blocks y ∨
      (((s.g.re ≤ y ∧ y < g'.re) ∨ ∃ k, y ∈ elsV Gs k) ∧ HoonMap.get g'.cond y = Option.none) := fun y h => by
    obtain ⟨o, b, hb, hm⟩ := defd_iff.mp h
    by_cases ho : o < s.g.bo
    · rw [N.body o ho] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      rcases mem_blockDefs_pre.mp hm with hm | hm
      · exact Or.inl (defd_iff.mpr ⟨o, b0, hb0, hm⟩)
      · obtain ⟨hf, hn⟩ := N.frontDef o y hm
        exact Or.inr ⟨hf.imp_right fun h => ⟨o, h⟩, hn⟩
    · obtain ⟨h1, h2, h3⟩ := N.newDef o b (Nat.not_lt.mp ho) hb y hm
      exact Or.inr ⟨Or.inl ⟨h1, h2⟩, h3⟩
  have hodef : ∀ y, Defd s.g.blocks y → unproxy g'.cond y = unproxy s.g.cond y ∧ unproxy s.g.cond y < s.g.re :=
    fun y h => by
      have h1 : unproxy s.g.cond y < s.g.re := D.defLt _ (defd_unpM_of h)
      refine ⟨unproxy_of_get (Classical.byContradiction fun e => ?_), h1⟩
      obtain ⟨h2, -, h3⟩ := N.key y e
      rw [unproxy_none h3] at h1
      exact absurd h1 (Nat.not_lt.mpr h2)
  refine ⟨⟨?_, ?_, ?_, D.ent, ?_⟩, ?_⟩
  · -- defLt
    intro y hy
    obtain ⟨y0, rfl, hd⟩ := defd_unpM_back hy
    rcases hdef y0 hd with hd | ⟨hf, hn⟩
    · obtain ⟨e1, e2⟩ := hodef y0 hd
      show unproxy g'.cond y0 < g'.re
      rw [e1]; exact Nat.lt_of_lt_of_le e2 N.re
    · show unproxy g'.cond y0 < g'.re
      rw [unproxy_none hn]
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
    · have hlt : y < s.g.re := St.vlt z y hz.symm
      rw [huo y hlt]
      exact D.unp y (Or.inr ⟨z, hz⟩)
  · -- into
    intro k b j c hb hj hc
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
  · -- sese
    intro e he t ht o c hc
    obtain ⟨ho, hla, hpl⟩ := St.soft o c hc
    refine (D.sese e he t ht o c hc).grow hsame St.lab St.jmp ho fun k b j hk hb hj => ?_
    rcases N.jmp k b hk hb j hj with h1 | ⟨e', he', ht'⟩
    · exact ⟨fun r => absurd (softReg_lt St.jmp ho r) (Nat.not_lt.mpr h1), fun e => by omega, fun e => by omega⟩
    · exact (D.sese e' he' _ ht' o c hc).ent
  · -- orph
    intro bl' hp' e he t ht hen z hl
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    have hB : ∀ x, x < s.g.bo → HoonMap.get bl' x = (HoonMap.get bl x).map (pre (F x)) := fun x hx => by
      rw [hp' x, hp x]
      show (HoonMap.get g'.blocks x).map _ = _
      rw [N.body x hx]
      cases HoonMap.get s.g.blocks x <;> simp [post, pre, List.append_assoc]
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
    obtain ⟨hl0, hz⟩ := liveK_neu_fwd (K := fun x y => unproxy s.g.cond y ∈ elsV Gs x) hB hjb hP
      (fun w z hw => (keysTo_grow hkey hw).1)
      (fun x z hz hk => show unproxy g'.cond z ∈ elsV Gs x by rw [huo z hz]; exact hk)
      (fun x z hr => N.read x z hr) hl (St.tgt e he t ht)
    rcases D.orph bl hp e he t ht (hent t hen) z hl0 with ⟨h1, h2, h3⟩ | ⟨hne, e2, he2, t2, ht2, hn2, hr2, hl2⟩
    · refine Or.inl ⟨?_, fun hd => ?_, fun x => ?_⟩
      · show unproxy g'.cond z < g'.re
        rw [huo z hz]; exact Nat.lt_of_lt_of_le h1 N.re
      · change Defd (unpM g') (unproxy g'.cond z) at hd
        rw [huo z hz] at hd
        obtain ⟨y0, hy0, hd0⟩ := defd_unpM_back hd
        rcases hdef y0 hd0 with hd1 | ⟨hf, hn⟩
        · obtain ⟨e1, -⟩ := hodef y0 hd1
          exact h2 (by rw [← hy0, e1]; exact defd_unpM_of hd1)
        · rw [unproxy_none hn] at hy0
          subst hy0
          rcases hf with ⟨hf1, -⟩ | ⟨k, hk⟩
          · exact absurd h1 (Nat.not_lt.mpr hf1)
          · exact (h3 k).1 hk
      · show unproxy g'.cond z ∉ elsV Gs x ∧ unproxy g'.cond z ∉ softV s.soft x
        rw [huo z hz]; exact h3 x
    · have hcl : unproxy s.g.cond z < s.g.re := by
        cases hc : HoonMap.get s.g.cond z with
        | none => exact absurd (unproxy_none hc) hne
        | some p =>
          have : unproxy s.g.cond z = p.1 := by simp [unproxy, hc]
          rw [this]; exact St.cond z p.1 p.2 hc
      refine Or.inr ⟨?_, e2, he2, t2, ht2, fun h => hn2 (hent t2 h), hrp _ _ hr2, ?_⟩
      · show unproxy g'.cond z ≠ z
        rw [huo z hz]; exact hne
      · refine liveK_neu_back (P := fun w => w < s.g.re) hB hlab (fun x b w hb hw => hP x b w hb (Or.inr hw))
          (fun w hw hm => Classical.byContradiction fun hn => absurd hz (Nat.not_lt.mpr ((keysTo_grow hkey hw).2 hm hn)))
          (fun x hk => show unproxy s.g.cond z ∈ elsV Gs x by rw [← huo z hz]; exact hk) (fun x hk hm => ?_) hl2
        rcases (mem_defsOf_augOps_iff _).mp hm with hm | ⟨w, hw, hzw⟩
        · rcases (N.frontDef x z hm).1 with ⟨h, -⟩ | h
          · exact absurd hz (Nat.not_lt.mpr h)
          · exact hne (D.unp z (Or.inr ⟨x, Or.inl h⟩))
        · obtain ⟨hf, hn⟩ := N.frontDef x w hw
          have hzw' : unproxy s.g.cond z = w := by
            rw [← huo z hz, keysTo_sound _ w z hzw, unproxy_none hn]
          rcases hf with ⟨h, -⟩ | h
          · exact absurd hcl (by rw [hzw']; exact Nat.not_lt.mpr h)
          · exact hk (by rw [hzw']; exact h)

#check @softReg_lt
#check @softReg_sameAt
#check @SoftSese.grow
#check @DFSide
#check @dfSide_of_DI
#check @DFNeu
#check @defd_unpM_of
#check @dfG_neutral
#print axioms dfG_neutral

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

end Raw
end SkaModel
end Formalization
