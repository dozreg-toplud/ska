import lemmas.Ska.RawInvStX
import lemmas.Ska.NoLtiStraight

/-!
# `StInv` of every straight `+to-straight` returns, from three facts of the raw blocks (track O5)

`StInv ρ L` (`Compiler/OptLinkTotalInv.lean`) is the invariant `+optimize` asks of its input:
a rank that falls along jumps, `Closed`, `ArityOK`, a block `0`, `TwoNA`, the labels in `L`.
Here it is derived for EVERY straight that `toStraightF` returns, on both of its paths (the
renaming path and the map path, with any proxies and any input need), from three facts of the
raw blocks it is handed (`RawSt`): a rank `DownRk ρ` (labels and jump targets at least `1`, the
rank falling along every jump), `ArityOK`, `TwoNA`.  No class premise on the nomm.

* `Closed`, the block `0` and the labels need nothing of the raw blocks: `+chase` fails on a jump
  to a label with no block and lands on a block that is not bypassable, which the fold keeps.
* The rank of the output is the raw rank, with the entry's rank at `0`: a chased jump goes
  through raw jumps (`chase_rawR`).
* `ArityOK` and `TwoNA` come from the raw blocks: the output's arguments and parameters are
  renamed (their number kept, `FinCh`, `OutBlk`), a chased jump is the jump itself or the hop
  of a block it passed, and in branch mode a jump without arguments is chased to one without
  (`chase_nil`).

`stInv_out` is the core, over any output map whose blocks are kept blocks of `bs` (`OutBlk`);
the two folds meet it (`renameBlocks_out`, `mapBlocks_out`, through `foldOut`).
`toStraightF_stInv` is the arm.  The finish forms (`finPes_stInv`, `finishLUCH_stInv`,
`finishLFCS2_stInv`) take `RawSt` of the blocks they hand to `+to-straight` as their one
premise (`FinPesSt`, `RunLUSt`, `RunLFSt`): what the generator invariant has to give.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-! ## The shape of an output block -/

/-- An end `fin1` of the output is the end `fin` with each jump chased in `bs` (in branch mode
on a two-way end) and its arguments renamed, their number kept. -/
def FinCh (bs : Map Blob) (fin fin1 : Termin) : Prop :=
  Compiler.twoWay fin1 = Compiler.twoWay fin ∧
  ∀ j1 ∈ getJmps fin1, ∃ j ∈ getJmps fin, ∃ j', chase bs (Compiler.twoWay fin) j = some j' ∧
    j1.there = j'.there ∧ j1.args.length = j'.args.length

/-- A block of the output at `k`: a kept block of `bs` (the entry `0`, or not bypassable), its
parameters renamed (their number kept), its end chased. -/
def OutBlk (bs : Map Blob) (k : Nat) (b1 : Blob) : Prop :=
  ∃ b, HoonMap.get bs k = some b ∧ (k = 0 ∨ bypassable true b = false) ∧
    b1.par.length = b.par.length ∧ FinCh bs b.fin b1.fin

/-- **The three facts of the raw blocks** that `+to-straight` turns into `StInv`. -/
def RawSt (bl : Map Blob) : Prop :=
  (∃ ρ, DownRk ρ bl) ∧ Compiler.ArityOK bl ∧ Compiler.TwoNA bl

theorem finCh_two {bs : Map Blob} {z o z1 o1 z' o' : Jmp} (hz : chase bs true z = some z')
    (ho : chase bs true o = some o') (ez : z1.there = z'.there ∧ z1.args.length = z'.args.length)
    (eo : o1.there = o'.there ∧ o1.args.length = o'.args.length) :
    ∀ j1 ∈ [z1, o1], ∃ j ∈ [z, o], ∃ j', chase bs true j = some j' ∧
      j1.there = j'.there ∧ j1.args.length = j'.args.length := by
  intro j1 hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact ⟨z, by simp, z', hz, ez⟩
  · exact ⟨o, by simp, o', ho, eo⟩

theorem renJmp_shape (ren : Nat → Nat) (j : Jmp) :
    (renJmp ren j).there = j.there ∧ (renJmp ren j).args.length = j.args.length := by
  simp [renJmp]

/-- **`+chase-fin` chases.** -/
theorem chaseFin_finCh {bs : Map Blob} {ren : Nat → Nat} {fin fin1 : Termin}
    (h : chaseFin bs ren fin = some fin1) : FinCh bs fin fin1 := by
  cases fin with
  | clq s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨rfl, finCh_two hz ho (renJmp_shape ren z') (renJmp_shape ren o')⟩
  | eqq l r z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨rfl, finCh_two hz ho (renJmp_shape ren z') (renJmp_shape ren o')⟩
  | brn s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨rfl, finCh_two hz ho (renJmp_shape ren z') (renJmp_shape ren o')⟩
  | brz s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact ⟨rfl, finCh_two hz ho (renJmp_shape ren z') (renJmp_shape ren o')⟩
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, rfl⟩ := h
    refine ⟨rfl, fun j1 hj => ?_⟩
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨t, by simp [getJmps], t', ht, renJmp_shape ren t'⟩
  | bom x =>
    cases x with
    | none => simp only [chaseFin, Option.some.injEq] at h; subst h; exact ⟨rfl, by simp [getJmps]⟩
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨rfl, by simp [getJmps]⟩
  | lti _ _ _ _ => simp [chaseFin] at h
  | jmp _ _ | jmf _ _ _ | jsp _ _ | jsf _ _ _ | don _ =>
    simp only [chaseFin, Option.some.injEq] at h; subst h; exact ⟨rfl, by simp [getJmps]⟩

section Rewrite
variable (rr : Nat → RM Map Nat) (bs : Map Blob)

theorem mapM_lengthR {α β : Type} (f : α → RM Map β) :
    ∀ (l : List α) (st : Nat × Map Nat) (p : List β × (Nat × Map Nat)), l.mapM f st = some p → p.1.length = l.length
  | [], st, p, h => by
    simp only [List.mapM_nil, pureR_apply, Option.some.injEq] at h; subst h; rfl
  | a :: l, st, p, h => by
    simp only [List.mapM_cons, bindR_apply, pureR_apply, Option.bind_eq_some_iff] at h
    obtain ⟨p1, _, p2, h2, e⟩ := h
    cases e
    simp only [List.length_cons]
    rw [mapM_lengthR f l _ p2 h2]

theorem rewriteArgs_shape {j : Jmp} {st : Nat × Map Nat} {p : Jmp × (Nat × Map Nat)}
    (h : rewriteArgs rr j st = some p) : p.1.there = j.there ∧ p.1.args.length = j.args.length := by
  unfold rewriteArgs at h
  split at h
  · simp only [pureR_apply, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · simp only [bindR_apply, pureR_apply, Option.bind_eq_some_iff] at h
    obtain ⟨p1, h1, e⟩ := h
    cases e
    exact ⟨rfl, mapM_lengthR _ _ _ p1 h1⟩

/-- A jump of the map path: chased, then its arguments renamed. -/
theorem rewriteJ_shape {br : Bool} {j : Jmp} {st : Nat × Map Nat} {p : Jmp × (Nat × Map Nat)}
    (h : ((liftR (chase bs br j) : RM Map Jmp) >>= fun j => rewriteArgs rr j) st = some p) :
    ∃ j', chase bs br j = some j' ∧ p.1.there = j'.there ∧ p.1.args.length = j'.args.length := by
  rw [bindR_apply] at h
  unfold liftR at h
  cases e : chase bs br j with
  | none => rw [e] at h; cases h
  | some j' =>
    rw [e] at h
    simp only [Option.map_some, Option.bind_some] at h
    exact ⟨j', rfl, rewriteArgs_shape rr h⟩

/-- **`+rewrite-fin` chases.** -/
theorem rewriteFin_finCh (t : Termin) (st : Nat × Map Nat) :
    ∀ x, rewriteFin rr bs t st = some x → FinCh bs t x.1 := by
  cases t with
  | clq s z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 _ => bind_all fun p2 h2 => bind_all fun p3 h3 x hx => ?_
    cases hx
    obtain ⟨z', hz, ez⟩ := rewriteJ_shape rr bs h2
    obtain ⟨o', ho, eo⟩ := rewriteJ_shape rr bs h3
    exact ⟨rfl, finCh_two hz ho ez eo⟩
  | eqq l r z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p0 _ => bind_all fun p1 _ => bind_all fun p2 h2 => bind_all fun p3 h3 x hx => ?_
    cases hx
    obtain ⟨z', hz, ez⟩ := rewriteJ_shape rr bs h2
    obtain ⟨o', ho, eo⟩ := rewriteJ_shape rr bs h3
    exact ⟨rfl, finCh_two hz ho ez eo⟩
  | brn s z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 _ => bind_all fun p2 h2 => bind_all fun p3 h3 x hx => ?_
    cases hx
    obtain ⟨z', hz, ez⟩ := rewriteJ_shape rr bs h2
    obtain ⟨o', ho, eo⟩ := rewriteJ_shape rr bs h3
    exact ⟨rfl, finCh_two hz ho ez eo⟩
  | brz s z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 _ => bind_all fun p2 h2 => bind_all fun p3 h3 x hx => ?_
    cases hx
    obtain ⟨z', hz, ez⟩ := rewriteJ_shape rr bs h2
    obtain ⟨o', ho, eo⟩ := rewriteJ_shape rr bs h3
    exact ⟨rfl, finCh_two hz ho ez eo⟩
  | hop t =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx => ?_
    cases hx
    obtain ⟨t', ht, et⟩ := rewriteJ_shape rr bs h1
    refine ⟨rfl, fun j1 hj => ?_⟩
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨t, by simp [getJmps], t', ht, et⟩
  | bom y =>
    cases y <;> simp only [rewriteFin, bindR_apply, pureR_apply] <;>
      (repeat (refine bind_all fun _ _ => ?_)) <;>
      (intro x hx; cases hx; exact ⟨rfl, by simp [getJmps]⟩)
  | lti _ _ _ _ => intro x hx; cases hx
  | jmp _ _ | jmf _ _ _ | jsp _ _ | jsf _ _ _ | don _ =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    repeat (refine bind_all fun _ _ => ?_)
    intro x hx; cases hx; exact ⟨rfl, by simp [getJmps]⟩

theorem rewriteBlob_shape (b : Blob) (st : Nat × Map Nat) :
    ∀ x, rewriteBlob rr bs b st = some x → x.1.par.length = b.par.length ∧ FinCh bs b.fin x.1.fin := by
  show ∀ x, ((rewritePar rr b.par st).bind fun x => (rewriteBody rr b.body x.2).bind fun y =>
    (rewriteFin rr bs b.fin y.2).bind fun z => some ((⟨x.1, y.1, z.1⟩ : Blob), z.2)) = some x →
      x.1.par.length = b.par.length ∧ FinCh bs b.fin x.1.fin
  refine bind_all fun p hp => bind_all fun y _ => bind_all fun z hz x hx => ?_
  cases hx
  exact ⟨mapM_lengthR _ _ _ p hp, rewriteFin_finCh rr bs b.fin y.2 z hz⟩

end Rewrite

/-! ## The two folds -/

theorem foldl_bind_none {β : Type} (f : β → Nat → Option β) :
    ∀ l : List Nat, l.foldl (fun acc k => acc.bind fun b => f b k) Option.none = Option.none
  | [] => rfl
  | _ :: l => foldl_bind_none f l

/-- **A fold that puts kept blocks**: each step either leaves the map (at a key that is not
kept) or puts one block with `Q` at its key.  After the fold every block has `Q`, and every
kept key of the list has a block. -/
theorem foldOut {β : Type} {f : β → Nat → Option β} (M : β → Map Blob) (Q : Nat → Blob → Prop)
    (K : Nat → Prop)
    (hf : ∀ b k b', f b k = some b' → (M b' = M b ∧ ¬ K k) ∨ ∃ b1, Q k b1 ∧ M b' = HoonMap.put (M b) k b1) :
    ∀ (l : List Nat) (b0 b' : β), l.foldl (fun acc k => acc.bind fun b => f b k) (some b0) = some b' →
      (∀ k b1, HoonMap.get (M b0) k = some b1 → Q k b1) →
      (∀ k b1, HoonMap.get (M b') k = some b1 → Q k b1) ∧
      (∀ k, (HoonMap.get (M b0) k).isSome → (HoonMap.get (M b') k).isSome) ∧
      (∀ k ∈ l, K k → (HoonMap.get (M b') k).isSome)
  | [], b0, b', h, hq => by
    cases h; exact ⟨hq, fun _ h => h, fun _ h => by cases h⟩
  | k :: l, b0, b', h, hq => by
    simp only [List.foldl_cons, Option.bind_some] at h
    cases e : f b0 k with
    | none => rw [e, foldl_bind_none] at h; cases h
    | some b1 =>
      rw [e] at h
      have step := hf b0 k b1 e
      have hq1 : ∀ k' c, HoonMap.get (M b1) k' = some c → Q k' c := fun k' c hc => by
        rcases step with ⟨e1, _⟩ | ⟨c1, q1, e1⟩
        · rw [e1] at hc; exact hq k' c hc
        · rw [e1, HoonMap.get_put] at hc
          split at hc
          · rename_i hk; cases hc; rw [hk]; exact q1
          · exact hq k' c hc
      have hs1 : ∀ k', (HoonMap.get (M b0) k').isSome → (HoonMap.get (M b1) k').isSome := fun k' hk => by
        rcases step with ⟨e1, _⟩ | ⟨c1, q1, e1⟩
        · rw [e1]; exact hk
        · rw [e1, HoonMap.get_put]
          split
          · rfl
          · exact hk
      have hk1 : K k → (HoonMap.get (M b1) k).isSome := fun hK => by
        rcases step with ⟨_, nK⟩ | ⟨c1, q1, e1⟩
        · exact absurd hK nK
        · rw [e1, HoonMap.get_put]; simp
      obtain ⟨A, B, C⟩ := foldOut M Q K hf l b1 b' h hq1
      refine ⟨A, fun k' h' => B k' (hs1 k' h'), fun k' hk' hK => ?_⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact B _ (hk1 hK)
      · exact C k' hk' hK

/-- A key of `bs` that the fold keeps. -/
def KeptK (bs : Map Blob) (k : Nat) : Prop :=
  ∃ b, HoonMap.get bs k = some b ∧ (k = 0 ∨ bypassable true b = false)

theorem not_kept {bs : Map Blob} {k : Nat} {b : Blob} (hb : HoonMap.get bs k = some b)
    (h : k ≠ 0 ∧ bypassable true b = true) : ¬ KeptK bs k := by
  rintro ⟨b', hb', h'⟩
  rw [hb] at hb'; cases hb'
  rcases h' with h0 | hf
  · exact h.1 h0
  · rw [h.2] at hf; cases hf

theorem kept_of {k : Nat} {b : Blob} (h : ¬ (k ≠ 0 ∧ bypassable true b = true)) :
    k = 0 ∨ bypassable true b = false := by
  by_cases h0 : k = 0
  · exact Or.inl h0
  · right; cases e : bypassable true b
    · rfl
    · exact absurd ⟨h0, e⟩ h

variable [HoonMapKeys Map]

/-- **The renaming path keeps the kept blocks, chased.** -/
theorem renameBlocks_out {bs : Map Blob} {ren : Nat → Nat} {new : Map Blob}
    (h : renameBlocks bs ren = some new) :
    (∀ k b1, HoonMap.get new k = some b1 → OutBlk bs k b1) ∧
      ∀ k b, HoonMap.get bs k = some b → (k = 0 ∨ bypassable true b = false) → (HoonMap.get new k).isSome := by
  unfold renameBlocks at h
  have F := foldOut (f := fun new k => (HoonMap.get bs k).bind fun b =>
      (keepBlock bs ren k b).map fun kb => match kb with
        | Option.none => new
        | some b1 => HoonMap.put new k b1) id (OutBlk bs) (KeptK bs) ?step
    (HoonMapKeys.keys bs) HoonMap.empty new h ?hq
  case hq => intro k b1 hk; simp only [id, HoonMap.get_empty] at hk; cases hk
  case step =>
    intro m k m' hs
    cases hb : HoonMap.get bs k with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb, Option.bind_some] at hs
      unfold keepBlock at hs
      split at hs
      · rename_i hby
        cases hs
        exact Or.inl ⟨rfl, not_kept hb hby⟩
      · rename_i hby
        cases e : chaseFin bs ren b.fin with
        | none => rw [e] at hs; cases hs
        | some fin =>
          rw [e] at hs; cases hs
          refine Or.inr ⟨_, ⟨b, hb, kept_of hby, by simp, chaseFin_finCh e⟩, rfl⟩
  obtain ⟨A, -, C⟩ := F
  exact ⟨A, fun k b hb hk => C k ((HoonMapKeys.mem_keys bs k).mpr (by rw [hb]; rfl)) ⟨b, hb, hk⟩⟩

/-- **The map path keeps the kept blocks, chased.** -/
theorem mapBlocks_out (rr : Nat → RM Map Nat) {bs : Map Blob} {st0 : Nat × Map Nat} {new : Map Blob}
    (h : mapBlocks rr bs st0 = some new) :
    (∀ k b1, HoonMap.get new k = some b1 → OutBlk bs k b1) ∧
      ∀ k b, HoonMap.get bs k = some b → (k = 0 ∨ bypassable true b = false) → (HoonMap.get new k).isSome := by
  unfold mapBlocks at h
  obtain ⟨⟨new', st'⟩, h2, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  have F := foldOut (M := Prod.fst) (OutBlk bs) (KeptK bs) ?step
    (HoonMapKeys.keys bs) (HoonMap.empty, st0) (new', st') h2 ?hq
  case hq => intro k b1 hk; simp only [HoonMap.get_empty] at hk; cases hk
  case step =>
    intro p k p' hs
    obtain ⟨m, st⟩ := p
    dsimp only at hs
    cases hb : HoonMap.get bs k with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb, Option.bind_some] at hs
      split at hs
      · rename_i hby
        cases hs
        exact Or.inl ⟨rfl, not_kept hb hby⟩
      · rename_i hby
        obtain ⟨⟨b1, st1⟩, hr, e⟩ := Option.map_eq_some_iff.mp hs
        cases e
        obtain ⟨hp, hf⟩ := rewriteBlob_shape rr bs b st (b1, st1) hr
        exact Or.inr ⟨b1, ⟨b, hb, kept_of hby, hp, hf⟩, rfl⟩
  obtain ⟨A, -, C⟩ := F
  exact ⟨A, fun k b hb hk => C k ((HoonMapKeys.mem_keys bs k).mpr (by rw [hb]; rfl)) ⟨b, hb, hk⟩⟩

/-! ## The core -/

/-- **`StInv` of an output map whose blocks are the kept blocks of `bs`, chased**, where `bs` is
the raw `blocks` with the entry `o` moved to `0`, given the three facts of the raw blocks.  The
rank is the raw rank, with the entry's at `0`; the labels are the output's keys. -/
theorem stInv_out {blocks : Map Blob} {o : Nat} {start : Blob} (hst : HoonMap.get blocks o = some start)
    {bs : Map Blob} (hbs0 : HoonMap.get bs 0 = some start) (hbso : HoonMap.get bs o = Option.none)
    (hbsk : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get blocks k)
    {ρ : Nat → Nat} (hd : DownRk ρ blocks) (har : Compiler.ArityOK blocks) (htw : Compiler.TwoNA blocks)
    {new : Map Blob} (hQ : ∀ k b1, HoonMap.get new k = some b1 → OutBlk bs k b1)
    (hK : ∀ k b, HoonMap.get bs k = some b → (k = 0 ∨ bypassable true b = false) → (HoonMap.get new k).isSome) :
    Compiler.StInv (fun k => if k = 0 then ρ o else ρ k) (HoonMapKeys.keys new) new := by
  have ho1 : 1 ≤ o := (hd o start hst).1
  -- the source block of an output block, in the raw blocks
  have SRC : ∀ k b, HoonMap.get bs k = some b → HoonMap.get blocks (labOf o k) = some b := by
    intro k b hb
    by_cases k0 : k = 0
    · subst k0; rw [hbs0] at hb; cases hb; simpa [labOf] using hst
    · have kO : k ≠ o := fun e => by rw [e, hbso] at hb; cases hb
      rw [hbsk k k0 kO] at hb; simpa [labOf, k0] using hb
  -- an output jump, traced back
  have JMP : ∀ k b1 j1, HoonMap.get new k = some b1 → j1 ∈ getJmps b1.fin →
      ∃ b j j' b', HoonMap.get blocks (labOf o k) = some b ∧ j ∈ getJmps b.fin ∧
        chase bs (Compiler.twoWay b.fin) j = some j' ∧ j1.there = j'.there ∧
        j1.args.length = j'.args.length ∧
        Compiler.twoWay b1.fin = Compiler.twoWay b.fin ∧
        ρ j'.there < ρ (labOf o k) ∧ 1 ≤ j'.there ∧ j'.there ≠ o ∧
        HoonMap.get blocks j'.there = some b' ∧ bypassable true b' = false ∧
        (j' = j ∨ ∃ m bm, HoonMap.get blocks m = some bm ∧ j' ∈ getJmps bm.fin) ∧
        (Compiler.twoWay b.fin = true → j.args = [] → j'.args = []) := by
    intro k b1 j1 hk hj1
    obtain ⟨b, hb, -, -, ⟨e2, hF⟩⟩ := hQ k b1 hk
    obtain ⟨j, hj, j', hc, et, ea⟩ := hF j1 hj1
    have hs := SRC k b hb
    have dj := (hd _ b hs).2 j (by rw [← getJmps_eq]; exact hj)
    obtain ⟨r1, r2, r3, ⟨b', hb', hby'⟩, -, -, r7, -, -⟩ :=
      chase_rawR hd hbsk hbso (ρ j.there + 1) j _ j' (Nat.lt_succ_self _) dj.1 hc
    refine ⟨b, j, j', b', hs, hj, hc, et, ea, e2, by omega, r3, r2, hb', bypassable_true_of hby', ?_, ?_⟩
    · rcases r7 with r7 | ⟨m, bm, -, hm, hjm⟩
      · exact Or.inl r7
      · exact Or.inr ⟨m, bm, hm, hjm⟩
    · intro h2 ha
      rw [h2] at hc
      exact chase_nil hd hbsk hbso (ρ j.there + 1) j j' (Nat.lt_succ_self _) dj.1 hc ha
  have RK : ∀ k, (if k = 0 then ρ o else ρ k) = ρ (labOf o k) := fun k => by
    by_cases k0 : k = 0 <;> simp [labOf, k0]
  have bsT : ∀ t b', 1 ≤ t → t ≠ o → HoonMap.get blocks t = some b' → HoonMap.get bs t = some b' :=
    fun t b' h1 ho h => by rw [hbsk t (by omega) ho]; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the rank
    intro k b1 j1 hk hj1
    obtain ⟨b, j, j', b', -, -, -, et, -, -, rk, h1, -⟩ := JMP k b1 j1 hk hj1
    show (if j1.there = 0 then ρ o else ρ j1.there) < (if k = 0 then ρ o else ρ k)
    rw [RK k, et, if_neg (by omega)]
    exact rk
  · -- closed
    intro k b1 j1 hk hj1
    obtain ⟨b, j, j', b', -, -, -, et, -, -, -, h1, hno, hb', hby, -⟩ := JMP k b1 j1 hk hj1
    rw [et]
    exact hK _ b' (bsT _ _ h1 hno hb') (Or.inr hby)
  · -- arity
    intro k b1 j1 b2 hk hj1 hb2
    obtain ⟨b, j, j', b', hs, hj, -, et, ea, -, -, h1, hno, hb', -, hjj, -⟩ := JMP k b1 j1 hk hj1
    obtain ⟨c, hc, -, ep, -⟩ := hQ _ b2 hb2
    have ec : c = b' := by rw [et, bsT _ _ h1 hno hb'] at hc; exact (Option.some.inj hc).symm
    rw [ep, ea, ec]
    rcases hjj with rfl | ⟨m, bm, hm, hjm⟩
    · exact har _ b j' b' hs hj hb'
    · exact har m bm j' b' hm hjm hb'
  · -- the block `0`
    exact hK 0 start hbs0 (Or.inl rfl)
  · -- two-way ends
    intro k b1 j1 hk h2 hj1
    obtain ⟨b, j, j', b', hs, hj, -, -, ea, e2, -, -, -, -, -, -, hn⟩ := JMP k b1 j1 hk hj1
    have h2' : Compiler.twoWay b.fin = true := e2 ▸ h2
    have := hn h2' (htw _ b j hs h2' hj)
    rw [this] at ea
    exact List.eq_nil_of_length_eq_zero ea
  · -- the labels
    intro k hk
    exact (HoonMapKeys.mem_keys new k).mpr hk

/-! ## The arm -/

/-- **`StInv` of every straight `+to-straight` returns**, on both of its paths, from `RawSt` of
the blocks it is handed. -/
theorem toStraightF_stInv {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need} {o : Nat}
    {c : Straight Map} (h : toStraightF cond blocks ned o = some c) (hR : RawSt blocks) :
    ∃ ρ, Compiler.StInv ρ (HoonMapKeys.keys c.blocks) c.blocks := by
  obtain ⟨⟨ρ, hd⟩, har, htw⟩ := hR
  unfold toStraightF at h
  simp only at h
  cases hst : HoonMap.get blocks o with
  | none => rw [hst] at h; cases h
  | some start =>
  rw [hst, Option.bind_some] at h
  have ho1 : 1 ≤ o := (hd o start hst).1
  generalize hbs : HoonMap.put (HoonMap.del blocks o) 0 start = bs at h
  have hbs0 : HoonMap.get bs 0 = some start := by simp [← hbs, HoonMap.get_put]
  have hbso : HoonMap.get bs o = Option.none := by
    simp [← hbs, HoonMap.get_put, HoonMap.get_del, show o ≠ 0 by omega]
  have hbsk : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get blocks k := fun k h0 hk => by
    simp [← hbs, HoonMap.get_put, HoonMap.get_del, h0, hk]
  obtain ⟨⟨input, st⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A, B⟩ := renameBlocks_out hnew
    exact ⟨_, stInv_out hst hbs0 hbso hbsk hd har htw A B⟩
  · obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A, B⟩ := mapBlocks_out _ hnew
    exact ⟨_, stInv_out hst hbs0 hbso hbsk hd har htw A B⟩

/-! ## The finish forms -/

variable {S : Type} [HoonSet S]

/-- What the end of `finish` (`finPes`) hands to `+to-straight` has `RawSt`: the state itself
at `~`, the state after `+coerce-soft` at a pessimized need. -/
def FinPesSt (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need) (o : Nat)
    (g : Comp.Gen Map) : Prop :=
  match pes with
  | Option.none => RawSt g.blocks
  | some (b, np) => ∀ x g', coerceSoftM b (ring b) np ned o g = some (x, g') → RawSt g'.blocks

theorem finPes_stInv {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)} {ned : Need} {o : Nat}
    {g : Comp.Gen Map} {c : Straight Map} (h : finPes ring pes ned o g = some c) (hR : FinPesSt ring pes ned o g) :
    ∃ ρ, Compiler.StInv ρ (HoonMapKeys.keys c.blocks) c.blocks := by
  unfold finPes at h
  unfold FinPesSt at hR
  split at h
  · exact toStraightF_stInv h hR
  · obtain ⟨⟨⟨nd, first⟩, g'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact toStraightF_stInv h2 (hR _ _ h1)

/-- **What the run of `+compile-unary` (hints included) owes**: `RawSt` of the blocks after
`+kerf`. -/
def RunLUSt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex g1 x g2, runLCH (S := S) (Map := Map) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1) →
    kerf nex g1 = some (x, g2) → RawSt g2.blocks

/-- **`StInv` of the whole-subject straight with hints**, given `RunLUSt`. -/
theorem finishLUCH_stInv {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {c : Straight Map}
    (h : finishLUCH (S := S) env snd nm = some c) (hR : RunLUSt (S := S) (Map := Map) env snd nm) :
    ∃ ρ, Compiler.StInv ρ (HoonMapKeys.keys c.blocks) c.blocks := by
  unfold finishLUCH at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  exact toStraightF_stInv h (hR nex g1 _ g2 h1 h2)

/-- **What the run of the n-ary soft finish owes**: `FinPesSt` of the state it hands to
`finPes`, after `+coerce-lazy`, `+soft-done` and the baked immediates. -/
def RunLFSt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) : Prop :=
  ∀ nex g1 nedFinal g2 u g3 g3' u' g4,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    needOrdAllocRegs ord g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    softDone softEmit tapS g3 = some g3' →
    addOps nex.th.there ((bake nedFinal).2.map fun (r, v) => Pole.imm v r) g3' = some (u', g4) →
    FinPesSt env.ring pes (bake nedFinal).1 nex.th.there g4

/-- **`StInv` of the n-ary soft straight (pessimized or not)**, given `RunLFSt`. -/
theorem finishLFCS2_stInv {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c)
    (hR : RunLFSt (S := S) (Map := Map) env snd tapS nm ord less bake pes) :
    ∃ ρ, Compiler.StInv ρ (HoonMapKeys.keys c.blocks) c.blocks := by
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨nedFinal, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h3', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  exact finPes_stInv h (hR nex g1 nedFinal g2 u g3 g3' u' g4 h1 h2 h3 h3' h4)

/-! ## `RawSt` along the generator: the two steps every emitter is made of -/

section Emit
variable {Map : Type → Type} [HoonMap Map]

/-- **A step that keeps each block's parameters and end keeps `RawSt`** (`+add-ops`, `+re`,
`+oo`, `+set-tag`, the proxies, the drop mode, a block deleted). -/
theorem rawSt_of_fins {bl bl' : Map Blob} (h : RawSt bl)
    (hf : ∀ k b', HoonMap.get bl' k = some b' → ∃ b, HoonMap.get bl k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin) :
    RawSt bl' := by
  obtain ⟨⟨ρ, hd⟩, har, htw⟩ := h
  refine ⟨⟨ρ, downRk_of_fins hd fun k b' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨b, hb, -, e⟩ := hf k b' hk; exact ⟨b, hb, e⟩
  · intro k b' j b2' hk hj ht
    obtain ⟨b, hb, -, e⟩ := hf k b' hk
    obtain ⟨b2, hb2, e2, -⟩ := hf _ b2' ht
    rw [e2]; rw [e] at hj
    exact har k b j b2 hb hj hb2
  · intro k b' j hk h2 hj
    obtain ⟨b, hb, -, e⟩ := hf k b' hk
    rw [e] at h2 hj
    exact htw k b j hb h2 hj

/-- **A block put at a label that has none and that no block jumps to keeps `RawSt`**, when its
jumps go to other labels at least `1` with the arity of the blocks there, and a two-way end
passes nothing (`+emit` at a fresh label; `+emir` at a label of `+oo` that nothing jumps to yet,
as in `+fork-need`).  The rank of the new label is above the ranks of its targets. -/
theorem rawSt_put {bl : Map Blob} (h : RawSt bl) {o : Nat} {b : Blob} (ho : 1 ≤ o)
    (hnew : HoonMap.get bl o = Option.none)
    (hin : ∀ k c, HoonMap.get bl k = some c → ∀ j ∈ getJmps c.fin, j.there ≠ o)
    (hj : ∀ j ∈ getJmps b.fin, 1 ≤ j.there ∧ j.there ≠ o ∧
      ∀ c, HoonMap.get bl j.there = some c → j.args.length = c.par.length)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ getJmps b.fin, j.args = []) :
    RawSt (HoonMap.put bl o b) := by
  obtain ⟨⟨ρ, hd⟩, har, htw⟩ := h
  let S := ((getJmps b.fin).map fun j => ρ j.there).sum
  refine ⟨⟨fun k => if k = o then S + 1 else ρ k, fun k c hk => ?_⟩, ?_, ?_⟩
  · rw [HoonMap.get_put] at hk
    split at hk
    · rename_i e; subst e; cases hk
      refine ⟨ho, fun j hjm => ?_⟩
      rw [← getJmps_eq] at hjm
      obtain ⟨j1, jo, -⟩ := hj j hjm
      refine ⟨j1, ?_⟩
      simp only [if_neg jo, if_pos rfl]
      exact Nat.lt_succ_of_le (Compiler.le_sum_map (fun j : Jmp => ρ j.there) _ j hjm)
    · rename_i e
      obtain ⟨k1, hk1⟩ := hd k c hk
      refine ⟨k1, fun j hjm => ?_⟩
      obtain ⟨t1, tl⟩ := hk1 j hjm
      have jo : j.there ≠ o := hin k c hk j (by rw [getJmps_eq]; exact hjm)
      refine ⟨t1, ?_⟩
      simp only [if_neg jo, if_neg e]
      exact tl
  · intro k c j c2 hk hjm ht
    rw [HoonMap.get_put] at hk ht
    split at hk
    · rename_i e; subst e; cases hk
      obtain ⟨-, jo, ja⟩ := hj j hjm
      rw [if_neg jo] at ht
      exact ja c2 ht
    · have jo' : j.there ≠ o := hin k c hk j hjm
      rw [if_neg jo'] at ht
      exact har k c j c2 hk hjm ht
  · intro k c j hk hc hjm
    rw [HoonMap.get_put] at hk
    split at hk
    · cases hk; exact h2 hc j hjm
    · exact htw k c j hk hc hjm

end Emit

end Raw
end SkaModel
end Formalization

#check @Formalization.SkaModel.Raw.FinCh
#check @Formalization.SkaModel.Raw.OutBlk
#check @Formalization.SkaModel.Raw.RawSt
#check @Formalization.SkaModel.Raw.chaseFin_finCh
#check @Formalization.SkaModel.Raw.rewriteFin_finCh
#check @Formalization.SkaModel.Raw.foldOut
#check @Formalization.SkaModel.Raw.renameBlocks_out
#check @Formalization.SkaModel.Raw.mapBlocks_out
#check @Formalization.SkaModel.Raw.stInv_out
#check @Formalization.SkaModel.Raw.toStraightF_stInv
#check @Formalization.SkaModel.Raw.FinPesSt
#check @Formalization.SkaModel.Raw.finPes_stInv
#check @Formalization.SkaModel.Raw.RunLUSt
#check @Formalization.SkaModel.Raw.finishLUCH_stInv
#check @Formalization.SkaModel.Raw.RunLFSt
#check @Formalization.SkaModel.Raw.finishLFCS2_stInv
#check @Formalization.SkaModel.Raw.rawSt_of_fins
#check @Formalization.SkaModel.Raw.rawSt_put
#print axioms Formalization.SkaModel.Raw.rawSt_put
#print axioms Formalization.SkaModel.Raw.toStraightF_stInv
#print axioms Formalization.SkaModel.Raw.finishLFCS2_stInv
#print axioms Formalization.SkaModel.Raw.finishLUCH_stInv
