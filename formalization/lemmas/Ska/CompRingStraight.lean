import lemmas.Ska.CompRingSim

/-!
# `+to-straight` keeps the relation of the rings (track R2)

`+to-straight` (`toStraightF`, `CompStraightMap.lean`) renames the registers of every block and
chases its jumps.  It reads of an op only its registers, and of a block met by a chase only
whether it is bypassable.  So it commutes with the erasure of the rings and keeps the callee and
the ring of every call.

* `callP`, `callT`: the callee and the ring of a direct call (`opRing_iff`, `finRing_iff`: what
  `OpRing rg` / `FinRing rg` read).  `CallKept P`: a property of blocks that reads only these
  (`callKept_blobOk`: `BlobOk rg`; `callKept_true`).
* `ERel P P' b b'`: two blocks with the same erasure, the first with `P`, the second with `P'`
  (`BRing rg rg'` is `ERel (BlobOk rg) (BlobOk rg')`).
* The steps commute with the erasure (`renPole_erase`, `rewriteOp_erase`, `rewriteBody_erase`,
  `chaseFin_erase`, `rewriteFin_erase`, `rewriteBlob_erase`, `keepBlock_erase`) and keep the
  calls (`..._call`); `chase_erase`: `+chase` is the same on block maps with the same erasures.
* `KeysCongr Map`: the order of `HoonMapKeys.keys` depends only on the set of the keys (true of
  the treap, `Compiler.treapMap_keys_congr`; the class `HoonMapKeys` gives only membership).
* **`toStraightF_rel`**: under `KeysCongr`, on block maps related by `ERel P P'` at every label
  `+to-straight` fails on both or gives straights with the same need and argument count and
  blocks related by `ERel P P'`.
* **`straightErase_of_keys`**: `StraightErase Map` (`P`, `P'` trivial).
* `RingsRel rg rg' a b`: two compile results that are `RingRel`, the first with the rings of `rg`
  in every block (`StraightOk`), the second with those of `rg'`.  **`ringStraight`**:
  `+to-straight` on block maps related by `BRing rg rg'` gives it.
* **`finishLUR_rings`**: `+compile-unary` on two runs that simulate over the rings.  **`ringsU`**,
  **`ringsF`**: `RingsRel env.rings none` of `finishLUCMR env` and `finishLUCM env.noRing`, of
  `finishLFCR env` and `finishLFC env.noRing` (so `RingEraseU`, `RingEraseF`, and the
  uniformity of the four).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]

/-! ## The calls of an op, properties that read only them -/

/-- The callee and the ring of a direct call op. -/
def callP : Pole → Option (Bell × Option Ring)
  | Pole.cal a _ _ => some (a, Option.none)
  | Pole.caf a _ _ n => some (a, some n)
  | Pole.csl a _ _ => some (a, Option.none)
  | Pole.csf a _ _ n => some (a, some n)
  | _ => Option.none

/-- The callee and the ring of a tail call. -/
def callT : Termin → Option (Bell × Option Ring)
  | Termin.jmp a _ => some (a, Option.none)
  | Termin.jmf a _ n => some (a, some n)
  | Termin.jsp a _ => some (a, Option.none)
  | Termin.jsf a _ n => some (a, some n)
  | _ => Option.none

theorem opRing_iff (rg : Bell → Option Ring) (p : Pole) : OpRing rg p ↔ ∀ x, callP p = some x → rg x.1 = x.2 := by
  cases p <;> simp [OpRing, callP]

theorem finRing_iff (rg : Bell → Option Ring) (t : Termin) : FinRing rg t ↔ ∀ x, callT t = some x → rg x.1 = x.2 := by
  cases t <;> simp [FinRing, callT]

/-- The calls of `b1` are calls of `b`. -/
def CallsIn (b b1 : Blob) : Prop := (∀ q ∈ b1.body, ∃ p ∈ b.body, callP q = callP p) ∧ callT b1.fin = callT b.fin

/-- **A property of blocks that reads only their calls.** -/
def CallKept (P : Blob → Prop) : Prop := ∀ b b1 : Blob, CallsIn b b1 → P b → P b1

theorem callKept_true : CallKept fun _ => True := fun _ _ _ _ => trivial

theorem callKept_blobOk (rg : Bell → Option Ring) : CallKept (BlobOk rg) := by
  intro b b1 ⟨hb, hf⟩ ⟨h1, h2⟩
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := hb q hq
    rw [opRing_iff, e, ← opRing_iff]
    exact h1 p hp
  · rw [finRing_iff, hf, ← finRing_iff]
    exact h2

/-- **Two blocks with the same erasure**, the first with `P`, the second with `P'`. -/
def ERel (P P' : Blob → Prop) (b b' : Blob) : Prop := eraseB b = eraseB b' ∧ P b ∧ P' b'

theorem bRing_eq (rg rg' : Bell → Option Ring) : BRing rg rg' = ERel (BlobOk rg) (BlobOk rg') := rfl

/-! ## The steps of `+to-straight` commute with the erasure and keep the calls -/

theorem renPole_erase (ren : Nat → Nat) (p : Pole) : renPole ren (eraseP p) = eraseP (renPole ren p) := by
  cases p <;> rfl

theorem renPole_call (ren : Nat → Nat) (p : Pole) : callP (renPole ren p) = callP p := by
  cases p <;> rfl

theorem bypassable_erase (br : Bool) (b : Blob) : bypassable br (eraseB b) = bypassable br b := by
  obtain ⟨par, body, fin⟩ := b
  cases par <;> cases body <;> cases fin <;> rfl

open Lean.Order in
/-- `+chase` on blocks with the same erasures: what the one returns, the other returns. -/
theorem chase_erase_some {bs bs' : Map Blob}
    (h : ∀ k, (HoonMap.get bs k).map eraseB = (HoonMap.get bs' k).map eraseB) (br : Bool) :
    ∀ j r, chase bs br j = some r → chase bs' br j = some r := by
  refine chase.partial_correctness bs br _ ?_
  intro ch ih j r hc
  rw [chase.eq_1]
  have e := h j.there
  cases e1 : HoonMap.get bs j.there with
  | none => simp [e1] at hc
  | some b =>
    cases e2 : HoonMap.get bs' j.there with
    | none => rw [e1, e2] at e; cases e
    | some b' =>
      rw [e1, e2] at e
      have eb : eraseB b = eraseB b' := Option.some.inj e
      have hby : bypassable br b = bypassable br b' := by rw [← bypassable_erase, eb, bypassable_erase]
      have hf : eraseT b.fin = eraseT b'.fin := congrArg Blob.fin eb
      simp only [e1, e2, Option.bind_some, bind, Option.bind] at hc ⊢
      cases hfin : b.fin with
      | hop t =>
        have hfin' : b'.fin = Termin.hop t := by rw [← eraseT_hop, ← hf, eraseT_hop]; exact hfin
        rw [hfin] at hc
        rw [hfin']
        simp only [← hby] at hc ⊢
        split at hc
        · split at hc
          · rename_i h1 h2
            rw [if_pos h1, if_pos h2]; exact ih t r hc
          · cases hc
        · rename_i h1
          rw [if_neg h1]; exact hc
      | _ =>
        rw [hfin] at hc
        have hn : ∀ t, b'.fin ≠ Termin.hop t := fun t ht => by
          have := (eraseT_hop (x := b.fin) (t := t)).mp (by rw [hf, ht]; rfl)
          rw [hfin] at this; cases this
        simp only at hc
        split
        · rename_i t ht; exact absurd ht (hn t)
        · exact hc

/-- **`+chase` is the same on block maps with the same erasures.** -/
theorem chase_erase {bs bs' : Map Blob}
    (h : ∀ k, (HoonMap.get bs k).map eraseB = (HoonMap.get bs' k).map eraseB) : chase bs = chase bs' := by
  funext br j
  cases e : chase bs br j with
  | some r => exact (chase_erase_some h br j r e).symm
  | none =>
    cases e' : chase bs' br j with
    | none => rfl
    | some r => rw [chase_erase_some (fun k => (h k).symm) br j r e'] at e; cases e

theorem chaseFin_erase (bs : Map Blob) (ren : Nat → Nat) (t : Termin) :
    chaseFin bs ren (eraseT t) = (chaseFin bs ren t).map eraseT := by
  cases t with
  | clq s z o | eqq _ s z o | brn s z o | brz s z o =>
    simp only [chaseFin, eraseT]
    cases chase bs true z <;> cases chase bs true o <;> rfl
  | hop t => simp only [chaseFin, eraseT]; cases chase bs false t <;> rfl
  | bom x =>
    cases x with
    | none => rfl
    | some x => simp only [chaseFin, eraseT]; cases chase bs true ⟨[], x⟩ <;> rfl
  | _ => rfl

theorem chaseFin_call {bs : Map Blob} {ren : Nat → Nat} {t t1 : Termin} (h : chaseFin bs ren t = some t1) :
    callT t1 = callT t := by
  cases t with
  | clq s z o | eqq _ s z o | brn s z o | brz s z o =>
    simp only [chaseFin] at h
    cases e1 : chase bs true z <;> cases e2 : chase bs true o <;> rw [e1, e2] at h <;> cases h <;> rfl
  | hop t => simp only [chaseFin] at h; cases e1 : chase bs false t <;> rw [e1] at h <;> cases h <;> rfl
  | bom x =>
    cases x with
    | none => cases h; rfl
    | some x => simp only [chaseFin] at h; cases e1 : chase bs true ⟨[], x⟩ <;> rw [e1] at h <;> cases h <;> rfl
  | lti _ _ _ _ => cases h
  | _ => cases h; rfl

theorem keepBlock_erase (bs : Map Blob) (ren : Nat → Nat) (k : Nat) (b : Blob) :
    keepBlock bs ren k (eraseB b) = (keepBlock bs ren k b).map (Option.map eraseB) := by
  unfold keepBlock
  rw [bypassable_erase]
  split
  · rfl
  · rw [show (eraseB b).fin = eraseT b.fin from rfl, chaseFin_erase]
    cases chaseFin bs ren b.fin with
    | none => rfl
    | some fin =>
      simp only [Option.map_some, eraseB, List.map_map, Option.some.injEq, Blob.mk.injEq, true_and, and_true]
      exact List.map_congr_left fun p _ => renPole_erase ren p

theorem keepBlock_call {bs : Map Blob} {ren : Nat → Nat} {k : Nat} {b b1 : Blob}
    (h : keepBlock bs ren k b = some (some b1)) : CallsIn b b1 := by
  unfold keepBlock at h
  split at h
  · cases h
  · cases e : chaseFin bs ren b.fin with
    | none => rw [e] at h; cases h
    | some fin =>
      rw [e] at h
      cases h
      refine ⟨fun q hq => ?_, chaseFin_call e⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨p, hp, renPole_call ren p⟩

/-! ### The map path -/

theorem optMapBind {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → γ) :
    (x.bind f).map g = x.bind fun a => (f a).map g := by
  cases x <;> rfl

section Rewrite
variable (rr : Nat → RM Map Nat)

theorem rewriteOp_erase (p : Pole) (st : Nat × Map Nat) :
    rewriteOp rr (eraseP p) st = (rewriteOp rr p st).map fun x => (eraseP x.1, x.2) := by
  cases p <;> simp only [eraseP, rewriteOp, bindR_apply, pureR_apply, optMapBind, Option.map_some] <;> rfl

theorem rewriteOp_call (p : Pole) (st : Nat × Map Nat) :
    (rewriteOp rr p st).map (fun x => callP x.1) = (rewriteOp rr p st).map fun _ => callP p := by
  cases p <;> simp only [callP, rewriteOp, bindR_apply, pureR_apply, optMapBind, Option.map_some] <;> rfl

theorem rewriteBody_cons (p : Pole) (l : List Pole) (st : Nat × Map Nat) :
    rewriteBody rr (p :: l) st =
      (rewriteOp rr p st).bind fun x => (rewriteBody rr l x.2).bind fun y => some (x.1 :: y.1, y.2) := by
  simp only [rewriteBody, List.mapM_cons, bindR_apply, pureR_apply]

theorem rewriteBody_erase : ∀ (l : List Pole) (st : Nat × Map Nat),
    rewriteBody rr (l.map eraseP) st = (rewriteBody rr l st).map fun x => (x.1.map eraseP, x.2)
  | [], st => rfl
  | p :: l, st => by
    rw [List.map_cons, rewriteBody_cons, rewriteBody_cons, rewriteOp_erase]
    cases rewriteOp rr p st with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some]
      rw [rewriteBody_erase l x.2]
      cases rewriteBody rr l x.2 <;> rfl

theorem rewriteBody_call : ∀ (l l1 : List Pole) (st st1 : Nat × Map Nat), rewriteBody rr l st = some (l1, st1) →
    ∀ q ∈ l1, ∃ p ∈ l, callP q = callP p
  | [], l1, st, st1, h => by cases h; exact fun q hq => nomatch hq
  | p :: l, l1, st, st1, h => by
    rw [rewriteBody_cons] at h
    have hc := rewriteOp_call rr p st
    cases e : rewriteOp rr p st with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h hc
      simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h hc
      cases e2 : rewriteBody rr l x.2 with
      | none => rw [e2] at h; cases h
      | some y =>
        rw [e2] at h
        cases h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨p, List.mem_cons_self, hc⟩
        · obtain ⟨p', hp', e'⟩ := rewriteBody_call l y.1 x.2 y.2 e2 q hq
          exact ⟨p', List.mem_cons_of_mem _ hp', e'⟩

variable (bs : Map Blob)

theorem rewriteFin_erase (t : Termin) (st : Nat × Map Nat) :
    rewriteFin rr bs (eraseT t) st = (rewriteFin rr bs t st).map fun x => (eraseT x.1, x.2) := by
  cases t with
  | bom x => cases x <;> simp only [eraseT, rewriteFin, bindR_apply, pureR_apply, optMapBind, Option.map_some] <;> rfl
  | lti _ _ _ _ => rfl
  | _ => simp only [eraseT, rewriteFin, bindR_apply, pureR_apply, optMapBind, Option.map_some] <;> rfl

theorem rewriteFin_call (t : Termin) (st : Nat × Map Nat) :
    (rewriteFin rr bs t st).map (fun x => callT x.1) = (rewriteFin rr bs t st).map fun _ => callT t := by
  cases t with
  | bom x => cases x <;> simp only [callT, rewriteFin, bindR_apply, pureR_apply, optMapBind, Option.map_some] <;> rfl
  | lti _ _ _ _ => rfl
  | _ => simp only [callT, rewriteFin, bindR_apply, pureR_apply, optMapBind, Option.map_some] <;> rfl

theorem rewriteBlob_apply (b : Blob) (st : Nat × Map Nat) :
    rewriteBlob rr bs b st = (rewritePar rr b.par st).bind fun x => (rewriteBody rr b.body x.2).bind fun y =>
      (rewriteFin rr bs b.fin y.2).bind fun z => some (⟨x.1, y.1, z.1⟩, z.2) := rfl

theorem rewriteBlob_erase (b : Blob) (st : Nat × Map Nat) :
    rewriteBlob rr bs (eraseB b) st = (rewriteBlob rr bs b st).map fun x => (eraseB x.1, x.2) := by
  rw [rewriteBlob_apply, rewriteBlob_apply]
  simp only [eraseB]
  cases rewritePar rr b.par st with
  | none => rfl
  | some x =>
    simp only [Option.bind_some, rewriteBody_erase]
    cases rewriteBody rr b.body x.2 with
    | none => rfl
    | some y =>
      simp only [Option.bind_some, Option.map_some, rewriteFin_erase]
      cases rewriteFin rr bs b.fin y.2 <;> rfl

theorem rewriteBlob_call {b b1 : Blob} {st st1 : Nat × Map Nat} (h : rewriteBlob rr bs b st = some (b1, st1)) :
    CallsIn b b1 := by
  rw [rewriteBlob_apply] at h
  cases e1 : rewritePar rr b.par st with
  | none => rw [e1] at h; cases h
  | some x =>
    rw [e1] at h
    simp only [Option.bind_some] at h
    cases e2 : rewriteBody rr b.body x.2 with
    | none => rw [e2] at h; cases h
    | some y =>
      rw [e2] at h
      simp only [Option.bind_some] at h
      have hc := rewriteFin_call rr bs b.fin y.2
      cases e3 : rewriteFin rr bs b.fin y.2 with
      | none => rw [e3] at h; cases h
      | some z =>
        rw [e3] at h hc
        cases h
        exact ⟨rewriteBody_call rr b.body y.1 x.2 y.2 e2, Option.some.inj hc⟩

end Rewrite

/-! ## The folds -/

/-- **The order of the keys depends only on the set of the keys** (of two maps, of any values). -/
def KeysCongr (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop :=
  ∀ {ν ν' : Type} (a : Map ν) (b : Map ν'), (∀ k, (HoonMap.get a k).isSome = (HoonMap.get b k).isSome) →
    HoonMapKeys.keys a = HoonMapKeys.keys b

variable {P P' : Blob → Prop}

theorem OptRel.erase_map {x y : Option Blob} (h : OptRel (ERel P P') x y) : x.map eraseB = y.map eraseB := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · exact h.elim
  · exact h.elim
  · exact congrArg some h.1

theorem OptRel.isSome_eq {α : Type} {R : α → α → Prop} {x y : Option α} (h : OptRel R x y) : x.isSome = y.isSome := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | exact h.elim

/-- Two block maps related at every label. -/
def MapRel (P P' : Blob → Prop) (m m' : Map Blob) : Prop := ∀ k, OptRel (ERel P P') (HoonMap.get m k) (HoonMap.get m' k)

theorem MapRel.put {m m' : Map Blob} (h : MapRel P P' m m') (o : Nat) {b b' : Blob} (hb : ERel P P' b b') :
    MapRel P P' (HoonMap.put m o b) (HoonMap.put m' o b') := fun k => by
  simp only [HoonMap.get_put]
  split
  · exact hb
  · exact h k

theorem mapRel_empty : MapRel (Map := Map) P P' HoonMap.empty HoonMap.empty := fun k => by
  rw [HoonMap.get_empty]; exact True.intro

/-- One block of the renaming path. -/
theorem keepBlock_rel (hP : CallKept P) (hP' : CallKept P') {bs bs' : Map Blob} (hc : chase bs = chase bs')
    (ren : Nat → Nat) (k : Nat) {b b' : Blob} (hb : ERel P P' b b') :
    OptRel (OptRel (ERel P P')) (keepBlock bs ren k b) (keepBlock bs' ren k b') := by
  have hcf : chaseFin bs = chaseFin bs' := by
    funext ren t; cases t <;> simp only [chaseFin, hc]
  have e : (keepBlock bs ren k b).map (Option.map eraseB) = (keepBlock bs' ren k b').map (Option.map eraseB) := by
    rw [← keepBlock_erase, ← keepBlock_erase, hb.1]
    unfold keepBlock
    rw [hcf]
  cases e1 : keepBlock bs ren k b with
  | none => cases e2 : keepBlock bs' ren k b' with
    | none => exact True.intro
    | some y => rw [e1, e2] at e; cases e
  | some x => cases e2 : keepBlock bs' ren k b' with
    | none => rw [e1, e2] at e; cases e
    | some y =>
      rw [e1, e2] at e
      rcases x with _ | x <;> rcases y with _ | y
      · exact True.intro
      · cases e
      · cases e
      · exact ⟨Option.some.inj (Option.some.inj e), hP _ _ (keepBlock_call e1) hb.2.1, hP' _ _ (keepBlock_call e2) hb.2.2⟩

/-- One block of the map path. -/
theorem rewriteBlob_rel (hP : CallKept P) (hP' : CallKept P') (rr : Nat → RM Map Nat) {bs bs' : Map Blob}
    (hc : chase bs = chase bs') {b b' : Blob} (hb : ERel P P' b b') (st : Nat × Map Nat) :
    OptRel (fun x y : Blob × (Nat × Map Nat) => ERel P P' x.1 y.1 ∧ x.2 = y.2) (rewriteBlob rr bs b st)
      (rewriteBlob rr bs' b' st) := by
  have hcf : rewriteFin rr bs = rewriteFin rr bs' := by
    funext t; cases t <;> simp only [rewriteFin, rewriteJump, rewriteHop, hc]
  have e : (rewriteBlob rr bs b st).map (fun x => (eraseB x.1, x.2)) =
      (rewriteBlob rr bs' b' st).map fun x => (eraseB x.1, x.2) := by
    rw [← rewriteBlob_erase, ← rewriteBlob_erase, hb.1, rewriteBlob_apply, rewriteBlob_apply, hcf]
  cases e1 : rewriteBlob rr bs b st with
  | none => cases e2 : rewriteBlob rr bs' b' st with
    | none => exact True.intro
    | some y => rw [e1, e2] at e; cases e
  | some x => cases e2 : rewriteBlob rr bs' b' st with
    | none => rw [e1, e2] at e; cases e
    | some y =>
      rw [e1, e2] at e
      obtain ⟨e3, e4⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨⟨e3, hP _ _ (rewriteBlob_call rr bs e1) hb.2.1, hP' _ _ (rewriteBlob_call rr bs' e2) hb.2.2⟩, e4⟩

section Keys
variable [HoonMapKeys Map]

/-- **The fold of the renaming path.** -/
theorem renameBlocks_rel (hP : CallKept P) (hP' : CallKept P') {bs bs' : Map Blob} (hb : MapRel P P' bs bs')
    (hk : HoonMapKeys.keys bs = HoonMapKeys.keys bs') (ren : Nat → Nat) :
    OptRel (MapRel P P') (renameBlocks bs ren) (renameBlocks bs' ren) := by
  have hc : chase bs = chase bs' := chase_erase fun k => (hb k).erase_map
  unfold renameBlocks
  rw [← hk]
  refine List.foldl_rel (r := OptRel (MapRel P P')) mapRel_empty fun k _ acc acc' ha => ?_
  rcases acc with _ | new <;> rcases acc' with _ | new'
  · exact True.intro
  · exact ha.elim
  · exact ha.elim
  simp only [Option.bind_some]
  have h1 := hb k
  cases e1 : HoonMap.get bs k with
  | none => cases e2 : HoonMap.get bs' k with
    | none => exact True.intro
    | some y => rw [e1, e2] at h1; exact h1.elim
  | some b => cases e2 : HoonMap.get bs' k with
    | none => rw [e1, e2] at h1; exact h1.elim
    | some b' =>
      rw [e1, e2] at h1
      have h2 := keepBlock_rel hP hP' hc ren k h1
      simp only [Option.bind_some]
      cases e3 : keepBlock bs ren k b with
      | none => cases e4 : keepBlock bs' ren k b' with
        | none => exact True.intro
        | some y => rw [e3, e4] at h2; exact h2.elim
      | some x => cases e4 : keepBlock bs' ren k b' with
        | none => rw [e3, e4] at h2; exact h2.elim
        | some y =>
          rw [e3, e4] at h2
          rcases x with _ | x <;> rcases y with _ | y
          · exact ha
          · exact h2.elim
          · exact h2.elim
          · exact MapRel.put ha k h2

/-- **The fold of the map path.** -/
theorem mapBlocks_rel (hP : CallKept P) (hP' : CallKept P') (rr : Nat → RM Map Nat) {bs bs' : Map Blob}
    (hb : MapRel P P' bs bs') (hk : HoonMapKeys.keys bs = HoonMapKeys.keys bs') (st0 : Nat × Map Nat) :
    OptRel (MapRel P P') (mapBlocks rr bs st0) (mapBlocks rr bs' st0) := by
  have hc : chase bs = chase bs' := chase_erase fun k => (hb k).erase_map
  unfold mapBlocks
  rw [← hk]
  have hf : OptRel (fun x y : Map Blob × (Nat × Map Nat) => MapRel P P' x.1 y.1 ∧ x.2 = y.2)
      ((HoonMapKeys.keys bs).foldl (fun acc k => acc.bind fun (new, st) =>
        (HoonMap.get bs k).bind fun b =>
          if k ≠ 0 ∧ bypassable true b then some (new, st) else
          (rewriteBlob rr bs b st).map fun (b1, st1) => (HoonMap.put new k b1, st1)) (some (HoonMap.empty, st0)))
      ((HoonMapKeys.keys bs).foldl (fun acc k => acc.bind fun (new, st) =>
        (HoonMap.get bs' k).bind fun b =>
          if k ≠ 0 ∧ bypassable true b then some (new, st) else
          (rewriteBlob rr bs' b st).map fun (b1, st1) => (HoonMap.put new k b1, st1)) (some (HoonMap.empty, st0))) := by
    refine List.foldl_rel (r := OptRel (fun x y : Map Blob × (Nat × Map Nat) => MapRel P P' x.1 y.1 ∧ x.2 = y.2))
      ⟨mapRel_empty, rfl⟩ fun k _ acc acc' ha => ?_
    rcases acc with _ | ⟨new, st⟩ <;> rcases acc' with _ | ⟨new', st'⟩
    · exact True.intro
    · exact ha.elim
    · exact ha.elim
    obtain ⟨ha, rfl⟩ := ha
    simp only [Option.bind_some]
    have h1 := hb k
    cases e1 : HoonMap.get bs k with
    | none => cases e2 : HoonMap.get bs' k with
      | none => exact True.intro
      | some y => rw [e1, e2] at h1; exact h1.elim
    | some b => cases e2 : HoonMap.get bs' k with
      | none => rw [e1, e2] at h1; exact h1.elim
      | some b' =>
        rw [e1, e2] at h1
        have hby : bypassable true b = bypassable true b' := by
          rw [← bypassable_erase, h1.1, bypassable_erase]
        simp only [Option.bind_some, hby]
        split
        · exact ⟨ha, rfl⟩
        · have h2 := rewriteBlob_rel hP hP' rr hc h1 st
          cases e3 : rewriteBlob rr bs b st with
          | none => cases e4 : rewriteBlob rr bs' b' st with
            | none => exact True.intro
            | some y => rw [e3, e4] at h2; exact h2.elim
          | some x => cases e4 : rewriteBlob rr bs' b' st with
            | none => rw [e3, e4] at h2; exact h2.elim
            | some y =>
              rw [e3, e4] at h2
              exact ⟨MapRel.put ha k h2.1, h2.2⟩
  revert hf
  generalize List.foldl _ _ _ = x
  generalize List.foldl _ _ _ = y
  intro hf
  rcases x with _ | x <;> rcases y with _ | y
  · exact True.intro
  · exact hf.elim
  · exact hf.elim
  · exact hf.1

/-- Two straights with the same need and argument count and related blocks. -/
def StrRel (P P' : Blob → Prop) (s s' : Straight Map) : Prop :=
  s.need = s'.need ∧ s.nargs = s'.nargs ∧ MapRel P P' s.blocks s'.blocks

/-- **`+to-straight` keeps the relation**: on block maps related at every label by `ERel P P'`
(the same erasures, `P` of the first, `P'` of the second, both read only the calls) it fails on
both, or gives straights with the same need and argument count and blocks related the same. -/
theorem toStraightF_rel (hK : KeysCongr Map) (hP : CallKept P) (hP' : CallKept P') (cond : Map (Nat × List Nat))
    {bl bl' : Map Blob} (h : MapRel P P' bl bl') (ned : Need) (o : Nat) :
    OptRel (StrRel P P') (toStraightF cond bl ned o) (toStraightF cond bl' ned o) := by
  unfold toStraightF
  simp only
  have h1 := h o
  cases e1 : HoonMap.get bl o with
  | none => cases e2 : HoonMap.get bl' o with
    | none => exact True.intro
    | some y => rw [e1, e2] at h1; exact h1.elim
  | some start => cases e2 : HoonMap.get bl' o with
    | none => rw [e1, e2] at h1; exact h1.elim
    | some start' =>
      rw [e1, e2] at h1
      simp only [Option.bind_some]
      have hb : MapRel P P' (HoonMap.put (HoonMap.del bl o) 0 start) (HoonMap.put (HoonMap.del bl' o) 0 start') :=
        MapRel.put (fun k => by
          simp only [HoonMap.get_del]
          split
          · exact True.intro
          · exact h k) 0 h1
      have hk := hK _ _ fun k => (hb k).isSome_eq
      cases rewriteInput (rer cond (hasProxies cond) (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
          (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)) ned (0, HoonMap.empty) with
      | none => exact True.intro
      | some x =>
        obtain ⟨input, st⟩ := x
        simp only [Option.bind_some]
        split
        · have h2 := renameBlocks_rel hP hP' hb hk (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)
          revert h2
          generalize renameBlocks (HoonMap.put (HoonMap.del bl o) 0 start) _ = x
          generalize renameBlocks (HoonMap.put (HoonMap.del bl' o) 0 start') _ = y
          intro h2
          rcases x with _ | x <;> rcases y with _ | y
          · exact True.intro
          · exact h2.elim
          · exact h2.elim
          · exact ⟨rfl, rfl, h2⟩
        · have h2 := mapBlocks_rel hP hP' (rer cond (hasProxies cond)
            (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
            (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)) hb hk st
          revert h2
          generalize mapBlocks _ (HoonMap.put (HoonMap.del bl o) 0 start) _ = x
          generalize mapBlocks _ (HoonMap.put (HoonMap.del bl' o) 0 start') _ = y
          intro h2
          rcases x with _ | x <;> rcases y with _ | y
          · exact True.intro
          · exact h2.elim
          · exact h2.elim
          · exact ⟨rfl, rfl, h2⟩

/-- Blocks with the same erasures are related with no property asked. -/
theorem mapRel_of_erase {bl bl' : Map Blob}
    (h : ∀ k, (HoonMap.get bl k).map eraseB = (HoonMap.get bl' k).map eraseB) :
    MapRel (fun _ => True) (fun _ => True) bl bl' := fun k => by
  have e := h k
  rcases e1 : HoonMap.get bl k with _ | x <;> rcases e2 : HoonMap.get bl' k with _ | y <;> rw [e1, e2] at e
  · exact True.intro
  · cases e
  · cases e
  · exact ⟨Option.some.inj e, trivial, trivial⟩

/-- Two results related are `RingRel`. -/
theorem ringRel_of_strRel {a b : Option (Straight Map)} (h : OptRel (StrRel P P') a b) : RingRel a b := by
  rcases a with _ | a <;> rcases b with _ | b
  · exact True.intro
  · exact h.elim
  · exact h.elim
  · exact ⟨h.1, h.2.1, fun k => (h.2.2 k).erase_map⟩

/-- **`+to-straight` commutes with the erasure of the rings**, where the order of the keys
depends only on their set. -/
theorem straightErase_of_keys (hK : KeysCongr Map) : StraightErase Map := fun cond bl bl' ned o h =>
  ringRel_of_strRel (toStraightF_rel hK callKept_true callKept_true cond (mapRel_of_erase h) ned o)

/-- Every block of a straight has the rings of `rg`. -/
def StraightOk (rg : Bell → Option Ring) (s : Straight Map) : Prop :=
  ∀ k blk, HoonMap.get s.blocks k = some blk → BlobOk rg blk

/-- **Two compile results equal up to rings, the first with the rings of `rg`, the second with
those of `rg'`**: `RingRel`, and every block of the first has the rings of `rg`, of the second
those of `rg'`. -/
def RingsRel (rg rg' : Bell → Option Ring) (a b : Option (Straight Map)) : Prop :=
  RingRel a b ∧ (∀ s, a = some s → StraightOk rg s) ∧ ∀ s, b = some s → StraightOk rg' s

theorem ringsRel_none (rg rg' : Bell → Option Ring) : RingsRel (Map := Map) rg rg' Option.none Option.none :=
  ⟨True.intro, (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- **`+to-straight` on blocks equal up to rings**, the first with the rings of `rg`, the second
with those of `rg'`: both fail, or the straights are `RingRel`, the first with the rings of
`rg`, the second with those of `rg'`. -/
theorem ringStraight (hK : KeysCongr Map) {rg rg' : Bell → Option Ring} (cond : Map (Nat × List Nat))
    (bl bl' : Map Blob) (ned : Need) (o : Nat)
    (h : ∀ k, OptRel (BRing rg rg') (HoonMap.get bl k) (HoonMap.get bl' k)) :
    RingsRel rg rg' (toStraightF cond bl ned o) (toStraightF cond bl' ned o) := by
  have h1 := toStraightF_rel hK (callKept_blobOk rg) (callKept_blobOk rg') cond h ned o
  refine ⟨ringRel_of_strRel h1, fun s hs k blk hk => ?_, fun s hs k blk hk => ?_⟩
  · rw [hs] at h1
    cases e : toStraightF cond bl' ned o with
    | none => rw [e] at h1; exact h1.elim
    | some s' =>
      rw [e] at h1
      have h2 := h1.2.2 k
      rw [hk] at h2
      cases e2 : HoonMap.get s'.blocks k with
      | none => rw [e2] at h2; exact h2.elim
      | some b' => rw [e2] at h2; exact h2.2.1
  · rw [hs] at h1
    cases e : toStraightF cond bl ned o with
    | none => rw [e] at h1; exact h1.elim
    | some s' =>
      rw [e] at h1
      have h2 := h1.2.2 k
      rw [hk] at h2
      cases e2 : HoonMap.get s'.blocks k with
      | none => rw [e2] at h2; exact h2.elim
      | some b' => rw [e2] at h2; exact h2.2.2

variable {S : Type} [HoonSet S]

/-- **`+compile-unary` on two runs that simulate over the rings** (`finishLUR_sim`). -/
theorem finishLUR_rings (hK : KeysCongr Map) {rg rg' : Bell → Option Ring}
    {R R0 : Nomm → CGoalL S → List Nat → CM Map (NextL S)} (nm : Nomm)
    (hR : CMSim (BRing rg rg') (R nm CGoalL.done []) (R0 nm CGoalL.done [])) :
    RingsRel rg rg' (finishLUR R nm) (finishLUR R0 nm) :=
  finishLUR_sim (ringsRel_none rg rg') (ringStraight hK) nm hR

/-- **`+compile-unary` through rings and with none** (`runLCMR_rings`): `RingEraseU`, the ring
compile has the rings of `env` in every block, the other none. -/
theorem ringsU (hK : KeysCongr Map) (env : CallEnv) (nm : Nomm) :
    RingsRel env.rings (fun _ => Option.none) (finishLUCMR (S := S) (Map := Map) env nm)
      (finishLUCM (S := S) env.noRing nm) :=
  finishLUR_rings (R := runLCMR env true Option.none) (R0 := runLCM env.noRing true Option.none) hK nm
    (runLCMR_rings env true nm Option.none CGoalL.done [])

/-- **The n-ary final pass through rings and with none** (`runLCR_rings`): `RingEraseF`, and the
rings of the two. -/
theorem ringsF (hK : KeysCongr Map) (env : CallEnv) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) :
    RingsRel env.rings (fun _ => Option.none) (finishLFCR (S := S) (Map := Map) env nm ord less bake)
      (finishLFC (S := S) env.noRing nm ord less bake) := by
  unfold finishLFCR finishLFC
  simp only [finPes_none]
  rw [finishF_pre, finishF_pre]
  exact finishF_sim (ringsRel_none _ _) (ringStraight hK) (runLCR_rings env nm) ord less bake

end Keys

end Comp
end SkaModel
end Formalization
