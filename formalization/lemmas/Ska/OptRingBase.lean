import lemmas.Ska.OptDriver
import lemmas.Ska.CompRingSem

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` and the rings: the re-ringing map, and the passes that only move ops (track O1)

Statement (M) (`Ska/OptRingDriver.lean`): the model `optimizeF` of `+optimize`, on two straights
with uniform rings that are equal after ring erasure, answers on both or on neither with outputs
equal after erasure.  It is proved as ONE commutation, pass by pass:

* `reP rg`, `reT rg`, `reB rg`: an op, an end, a block with the ring of every call set to what
  `rg` gives its callee (`rg = fun _ => none` is the erasure `eraseB`: `reB_none`).
* `MR rg bl bl'`: `bl'` is `bl` re-ringed by `rg`, block by block (`get bl' k = (get bl k).map
  (reB rg)`).  A map is UNIFORM with the rings `rg0` when `MR rg0 bl bl` (`mr_self_iff`).
* every pass `P` of the driver: `MR rg bl bl' → P bl = some r → P bl' = some r'` with `MR rg` of
  the two results and the same change flag.  ONE lemma per pass serves the pair of (M) AND the
  invariant "the output is uniform" (take `rg := rg0`, `bl' := bl`: `mr_self_of`).

The passes do not read a ring: they read registers (`poleRegs`, `finRegs`, `safeAssign`), jumps
(`getJmps`), the kind of an op or an end, and they move ops.  The ONE place where uniformity is
read is `+remove-useless-branching` (`rubTwo`: "the two target blocks are equal nouns"; a block
equal to another only after erasure must not be merged with it): `OptRingBranch.lean`.

Here: the definitions, `+bb-topo`, `+rev-cfg` (their results hold no block: EQUAL), and
`+remove-hops`, `+remove-dead-code`.  The fold order of `+rep:by` (`MapKeys.keys`) is the same
for `bl` and `bl'` on a map whose key order is a function of its key set (`KeysCongr`; the
treaps of the pill: `TreapMap.rap_keys_congr`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Comp

/-! ## Re-ringing -/

/-- A call op with the ring `o`. -/
def calR (o : Option Ring) (a : Bell) (v : List Nat) (d : Nat) : Pole :=
  match o with | some n => Pole.caf a v d n | none => Pole.cal a v d

/-- A call-by-subject op with the ring `o`. -/
def cslR (o : Option Ring) (a : Bell) (s d : Nat) : Pole :=
  match o with | some n => Pole.csf a s d n | none => Pole.csl a s d

/-- A tail call with the ring `o`. -/
def jmpR (o : Option Ring) (a : Bell) (v : List Nat) : Termin :=
  match o with | some n => Termin.jmf a v n | none => Termin.jmp a v

/-- A tail call by subject with the ring `o`. -/
def jspR (o : Option Ring) (a : Bell) (s : Nat) : Termin :=
  match o with | some n => Termin.jsf a s n | none => Termin.jsp a s

/-- **An op with the ring `rg` gives its callee.** -/
def reP (rg : Bell → Option Ring) : Pole → Pole
  | Pole.cal a v d => calR (rg a) a v d
  | Pole.caf a v d _ => calR (rg a) a v d
  | Pole.csl a s d => cslR (rg a) a s d
  | Pole.csf a s d _ => cslR (rg a) a s d
  | p => p

/-- **An end with the ring `rg` gives its callee.** -/
def reT (rg : Bell → Option Ring) : Termin → Termin
  | Termin.jmp a v => jmpR (rg a) a v
  | Termin.jmf a v _ => jmpR (rg a) a v
  | Termin.jsp a s => jspR (rg a) a s
  | Termin.jsf a s _ => jspR (rg a) a s
  | t => t

/-- **A block re-ringed.** -/
def reB (rg : Bell → Option Ring) (b : Blob) : Blob := ⟨b.par, b.body.map (reP rg), reT rg b.fin⟩

variable {rg : Bell → Option Ring}

theorem map_fix_iff {α : Type} (f : α → α) : ∀ l : List α, l.map f = l ↔ ∀ p ∈ l, f p = p
  | [] => by simp
  | a :: l => by simp [map_fix_iff f l]

theorem reP_none (p : Pole) : reP (fun _ => none) p = eraseP p := by cases p <;> rfl

theorem reT_none (t : Termin) : reT (fun _ => none) t = eraseT t := by cases t <;> rfl

theorem reB_none (b : Blob) : reB (fun _ => none) b = eraseB b := by
  simp only [reB, eraseB, reT_none]
  rw [show reP (fun _ => none) = eraseP from funext reP_none]

/-- Re-ringing reads only the erasure. -/
theorem reP_erase (p : Pole) : reP rg (eraseP p) = reP rg p := by cases p <;> rfl

theorem reT_erase (t : Termin) : reT rg (eraseT t) = reT rg t := by cases t <;> rfl

theorem reB_erase (b : Blob) : reB rg (eraseB b) = reB rg b := by
  simp only [reB, eraseB, reT_erase, List.map_map]
  rw [show reP rg ∘ eraseP = reP rg from funext reP_erase]

theorem eraseP_re (p : Pole) : eraseP (reP rg p) = eraseP p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

theorem eraseT_re (t : Termin) : eraseT (reT rg t) = eraseT t := by
  cases t <;> first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)

theorem eraseB_re (b : Blob) : eraseB (reB rg b) = eraseB b := by
  simp only [reB, eraseB, eraseT_re, List.map_map]
  rw [show eraseP ∘ reP rg = eraseP from funext eraseP_re]

/-- **An op is its own re-ringing exactly when its ring is the one `rg` gives.** -/
theorem reP_fix_iff (p : Pole) : reP rg p = p ↔ OpRing rg p := by
  cases p <;> simp only [reP, OpRing] <;>
    first | trivial | (generalize rg _ = o; cases o <;> simp [calR, cslR])

theorem reT_fix_iff (t : Termin) : reT rg t = t ↔ FinRing rg t := by
  cases t <;> simp only [reT, FinRing] <;>
    first | trivial | (generalize rg _ = o; cases o <;> simp [jmpR, jspR])

theorem reB_fix_iff (b : Blob) : reB rg b = b ↔ (∀ p ∈ b.body, OpRing rg p) ∧ FinRing rg b.fin := by
  obtain ⟨par, body, fin⟩ := b
  simp only [reB, Blob.mk.injEq, true_and, reT_fix_iff]
  rw [map_fix_iff]
  exact and_congr_left fun _ => forall_congr' fun p => imp_congr_right fun _ => reP_fix_iff p

/-! ## What the passes read is kept -/

@[simp] theorem getJmps_reT (t : Termin) : getJmps (reT rg t) = getJmps t := by
  cases t <;> first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)

@[simp] theorem finRegs_reT (t : Termin) : finRegs (reT rg t) = finRegs t := by
  cases t <;> first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)

@[simp] theorem poleRegs_reP (p : Pole) : poleRegs (reP rg p) = poleRegs p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

@[simp] theorem safeAssign_reP (p : Pole) : safeAssign (reP rg p) = safeAssign p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

@[simp] theorem reT_hop (j : Jmp) : reT rg (Termin.hop j) = Termin.hop j := rfl

/-- An end is a hop exactly when its re-ringing is. -/
theorem reT_eq_hop {t : Termin} {j : Jmp} : reT rg t = Termin.hop j ↔ t = Termin.hop j := by
  cases t <;> simp only [reT, reduceCtorEq, iff_false, Termin.hop.injEq] <;>
    first | exact Iff.rfl | (generalize rg _ = o; cases o <;> simp [jmpR, jspR])

theorem hop_or (t : Termin) : (∃ j, t = Termin.hop j) ∨ ∀ j, t ≠ Termin.hop j := by
  cases t <;> simp

@[simp] theorem reB_par (b : Blob) : (reB rg b).par = b.par := rfl
@[simp] theorem reB_body (b : Blob) : (reB rg b).body = b.body.map (reP rg) := rfl
@[simp] theorem reB_fin (b : Blob) : (reB rg b).fin = reT rg b.fin := rfl

/-! ## Maps re-ringed -/

variable {Map : Type → Type} [HoonMap Map]

/-- **`bl'` is `bl` re-ringed by `rg`**, block by block. -/
def MR (rg : Bell → Option Ring) (bl bl' : Map Blob) : Prop :=
  ∀ k, HoonMap.get bl' k = (HoonMap.get bl k).map (reB rg)

theorem mr_empty : MR rg (HoonMap.empty : Map Blob) HoonMap.empty := fun k => by
  simp only [HoonMap.get_empty, Option.map_none]

theorem mr_put {bl bl' : Map Blob} (h : MR rg bl bl') (k : Nat) (b : Blob) :
    MR rg (HoonMap.put bl k b) (HoonMap.put bl' k (reB rg b)) := fun k' => by
  rw [HoonMap.get_put, HoonMap.get_put]
  split
  · rfl
  · exact h k'

theorem mr_del {bl bl' : Map Blob} (h : MR rg bl bl') (k : Nat) :
    MR rg (HoonMap.del bl k) (HoonMap.del bl' k) := fun k' => by
  rw [HoonMap.get_del, HoonMap.get_del]
  split
  · rfl
  · exact h k'

/-- **Uniform rings**: a map that is its own re-ringing by `rg` has, in every block, the ring
`rg` gives at every call (`RingUniform`'s body). -/
theorem mr_self_iff {bl : Map Blob} : MR rg bl bl ↔
    ∀ k b, HoonMap.get bl k = some b → (∀ p ∈ b.body, OpRing rg p) ∧ FinRing rg b.fin := by
  constructor
  · intro h k b hb
    have := h k
    rw [hb, Option.map_some, Option.some.injEq] at this
    exact (reB_fix_iff b).1 this.symm
  · intro h k
    cases hb : HoonMap.get bl k with
    | none => rfl
    | some b => rw [Option.map_some, (reB_fix_iff b).2 (h k b hb)]

/-- On a uniform map, two blocks with the same re-ringing are equal. -/
theorem mr_inj {rg0 : Bell → Option Ring} {bl : Map Blob} (hu : MR rg0 bl bl) {k1 k2 : Nat} {b1 b2 : Blob}
    (h1 : HoonMap.get bl k1 = some b1) (h2 : HoonMap.get bl k2 = some b2) (e : reB rg b1 = reB rg b2) :
    b1 = b2 := by
  have e1 := hu k1
  have e2 := hu k2
  rw [h1, Option.map_some, Option.some.injEq] at e1
  rw [h2, Option.map_some, Option.some.injEq] at e2
  rw [e1, e2, ← reB_erase b1, ← reB_erase b2, ← eraseB_re (rg := rg) b1, ← eraseB_re (rg := rg) b2, e]

/-- **The key order of a map is a function of its key set** (the treaps of the pill). -/
def KeysCongr (Map : Type → Type) [HoonMap Map] [MapKeys Map] : Prop :=
  ∀ (ν ν' : Type) (a : Map ν) (b : Map ν'), (∀ k, (HoonMap.get a k).isSome = (HoonMap.get b k).isSome) →
    MapKeys.keys a = MapKeys.keys b

theorem mr_keys [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') :
    MapKeys.keys bl' = MapKeys.keys bl :=
  KC _ _ bl' bl fun k => by rw [h k, Option.isSome_map]

/-! ## Two folds, related step by step -/

/-- A `foldlM` in `Option` carries a relation of the two accumulators that each step carries. -/
theorem foldlM_rel {α α' β : Type} (R : α → α' → Prop) (G : α → β → Option α) (G' : α' → β → Option α')
    (hstep : ∀ o a a' a1, R a a' → G a o = some a1 → ∃ a1', G' a' o = some a1' ∧ R a1 a1') :
    ∀ (ks : List β) (a : α) (a' : α') (r : α), R a a' → ks.foldlM G a = some r →
      ∃ r', ks.foldlM G' a' = some r' ∧ R r r'
  | [], a, a', r, ha, hr => by
    cases hr
    exact ⟨a', rfl, ha⟩
  | o :: ks, a, a', r, ha, hr => by
    rw [List.foldlM_cons] at hr ⊢
    cases h1 : G a o with
    | none => rw [h1] at hr; simp at hr
    | some a1 =>
      rw [h1] at hr
      obtain ⟨a1', h1', ha1⟩ := hstep o a a' a1 ha h1
      rw [h1']
      exact foldlM_rel R G G' hstep ks a1 a1' r ha1 hr

theorem foldl_bind_none {α β : Type} (G : β → α → Option α) :
    ∀ ks : List β, ks.foldl (fun acc o => acc.bind (G o)) none = none
  | [] => rfl
  | _ :: ks => by rw [List.foldl_cons]; exact foldl_bind_none G ks

/-- The same for a `foldl` whose accumulator is an `Option` that every step binds (the
`+rep:by` of `+remove-useless-branching` and `+remove-empty-middle`). -/
theorem foldl_bind_rel {α α' β : Type} (R : α → α' → Prop) (G : β → α → Option α) (G' : β → α' → Option α')
    (hstep : ∀ o a a' a1, R a a' → G o a = some a1 → ∃ a1', G' o a' = some a1' ∧ R a1 a1') :
    ∀ (ks : List β) (a : α) (a' : α') (r : α), R a a' →
      ks.foldl (fun acc o => acc.bind (G o)) (some a) = some r →
      ∃ r', ks.foldl (fun acc o => acc.bind (G' o)) (some a') = some r' ∧ R r r'
  | [], a, a', r, ha, hr => by
    cases hr
    exact ⟨a', rfl, ha⟩
  | o :: ks, a, a', r, ha, hr => by
    rw [List.foldl_cons, Option.bind_some] at hr ⊢
    cases h1 : G o a with
    | none => rw [h1, foldl_bind_none] at hr; cases hr
    | some a1 =>
      rw [h1] at hr
      obtain ⟨a1', h1', ha1⟩ := hstep o a a' a1 ha h1
      rw [h1']
      exact foldl_bind_rel R G G' hstep ks a1 a1' r ha1 hr

/-! ## `+bb-topo` and `+rev-cfg`: equal -/

theorem dfs_re {bl bl' : Map Blob} (h : MR rg bl bl') : ∀ (n o : Nat) (acc : List Nat × List Nat),
    dfs bl' n o acc = dfs bl n o acc
  | 0, _, _ => rfl
  | n + 1, o, (out, saw) => by
    have ih : (fun (acc : List Nat × List Nat) (j : Jmp) => if j.there ∈ acc.2 then some acc else dfs bl' n j.there acc) =
        fun acc j => if j.there ∈ acc.2 then some acc else dfs bl n j.there acc := by
      funext acc j; rw [dfs_re h n]
    simp only [dfs, h o, ih]
    cases HoonMap.get bl o with
    | none => rfl
    | some b => simp only [Option.map_some, Option.bind_some, reB_fin, getJmps_reT]

theorem bbTopo_re {bl bl' : Map Blob} (h : MR rg bl bl') (fuel : Nat) : bbTopo fuel bl' = bbTopo fuel bl := by
  simp only [bbTopo, dfs_re h]

theorem revCfg_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (topo : List Nat) :
    revCfg bl' topo = revCfg bl topo := by
  have e : revStep bl' topo = revStep bl topo := by
    funext acc o
    simp only [revStep, h o]
    cases HoonMap.get bl o with
    | none => rfl
    | some b => simp only [Option.map_some, reB_fin, getJmps_reT]
  simp only [revCfg, mr_keys KC h, e]

/-! ## `+remove-hops` -/

theorem hopSeg_re : ∀ (as : List (Option Nat)) (ps : List Nat) (ops : List Pole),
    hopSeg as ps (ops.map (reP rg)) = (hopSeg as ps ops).map (List.map (reP rg))
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, p :: ps, ops => by
    simp only [hopSeg]
    rw [← hopSeg_re as ps]
    cases a <;> rfl

theorem hopDone_re (bnew : Blob) (segs : List (List Pole)) :
    hopDone (reB rg bnew) (segs.map (List.map (reP rg))) = reB rg (hopDone bnew segs) := by
  simp only [hopDone, reB, List.map_append, List.map_flatten, List.map_reverse]

theorem hopChain_re {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) :
    ∀ (n o : Nat) (bnew : Blob) (segs : List (List Pole)) (saw : List Nat),
      hopChain bl' rev n o (reB rg bnew) (segs.map (List.map (reP rg))) saw =
        (hopChain bl rev n o bnew segs saw).map fun r => (reB rg r.1, r.2)
  | 0, _, _, _, _ => rfl
  | n + 1, o, bnew, segs, saw => by
    rcases hop_or bnew.fin with ⟨t, ht⟩ | hn
    · obtain ⟨par, body, fin⟩ := bnew
      subst ht
      simp only [hopChain, reB, reT_hop, h t.there]
      split
      · rfl
      · split
        · rw [Option.map_some]
          exact congrArg (fun x => some (x, saw)) (hopDone_re (rg := rg) ⟨par, body, Termin.hop t⟩ segs)
        · cases HoonMap.get bl t.there with
          | none => rfl
          | some b1 =>
            simp only [Option.map_some, Option.bind_some, reB_par, reB_body, hopSeg_re]
            cases hopSeg t.args b1.par b1.body with
            | none => rfl
            | some seg =>
              simp only [Option.map_some, Option.bind_some]
              exact hopChain_re h rev n t.there ⟨par, body, b1.fin⟩ (seg :: segs) (t.there :: saw)
    · have e1 : hopChain bl rev (n + 1) o bnew segs saw = some (hopDone bnew segs, saw) := by
        obtain ⟨par, body, fin⟩ := bnew
        cases fin <;> first | rfl | exact absurd rfl (hn _)
      have hn' : ∀ j, (reB rg bnew).fin ≠ Termin.hop j := fun j e => hn j (reT_eq_hop.1 e)
      have e2 : hopChain bl' rev (n + 1) o (reB rg bnew) (segs.map (List.map (reP rg))) saw =
          some (hopDone (reB rg bnew) (segs.map (List.map (reP rg))), saw) := by
        generalize reB rg bnew = b2 at hn' ⊢
        obtain ⟨par, body, fin⟩ := b2
        cases fin <;> first | rfl | exact absurd rfl (hn' _)
      rw [e1, e2, Option.map_some, hopDone_re]

theorem hopsStep_re {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) (fuel : Nat)
    {acc acc' r : Map Blob × List Nat} (ha : MR rg acc.1 acc'.1) (hs : acc'.2 = acc.2) (o : Nat)
    (hr : hopsStep fuel bl rev acc o = some r) :
    ∃ r', hopsStep fuel bl' rev acc' o = some r' ∧ MR rg r.1 r'.1 ∧ r'.2 = r.2 := by
  unfold hopsStep at hr ⊢
  rw [hs]
  split at hr
  · cases hr
    rw [if_pos (by assumption)]
    exact ⟨acc', rfl, ha, hs⟩
  · rw [if_neg (by assumption), h o]
    obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hr
    have := hopChain_re h rev fuel o b [] acc.2
    rw [hc, List.map_nil, Option.map_some] at this
    rw [hb, Option.map_some, Option.bind_some, this, Option.map_some]
    exact ⟨_, rfl, mr_put ha o c.1, rfl⟩

/-- **`+remove-hops` commutes with re-ringing.** -/
theorem removeHops_re {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) (fuel : Nat) (topo : List Nat)
    {r : Bool × Map Blob} (hr : removeHops fuel bl rev topo = some r) :
    ∃ bl2, removeHops fuel bl' rev topo = some (r.1, bl2) ∧ MR rg r.2 bl2 := by
  unfold removeHops at hr ⊢
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨a', ha', hm, hs⟩ := foldlM_rel (fun (x x' : Map Blob × List Nat) => MR rg x.1 x'.1 ∧ x'.2 = x.2) _ _
    (fun o x x' x1 hx h1 => hopsStep_re h rev fuel hx.1 hx.2 o h1) topo _ (HoonMap.empty, []) a
    ⟨mr_empty (rg := rg), rfl⟩ ha
  rw [ha', Option.map_some, hs]
  exact ⟨a'.1, rfl, hm⟩

/-! ## `+remove-dead-code` -/

theorem deadBody_re : ∀ (l nb : List Pole) (saw : List Nat),
    deadBody (l.map (reP rg)) (nb.map (reP rg)) saw =
      ((deadBody l nb saw).1.map (reP rg), (deadBody l nb saw).2)
  | [], _, _ => rfl
  | op :: rest, nb, saw => by
    simp only [List.map_cons, deadBody, safeAssign_reP, poleRegs_reP]
    cases safeAssign op with
    | none => exact deadBody_re rest (op :: nb) _
    | some d =>
      simp only
      split
      · exact deadBody_re rest (op :: nb) _
      · exact deadBody_re rest nb saw

theorem deadStep_re {bl bl' : Map Blob} (h : MR rg bl bl') (o : Nat) (acc acc' a1 : Map Blob × List Nat)
    (ha : MR rg acc.1 acc'.1 ∧ acc'.2 = acc.2)
    (h1 : ((HoonMap.get bl o).map fun b =>
      let r := deadBody b.body.reverse [] (finRegs b.fin ++ acc.2)
      (HoonMap.put acc.1 o { b with body := r.1 }, r.2)) = some a1) :
    ∃ a1', ((HoonMap.get bl' o).map fun b =>
      let r := deadBody b.body.reverse [] (finRegs b.fin ++ acc'.2)
      (HoonMap.put acc'.1 o { b with body := r.1 }, r.2)) = some a1' ∧ MR rg a1.1 a1'.1 ∧ a1'.2 = a1.2 := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h1
  have e := deadBody_re (rg := rg) b.body.reverse [] (finRegs b.fin ++ acc.2)
  rw [List.map_nil, List.map_reverse] at e
  rw [h o, hb, Option.map_some, Option.map_some]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [reB_body, reB_fin, reB_par, finRegs_reT, ha.2, e]
    exact mr_put ha.1 o _
  · simp only [reB_body, reB_fin, finRegs_reT, ha.2, e]

/-- **`+remove-dead-code` commutes with re-ringing.** -/
theorem removeDeadCode_re {bl bl' : Map Blob} (h : MR rg bl bl') (revTopo : List Nat) {r : Map Blob}
    (hr : removeDeadCode bl revTopo = some r) :
    ∃ r', removeDeadCode bl' revTopo = some r' ∧ MR rg r r' := by
  unfold removeDeadCode at hr ⊢
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨a', ha', hm, -⟩ := foldlM_rel (fun (x x' : Map Blob × List Nat) => MR rg x.1 x'.1 ∧ x'.2 = x.2) _ _
    (deadStep_re h) revTopo _ (HoonMap.empty, []) a ⟨mr_empty (rg := rg), rfl⟩ ha
  rw [ha', Option.map_some]
  exact ⟨a'.1, rfl, hm⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.MR
#check @Formalization.SkaModel.Opt.mr_self_iff
#check @Formalization.SkaModel.Opt.mr_inj
#check @Formalization.SkaModel.Opt.bbTopo_re
#check @Formalization.SkaModel.Opt.revCfg_re
#check @Formalization.SkaModel.Opt.removeHops_re
#check @Formalization.SkaModel.Opt.removeDeadCode_re
