import lemmas.Glue.EntryPoisCtx

/-!
# Steps of the run on a static poison annotation (track H11, 2026-12-09)

`PoisCtx bl Rq ctx gd` (`Glue/EntryPoisCtx.lean`) is the backward run invariant of the hinted run (track H10
7.1): a requirement `Rq` at the pending entries (the facts of the enclosing `+fork` branches), the local
conditions `PoisBlk` at every block.  Here are its steps, on a lookup `bl` (the view `renView` of the
state's blocks: `renView_put`), each a lemma on `PoisCtx` of the updated lookup (`SccLoop.upd`):

* **`poisCtx_upd`**: one block put at `n` with facts `Fn` and guards `Gn`; the blocks that do not jump to `n`
  are framed (`PoisBlk.upd_away`), those that do are the caller's (`hin`); `poisCtx_upd_same` when the
  interface of `n` (parameters, facts at most the old, guards at least the old) is kept, `poisCtx_emit` at a
  label no block jumps to (`+emit`).
* Blocks with no guards (`noG`, the blocks emitted at the front of the backward run): **`poisBlk_noG`**
  (jumps with no arguments: the targets' facts follow from the block's), **`poisBlk_brn`** (the `%brn` of
  `+fork`: its targets, the branch entries, required their side's fact `(rCond, side)`),
  **`poisBlk_hop0`** (a hop with no arguments and guards: the target has at most its facts and at least its
  guards; `+kerf`, `+sect`'s `o0b`/`o1b`, the hop `+insert-hop` leaves).
* **`poisBlk_addOps`**: ops put in front of a body (`+add-ops` into a lazy block) keep the block's conditions
  when they neither read, move nor write a guarded register and write no register its facts or its guards'
  facts tell.
* **`poisCtx_insertHop`**: `+insert-hop` (the body of `a` moved to the fresh `o2`, `a` hopping to `o1`): `o2`
  takes `a`'s facts and guards; the blocks that jump to `o2` (the join of `+fork-need`) are the caller's.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path
open SccLoop (upd upd_same upd_ne)

/-- No guards. -/
def noG : Nat → Nat → Bool → Prop := fun _ _ _ => False

theorem FactLe.trans {F G H : BrFacts} (h1 : FactLe F G) (h2 : FactLe G H) : FactLe F H :=
  fun t v e => h2 t v (h1 t v e)

/-- **A block whose jumps avoid `n`** keeps its conditions when `n` is updated. -/
theorem PoisBlk.upd_away {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {b : Blob} (h : PoisBlk bl ctx gd F G b) {n : Nat}
    {x : Option Blob} {Fn : BrFacts} {Gn : Nat → Nat → Bool → Prop}
    (hn : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ n) :
    PoisBlk (upd bl n x) (upd ctx n Fn) (upd gd n Gn) F G b :=
  h.mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt => by
    have jn := hn j bo hj
    rw [upd_ne _ _ jn] at hbt
    exact ⟨⟨bt, hbt, rfl⟩, by rw [upd_ne _ _ jn]; exact fun _ _ e => e,
      by rw [upd_ne _ _ jn]; exact fun _ _ _ e _ => e⟩

/-- **One block updated.**  The block `b` at `n` with facts `Fn` and guards `Gn` meets its conditions in the
new lookup; every other block that jumps to `n` meets its own (`hin`); the others are framed. -/
theorem poisCtx_upd {bl : Nat → Option Blob} {Rq Rq' : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {n : Nat} {b : Blob} {Fn : BrFacts}
    {Gn : Nat → Nat → Bool → Prop}
    (hb : PoisBlk (upd bl n (some b)) (upd ctx n Fn) (upd gd n Gn) Fn Gn b)
    (hin : ∀ o b', o ≠ n → bl o = some b' → (∃ j bo, (j, bo) ∈ edgeOuts b'.fin ∧ j.there = n) →
      PoisBlk (upd bl n (some b)) (upd ctx n Fn) (upd gd n Gn) (ctx o) (gd o) b')
    (hRq : ∀ o F, Rq' o = some F → FactLe (upd ctx n Fn o) F) :
    PoisCtx (upd bl n (some b)) Rq' (upd ctx n Fn) (upd gd n Gn) := by
  refine ⟨hRq, fun o b' hb' => ?_⟩
  by_cases on : o = n
  · subst on
    rw [upd_same] at hb'; cases hb'
    rw [upd_same, upd_same]; exact hb
  · rw [upd_ne _ _ on] at hb'
    rw [upd_ne _ _ on, upd_ne _ _ on]
    by_cases hj : ∃ j bo, (j, bo) ∈ edgeOuts b'.fin ∧ j.there = n
    · exact hin o b' on hb' hj
    · exact (h.blk o b' hb').upd_away fun j bo hj' e => hj ⟨j, bo, hj', e⟩

/-- The requirement after an update: `n` required `R` (at least its new facts), the rest as before. -/
theorem PoisCtx.start_upd {bl : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {n : Nat} {Fn : BrFacts}
    {R : Option BrFacts} (hR : ∀ F, R = some F → FactLe Fn F) :
    ∀ o F, upd Rq n R o = some F → FactLe (upd ctx n Fn o) F := fun o F e => by
  by_cases on : o = n
  · subst on; rw [upd_same] at e; rw [upd_same]; exact hR F e
  · rw [upd_ne _ _ on] at e; rw [upd_ne _ _ on]; exact h.start o F e

/-- **The interface of `n` kept** (same parameters, facts at most the old, guards at least the old): the blocks
that jump to `n` are framed too. -/
theorem poisCtx_upd_same {bl : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {n : Nat} {b0 b : Blob} {Fn : BrFacts}
    {Gn : Nat → Nat → Bool → Prop} (h0 : bl n = some b0) (hp : b0.par = b.par) (hF : FactLe Fn (ctx n))
    (hG : ∀ x t v, gd n x t v → Gn x t v)
    (hb : PoisBlk (upd bl n (some b)) (upd ctx n Fn) (upd gd n Gn) Fn Gn b) :
    PoisCtx (upd bl n (some b)) Rq (upd ctx n Fn) (upd gd n Gn) := by
  refine poisCtx_upd h hb (fun o b' on hb' _ => ?_) fun o F e => ?_
  · refine (h.blk o b' hb').mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt => ?_
    by_cases jn : j.there = n
    · rw [jn, upd_same] at hbt ⊢; cases hbt; rw [upd_same]
      exact ⟨⟨b0, h0, hp⟩, hF, fun x t v e _ => hG x t v e⟩
    · rw [upd_ne _ _ jn] at hbt ⊢; rw [upd_ne _ _ jn]
      exact ⟨⟨bt, hbt, rfl⟩, fun _ _ e => e, fun _ _ _ e _ => e⟩
  · by_cases on : o = n
    · subst on; rw [upd_same]; exact hF.trans (h.start o F e)
    · rw [upd_ne _ _ on]; exact h.start o F e

/-- **`+emit`**: a block put at a label no block jumps to, its own jumps elsewhere; the new label is required
`R` (at least its facts). -/
theorem poisCtx_emit {bl : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {n : Nat} {b : Blob} {Fn : BrFacts}
    {Gn : Nat → Nat → Bool → Prop} {R : Option BrFacts}
    (hfresh : ∀ o b', bl o = some b' → ∀ j bo, (j, bo) ∈ edgeOuts b'.fin → j.there ≠ n)
    (hself : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ n) (hb : PoisBlk bl ctx gd Fn Gn b)
    (hR : ∀ F, R = some F → FactLe Fn F) :
    PoisCtx (upd bl n (some b)) (upd Rq n R) (upd ctx n Fn) (upd gd n Gn) :=
  poisCtx_upd h (hb.upd_away hself)
    (fun o b' _ hb' ⟨j, bo, hj, e⟩ => absurd e (hfresh o b' hb' j bo hj)) (h.start_upd hR)

/-! ## Blocks with no guards -/

/-- **A block with no guards whose jumps pass no arguments**: the facts of each target the edge allows follow
from the block's (after its body, with the edge's fact), and are not of the target's parameters. -/
theorem poisBlk_noG {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {b : Blob} (hargs : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.args = [])
    (hctx : ∀ j bo bt t v, (j, bo) ∈ edgeOuts b.fin → Consistent (factAt b.body b.body.length F) bo →
      bl j.there = some bt → ctx j.there t = some v →
      t ∉ bt.par ∧ addFact (factAt b.body b.body.length F) bo t = some v) :
    PoisBlk bl ctx gd F noG b where
  body := fun _ _ _ _ _ _ _ _ _ hg => False.elim hg
  fin := fun _ _ _ _ _ _ hg => False.elim hg
  edgeCtx := fun j bo bt t v hj hcon hbt hct => by
    obtain ⟨hp, he⟩ := hctx j bo bt t v hj hcon hbt hct
    exact ⟨Or.inl ⟨hp, he⟩, fun hm => absurd hm hp⟩
  edgeNone := fun j bo bt x hj _ _ hx => by
    rw [hargs j bo hj] at hx; simp at hx
  edgeGuard := fun _ _ _ _ _ _ _ _ hg => False.elim hg

theorem factAt_nil (F : BrFacts) : factAt ([] : List Pole) 0 F = F := funext (factAt_zero [] F)

/-- **The `%brn` of `+fork`** (`sixNextForkC`): no body, no guards; each branch entry (no parameters) has at most
the block's facts with its side's fact (its requirement, `Rq`). -/
theorem poisBlk_brn {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {s y nu : Nat}
    (hy : ∀ bt, bl y = some bt → bt.par = []) (hn : ∀ bt, bl nu = some bt → bt.par = [])
    (hcy : FactLe (ctx y) (addFact F (some (s, true)))) (hcn : FactLe (ctx nu) (addFact F (some (s, false)))) :
    PoisBlk bl ctx gd F noG ⟨[], [], Termin.brn s (Comp.jmp0 y) (Comp.jmp0 nu)⟩ := by
  refine poisBlk_noG (fun j bo hj => ?_) fun j bo bt t v hj _ hbt hct => ?_
  · simp only [edgeOuts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  · simp only [edgeOuts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    simp only [List.length_nil, factAt_nil]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rw [hy bt hbt]; exact List.not_mem_nil, hcy t v hct⟩
    · exact ⟨by rw [hn bt hbt]; exact List.not_mem_nil, hcn t v hct⟩

/-- **A hop with no arguments and no body**, facts `F` and guards `G`: the target (no parameters) has at most
`F` and at least `G`. -/
theorem poisBlk_hop0 {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {par : List Nat} {m : Nat}
    (hm : ∀ bt, bl m = some bt → bt.par = []) (hc : FactLe (ctx m) F) (hg : ∀ q t v, G q t v → gd m q t v) :
    PoisBlk bl ctx gd F G ⟨par, [], Termin.hop (Comp.jmp0 m)⟩ where
  body := fun i p r q t v hp => by simp at hp
  fin := fun r q t v hr => by simp [finReads] at hr
  edgeCtx := fun j bo bt t v hj hcon hbt hct => by
    simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp only [List.length_nil, factAt_nil, addFact]
    rw [hm bt hbt]
    exact ⟨Or.inl ⟨List.not_mem_nil, hc t v hct⟩, fun h => absurd h List.not_mem_nil⟩
  edgeNone := fun j bo bt x hj _ hbt hx => by
    simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp [Comp.jmp0] at hx
  edgeGuard := fun j bo bt q t v x hj hgq hne hcon hbt hx => by
    simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hj
    obtain ⟨rfl, rfl⟩ := hj
    have hx' : x = q := by
      rcases hx with ⟨-, h⟩ | ⟨r, h, -⟩
      · exact h
      · simp [Comp.jmp0] at h
    subst hx'
    refine ⟨t, v, hg x t v hgq, ?_⟩
    simp only [List.length_nil, factAt_nil, addFact]
    rw [hm bt hbt]
    exact ⟨Or.inl ⟨List.not_mem_nil, by simp⟩, fun h => absurd h List.not_mem_nil⟩

/-! ## Ops in front of a body (`+add-ops`) -/

theorem noWriteBefore_append {ops body : List Pole} {s : Nat} (hs : ∀ p ∈ ops, aliasDst p ≠ some s) (i : Nat) :
    NoWriteBefore (ops ++ body) (ops.length + i) s ↔ NoWriteBefore body i s := by
  constructor
  · intro h l hl q hq
    exact h (ops.length + l) (Nat.add_lt_add_left hl _) q (by rw [List.getElem?_append_right (by omega)]; simpa using hq)
  · intro h l hl q hq
    by_cases hlo : l < ops.length
    · rw [List.getElem?_append_left hlo] at hq
      exact hs q (List.mem_of_getElem? hq)
    · rw [List.getElem?_append_right (by omega)] at hq
      exact h (l - ops.length) (by omega) q hq

/-- The facts after ops that write none of their registers, then a body: those after the body. -/
theorem factAt_append {ops body : List Pole} {F : BrFacts}
    (hw : ∀ p ∈ ops, ∀ d, aliasDst p = some d → F d = Option.none) :
    factAt (ops ++ body) (ops ++ body).length F = factAt body body.length F := funext fun t => by
  cases hF : F t with
  | none =>
    unfold factAt; rw [hF]; split <;> split <;> rfl
  | some v =>
    have hs : ∀ p ∈ ops, aliasDst p ≠ some t := fun p hp e => by rw [hw p hp t e] at hF; cases hF
    unfold factAt
    rw [List.length_append]
    by_cases hb : NoWriteBefore body body.length t
    · rw [if_pos hb, if_pos ((noWriteBefore_append hs body.length).mpr hb)]
    · rw [if_neg hb, if_neg (fun h => hb ((noWriteBefore_append hs body.length).mp h))]

theorem poisAt_append_left {ops body : List Pole} {P : Nat → Prop} :
    ∀ k, k ≤ ops.length → ∀ r, (poisAt (ops ++ body) P k r ↔ poisAt ops P k r)
  | 0, _, r => Iff.rfl
  | k + 1, hk, r => by
    have hk' : k < ops.length := hk
    simp only [poisAt, List.getElem?_append_left hk']
    split
    · split
      · exact exists_congr fun s => and_congr_right fun _ => poisAt_append_left k (Nat.le_of_lt hk') s
      · exact poisAt_append_left k (Nat.le_of_lt hk') r
    · exact poisAt_append_left k (Nat.le_of_lt hk') r

theorem poisAt_append_right {ops body : List Pole} {P : Nat → Prop} :
    ∀ i r, (poisAt (ops ++ body) P (ops.length + i) r ↔ poisAt body (poisAt ops P ops.length) i r)
  | 0, r => by
    show poisAt (ops ++ body) P ops.length r ↔ poisAt ops P ops.length r
    exact poisAt_append_left ops.length (Nat.le_refl _) r
  | i + 1, r => by
    have e : (ops ++ body)[ops.length + i]? = body[i]? := by
      rw [List.getElem?_append_right (by omega)]; simp
    rw [show ops.length + (i + 1) = (ops.length + i) + 1 from rfl]
    simp only [poisAt, e]
    split
    · split
      · exact exists_congr fun s => and_congr_right fun _ => poisAt_append_right i s
      · exact poisAt_append_right i r
    · exact poisAt_append_right i r

/-- Ops that neither move nor write `q`: after them only `q` holds what `q` held. -/
theorem poisAt_untouched {ops : List Pole} {q : Nat} (hq : ∀ p ∈ ops, aliasDst p ≠ some q ∧ movSrc p ≠ some q) :
    ∀ k r, (poisAt ops (· = q) k r ↔ r = q)
  | 0, r => Iff.rfl
  | k + 1, r => by
    simp only [poisAt]
    split
    · rename_i p hp
      have hm := hq p (List.mem_of_getElem? hp)
      split
      · rename_i ha
        refine ⟨fun ⟨s, hs, h⟩ => ?_, fun e => ?_⟩
        · rw [(poisAt_untouched hq k s).mp h] at hs; exact absurd hs hm.2
        · subst e; exact absurd ha hm.1
      · exact poisAt_untouched hq k r
    · exact poisAt_untouched hq k r

theorem poisAt_ops {ops body : List Pole} {q : Nat} (hq : ∀ p ∈ ops, aliasDst p ≠ some q ∧ movSrc p ≠ some q)
    (i r : Nat) : poisAt (ops ++ body) (· = q) (ops.length + i) r ↔ poisAt body (· = q) i r := by
  have e : poisAt ops (· = q) ops.length = (· = q) := funext fun r => propext (poisAt_untouched hq _ r)
  rw [poisAt_append_right, e]

/-- **`+add-ops`**: ops in front of the body keep a block's conditions when they neither read, move nor write
a guarded register, and write no register that its facts or its guards' facts tell. -/
theorem poisBlk_addOps {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {par : List Nat} {body ops : List Pole} {fin : Termin}
    (h : PoisBlk bl ctx gd F G ⟨par, body, fin⟩)
    (hq : ∀ q t v, G q t v → ∀ p ∈ ops, aliasDst p ≠ some q ∧ movSrc p ≠ some q ∧ q ∉ poleReads (A 1) p)
    (hw : ∀ p ∈ ops, ∀ d, aliasDst p = some d → F d = Option.none ∧ ∀ q t v, G q t v → t ≠ d) :
    PoisBlk bl ctx gd F G ⟨par, ops ++ body, fin⟩ := by
  have hq' : ∀ q t v, G q t v → ∀ p ∈ ops, aliasDst p ≠ some q ∧ movSrc p ≠ some q :=
    fun q t v hg p hp => ⟨(hq q t v hg p hp).1, (hq q t v hg p hp).2.1⟩
  have fA : factAt (ops ++ body) (ops ++ body).length F = factAt body body.length F :=
    factAt_append fun p hp d e => (hw p hp d e).1
  have fG : ∀ q t v, G q t v →
      factAt (ops ++ body) (ops ++ body).length (addFact F (some (t, v))) =
        factAt body body.length (addFact F (some (t, v))) := fun q t v hg =>
    factAt_append fun p hp d e => by
      obtain ⟨h1, h2⟩ := hw p hp d e
      simp only [addFact]; rw [if_neg (fun e' => h2 q t v hg e'.symm), h1]
  have pE : ∀ q t v, G q t v → ∀ r,
      poisAt (ops ++ body) (· = q) (ops ++ body).length r ↔ poisAt body (· = q) body.length r :=
    fun q t v hg r => by rw [List.length_append]; exact poisAt_ops (hq' q t v hg) _ r
  refine ⟨fun i p r q t v hp hr hpo hg => ?_, fun r q t v hr hpo hg => ?_, fun j bo bt t v hj hcon hbt hct => ?_,
    fun j bo bt x hj hcon hbt hx => ?_, fun j bo bt q t v x hj hg hne hcon hbt hx => ?_⟩
  · simp only at hp hpo
    by_cases hi : i < ops.length
    · rw [List.getElem?_append_left hi] at hp
      have hm := hq q t v hg p (List.mem_of_getElem? hp)
      rw [(poisAt_append_left i (Nat.le_of_lt hi) r).trans (poisAt_untouched (hq' q t v hg) i r)] at hpo
      subst hpo; exact absurd hr hm.2.2
    · obtain ⟨k, rfl⟩ : ∃ k, i = ops.length + k := ⟨i - ops.length, by omega⟩
      rw [List.getElem?_append_right (by omega)] at hp
      simp only [Nat.add_sub_cancel_left] at hp
      exact h.body k p r q t v hp hr ((poisAt_ops (hq' q t v hg) k r).mp hpo) hg
  · exact h.fin r q t v hr ((pE q t v hg r).mp hpo) hg
  · simp only at hcon ⊢; rw [fA] at hcon ⊢; exact h.edgeCtx j bo bt t v hj hcon hbt hct
  · simp only at hcon ⊢; rw [fA] at hcon ⊢; exact h.edgeNone j bo bt x hj hcon hbt hx
  · simp only at hcon hx ⊢; rw [fG q t v hg] at hcon ⊢
    have hx' : (x ∉ bt.par ∧ poisAt body (· = q) body.length x) ∨
        ∃ r, (x, some r) ∈ bt.par.zip j.args ∧ poisAt body (· = q) body.length r := by
      rcases hx with ⟨h1, h2⟩ | ⟨r, h1, h2⟩
      · exact Or.inl ⟨h1, (pE q t v hg x).mp h2⟩
      · exact Or.inr ⟨r, h1, (pE q t v hg r).mp h2⟩
    exact h.edgeGuard j bo bt q t v x hj hg hne hcon hbt hx'

/-! ## `+insert-hop` -/

/-- **`+insert-hop`** (`a -> o1 ... o2 -> rest`): the body and end of `a` (no parameters) move to `o2`, which
takes `a`'s facts and guards and is not required; `a` hops to `o1` (no parameters, at most `a`'s facts, at
least its guards).  The blocks that jump to `o2` (the join of `+fork-need`, emitted before `o2`) are the
caller's (`hin`); the others are framed (`a` keeps its interface). -/
theorem poisCtx_insertHop {bl : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {a o1 o2 : Nat} {body : List Pole}
    {fin : Termin} {b1 : Blob} (ha : bl a = some ⟨[], body, fin⟩) (h2a : o2 ≠ a) (h1a : o1 ≠ a) (h12 : o1 ≠ o2)
    (hA : ∀ j bo, (j, bo) ∈ edgeOuts fin → j.there ≠ o2)
    (hb1 : bl o1 = some b1) (hp1 : b1.par = []) (hc1 : FactLe (ctx o1) (ctx a))
    (hg1 : ∀ q t v, gd a q t v → gd o1 q t v)
    (hin : ∀ o b', o ≠ a → o ≠ o2 → bl o = some b' → (∃ j bo, (j, bo) ∈ edgeOuts b'.fin ∧ j.there = o2) →
      PoisBlk (upd (upd bl o2 (some ⟨[], body, fin⟩)) a (some ⟨[], [], Termin.hop (Comp.jmp0 o1)⟩))
        (upd ctx o2 (ctx a)) (upd gd o2 (gd a)) (ctx o) (gd o) b') :
    PoisCtx (upd (upd bl o2 (some ⟨[], body, fin⟩)) a (some ⟨[], [], Termin.hop (Comp.jmp0 o1)⟩))
      (upd Rq o2 Option.none) (upd ctx o2 (ctx a)) (upd gd o2 (gd a)) := by
  -- a target other than `o2`: the same parameters, facts and guards
  have T : ∀ k bt, k ≠ o2 →
      upd (upd bl o2 (some ⟨[], body, fin⟩)) a (some ⟨[], [], Termin.hop (Comp.jmp0 o1)⟩) k = some bt →
      (∃ bt0, bl k = some bt0 ∧ bt0.par = bt.par) ∧ FactLe (upd ctx o2 (ctx a) k) (ctx k) ∧
        ∀ x t v, gd k x t v → upd gd o2 (gd a) k x t v := fun k bt k2 hk => by
    rw [upd_ne _ _ k2, upd_ne _ _ k2]
    refine ⟨?_, fun _ _ e => e, fun _ _ _ e => e⟩
    by_cases ka : k = a
    · subst ka; rw [upd_same] at hk; cases hk; exact ⟨_, ha, rfl⟩
    · rw [upd_ne _ _ ka, upd_ne _ _ k2] at hk; exact ⟨bt, hk, rfl⟩
  refine ⟨fun o F e => ?_, fun o b' hb' => ?_⟩
  · by_cases o2' : o = o2
    · subst o2'; rw [upd_same] at e; cases e
    · rw [upd_ne _ _ o2'] at e; rw [upd_ne _ _ o2']; exact h.start o F e
  by_cases oa : o = a
  · subst oa
    rw [upd_same] at hb'; cases hb'
    rw [upd_ne _ _ h2a.symm, upd_ne _ _ h2a.symm]
    refine poisBlk_hop0 (fun bt hbt => ?_) ?_ ?_
    · rw [upd_ne _ _ h1a, upd_ne _ _ h12, hb1] at hbt; cases hbt; exact hp1
    · rw [upd_ne _ _ h12]; exact hc1
    · rw [upd_ne _ _ h12]; exact hg1
  rw [upd_ne _ _ oa] at hb'
  by_cases o2' : o = o2
  · subst o2'
    rw [upd_same] at hb'; cases hb'
    rw [upd_same, upd_same]
    exact (h.blk a _ ha).mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt =>
      (T _ bt (hA j bo hj) hbt).imp id (And.imp id fun c x t v e _ => c x t v e)
  rw [upd_ne _ _ o2'] at hb'
  rw [upd_ne _ _ o2', upd_ne _ _ o2']
  by_cases hj : ∃ j bo, (j, bo) ∈ edgeOuts b'.fin ∧ j.there = o2
  · exact hin o b' oa o2' hb' hj
  · exact (h.blk o b' hb').mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj' hbt =>
      (T _ bt (fun e => hj ⟨j, bo, hj', e⟩) hbt).imp id (And.imp id fun c x t v e _ => c x t v e)

/-! ## The view of a put -/

/-- The view of the blocks with one block put: the view updated there. -/
theorem renView_put {Map : Type → Type} [HoonMap Map] (bs : Map Blob) (f : Nat → Nat) (n : Nat) (b : Blob) :
    renView (HoonMap.put bs n b) f = upd (renView bs f) n (some (Comp.renBlob f b)) := funext fun k => by
  unfold renView
  rw [HoonMap.get_put]
  by_cases kn : k = n
  · rw [if_pos kn, kn, upd_same]; rfl
  · rw [if_neg kn, upd_ne _ _ kn]

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.noG
open Formalization SkaModel Glue in
#check @Glue.FactLe.trans
open Formalization SkaModel Glue in
#check @Glue.PoisBlk.upd_away
open Formalization SkaModel Glue in
#check @Glue.poisCtx_upd
open Formalization SkaModel Glue in
#check @Glue.PoisCtx.start_upd
open Formalization SkaModel Glue in
#check @Glue.poisCtx_upd_same
open Formalization SkaModel Glue in
#check @Glue.poisCtx_emit
open Formalization SkaModel Glue in
#check @Glue.poisBlk_noG
open Formalization SkaModel Glue in
#check @Glue.factAt_nil
open Formalization SkaModel Glue in
#check @Glue.poisBlk_brn
open Formalization SkaModel Glue in
#check @Glue.poisBlk_hop0
open Formalization SkaModel Glue in
#check @Glue.noWriteBefore_append
open Formalization SkaModel Glue in
#check @Glue.factAt_append
open Formalization SkaModel Glue in
#check @Glue.poisAt_append_left
open Formalization SkaModel Glue in
#check @Glue.poisAt_append_right
open Formalization SkaModel Glue in
#check @Glue.poisAt_untouched
open Formalization SkaModel Glue in
#check @Glue.poisAt_ops
open Formalization SkaModel Glue in
#check @Glue.poisBlk_addOps
open Formalization SkaModel Glue in
#check @Glue.poisCtx_insertHop
open Formalization SkaModel Glue in
#check @Glue.renView_put
