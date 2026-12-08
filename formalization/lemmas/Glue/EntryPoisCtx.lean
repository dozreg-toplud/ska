import lemmas.Glue.StraightRen
import lemmas.Ska.SccLoop

/-!
# The poison certificate from a static annotation (track H9, 2026-12-09)

`PoisAnn bl W` (`Glue/Entry.lean`) is a path-sensitive certificate: a set `W` of states at block entries
(the facts `F` the branches of a path told, the registers `P` that may hold `~`), closed under every edge
the facts allow.  Where `+sect` threads, the least one tells the two sides of a `%6` apart: the join's
parameter that the other end passes `~` is read only in the lazy blocks behind a re-test of the fork's flag
(`brz` of a proxy of it, read in the renamed view as the flag itself, or as a join parameter that carries
it).  Here that certificate follows from a STATIC annotation of the blocks, `PoisCtx bl ctx gd`:

* `ctx o`: facts that hold at EVERY entry of block `o` (the fork kids of a re-test learn its flag);
* `gd o q t v`: when `q` may hold `~` at the entry of `o`, the facts say `v` of `t` for one such `(t, v)`
  (the join parameter that the no end passes `~` has the guard "the flag is not `0`").

Its conditions are local, one block and one edge at a time: a read of a register that a guarded `q`
reaches (through `%mov`s) clashes with the block's facts; the facts of the target and the guards of every
register that `~` or a guarded register reaches follow from the source's facts (with the guard's fact) and
the edge's branch fact through the pass (`PassFactS`: `PassFact` where a parameter gets an argument).

* **Shape (track H11)**: `PoisCtx bl Rq ctx gd` is a REQUIREMENT `Rq : Nat → Option BrFacts` (`start`: a required
  block's facts are below its requirement; the entry with no facts is `rqAt o noF`) and the local conditions
  `PoisBlk` of every block; `PoisBlk.mono` is the frame of one block (more facts, fewer guards at its entry;
  targets with the same blocks, fewer facts, more guards), `PoisCtx.rq_mono` weakens the requirement.
* **`poisAnn_of_ctx`**: `PoisCtx bl Rq ctx gd → Rq 0 = some noF → PoisAnn bl (ctxW ctx gd)`, with `ctxW o F P`: `F` extends
  `ctx o`, and each register of `P` has a guard that `F` tells.
* **`poisCtx_ren`**: an injective renaming of the registers keeps a static annotation (renamed facts
  `renFacts`, guards `renGd`); with `RenF` (facts renamed), `passFactS_ren`, `poisAt_ren`.  The view of
  `PoisEnd` is the unproxied raw blocks renamed by `renReg sub 1` (injective), so a run invariant may be
  stated on the unproxied raw state.  `PoisBlk.ren` is one block renamed (track H11); `poisCtx_ren_on` a
  renaming on a part `D` closed under the jumps (`renOn`), the blocks outside that jump into `D` the caller's.
* **`PoisCtxRaw`** (the view unproxied, no input renaming) gives **`PoisCtxEnd`** (`poisCtxEnd_of_raw`),
  the static annotation of `PoisEnd`'s view (the state the top `+kerf` leaves, start block
  at `0`, renamed by the final pass's map with no chase); **`poisEnd_of_ctx`**: it gives `PoisEnd`.
  EXECUTED at `nm1` and the 792 nomms of `famA` / `famD` / `famE`
  (`checks/Glue/MonoLeavesPoisCtxCheck.lean`: candidates from the least certificate, conditions decided at
  every block of the view).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path

/-! ## Facts, ordered -/

/-- `F'` tells all that `F` tells. -/
def FactLe (F F' : BrFacts) : Prop := ∀ t v, F t = some v → F' t = some v

theorem factAt_mono {F F' : BrFacts} (h : FactLe F F') (body : List Pole) (i : Nat) :
    FactLe (factAt body i F) (factAt body i F') := fun t v e => by
  obtain ⟨hw, hf⟩ := factAt_some e
  unfold factAt; rw [if_pos hw]; exact h t v hf

theorem addFact_mono {F F' : BrFacts} (h : FactLe F F') (bo : Option (Nat × Bool)) :
    FactLe (addFact F bo) (addFact F' bo) := fun t v e => by
  cases bo with
  | none => exact h t v e
  | some sb =>
    obtain ⟨s, b⟩ := sb
    simp only [addFact] at e ⊢
    by_cases hts : t = s
    · rw [if_pos hts] at e ⊢; exact e
    · rw [if_neg hts] at e ⊢; exact h t v e

theorem consistent_anti {F F' : BrFacts} (h : FactLe F F') {bo : Option (Nat × Bool)} (hc : Consistent F' bo) :
    Consistent F bo := by
  cases bo with
  | none => trivial
  | some sb =>
    obtain ⟨s, b⟩ := sb
    exact fun e => hc (h s _ e)

/-- `F` with the fact `v` of `t` added: below every `F'` that extends `F` and tells `v` of `t`. -/
theorem factLe_addFact {F F' : BrFacts} (h : FactLe F F') {t : Nat} {v : Bool} (ht : F' t = some v) :
    FactLe (addFact F (some (t, v))) F' := fun r w e => by
  simp only [addFact] at e
  by_cases hr : r = t
  · rw [if_pos hr] at e; cases e; rw [hr]; exact ht
  · rw [if_neg hr] at e; exact h r w e

/-! ## The pass, with the argument present -/

/-- `PassFact` where a parameter gets an argument: then the fact after the pass is determined. -/
def PassFactS (G : BrFacts) (par : List Nat) (args : List (Option Nat)) (t : Nat) (v : Bool) : Prop :=
  PassFact G par args t v ∧ (t ∈ par → ∃ a ∈ par.zip args, a.1 = t)

theorem passFactS_mono {G G' : BrFacts} (hG : FactLe G G') {par : List Nat} {args : List (Option Nat)} {t : Nat}
    {v : Bool} (h : PassFactS G par args t v) : PassFactS G' par args t v :=
  ⟨passFact_mono hG h.1, h.2⟩

theorem passFactS_unique {G : BrFacts} {par : List Nat} {args : List (Option Nat)} {t : Nat} {v w : Bool}
    (h1 : PassFactS G par args t v) (h2 : PassFactS G par args t w) : v = w := by
  rcases h1.1 with ⟨hn, hg⟩ | ⟨hp, hall⟩
  · rcases h2.1 with ⟨-, hg'⟩ | ⟨hp', -⟩
    · rw [hg] at hg'; cases hg'; rfl
    · exact absurd hp' hn
  · obtain ⟨a, ha, e⟩ := h1.2 hp
    obtain ⟨s, hs, hgs⟩ := hall a ha e
    rcases h2.1 with ⟨hn', -⟩ | ⟨-, hall'⟩
    · exact absurd hp hn'
    · obtain ⟨s', hs', hgs'⟩ := hall' a ha e
      rw [hs] at hs'; cases hs'
      rw [hgs] at hgs'; cases hgs'; rfl

open Classical in
/-- The facts after the pass: those `PassFactS` determines. -/
noncomputable def passF (G : BrFacts) (par : List Nat) (args : List (Option Nat)) : BrFacts := fun t =>
  if h : ∃ v, PassFactS G par args t v then some (Classical.choose h) else Option.none

theorem passF_some {G : BrFacts} {par : List Nat} {args : List (Option Nat)} {t : Nat} {v : Bool}
    (h : PassFactS G par args t v) : passF G par args t = some v := by
  have e : ∃ v, PassFactS G par args t v := ⟨v, h⟩
  unfold passF; rw [dif_pos e]
  exact congrArg some (passFactS_unique (Classical.choose_spec e) h)

theorem passF_fact {G : BrFacts} {par : List Nat} {args : List (Option Nat)} {t : Nat} {v : Bool}
    (h : passF G par args t = some v) : PassFact G par args t v := by
  unfold passF at h
  split at h
  · cases h; exact (Classical.choose_spec ‹∃ v, PassFactS G par args t v›).1
  · cases h

/-! ## `~` traced to one register -/

/-- A register that may hold `~` after `i` ops got it from one register of `P` at the entry. -/
theorem poisAt_one {body : List Pole} {P : Nat → Prop} :
    ∀ {i r}, poisAt body P i r → ∃ q, P q ∧ poisAt body (· = q) i r
  | 0, r, h => ⟨r, h, rfl⟩
  | i + 1, r, h => by
    cases hb : body[i]? with
    | none =>
      simp only [poisAt, hb] at h
      obtain ⟨q, hq, h⟩ := poisAt_one h
      exact ⟨q, hq, by simp only [poisAt, hb]; exact h⟩
    | some p =>
      simp only [poisAt, hb] at h
      by_cases ha : aliasDst p = some r
      · rw [if_pos ha] at h
        obtain ⟨s, hs, h⟩ := h
        obtain ⟨q, hq, h⟩ := poisAt_one h
        exact ⟨q, hq, by simp only [poisAt, hb]; rw [if_pos ha]; exact ⟨s, hs, h⟩⟩
      · rw [if_neg ha] at h
        obtain ⟨q, hq, h⟩ := poisAt_one h
        exact ⟨q, hq, by simp only [poisAt, hb]; rw [if_neg ha]; exact h⟩

/-! ## The static annotation -/

/-- No facts. -/
def noF : BrFacts := fun _ => Option.none

/-- The requirement `F` at the block `o` alone (`rqAt o noF`: `o` the one entry, with no facts). -/
def rqAt (o : Nat) (F : BrFacts) (k : Nat) : Option BrFacts := if k = o then some F else Option.none

/-- **The local conditions of one block** `b` whose entry has the facts `F` and the guards `G` (`G q t v`: when `q`
may hold `~` there, the facts say `v` of `t`), against the facts `ctx` and guards `gd` of its targets in `bl`.  A read
of a register that a guarded `q` reaches clashes with `F`; along every edge the facts allow, the target's facts and
the guards of the registers that `~` or a guarded register reaches (`%mov`s, then the pass; a `~` argument is
`edgeNone`'s) follow from `F` (and the guard's fact) through the branch fact and the pass. -/
structure PoisBlk (bl : Nat → Option Blob) (ctx : Nat → BrFacts) (gd : Nat → Nat → Nat → Bool → Prop)
    (F : BrFacts) (G : Nat → Nat → Bool → Prop) (b : Blob) : Prop where
  body : ∀ i p r q t v, b.body[i]? = some p → r ∈ poleReads (A 1) p → poisAt b.body (· = q) i r → G q t v →
    F t = some (!v)
  fin : ∀ r q t v, r ∈ finReads b.fin → poisAt b.body (· = q) b.body.length r → G q t v → F t = some (!v)
  edgeCtx : ∀ j bo bt t v, (j, bo) ∈ edgeOuts b.fin → Consistent (factAt b.body b.body.length F) bo →
    bl j.there = some bt → ctx j.there t = some v →
    PassFactS (addFact (factAt b.body b.body.length F) bo) bt.par j.args t v
  edgeNone : ∀ j bo bt x, (j, bo) ∈ edgeOuts b.fin → Consistent (factAt b.body b.body.length F) bo →
    bl j.there = some bt → (x, Option.none) ∈ bt.par.zip j.args →
    ∃ t v, gd j.there x t v ∧ PassFactS (addFact (factAt b.body b.body.length F) bo) bt.par j.args t v
  edgeGuard : ∀ j bo bt q t v x, (j, bo) ∈ edgeOuts b.fin → G q t v → F t ≠ some (!v) →
    Consistent (factAt b.body b.body.length (addFact F (some (t, v)))) bo → bl j.there = some bt →
    ((x ∉ bt.par ∧ poisAt b.body (· = q) b.body.length x) ∨
      ∃ r, (x, some r) ∈ bt.par.zip j.args ∧ poisAt b.body (· = q) b.body.length r) →
    ∃ t' v', gd j.there x t' v' ∧
      PassFactS (addFact (factAt b.body b.body.length (addFact F (some (t, v)))) bo) bt.par j.args t' v'

/-- **A static poison annotation** of the blocks `bl` (a lookup, as `PoisAnn`'s): facts `ctx o` that hold at
every entry of `o`, guards `gd o q t v` (when `q` may hold `~` at the entry of `o`, the facts say `v` of `t`
for one such `(t, v)`); every block meets its local conditions `PoisBlk` with `ctx o`, `gd o`.  The REQUIREMENT
`Rq` bounds the facts of some blocks (`start`): the view of `PoisEnd` is the instance `rqAt 0 noF` (the entry `0`
with no facts); a state of the run (track H11) is the instance at its pending entries, each with the facts of the
enclosing `+fork` branches (the backward form, track H10 7.1). -/
structure PoisCtx (bl : Nat → Option Blob) (Rq : Nat → Option BrFacts) (ctx : Nat → BrFacts)
    (gd : Nat → Nat → Nat → Bool → Prop) : Prop where
  start : ∀ o F, Rq o = some F → FactLe (ctx o) F
  blk : ∀ o b, bl o = some b → PoisBlk bl ctx gd (ctx o) (gd o) b

theorem PoisCtx.entry {bl : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {o : Nat} (e : Rq o = some noF) (t : Nat) :
    ctx o t = Option.none := by
  cases hc : ctx o t with
  | none => rfl
  | some v => exact nomatch h.start o noF e t v hc

/-- **A weaker requirement** (each required facts of `Rq'` tell all that some of `Rq` tells). -/
theorem PoisCtx.rq_mono {bl : Nat → Option Blob} {Rq Rq' : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd)
    (hR : ∀ o F, Rq' o = some F → ∃ F0, Rq o = some F0 ∧ FactLe F0 F) : PoisCtx bl Rq' ctx gd :=
  ⟨fun o F e => by
    obtain ⟨F0, e0, hle⟩ := hR o F e
    exact fun t v hc => hle t v (h.start o F0 e0 t v hc), h.blk⟩

/-- The block `b` (entry guards `G`) may poison `x` at an edge with the target parameters `par` and the arguments
`args`: it passes `~` to `x`, or a guarded register reaches `x` (a parameter through its argument, any other
register as it is).  Only such `x` need their guards at the target (`PoisBlk.edgeNone`, `edgeGuard`). -/
def PoisEdge (G : Nat → Nat → Bool → Prop) (b : Blob) (par : List Nat) (args : List (Option Nat)) (x : Nat) : Prop :=
  (x, Option.none) ∈ par.zip args ∨ ∃ q t v, G q t v ∧
    ((x ∉ par ∧ poisAt b.body (· = q) b.body.length x) ∨
      ∃ r, (x, some r) ∈ par.zip args ∧ poisAt b.body (· = q) b.body.length r)

/-- **The frame of one block**: its conditions survive more facts and fewer guards at its entry, and targets
with the same blocks, fewer facts and more guards (track H13: more guards only for the registers the block may
poison there, `PoisEdge`). -/
theorem PoisBlk.mono {bl bl' : Nat → Option Blob} {ctx ctx' : Nat → BrFacts} {gd gd' : Nat → Nat → Nat → Bool → Prop}
    {F F' : BrFacts} {G G' : Nat → Nat → Bool → Prop} {b : Blob} (h : PoisBlk bl ctx gd F G b) (hF : FactLe F F')
    (hG : ∀ q t v, G' q t v → G q t v)
    (hT : ∀ j bo bt, (j, bo) ∈ edgeOuts b.fin → bl' j.there = some bt →
      (∃ bt0, bl j.there = some bt0 ∧ bt0.par = bt.par) ∧ FactLe (ctx' j.there) (ctx j.there) ∧
        ∀ x t v, gd j.there x t v → PoisEdge G' b bt.par j.args x → gd' j.there x t v) :
    PoisBlk bl' ctx' gd' F' G' b where
  body := fun i p r q t v hp hr hpo hg => hF t _ (h.body i p r q t v hp hr hpo (hG q t v hg))
  fin := fun r q t v hr hpo hg => hF t _ (h.fin r q t v hr hpo (hG q t v hg))
  edgeCtx := fun j bo bt t v hj hcon hbt hct => by
    obtain ⟨⟨bt0, hbt0, ep⟩, hc, -⟩ := hT j bo bt hj hbt
    rw [← ep]
    exact passFactS_mono (addFact_mono (factAt_mono hF _ _) bo)
      (h.edgeCtx j bo bt0 t v hj (consistent_anti (factAt_mono hF _ _) hcon) hbt0 (hc t v hct))
  edgeNone := fun j bo bt x hj hcon hbt hx => by
    obtain ⟨⟨bt0, hbt0, ep⟩, -, hg⟩ := hT j bo bt hj hbt
    have hpe : PoisEdge G' b bt.par j.args x := Or.inl hx
    rw [← ep] at hx ⊢
    obtain ⟨t, v, hgd, hp⟩ := h.edgeNone j bo bt0 x hj (consistent_anti (factAt_mono hF _ _) hcon) hbt0 hx
    exact ⟨t, v, hg _ _ _ hgd hpe, passFactS_mono (addFact_mono (factAt_mono hF _ _) bo) hp⟩
  edgeGuard := fun j bo bt q t v x hj hg hne hcon hbt hx => by
    obtain ⟨⟨bt0, hbt0, ep⟩, -, hgt⟩ := hT j bo bt hj hbt
    have hpe : PoisEdge G' b bt.par j.args x := Or.inr ⟨q, t, v, hg, hx⟩
    rw [← ep] at hx ⊢
    have hF' := factAt_mono (addFact_mono hF (some (t, v))) b.body b.body.length
    obtain ⟨t', v', hgd, hp⟩ := h.edgeGuard j bo bt0 q t v x hj (hG q t v hg) (fun e => hne (hF t _ e))
      (consistent_anti hF' hcon) hbt0 hx
    exact ⟨t', v', hgt _ _ _ hgd hpe, passFactS_mono (addFact_mono hF' bo) hp⟩

/-- The certificate of a static annotation: `F` extends the block's facts, and every register of `P` has a
guard that `F` tells. -/
def ctxW (ctx : Nat → BrFacts) (gd : Nat → Nat → Nat → Bool → Prop) : Nat → BrFacts → (Nat → Prop) → Prop :=
  fun o F P => FactLe (ctx o) F ∧ ∀ q, P q → ∃ t v, gd o q t v ∧ F t = some v

theorem ctxW_clash {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop} {o : Nat} {F : BrFacts}
    {P : Nat → Prop} (hW : ctxW ctx gd o F P) {q : Nat} (hq : P q)
    (h : ∀ t v, gd o q t v → ctx o t = some (!v)) : False := by
  obtain ⟨hL, hG⟩ := hW
  obtain ⟨t, v, hg, hF⟩ := hG q hq
  have e := hL t _ (h t v hg)
  rw [hF] at e
  cases v <;> simp at e

/-- **The poison certificate of a static annotation.** -/
theorem poisAnn_of_ctx {bl : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) (h0 : Rq 0 = some noF) :
    PoisAnn bl (ctxW ctx gd) where
  start := ⟨fun t v e => (by rw [h.entry h0 t] at e; cases e), fun q (hq : False) => hq.elim⟩
  body := fun o F P b i p r hW hb hp hr hpo => by
    obtain ⟨q, hq, hpo⟩ := poisAt_one hpo
    exact ctxW_clash hW hq fun t v hg => (h.blk o b hb).body i p r q t v hp hr hpo hg
  fin := fun o F P b r hW hb hr hpo => by
    obtain ⟨q, hq, hpo⟩ := poisAt_one hpo
    exact ctxW_clash hW hq fun t v hg => (h.blk o b hb).fin r q t v hr hpo hg
  edge := fun o F P b j bo bt hW hb hj hcon hbt => by
    obtain ⟨hL, hW2⟩ := hW
    have hG : FactLe (addFact (factAt b.body b.body.length (ctx o)) bo) (addFact (factAt b.body b.body.length F) bo) :=
      addFact_mono (factAt_mono hL _ _) bo
    -- a register that a guarded `q` of `P` reaches through the pass has a guard after it
    have key : ∀ q x, P q → ((x ∉ bt.par ∧ poisAt b.body (· = q) b.body.length x) ∨
        ∃ r, (x, some r) ∈ bt.par.zip j.args ∧ poisAt b.body (· = q) b.body.length r) →
        ∃ t' v', gd j.there x t' v' ∧
          passF (addFact (factAt b.body b.body.length F) bo) bt.par j.args t' = some v' := by
      intro q x hq hx
      obtain ⟨t, v, hg, hF⟩ := hW2 q hq
      have hne : ctx o t ≠ some (!v) := fun e => by
        have e' := hL t _ e; rw [hF] at e'; cases v <;> simp at e'
      have hL' := factLe_addFact hL hF
      obtain ⟨t', v', hg', hp⟩ := (h.blk o b hb).edgeGuard j bo bt q t v x hj hg hne
        (consistent_anti (factAt_mono hL' _ _) hcon) hbt hx
      exact ⟨t', v', hg', passF_some (passFactS_mono (addFact_mono (factAt_mono hL' _ _) bo) hp)⟩
    refine ⟨passF (addFact (factAt b.body b.body.length F) bo) bt.par j.args,
      PassPois (poisAt b.body P b.body.length) bt.par j.args, ⟨?_, ?_⟩, fun r v e => passF_fact e, fun q hq => hq⟩
    · intro t v e
      exact passF_some (passFactS_mono hG
        ((h.blk o b hb).edgeCtx j bo bt t v hj (consistent_anti (factAt_mono hL _ _) hcon) hbt e))
    · intro x hx
      rcases hx with ⟨hxp, hxq⟩ | ⟨a, ha, e, hn | ⟨r, hr, hrq⟩⟩
      · obtain ⟨q, hq, hq'⟩ := poisAt_one hxq
        exact key q x hq (Or.inl ⟨hxp, hq'⟩)
      · obtain ⟨a1, a2⟩ := a
        simp only at e hn
        subst hn; subst e
        obtain ⟨t, v, hg, hp⟩ := (h.blk o b hb).edgeNone j bo bt _ hj (consistent_anti (factAt_mono hL _ _) hcon) hbt ha
        exact ⟨t, v, hg, passF_some (passFactS_mono hG hp)⟩
      · obtain ⟨q, hq, hq'⟩ := poisAt_one hrq
        obtain ⟨a1, a2⟩ := a
        simp only at e hr
        subst hr; subst e
        exact key q _ hq (Or.inr ⟨r, ha, hq'⟩)

/-! ## Renaming the registers -/

open Comp in
theorem poleReads_renPole (g : Noun) (f : Nat → Nat) (p : Pole) :
    poleReads g (renPole f p) = (poleReads g p).map f := by
  cases p <;> simp only [renPole, poleReads, List.map_cons, List.map_nil]
  · split <;> rfl
  · split <;> rfl

open Comp in
theorem finReads_renFin (f : Nat → Nat) (fin : Termin) : finReads (renFin f fin) = (finReads fin).map f := by
  cases fin <;> rfl

open Comp in
theorem movSrc_ren (f : Nat → Nat) (p : Pole) : movSrc (renPole f p) = (movSrc p).map f := by
  cases p <;> rfl

/-- A fact of a renamed register. -/
def renBO (f : Nat → Nat) (bo : Option (Nat × Bool)) : Option (Nat × Bool) := bo.map fun sb => (f sb.1, sb.2)

open Comp in
theorem edgeOuts_renFin {f : Nat → Nat} {fin : Termin} {j' : Jmp} {bo' : Option (Nat × Bool)}
    (h : (j', bo') ∈ edgeOuts (renFin f fin)) :
    ∃ j bo, (j, bo) ∈ edgeOuts fin ∧ j' = renJmp f j ∧ bo' = renBO f bo := by
  cases fin with
  | brn s z o =>
    simp only [renFin, edgeOuts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, some (s, true), by simp [edgeOuts], rfl, rfl⟩
    · exact ⟨o, some (s, false), by simp [edgeOuts], rfl, rfl⟩
  | brz s z o =>
    simp only [renFin, edgeOuts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, some (s, true), by simp [edgeOuts], rfl, rfl⟩
    · exact ⟨o, some (s, false), by simp [edgeOuts], rfl, rfl⟩
  | clq s z o =>
    simp only [renFin, edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
    · exact ⟨o, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
  | eqq l r z o =>
    simp only [renFin, edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
    · exact ⟨o, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
  | lti n s z o =>
    simp only [renFin, edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
    · exact ⟨o, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
  | hop t =>
    simp only [renFin, edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, Option.none, by simp [edgeOuts, getJmps], rfl, rfl⟩
  | _ => simp [renFin, edgeOuts, getJmps] at h

/-- `G'` is `G` with the registers renamed by `f`: the renamed register has the fact, another none. -/
def RenF (f : Nat → Nat) (G G' : BrFacts) : Prop := (∀ s, G' (f s) = G s) ∧ ∀ t, (∀ s, f s ≠ t) → G' t = Option.none

open Classical in
/-- The facts `G` renamed by `f`. -/
noncomputable def renFacts (f : Nat → Nat) (G : BrFacts) : BrFacts := fun t =>
  if h : ∃ s, f s = t then G (Classical.choose h) else Option.none

theorem renF_renFacts {f : Nat → Nat} (hf : Comp.Inj f) (G : BrFacts) : RenF f G (renFacts f G) := by
  refine ⟨fun s => ?_, fun t ht => ?_⟩
  · have e : ∃ s', f s' = f s := ⟨s, rfl⟩
    unfold renFacts; rw [dif_pos e, hf _ _ (Classical.choose_spec e)]
  · unfold renFacts; rw [dif_neg (fun ⟨s, hs⟩ => ht s hs)]

theorem renF_some {f : Nat → Nat} {G G' : BrFacts} (h : RenF f G G') {t : Nat} {v : Bool} (e : G' t = some v) :
    ∃ s, f s = t ∧ G s = some v := by
  by_cases ht : ∃ s, f s = t
  · obtain ⟨s, rfl⟩ := ht; exact ⟨s, rfl, by rw [← h.1 s]; exact e⟩
  · rw [h.2 t (fun s hs => ht ⟨s, hs⟩)] at e; cases e

theorem nwb_ren_iff {f : Nat → Nat} (hf : Comp.Inj f) (body : List Pole) (i s : Nat) :
    NoWriteBefore (body.map (Comp.renPole f)) i (f s) ↔ NoWriteBefore body i s := by
  constructor
  · intro h l hl q hq e
    exact h l hl _ (by rw [List.getElem?_map, hq]; rfl) (by rw [aliasDst_ren, e]; rfl)
  · intro h l hl q' hq e
    rw [List.getElem?_map] at hq
    obtain ⟨q, hq0, rfl⟩ := Option.map_eq_some_iff.mp hq
    rw [aliasDst_ren] at e
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp e
    exact h l hl q hq0 (by rw [hd, hf _ _ e])

theorem renF_factAt {f : Nat → Nat} (hf : Comp.Inj f) {G G' : BrFacts} (h : RenF f G G') (body : List Pole)
    (i : Nat) : RenF f (factAt body i G) (factAt (body.map (Comp.renPole f)) i G') := by
  refine ⟨fun s => ?_, fun t ht => ?_⟩
  · unfold factAt
    by_cases hw : NoWriteBefore body i s
    · rw [if_pos ((nwb_ren_iff hf body i s).2 hw), if_pos hw, h.1]
    · rw [if_neg (fun h' => hw ((nwb_ren_iff hf body i s).1 h')), if_neg hw]
  · unfold factAt
    split
    · exact h.2 t ht
    · rfl

theorem renF_addFact {f : Nat → Nat} (hf : Comp.Inj f) {G G' : BrFacts} (h : RenF f G G')
    (bo : Option (Nat × Bool)) : RenF f (addFact G bo) (addFact G' (renBO f bo)) := by
  cases bo with
  | none => exact h
  | some sb =>
    obtain ⟨s, b⟩ := sb
    refine ⟨fun r => ?_, fun t ht => ?_⟩
    · show (if f r = f s then some b else G' (f r)) = (if r = s then some b else G r)
      by_cases e : r = s
      · subst e; simp
      · rw [if_neg (fun e' => e (hf _ _ e')), if_neg e, h.1]
    · show (if t = f s then some b else G' t) = Option.none
      rw [if_neg (fun e => ht s e.symm), h.2 t ht]

theorem renF_consistent {f : Nat → Nat} {G G' : BrFacts} (h : RenF f G G') {bo : Option (Nat × Bool)}
    (hc : Consistent G' (renBO f bo)) : Consistent G bo := by
  cases bo with
  | none => trivial
  | some sb =>
    obtain ⟨s, b⟩ := sb
    exact fun e => hc (by show G' (f s) = _; rw [h.1]; exact e)

theorem zip_ren_mem {f : Nat → Nat} {par : List Nat} {args : List (Option Nat)} {x' : Nat} {a' : Option Nat}
    (h : (x', a') ∈ (par.map f).zip (args.map (Option.map f))) :
    ∃ x a, (x, a) ∈ par.zip args ∧ x' = f x ∧ a' = a.map f := by
  rw [List.zip_map] at h
  obtain ⟨⟨x, a⟩, hm, e⟩ := List.mem_map.mp h
  simp only [Prod.map, Prod.mk.injEq] at e
  exact ⟨x, a, hm, e.1.symm, e.2.symm⟩

theorem zip_ren_of {f : Nat → Nat} {par : List Nat} {args : List (Option Nat)} {x : Nat} {a : Option Nat}
    (h : (x, a) ∈ par.zip args) : (f x, a.map f) ∈ (par.map f).zip (args.map (Option.map f)) := by
  rw [List.zip_map]; exact List.mem_map.mpr ⟨(x, a), h, rfl⟩

theorem passFactS_ren {f : Nat → Nat} (hf : Comp.Inj f) {G G' : BrFacts} (h : RenF f G G') {par : List Nat}
    {args : List (Option Nat)} {t : Nat} {v : Bool} (hp : PassFactS G par args t v) :
    PassFactS G' (par.map f) (args.map (Option.map f)) (f t) v := by
  have mem : ∀ {y}, f y ∈ par.map f ↔ y ∈ par := fun {y} =>
    ⟨fun e => by obtain ⟨z, hz, e⟩ := List.mem_map.mp e; rw [← hf _ _ e]; exact hz, fun e => List.mem_map_of_mem e⟩
  refine ⟨?_, fun ht => ?_⟩
  · rcases hp.1 with ⟨hn, hg⟩ | ⟨hin, hall⟩
    · exact Or.inl ⟨fun e => hn (mem.1 e), by rw [h.1]; exact hg⟩
    · refine Or.inr ⟨mem.2 hin, fun a' ha' e => ?_⟩
      obtain ⟨y', b'⟩ := a'
      obtain ⟨x, a, hm, rfl, rfl⟩ := zip_ren_mem ha'
      obtain ⟨s, hs, hg⟩ := hall (x, a) hm (hf _ _ e)
      have hs' : a = some s := hs
      subst hs'
      exact ⟨f s, rfl, by rw [h.1]; exact hg⟩
  · obtain ⟨⟨x, b⟩, ha, e⟩ := hp.2 (mem.1 ht)
    have e' : x = t := e
    subst e'
    exact ⟨(f x, b.map f), zip_ren_of ha, rfl⟩

/-- A register of the renamed body that may hold `~` from `f q` is the renaming of one that may hold it
from `q`. -/
theorem poisAt_ren {f : Nat → Nat} (hf : Comp.Inj f) {body : List Pole} {q : Nat} :
    ∀ {i x}, poisAt (body.map (Comp.renPole f)) (· = f q) i x → ∃ r, x = f r ∧ poisAt body (· = q) i r
  | 0, x, h => ⟨q, h, rfl⟩
  | i + 1, x, h => by
    cases hb : body[i]? with
    | none =>
      have hb' : (body.map (Comp.renPole f))[i]? = Option.none := by rw [List.getElem?_map, hb]; rfl
      simp only [poisAt, hb'] at h
      obtain ⟨r, rfl, h1⟩ := poisAt_ren hf h
      exact ⟨r, rfl, by simp only [poisAt, hb]; exact h1⟩
    | some p =>
      have hb' : (body.map (Comp.renPole f))[i]? = some (Comp.renPole f p) := by rw [List.getElem?_map, hb]; rfl
      simp only [poisAt, hb'] at h
      by_cases ha : aliasDst (Comp.renPole f p) = some x
      · rw [if_pos ha] at h
        obtain ⟨s', hs', h⟩ := h
        obtain ⟨r, rfl, h1⟩ := poisAt_ren hf h
        rw [aliasDst_ren] at ha
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp ha
        rw [movSrc_ren] at hs'
        obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp hs'
        refine ⟨d, rfl, ?_⟩
        simp only [poisAt, hb]; rw [if_pos hd]
        exact ⟨s, hs, by rw [hf _ _ e]; exact h1⟩
      · rw [if_neg ha] at h
        obtain ⟨r, rfl, h1⟩ := poisAt_ren hf h
        refine ⟨r, rfl, ?_⟩
        simp only [poisAt, hb]
        rw [if_neg (fun e => ha (by rw [aliasDst_ren, e]; rfl))]
        exact h1

/-- The guards of one block renamed by `f`. -/
def renG (f : Nat → Nat) (G : Nat → Nat → Bool → Prop) : Nat → Nat → Bool → Prop :=
  fun x t v => ∃ q s, f q = x ∧ f s = t ∧ G q s v

/-- The guards renamed by `f`. -/
def renGd (f : Nat → Nat) (gd : Nat → Nat → Nat → Bool → Prop) : Nat → Nat → Nat → Bool → Prop :=
  fun o => renG f (gd o)

/-- **One block renamed by an injective `f`**, with its facts and guards, against targets renamed by `f`
(blocks, facts, guards). -/
theorem PoisBlk.ren {bl bl' : Nat → Option Blob} {ctx ctx' : Nat → BrFacts} {gd gd' : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {b : Blob} (H : PoisBlk bl ctx gd F G b) {f : Nat → Nat}
    (hf : Comp.Inj f)
    (hT : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → bl' j.there = (bl j.there).map (Comp.renBlob f) ∧
      ctx' j.there = renFacts f (ctx j.there) ∧ gd' j.there = renGd f gd j.there) :
    PoisBlk bl' ctx' gd' (renFacts f F) (renG f G) (Comp.renBlob f b) := by
  have R0 : RenF f F (renFacts f F) := renF_renFacts hf F
  have tget : ∀ j bo bt', (j, bo) ∈ edgeOuts b.fin → bl' j.there = some bt' →
      ∃ bt, bl j.there = some bt ∧ bt' = Comp.renBlob f bt := fun j bo bt' hj e => by
    rw [(hT j bo hj).1] at e
    obtain ⟨bt, hb, rfl⟩ := Option.map_eq_some_iff.mp e; exact ⟨bt, hb, rfl⟩
  have tctx : ∀ j bo t v, (j, bo) ∈ edgeOuts b.fin → ctx' j.there t = some v →
      renFacts f (ctx j.there) t = some v := fun j bo t v hj e => by rw [← (hT j bo hj).2.1]; exact e
  have tgd : ∀ j bo x t v, (j, bo) ∈ edgeOuts b.fin → gd j.there x t v → gd' j.there (f x) (f t) v :=
    fun j bo x t v hj hg => by rw [(hT j bo hj).2.2]; exact ⟨_, _, rfl, rfl, hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i p' r' x t v hp hr hpo hg
    obtain ⟨q, s, rfl, rfl, hg⟩ := hg
    simp only [Comp.renBlob, List.getElem?_map] at hp
    obtain ⟨p, hp0, rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [poleReads_renPole] at hr
    obtain ⟨r, hr0, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r0, e, hpo0⟩ := poisAt_ren hf hpo
    rw [hf _ _ e] at hr0
    rw [R0.1]; exact H.body i p r0 q s v hp0 hr0 hpo0 hg
  · intro r' x t v hr hpo hg
    obtain ⟨q, s, rfl, rfl, hg⟩ := hg
    simp only [Comp.renBlob, finReads_renFin] at hr
    obtain ⟨r, hr0, rfl⟩ := List.mem_map.mp hr
    simp only [Comp.renBlob, List.length_map] at hpo
    obtain ⟨r0, e, hpo0⟩ := poisAt_ren hf hpo
    rw [hf _ _ e] at hr0
    rw [R0.1]; exact H.fin r0 q s v hr0 hpo0 hg
  · intro j' bo' bt' t v hj hc hbt e
    obtain ⟨j, bo, hj0, rfl, rfl⟩ := edgeOuts_renFin hj
    obtain ⟨bt, hbt0, rfl⟩ := tget j bo bt' hj0 hbt
    have RF := renF_factAt hf R0 b.body b.body.length
    obtain ⟨s, rfl, e0⟩ := renF_some (renF_renFacts hf (ctx j.there)) (tctx j bo _ _ hj0 e)
    have hc' : Consistent (factAt (b.body.map (Comp.renPole f)) b.body.length (renFacts f F)) (renBO f bo) := by
      simp only [Comp.renBlob, List.length_map] at hc; exact hc
    have hp := H.edgeCtx j bo bt s v hj0 (renF_consistent RF hc') hbt0 e0
    have := passFactS_ren hf (renF_addFact hf RF bo) hp
    simp only [Comp.renBlob, Comp.renJmp, List.length_map]; exact this
  · intro j' bo' bt' x' hj hc hbt hx
    obtain ⟨j, bo, hj0, rfl, rfl⟩ := edgeOuts_renFin hj
    obtain ⟨bt, hbt0, rfl⟩ := tget j bo bt' hj0 hbt
    have RF := renF_factAt hf R0 b.body b.body.length
    have hx' : (x', Option.none) ∈ (bt.par.map f).zip (j.args.map (Option.map f)) := hx
    have hc' : Consistent (factAt (b.body.map (Comp.renPole f)) b.body.length (renFacts f F)) (renBO f bo) := by
      simp only [Comp.renBlob, List.length_map] at hc; exact hc
    obtain ⟨x, a, hm, rfl, ha⟩ := zip_ren_mem hx'
    cases a with
    | some _ => cases ha
    | none =>
      obtain ⟨t, v, hg, hp⟩ := H.edgeNone j bo bt x hj0 (renF_consistent RF hc') hbt0 hm
      have := passFactS_ren hf (renF_addFact hf RF bo) hp
      exact ⟨f t, v, tgd j bo _ _ _ hj0 hg, by simp only [Comp.renBlob, Comp.renJmp, List.length_map]; exact this⟩
  · intro j' bo' bt' x' t' v x'' hj hg hne hc hbt hx
    obtain ⟨j, bo, hj0, rfl, rfl⟩ := edgeOuts_renFin hj
    obtain ⟨bt, hbt0, rfl⟩ := tget j bo bt' hj0 hbt
    obtain ⟨q, s, rfl, rfl, hg⟩ := hg
    have hne' : F s ≠ some (!v) := fun e => hne (by rw [R0.1]; exact e)
    have RA := renF_factAt hf (renF_addFact hf R0 (some (s, v))) b.body b.body.length
    have hc0 : Consistent (factAt (b.body.map (Comp.renPole f)) b.body.length
        (addFact (renFacts f F) (renBO f (some (s, v))))) (renBO f bo) := by
      simp only [Comp.renBlob, List.length_map] at hc; exact hc
    have hc' : Consistent (factAt b.body b.body.length (addFact F (some (s, v)))) bo := renF_consistent RA hc0
    have hx' : (∃ y, x'' = f y ∧ ((y ∉ bt.par ∧ poisAt b.body (· = q) b.body.length y) ∨
        ∃ r, (y, some r) ∈ bt.par.zip j.args ∧ poisAt b.body (· = q) b.body.length r)) := by
      have hx1 : (x'' ∉ bt.par.map f ∧ poisAt (b.body.map (Comp.renPole f)) (· = f q) b.body.length x'') ∨
          ∃ r, (x'', some r) ∈ (bt.par.map f).zip (j.args.map (Option.map f)) ∧
            poisAt (b.body.map (Comp.renPole f)) (· = f q) b.body.length r := by
        simp only [Comp.renBlob, Comp.renJmp, List.length_map] at hx; exact hx
      rcases hx1 with ⟨hn, hpo⟩ | ⟨r', hm, hpo⟩
      · obtain ⟨y, rfl, hpo1⟩ := poisAt_ren hf hpo
        exact ⟨y, rfl, Or.inl ⟨fun e => hn (List.mem_map_of_mem e), hpo1⟩⟩
      · obtain ⟨y, a, hm1, rfl, ha⟩ := zip_ren_mem hm
        cases a with
        | none => cases ha
        | some r =>
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          obtain ⟨r0, e, hpo⟩ := poisAt_ren hf hpo
          rw [hf _ _ e] at hm1
          exact ⟨y, rfl, Or.inr ⟨r0, hm1, hpo⟩⟩
    obtain ⟨y, rfl, hy⟩ := hx'
    obtain ⟨t2, v2, hg2, hp⟩ := H.edgeGuard j bo bt q s v y hj0 hg hne' hc' hbt0 hy
    have := passFactS_ren hf (renF_addFact hf RA bo) hp
    exact ⟨f t2, v2, tgd j bo _ _ _ hj0 hg2, by simp only [Comp.renBlob, Comp.renJmp, List.length_map]; exact this⟩


/-- **A static annotation survives an injective renaming of the registers** (the final pass's input
renaming `renReg sub 1` after the unproxying). -/
theorem poisCtx_ren {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {Rq : Nat → Option BrFacts} (h : PoisCtx bl Rq ctx gd) {f : Nat → Nat} (hf : Comp.Inj f) :
    PoisCtx (fun o => (bl o).map (Comp.renBlob f)) (fun o => (Rq o).map (renFacts f)) (fun o => renFacts f (ctx o))
      (renGd f gd) := by
  refine ⟨fun o F e => ?_, fun o b' hb => ?_⟩
  · obtain ⟨F0, e0, rfl⟩ := Option.map_eq_some_iff.mp e
    intro t v hc
    obtain ⟨s, rfl, hs⟩ := renF_some (renF_renFacts hf (ctx o)) hc
    rw [(renF_renFacts hf F0).1]; exact h.start o F0 e0 s v hs
  obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact (h.blk o b hb0).ren hf fun j bo _ => ⟨rfl, rfl, rfl⟩

theorem map_fix {f : Nat → Nat} : ∀ {l : List Nat}, (∀ r ∈ l, f r = r) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons]
    rw [h a (by simp), map_fix fun r hr => h r (by simp [hr])]

/-- The lookup, facts and guards renamed by `f` on the part `D` of the blocks. -/
def renOn (D : Nat → Prop) [DecidablePred D] {α : Type} (c : Nat → α) (r : Nat → α) : Nat → α :=
  fun o => if D o then r o else c o

/-- **A block outside `D` whose targets in `D` keep their interface under `f`** (parameters, facts, and the guards
of the registers the block may poison there, `PoisEdge`; track H13: only those) keeps its conditions after the
renaming on `D`. -/
theorem PoisBlk.ren_fixed {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {b : Blob} (H : PoisBlk bl ctx gd F G b) {f : Nat → Nat}
    (hf : Comp.Inj f) {D : Nat → Prop} [DecidablePred D]
    (hB : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → D j.there → ∀ bt, bl j.there = some bt →
      (∀ r ∈ bt.par, f r = r) ∧ (∀ r v, ctx j.there r = some v → f r = r) ∧
        ∀ x t v, gd j.there x t v → PoisEdge G b bt.par j.args x → f x = x ∧ f t = t) :
    PoisBlk (renOn D bl fun o => (bl o).map (Comp.renBlob f)) (renOn D ctx fun o => renFacts f (ctx o))
      (renOn D gd (renGd f gd)) F G b := by
  refine H.mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt => ?_
  unfold renOn at hbt ⊢
  by_cases hDj : D j.there
  · simp only [if_pos hDj] at hbt ⊢
    obtain ⟨bt0, hbt0, rfl⟩ := Option.map_eq_some_iff.mp hbt
    obtain ⟨hp, hc, hg⟩ := hB j bo hj hDj bt0 hbt0
    have hp' : (Comp.renBlob f bt0).par = bt0.par := map_fix hp
    refine ⟨⟨bt0, hbt0, hp'.symm⟩, fun t v e => ?_, fun x t v e hpe => ?_⟩
    · obtain ⟨s, rfl, hs⟩ := renF_some (renF_renFacts hf (ctx j.there)) e
      rw [hc s v hs]; exact hs
    · rw [hp'] at hpe
      exact ⟨x, t, (hg x t v e hpe).1, (hg x t v e hpe).2, e⟩
  · simp only [if_neg hDj] at hbt ⊢
    exact ⟨⟨bt, hbt, rfl⟩, fun _ _ e => e, fun _ _ _ e _ => e⟩

/-- One block's conditions read only its body and its end, not its parameters. -/
theorem PoisBlk.congr {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {b b' : Blob} (H : PoisBlk bl ctx gd F G b)
    (hb : b'.body = b.body) (hf : b'.fin = b.fin) : PoisBlk bl ctx gd F G b' := by
  obtain ⟨par', body', fin'⟩ := b'
  simp only at hb hf
  subst hb hf
  exact ⟨H.body, H.fin, H.edgeCtx, H.edgeNone, H.edgeGuard⟩

/-- **A renaming on a part `D` of the blocks closed under the jumps** (`+sect`'s re-pointing renames the blocks
after the join, track H10 7.2(v)): the blocks of `D` keep their body and end renamed by an injective `f` (`hDb`;
their parameters may change: `+sect`'s join gets new ones in front), their targets are renamed whole (`hDt`),
with facts and guards renamed and the extra guards `XG` (`hX`: the block's conditions for them, given its renamed
ones); the blocks outside keep their parameters (`hOp`), and those that changed or jump into `D` meet their
conditions in the new lookup (`hB`: by `PoisBlk.ren_fixed` when `f` fixes the interface of their targets; at
`+sect`'s join it does not, the ends pass the new parameters, `PoisBlk.sectEnd`).  `poisCtx_ren` is the case
of every block. -/
theorem poisCtx_ren_on {bl bl' : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {Rq : Nat → Option BrFacts} (h : PoisCtx bl Rq ctx gd) {f : Nat → Nat} (hf : Comp.Inj f) {D : Nat → Prop}
    [DecidablePred D] {XG : Nat → Nat → Nat → Bool → Prop}
    (hD : ∀ o b, D o → bl o = some b → ∀ j bo, (j, bo) ∈ edgeOuts b.fin → D j.there)
    (hDb : ∀ o b', D o → bl' o = some b' → ∃ b, bl o = some b ∧ b'.body = (Comp.renBlob f b).body ∧
      b'.fin = (Comp.renBlob f b).fin)
    (hDt : ∀ o b j bo, D o → bl o = some b → (j, bo) ∈ edgeOuts b.fin →
      bl' j.there = (bl j.there).map (Comp.renBlob f))
    (hOp : ∀ o b', ¬ D o → bl' o = some b' → ∃ b, bl o = some b ∧ b.par = b'.par)
    (hX : ∀ o b', D o → bl' o = some b' →
      PoisBlk bl' (renOn D ctx fun o => renFacts f (ctx o)) (renOn D gd fun o x t v => renGd f gd o x t v ∨ XG o x t v)
        (renFacts f (ctx o)) (renG f (gd o)) b' →
      PoisBlk bl' (renOn D ctx fun o => renFacts f (ctx o)) (renOn D gd fun o x t v => renGd f gd o x t v ∨ XG o x t v)
        (renFacts f (ctx o)) (fun x t v => renG f (gd o) x t v ∨ XG o x t v) b')
    (hB : ∀ o b', ¬ D o → bl' o = some b' → (bl o ≠ some b' ∨ ∃ j bo, (j, bo) ∈ edgeOuts b'.fin ∧ D j.there) →
      PoisBlk bl' (renOn D ctx fun o => renFacts f (ctx o)) (renOn D gd fun o x t v => renGd f gd o x t v ∨ XG o x t v)
        (ctx o) (gd o) b') :
    PoisCtx bl' (renOn D Rq fun o => (Rq o).map (renFacts f)) (renOn D ctx fun o => renFacts f (ctx o))
      (renOn D gd fun o x t v => renGd f gd o x t v ∨ XG o x t v) := by
  refine ⟨fun o F e => ?_, fun o b' hb => ?_⟩
  · unfold renOn at e ⊢
    by_cases hDo : D o
    · simp only [if_pos hDo] at e ⊢
      obtain ⟨F0, e0, rfl⟩ := Option.map_eq_some_iff.mp e
      intro t v hc
      obtain ⟨s, rfl, hs⟩ := renF_some (renF_renFacts hf (ctx o)) hc
      rw [(renF_renFacts hf F0).1]; exact h.start o F0 e0 s v hs
    · simp only [if_neg hDo] at e ⊢; exact h.start o F e
  by_cases hDo : D o
  · have e2 : renOn D ctx (fun o => renFacts f (ctx o)) o = renFacts f (ctx o) := if_pos hDo
    have e3 : renOn D gd (fun o x t v => renGd f gd o x t v ∨ XG o x t v) o =
        fun x t v => renG f (gd o) x t v ∨ XG o x t v := if_pos hDo
    rw [e2, e3]
    obtain ⟨b, hb0, eb, ef⟩ := hDb o b' hDo hb
    refine hX o b' hDo hb (PoisBlk.congr (((h.blk o b hb0).ren (bl' := bl') (ctx' := renOn D ctx fun o => renFacts f (ctx o))
      (gd' := renGd f gd) hf fun j bo hj => ?_).mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt => ?_) eb ef)
    · have hD' := hD o b hDo hb0 j bo hj
      exact ⟨hDt o b j bo hDo hb0 hj, if_pos hD', rfl⟩
    · refine ⟨⟨bt, hbt, rfl⟩, fun _ _ e => e, fun x t v e _ => ?_⟩
      have hD' : D j.there := by
        obtain ⟨j0, bo0, hj0, rfl, -⟩ := edgeOuts_renFin hj
        exact hD o b hDo hb0 j0 bo0 hj0
      show renOn D gd (fun o x t v => renGd f gd o x t v ∨ XG o x t v) j.there x t v
      unfold renOn; rw [if_pos hD']; exact Or.inl e
  · have e2 : renOn D ctx (fun o => renFacts f (ctx o)) o = ctx o := if_neg hDo
    have e3 : renOn D gd (fun o x t v => renGd f gd o x t v ∨ XG o x t v) o = gd o := if_neg hDo
    rw [e2, e3]
    by_cases hc : bl o ≠ some b' ∨ ∃ j bo, (j, bo) ∈ edgeOuts b'.fin ∧ D j.there
    · exact hB o b' hDo hb hc
    · have hb0 : bl o = some b' := Classical.byContradiction fun hn => hc (Or.inl hn)
      have hnD : ∀ j bo, (j, bo) ∈ edgeOuts b'.fin → ¬ D j.there := fun j bo hj hDj => hc (Or.inr ⟨j, bo, hj, hDj⟩)
      refine (h.blk o b' hb0).mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt => ?_
      have hDj := hnD j bo hj
      obtain ⟨bt0, hbt0, ep⟩ := hOp j.there bt hDj hbt
      refine ⟨⟨bt0, hbt0, ep⟩, ?_, ?_⟩
      · show FactLe (renOn D ctx (fun o => renFacts f (ctx o)) j.there) (ctx j.there)
        unfold renOn; rw [if_neg hDj]; exact fun _ _ e => e
      · intro x t v e _
        show renOn D gd (fun o x t v => renGd f gd o x t v ∨ XG o x t v) j.there x t v
        unfold renOn; rw [if_neg hDj]; exact e

open Comp in
theorem renFin_comp (f u : Nat → Nat) (fin : Termin) : renFin f (renFin u fin) = renFin (f ∘ u) fin := by
  cases fin <;> simp [renFin, renJmp_comp, List.map_map]

open Comp in
theorem renBlob_comp (f u : Nat → Nat) (b : Blob) : renBlob f (renBlob u b) = renBlob (f ∘ u) b := by
  have e : renPole f ∘ renPole u = renPole (f ∘ u) := funext (renPole_comp f u)
  simp only [renBlob, List.map_map, renFin_comp, e]

/-- The view renamed by a composite is the view renamed twice. -/
theorem renView_comp {Map : Type → Type} [HoonMap Map] (bs : Map Blob) (f u : Nat → Nat) (o : Nat) :
    renView bs (f ∘ u) o = (renView bs u o).map (Comp.renBlob f) := by
  unfold renView
  cases HoonMap.get bs o <;> simp [renBlob_comp]

/-! ## The entry moved to `0` (track H10) -/

open Comp in
/-- A block of the view with the entry `o` moved to `0` is a block of the view at `o` (at `0`) or at the same
label (elsewhere), and its jumps do not go to `0`. -/
theorem start_src {Map : Type → Type} [HoonMap Map] {bs : Map Blob} {f : Nat → Nat} {o : Nat} {start : Blob}
    (hst : HoonMap.get bs o = some start)
    (hJ : ∀ k b, HoonMap.get bs k = some b → ∀ j ∈ getJmps b.fin, j.there ≠ 0) {k : Nat} {b : Blob}
    (hb : renView (HoonMap.put (HoonMap.del bs o) 0 start) f k = some b) :
    ((k = 0 ∧ renView bs f o = some b) ∨ (k ≠ 0 ∧ renView bs f k = some b)) ∧
      ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ 0 := by
  unfold renView at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [HoonMap.get_put] at hb0
  have hJ0 : ∀ k', HoonMap.get bs k' = some b0 → ∀ j bo, (j, bo) ∈ edgeOuts (renBlob f b0).fin → j.there ≠ 0 :=
    fun k' hk j bo hj => by
      obtain ⟨j0, bo0, hj0, rfl, -⟩ := edgeOuts_renFin hj
      exact hJ k' b0 hk j0 (edgeOuts_mem hj0)
  by_cases k0 : k = 0
  · rw [if_pos k0] at hb0
    cases hb0
    exact ⟨Or.inl ⟨k0, by unfold renView; rw [hst]; rfl⟩, hJ0 o hst⟩
  · rw [if_neg k0, HoonMap.get_del] at hb0
    split at hb0
    · cases hb0
    · exact ⟨Or.inr ⟨k0, by unfold renView; rw [hb0]; rfl⟩, hJ0 k hb0⟩

/-- A block of the moved view at a label other than `0` is the old view's. -/
theorem start_tgt {Map : Type → Type} [HoonMap Map] {bs : Map Blob} {f : Nat → Nat} {o : Nat} {start : Blob}
    {x : Nat} {b : Blob} (hx : x ≠ 0) (hb : renView (HoonMap.put (HoonMap.del bs o) 0 start) f x = some b) :
    renView bs f x = some b := by
  unfold renView at hb ⊢
  rw [HoonMap.get_put, if_neg hx, HoonMap.get_del] at hb
  split at hb
  · cases hb
  · exact hb

/-- The annotation of a view whose entry `o` moved to `0`: `o`'s at `0`, the same elsewhere. -/
def atStart {α : Type} (c : Nat → α) (o : Nat) : Nat → α := SccLoop.upd c 0 (c o)

theorem atStart_ne {α : Type} (c : Nat → α) (o : Nat) {k : Nat} (hk : k ≠ 0) : atStart c o k = c k :=
  SccLoop.upd_ne c (c o) hk

theorem atStart_zero {α : Type} (c : Nat → α) (o : Nat) : atStart c o 0 = c o := SccLoop.upd_same c 0 (c o)

/-- **Moving an entry to `0` keeps a static annotation** (the start relabel of `PoisEnd`'s view): the entry
`o` (required `F`) becomes the only required block `0`; no jump goes to `0`. -/
theorem poisCtx_start {Map : Type → Type} [HoonMap Map] {bs : Map Blob} {f : Nat → Nat} {Rq : Nat → Option BrFacts}
    {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop} {o : Nat} {F : BrFacts} {start : Blob}
    (h : PoisCtx (renView bs f) Rq ctx gd) (hE : Rq o = some F) (hst : HoonMap.get bs o = some start)
    (hJ : ∀ k b, HoonMap.get bs k = some b → ∀ j ∈ getJmps b.fin, j.there ≠ 0) :
    PoisCtx (renView (HoonMap.put (HoonMap.del bs o) 0 start) f) (rqAt 0 F) (atStart ctx o) (atStart gd o) := by
  refine ⟨fun k F' e => ?_, fun k b hb => ?_⟩
  · by_cases k0 : k = 0
    · subst k0; simp only [rqAt, if_pos] at e; cases e; rw [atStart_zero]; exact h.start o F hE
    · simp only [rqAt, if_neg k0] at e; cases e
  obtain ⟨hk, hj⟩ := start_src hst hJ hb
  have T : ∀ j bo bt, (j, bo) ∈ edgeOuts b.fin →
      renView (HoonMap.put (HoonMap.del bs o) 0 start) f j.there = some bt → (∃ bt0, renView bs f j.there = some bt0 ∧ bt0.par = bt.par) ∧
        FactLe (atStart ctx o j.there) (ctx j.there) ∧
          ∀ x t v, gd j.there x t v → PoisEdge (atStart gd o k) b bt.par j.args x → atStart gd o j.there x t v :=
    fun j bo bt hj' hbt => by
      have x0 := hj j bo hj'
      exact ⟨⟨bt, start_tgt x0 hbt, rfl⟩, by rw [atStart_ne ctx o x0]; exact fun _ _ e => e,
        by rw [atStart_ne gd o x0]; exact fun _ _ _ e _ => e⟩
  rcases hk with ⟨k0, hbo⟩ | ⟨k0, hbo⟩
  · subst k0
    exact (h.blk o b hbo).mono (by rw [atStart_zero]; exact fun _ _ e => e)
      (by rw [atStart_zero]; exact fun _ _ _ e => e) T
  · exact (h.blk k b hbo).mono (by rw [atStart_ne ctx o k0]; exact fun _ _ e => e)
      (by rw [atStart_ne gd o k0]; exact fun _ _ _ e => e) T

/-! ## At the end of a run -/

section
open Comp Lazy

variable (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]

/-- **The static poison annotation at the end of a run** (named run fact, track H9): on a nomm of `C`, at the
state the top `+kerf` leaves after the run `R` (from `gen0` under `%done`), `PoisEnd`'s view (the start block
moved to `0`, the blocks renamed by the final pass's register map with no chase, `renView`) has a static
annotation `PoisCtx`.  EXECUTED at `nm1` and the 792 nomms of `famA` / `famD` / `famE`
(`checks/Glue/MonoLeavesPoisCtxCheck.lean`). -/
def PoisCtxEnd (R : Nomm → CGoalL S → List Nat → CM Map (NextL S)) (C : Nomm → Prop) : Prop :=
  ∀ nm, C nm → ∀ (nex : NextL S) (g1 g2 : Comp.Gen Map) (o sub : Nat) (start : Blob),
    R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) →
    kerf nex g1 = some ((o, sub), g2) → HoonMap.get g2.blocks o = some start →
    ∃ ctx gd, PoisCtx (renView (HoonMap.put (HoonMap.del g2.blocks o) 0 start)
      (proxRen g2.cond (hasProxies g2.cond) (renReg sub 1))) (rqAt 0 noF) ctx gd

/-- **The raw static poison annotation** (named run fact, track H9): `PoisCtxEnd` on the view with the proxies
read as their definitions and NO input renaming (`renReg sub 1` is injective, `poisCtx_ren`), the form a run
invariant on the raw state can conclude.  EXECUTED (`checks/Glue/MonoLeavesPoisCtxCheck.lean`, `viewRaw`). -/
def PoisCtxRaw (R : Nomm → CGoalL S → List Nat → CM Map (NextL S)) (C : Nomm → Prop) : Prop :=
  ∀ nm, C nm → ∀ (nex : NextL S) (g1 g2 : Comp.Gen Map) (o sub : Nat) (start : Blob),
    R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) →
    kerf nex g1 = some ((o, sub), g2) → HoonMap.get g2.blocks o = some start →
    ∃ ctx gd, PoisCtx (renView (HoonMap.put (HoonMap.del g2.blocks o) 0 start)
      (fun r => if hasProxies g2.cond then unproxy g2.cond r else r)) (rqAt 0 noF) ctx gd


/-- **The static poison annotation at the state `+kerf` leaves** (named run fact, track H10; kind S, poison;
plus the structural clause "no jump goes to `0`", `RawSt`'s `jmpPos_of_rawSt`): on a nomm of `C`, at the
state the top `+kerf` leaves after the run `R`, the unproxied raw blocks, NOT relabeled, have a static
annotation whose one entry is `+kerf`'s block `o` (the form of the forward run invariant: at every state the
blocks no jump reaches have no facts).  EXECUTED (`checks/Glue/MonoLeavesPoisMidCheck.lean`: `tallyK` at
`nm1` and all 792 nomms of `famA` / `famD` / `famE`; the same invariant at the end of every sub-run of the
run, `tallyM`). -/
def PoisCtxKerf (R : Nomm → CGoalL S → List Nat → CM Map (NextL S)) (C : Nomm → Prop) : Prop :=
  ∀ nm, C nm → ∀ (nex : NextL S) (g1 g2 : Comp.Gen Map) (o sub : Nat),
    R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) → kerf nex g1 = some ((o, sub), g2) →
    (∀ k b, HoonMap.get g2.blocks k = some b → ∀ j ∈ getJmps b.fin, j.there ≠ 0) ∧
    ∃ ctx gd, PoisCtx (renView g2.blocks (fun r => if hasProxies g2.cond then unproxy g2.cond r else r))
      (rqAt o noF) ctx gd
variable {S Map}

/-- **`PoisCtxEnd` from the raw annotation**: the final pass's map is the input renaming after the
unproxying (`renView_comp`), and the input renaming is injective (`poisCtx_ren`). -/
theorem poisCtxEnd_of_raw {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C : Nomm → Prop}
    (h : PoisCtxRaw S Map R C) : PoisCtxEnd S Map R C := by
  intro nm hn nex g1 g2 o sub start h1 h2 h3
  obtain ⟨ctx, gd, hc⟩ := h nm hn nex g1 g2 o sub start h1 h2 h3
  have e : renView (HoonMap.put (HoonMap.del g2.blocks o) 0 start)
      (proxRen g2.cond (hasProxies g2.cond) (renReg sub 1)) = fun k =>
      (renView (HoonMap.put (HoonMap.del g2.blocks o) 0 start)
        (fun r => if hasProxies g2.cond then unproxy g2.cond r else r) k).map (renBlob (renReg sub 1)) :=
    funext fun k => renView_comp _ (renReg sub 1) (fun r => if hasProxies g2.cond then unproxy g2.cond r else r) k
  rw [e]
  refine ⟨_, _, (poisCtx_ren hc (renReg_inj sub 1)).rq_mono fun k F' e' => ?_⟩
  by_cases k0 : k = 0
  · subst k0; simp only [rqAt, if_pos] at e'; cases e'
    refine ⟨_, rfl, fun t v hc => ?_⟩
    obtain ⟨s, -, hs⟩ := renF_some (renF_renFacts (renReg_inj sub 1) noF) hc
    cases hs
  · simp only [rqAt, if_neg k0] at e'; cases e'

/-- **`PoisEnd` from the static annotation** (`poisAnn_of_ctx`). -/
theorem poisEnd_of_ctx {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C : Nomm → Prop}
    (h : PoisCtxEnd S Map R C) : PoisEnd S Map R C := by
  intro nm hn nex g1 g2 o sub start h1 h2 h3
  obtain ⟨ctx, gd, hc⟩ := h nm hn nex g1 g2 o sub start h1 h2 h3
  exact ⟨_, poisAnn_of_ctx hc (if_pos rfl)⟩

/-- **`PoisCtxRaw` from the annotation at the `+kerf` state** (`poisCtx_start`: the entry moved to `0`). -/
theorem poisCtxRaw_of_kerf {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C : Nomm → Prop}
    (h : PoisCtxKerf S Map R C) : PoisCtxRaw S Map R C := by
  intro nm hn nex g1 g2 o sub start h1 h2 h3
  obtain ⟨hJ, ctx, gd, hc⟩ := h nm hn nex g1 g2 o sub h1 h2
  exact ⟨_, _, poisCtx_start hc (if_pos rfl) h3 hJ⟩

/-- **`PoisEnd` from the annotation at the `+kerf` state.** -/
theorem poisEnd_of_kerf {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {C : Nomm → Prop}
    (h : PoisCtxKerf S Map R C) : PoisEnd S Map R C :=
  poisEnd_of_ctx (poisCtxEnd_of_raw (poisCtxRaw_of_kerf h))

end

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.FactLe
open Formalization SkaModel Glue in
#check @Glue.factAt_mono
open Formalization SkaModel Glue in
#check @Glue.addFact_mono
open Formalization SkaModel Glue in
#check @Glue.consistent_anti
open Formalization SkaModel Glue in
#check @Glue.factLe_addFact
open Formalization SkaModel Glue in
#check @Glue.PassFactS
open Formalization SkaModel Glue in
#check @Glue.passFactS_mono
open Formalization SkaModel Glue in
#check @Glue.passFactS_unique
open Formalization SkaModel Glue in
#check @Glue.passF
open Formalization SkaModel Glue in
#check @Glue.passF_some
open Formalization SkaModel Glue in
#check @Glue.passF_fact
open Formalization SkaModel Glue in
#check @Glue.poisAt_one
open Formalization SkaModel Glue in
#check @Glue.PoisCtx
open Formalization SkaModel Glue in
#check @Glue.ctxW
open Formalization SkaModel Glue in
#check @Glue.ctxW_clash
open Formalization SkaModel Glue in
#check @Glue.poisAnn_of_ctx
open Formalization SkaModel Glue in
#check @Glue.PoisCtxEnd
open Formalization SkaModel Glue in
#check @Glue.poisEnd_of_ctx
open Formalization SkaModel Glue in
#check @Glue.poleReads_renPole
open Formalization SkaModel Glue in
#check @Glue.finReads_renFin
open Formalization SkaModel Glue in
#check @Glue.movSrc_ren
open Formalization SkaModel Glue in
#check @Glue.renBO
open Formalization SkaModel Glue in
#check @Glue.edgeOuts_renFin
open Formalization SkaModel Glue in
#check @Glue.RenF
open Formalization SkaModel Glue in
#check @Glue.renFacts
open Formalization SkaModel Glue in
#check @Glue.renF_renFacts
open Formalization SkaModel Glue in
#check @Glue.renF_some
open Formalization SkaModel Glue in
#check @Glue.nwb_ren_iff
open Formalization SkaModel Glue in
#check @Glue.renF_factAt
open Formalization SkaModel Glue in
#check @Glue.renF_addFact
open Formalization SkaModel Glue in
#check @Glue.renF_consistent
open Formalization SkaModel Glue in
#check @Glue.zip_ren_mem
open Formalization SkaModel Glue in
#check @Glue.zip_ren_of
open Formalization SkaModel Glue in
#check @Glue.passFactS_ren
open Formalization SkaModel Glue in
#check @Glue.poisAt_ren
open Formalization SkaModel Glue in
#check @Glue.renGd
open Formalization SkaModel Glue in
#check @Glue.poisCtx_ren
open Formalization SkaModel Glue in
#check @Glue.renFin_comp
open Formalization SkaModel Glue in
#check @Glue.renBlob_comp
open Formalization SkaModel Glue in
#check @Glue.renView_comp
open Formalization SkaModel Glue in
#check @Glue.PoisCtxRaw
open Formalization SkaModel Glue in
#check @Glue.poisCtxEnd_of_raw
open Formalization SkaModel Glue in
#print axioms Glue.poisEnd_of_ctx
open Formalization SkaModel Glue in
#print axioms Glue.poisCtxEnd_of_raw
open Formalization SkaModel Glue in
#print axioms Glue.poisCtx_ren
open Formalization SkaModel Glue in
#check @Glue.start_src
open Formalization SkaModel Glue in
#check @Glue.start_tgt
open Formalization SkaModel Glue in
#check @Glue.atStart
open Formalization SkaModel Glue in
#check @Glue.atStart_ne
open Formalization SkaModel Glue in
#check @Glue.poisCtx_start
open Formalization SkaModel Glue in
#check @Glue.PoisCtxKerf
open Formalization SkaModel Glue in
#check @Glue.poisCtxRaw_of_kerf
open Formalization SkaModel Glue in
#check @Glue.poisEnd_of_kerf
open Formalization SkaModel Glue in
#print axioms Glue.poisCtx_start
open Formalization SkaModel Glue in
#print axioms Glue.poisEnd_of_kerf
open Formalization SkaModel Glue in
#check @Glue.noF
open Formalization SkaModel Glue in
#check @Glue.rqAt
open Formalization SkaModel Glue in
#check @Glue.PoisBlk
open Formalization SkaModel Glue in
#check @Glue.PoisCtx.entry
open Formalization SkaModel Glue in
#check @Glue.PoisCtx.rq_mono
open Formalization SkaModel Glue in
#check @Glue.PoisBlk.mono
open Formalization SkaModel Glue in
#check @Glue.atStart_zero
open Formalization SkaModel Glue in
#check @Glue.renG
open Formalization SkaModel Glue in
#check @Glue.PoisBlk.ren
open Formalization SkaModel Glue in
#check @Glue.map_fix
open Formalization SkaModel Glue in
#check @Glue.poisCtx_ren_on
open Formalization SkaModel Glue in
#check @Glue.renOn
open Formalization SkaModel Glue in
#check @Glue.PoisBlk.ren_fixed
open Formalization SkaModel Glue in
#print axioms Glue.poisCtx_ren_on
