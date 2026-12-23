import lemmas.Opt.EntryStatic
import lemmas.Total.StraightMap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The poison certificate through `+to-straight` (track OPT, run one; the producer of `StaticAnn`, first carry)

`StaticAnn` (`EntryStatic.lean`) asks a poison certificate (`Glue.PoisAnn`) of every entry of the two caches.  An
entry is a straight of `+to-straight`.  This file is the carry through that last step:

* `renView bs f`: the blocks of `bs` renamed by `f` with NO chase (the view the certificate is stated on before the
  step).
* **`poisAnn_rename`**: `PoisAnn (renView bs f) W → renameBlocks bs f = some new → PoisAnn (HoonMap.get new) W`: a
  chased edge is a path of edges through bypassed blocks (no parameter, no body, no argument into them), along
  which the facts and the `~` only pass on.  (The proof of track H6, `lemmas/Glue/StraightRen.lean`, 2026-12-08,
  which was over the model before the lax join and no longer builds; copied here against the present
  `renameBlocks`, with its helpers `chase_step`, `finReads_chaseFin`, `edgeOuts_chaseFin`.)
* `PoisFlatV bl Z`: the flat certificate (`PoisFlat`) on a view, over all its blocks; **`poisAnn_of_flatV`**: it is a
  poison certificate; **`PoisFlatV.ren`**: it is kept by a renaming of the registers that `Z` respects (not
  necessarily injective), at the image of `Z`.
* **`poisAnn_toStraight_flat`**: so a flat certificate of the blocks BEFORE `+to-straight` (entry block moved to
  `0`), over a set of registers that `unproxy` respects, gives a poison certificate of the straight.
* **`poisAnn_toStraight`**: at `+to-straight` of any need whose registers are no proxies (the totality track's
  `toStraightF_specN`): the certificate of the blocks with the entry block moved to `0`, renamed by the pass's
  register map behind `unproxy`, is a certificate of the straight.

What is left before this step (not here): the certificate on that view from the state behind the walk, through
`+coerce-lazy`, `+soft-done` (which makes the `~` of a deferred `%mean`), the load of the baked registers and
`+coerce-soft`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

section Chase
variable {Map : Type → Type} [HoonMap Map]

theorem bypassable_body {br : Bool} {b : Blob} (h : bypassable br b = true) : b.body = [] := by
  obtain ⟨par, body, fin⟩ := b
  cases par <;> cases body <;> cases fin <;> simp_all [bypassable]


open Lean.Order in
/-- **A property carried along a chase** from the jump into each bypassed block (no argument) to the
block's hop (track H6; `chase_keeps` is the case where the step ignores the jump). -/
theorem chase_step (bs : Map Blob) (br : Bool) (P : Jmp → Prop)
    (h : ∀ j b t, HoonMap.get bs j.there = some b → bypassable br b = true → j.args = [] → b.fin = Termin.hop t →
      P j → P t) :
    ∀ j j', chase bs br j = some j' → P j → P j' := by
  refine chase.fixpoint_induct bs br (fun f => ∀ j j', f j = some j' → P j → P j') ?_ ?_
  · exact admissible_pi_apply _ (fun j => admissible_pi _ (fun j' => Option.admissible_eq_some _ j'))
  · intro f ih j j' hf hj
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨b, hb, hf⟩ := hf
    split at hf
    · rename_i t ht
      split at hf
      · rename_i hby
        split at hf
        · rename_i ha
          exact ih t j' hf (h j b t hb hby ha ht hj)
        · cases hf
      · cases hf; exact hj
    · cases hf; exact hj

/-- The blocks of `bs` renamed by `f` with no chase: the view the raw poison certificate is stated on. -/
def renView (bs : Map Blob) (f : Nat → Nat) (o : Nat) : Option Blob := (HoonMap.get bs o).map (renBlob f)

theorem bypassable_par {br : Bool} {b : Blob} (h : bypassable br b = true) : b.par = [] := by
  obtain ⟨par, body, fin⟩ := b
  cases par <;> cases body <;> cases fin <;> simp_all [bypassable]

/-- The real reads of a chased end are those of the end renamed. -/
theorem finReads_chaseFin {bs : Map Blob} {f : Nat → Nat} {fin fin' : Termin} (hc : chaseFin bs f fin = some fin') :
    Path.finReads fin' = Path.finReads (renFin f fin) := by
  cases fin with
  | clq | eqq | brn | brz =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, -, _, -, rfl⟩ := hc; rfl
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, -, rfl⟩ := hc; rfl
  | lti => simp [chaseFin] at hc
  | bom x =>
    cases x with
    | none => simp only [chaseFin, Option.some.injEq] at hc; subst hc; rfl
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨_, -, rfl⟩ := hc; rfl
  | _ => simp only [chaseFin, Option.some.injEq] at hc; subst hc; rfl

/-- The edges of a chased end are chased edges of the end renamed, with the same branch facts. -/
theorem edgeOuts_chaseFin {bs : Map Blob} {f : Nat → Nat} {fin fin' : Termin} (hc : chaseFin bs f fin = some fin')
    {j' : Jmp} {bo : Option (Nat × Bool)} (h : (j', bo) ∈ edgeOuts fin') :
    ∃ j br j1, (renJmp f j, bo) ∈ edgeOuts (renFin f fin) ∧ chase bs br j = some j1 ∧ j' = renJmp f j1 := by
  cases fin with
  | clq s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o', ho, rfl⟩ := hc
    simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, true, z', by simp [edgeOuts, getJmps, renFin], hz, rfl⟩
    · exact ⟨o, true, o', by simp [edgeOuts, getJmps, renFin], ho, rfl⟩
  | eqq l r z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o', ho, rfl⟩ := hc
    simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, true, z', by simp [edgeOuts, getJmps, renFin], hz, rfl⟩
    · exact ⟨o, true, o', by simp [edgeOuts, getJmps, renFin], ho, rfl⟩
  | brn s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o', ho, rfl⟩ := hc
    simp only [edgeOuts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, true, z', by simp [edgeOuts, renFin], hz, rfl⟩
    · exact ⟨o, true, o', by simp [edgeOuts, renFin], ho, rfl⟩
  | brz s z o =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o', ho, rfl⟩ := hc
    simp only [edgeOuts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, true, z', by simp [edgeOuts, renFin], hz, rfl⟩
    · exact ⟨o, true, o', by simp [edgeOuts, renFin], ho, rfl⟩
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', ht, rfl⟩ := hc
    simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, false, t', by simp [edgeOuts, getJmps, renFin], ht, rfl⟩
  | lti => simp [chaseFin] at hc
  | bom x =>
    cases x with
    | none => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [edgeOuts, getJmps] at h
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨_, -, rfl⟩ := hc; simp [edgeOuts, getJmps] at h
  | _ => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [edgeOuts, getJmps] at h

theorem passFact_mono {G G' : BrFacts} (hG : ∀ s v, G s = some v → G' s = some v) {par : List Nat}
    {args : List (Option Nat)} {r : Nat} {v : Bool} (h : PassFact G par args r v) : PassFact G' par args r v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hG r v h2⟩
  · exact Or.inr ⟨h1, fun a ha e => (h2 a ha e).imp fun s hs => ⟨hs.1, hG s v hs.2⟩⟩


end Chase

/-- **The renaming path carries the poison certificate** from the blocks renamed with no chase
(`renView`) to the finished code: a chased edge is a path of edges through bypassed blocks (no
parameter, no body, no argument into them), along which the facts and the `~` only pass on. -/
theorem poisAnn_rename {bs new : TM Blob} {f : Nat → Nat} {W : Nat → BrFacts → (Nat → Prop) → Prop}
    (hW : PoisAnn (renView bs f) W) (h : renameBlocks bs f = some new) : PoisAnn (HoonMap.get new) W := by
  have get : ∀ k b', HoonMap.get new k = some b' → ∃ b fin, HoonMap.get bs k = some b ∧
      chaseFin bs f b.fin = some fin ∧ b' = ⟨b.par.map f, b.body.map (renPole f), fin⟩ := by
    intro k b' hk
    cases hb : HoonMap.get bs k with
    | none => rw [(Total.renameBlocks_get h k).1 hb] at hk; cases hk
    | some b =>
    obtain ⟨kb, hkb, hkn⟩ := (Total.renameBlocks_get h k).2 b hb
    rw [hkn] at hk
    subst hk
    unfold keepBlock at hkb
    split at hkb
    · cases hkb
    obtain ⟨fin, hfin, e⟩ := Option.map_eq_some_iff.mp hkb
    cases e
    exact ⟨b, fin, rfl, hfin, rfl⟩
  have view : ∀ k b, HoonMap.get bs k = some b → renView bs f k = some (renBlob f b) := fun k b hb => by
    simp [renView, hb]
  refine ⟨hW.start, ?_, ?_, ?_⟩
  · intro o F P b' i p r hw hb hp hr
    obtain ⟨b, fin, hb0, -, rfl⟩ := get o b' hb
    exact hW.body o F P (renBlob f b) i p r hw (view o b hb0) hp hr
  · intro o F P b' r hw hb hr
    obtain ⟨b, fin, hb0, hfin, rfl⟩ := get o b' hb
    exact hW.fin o F P (renBlob f b) r hw (view o b hb0) (by show r ∈ Path.finReads (renFin f b.fin); rw [← finReads_chaseFin hfin]; exact hr)
  · intro o F P b' j' bo bt' hw hb hj hcon hbt
    obtain ⟨b, fin, hb0, hfin, rfl⟩ := get o b' hb
    obtain ⟨j, br, j1, hj0, hc, rfl⟩ := edgeOuts_chaseFin hfin hj
    obtain ⟨bt, -, hbt0, -, rfl⟩ := get _ bt' hbt
    let G0 := addFact (factAt (b.body.map (renPole f)) (b.body.map (renPole f)).length F) bo
    let Q0 := poisAt (b.body.map (renPole f)) P (b.body.map (renPole f)).length
    let Pr : Jmp → Prop := fun t => ∀ c, HoonMap.get bs t.there = some c → ∃ F' P', W t.there F' P' ∧
      (∀ r v, F' r = some v → PassFact G0 (c.par.map f) (renJmp f t).args r v) ∧
      ∀ q, PassPois Q0 (c.par.map f) (renJmp f t).args q → P' q
    have h0 : Pr j := fun c hc0 =>
      hW.edge o F P (renBlob f b) (renJmp f j) bo (renBlob f c) hw (view o b hb0) hj0 hcon (view _ c hc0)
    refine chase_step bs br Pr (fun t c t2 hc1 hby ha ht hP => ?_) j j1 hc h0 bt hbt0
    intro c2 hc2
    have hpar : c.par = [] := bypassable_par hby
    have hbody : c.body = [] := bypassable_body hby
    obtain ⟨F1, P1, hw1, hf1, hp1⟩ := hP c hc1
    have hv1 : renView bs f t.there = some ⟨[], [], Termin.hop (renJmp f t2)⟩ := by
      rw [view _ c hc1]; simp [renBlob, hpar, hbody, ht, renFin]
    obtain ⟨F2, P2, hw2, hf2, hp2⟩ := hW.edge t.there F1 P1 _ (renJmp f t2) Option.none (renBlob f c2) hw1 hv1
      (by simp [edgeOuts, getJmps]) trivial (view _ c2 hc2)
    have ha' : (renJmp f t).args = [] := by simp [renJmp, ha]
    refine ⟨F2, P2, hw2, fun r v hr => passFact_mono ?_ (hf2 r v hr), fun q hq => hp2 q (passPois_mono ?_ hq)⟩
    · intro s w hs
      have := hf1 s w (by simpa [factAt_zero, addFact] using hs)
      rw [hpar, ha'] at this
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · simp at h
    · intro s hs
      exact (show poisAt [] P1 0 s from hp1 s (by rw [hpar, ha']; exact Or.inl ⟨by simp, hs⟩))

/-! ## The flat certificate on a view, and under a renaming -/

theorem poleReads_renPole (g : Noun) (f : Nat → Nat) (p : Pole) :
    poleReads g (renPole f p) = (poleReads g p).map f := by
  cases p <;> simp only [renPole, poleReads, List.map_cons, List.map_nil]
  · split <;> rfl
  · split <;> rfl

theorem finReads_renFin (f : Nat → Nat) (fin : Termin) : finReads (renFin f fin) = (finReads fin).map f := by
  cases fin <;> rfl

theorem movSrc_ren (f : Nat → Nat) (p : Pole) : movSrc (renPole f p) = (movSrc p).map f := by
  cases p <;> rfl

theorem aliasDst_ren (f : Nat → Nat) (p : Pole) : aliasDst (renPole f p) = (aliasDst p).map f := by
  cases p <;> simp [aliasDst, renPole]

theorem getJmps_renFin (f : Nat → Nat) (fin : Termin) : getJmps (renFin f fin) = (getJmps fin).map (renJmp f) := by
  cases fin <;> rfl

/-- **The flat poison certificate on a view** (a lookup of blocks), over ALL its blocks: `PoisFlat` without the
reachability, on the lookup the carries are stated on. -/
structure PoisFlatV (bl : Nat → Option Blob) (Z : Nat → Prop) : Prop where
  /-- a parameter that a jump passes `~`, or a register of `Z`, is in `Z` -/
  pass : ∀ o b j bt a, bl o = some b → j ∈ getJmps b.fin → bl j.there = some bt → a ∈ bt.par.zip j.args →
    (a.2 = Option.none ∨ ∃ r, a.2 = some r ∧ Z r) → Z a.1
  /-- the destination of a `%mov` from a register of `Z` is in `Z` -/
  mov : ∀ o b q s d, bl o = some b → q ∈ b.body → movSrc q = some s → aliasDst q = some d → Z s → Z d
  /-- no op really reads a register of `Z` -/
  body : ∀ o b p r, bl o = some b → p ∈ b.body → r ∈ poleReads (A 1) p → ¬ Z r
  /-- no end really reads a register of `Z` -/
  fin : ∀ o b r, bl o = some b → r ∈ finReads b.fin → ¬ Z r

/-- The states of the certificate that `PoisFlatV` gives: no fact, poison inside `Z`. -/
def flatWV (Z : Nat → Prop) : Nat → BrFacts → (Nat → Prop) → Prop :=
  fun _ F P => F = (fun _ => Option.none) ∧ ∀ r, P r → Z r

/-- **The flat certificate on a view is a poison certificate.** -/
theorem poisAnn_of_flatV {bl : Nat → Option Blob} {Z : Nat → Prop} (h : PoisFlatV bl Z) :
    PoisAnn bl (flatWV Z) where
  start := ⟨rfl, fun _ hr => hr.elim⟩
  body := fun o F P b i p r hW hb hp hr hpo => by
    obtain ⟨-, hP⟩ := hW
    exact h.body o b p r hb (List.mem_of_getElem? hp) hr
      (poisAt_flat hP (fun q s d hq hs hd hz => h.mov o b q s d hb hq hs hd hz) i r hpo)
  fin := fun o F P b r hW hb hr hpo => by
    obtain ⟨-, hP⟩ := hW
    exact h.fin o b r hb hr
      (poisAt_flat hP (fun q s d hq hs hd hz => h.mov o b q s d hb hq hs hd hz) _ r hpo)
  edge := fun o F P b j bo bt hW hb hj _ hbt => by
    obtain ⟨-, hP⟩ := hW
    have hj' := edgeOuts_mem hj
    have hZ : ∀ r, poisAt b.body P b.body.length r → Z r :=
      poisAt_flat hP (fun q s d hq hs hd hz => h.mov o b q s d hb hq hs hd hz) _
    refine ⟨fun _ => Option.none, Z, ⟨rfl, fun _ hr => hr⟩, fun r v hv => (by cases hv), fun q hq => ?_⟩
    rcases hq with ⟨-, hq⟩ | ⟨a, ha, e, h0 | ⟨r, hr, hq⟩⟩
    · exact hZ q hq
    · exact e ▸ h.pass o b j bt a hb hj' hbt ha (Or.inl h0)
    · exact e ▸ h.pass o b j bt a hb hj' hbt ha (Or.inr ⟨r, hr, hZ r hq⟩)

/-- **The flat certificate under a renaming of the registers** that `Z` respects (two registers renamed to one are
both in `Z` or both outside): the image of `Z` is a flat certificate of the renamed blocks.  The renaming need not
be injective (`unproxy` is not). -/
theorem PoisFlatV.ren {bl : Nat → Option Blob} {Z : Nat → Prop} {f : Nat → Nat}
    (hf : ∀ r r', f r = f r' → Z r → Z r') (h : PoisFlatV bl Z) :
    PoisFlatV (fun k => (bl k).map (renBlob f)) fun q => ∃ r, f r = q ∧ Z r := by
  have back : ∀ r, (∃ r', f r' = f r ∧ Z r') → Z r := fun r ⟨r', e, hz⟩ => hf r' r e hz
  have blk : ∀ k b', (bl k).map (renBlob f) = some b' → ∃ b, bl k = some b ∧ b' = renBlob f b := fun k b' hk => by
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨b, hb, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o b' j' bt' a hb hj hbt ha hz
    obtain ⟨b, hb0, rfl⟩ := blk o b' hb
    have hj1 : j' ∈ (getJmps b.fin).map (renJmp f) := by rw [← getJmps_renFin]; exact hj
    obtain ⟨j, hj0, rfl⟩ := List.mem_map.mp hj1
    obtain ⟨bt, hbt0, rfl⟩ := blk _ bt' hbt
    have ha1 : a ∈ (bt.par.zip j.args).map (Prod.map f (Option.map f)) := by
      rw [← List.zip_map]; exact ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha1
    refine ⟨a0.1, rfl, h.pass o b j bt a0 hb0 hj0 hbt0 ha0 ?_⟩
    rcases hz with h0 | ⟨r, hr, hzr⟩
    · left
      cases e : a0.2 with
      | none => rfl
      | some x => simp [Prod.map, e] at h0
    · right
      cases e : a0.2 with
      | none => simp [Prod.map, e] at hr
      | some x =>
        simp only [Prod.map, e, Option.map_some, Option.some.injEq] at hr
        exact ⟨x, rfl, back x (hr ▸ hzr)⟩
  · intro o b' q' s' d' hb hq hs hd hz
    obtain ⟨b, hb0, rfl⟩ := blk o b' hb
    obtain ⟨q, hq0, rfl⟩ := List.mem_map.mp (show q' ∈ b.body.map (renPole f) from hq)
    rw [movSrc_ren] at hs
    rw [aliasDst_ren] at hd
    obtain ⟨s, hs0, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨d, hd0, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨d, rfl, h.mov o b q s d hb0 hq0 hs0 hd0 (back s hz)⟩
  · intro o b' p' r' hb hp hr hz
    obtain ⟨b, hb0, rfl⟩ := blk o b' hb
    obtain ⟨p, hp0, rfl⟩ := List.mem_map.mp (show p' ∈ b.body.map (renPole f) from hp)
    rw [poleReads_renPole] at hr
    obtain ⟨r, hr0, rfl⟩ := List.mem_map.mp hr
    exact h.body o b p r hb0 hp0 hr0 (back r hz)
  · intro o b' r' hb hr hz
    obtain ⟨b, hb0, rfl⟩ := blk o b' hb
    have hr1 : r' ∈ (finReads b.fin).map f := by rw [← finReads_renFin]; exact hr
    obtain ⟨r, hr0, rfl⟩ := List.mem_map.mp hr1
    exact h.fin o b r hb0 hr0 (back r hz)

/-- **`+to-straight` carries the poison certificate**: for a need whose registers are no proxies, the certificate
of the blocks with the entry block moved to `0`, renamed with no chase by the pass's register map behind `unproxy`
(an injective `ρ`), is a certificate of the straight. -/
theorem poisAnn_toStraight {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = Option.none)
    (h : toStraightF cond blocks ned o = some str) :
    ∃ start ρ, HoonMap.get blocks o = some start ∧ RInj ρ ∧ (∀ r ∈ flattenNeed ned, ρ r < str.nargs) ∧
      ∀ W, PoisAnn (renView (HoonMap.put (HoonMap.del blocks o) 0 start) fun r => ρ (unproxy cond r)) W →
        PoisAnn (HoonMap.get str.blocks) W := by
  obtain ⟨start, ρ, hs, hi, hn, hr⟩ := toStraightF_specN hc h
  exact ⟨start, ρ, hs, hi, hn, fun W hW => poisAnn_rename hW hr⟩

/-- **`+to-straight` carries the flat certificate**: for a need whose registers are no proxies, a flat certificate
of the blocks with the entry block moved to `0`, over a set `Z` of registers that `unproxy` respects, gives a poison
certificate of the straight. -/
theorem poisAnn_toStraight_flat {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat}
    {str : Straight TM} (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = Option.none)
    (h : toStraightF cond blocks ned o = some str) {start : Blob} (hs : HoonMap.get blocks o = some start)
    {Z : Nat → Prop} (hu : ∀ r r', unproxy cond r = unproxy cond r' → Z r → Z r')
    (hZ : PoisFlatV (HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start)) Z) :
    ∃ W, PoisAnn (HoonMap.get str.blocks) W := by
  obtain ⟨start', ρ, hs', hi, -, hW⟩ := poisAnn_toStraight hc h
  rw [hs] at hs'
  cases hs'
  have hf : ∀ r r', (fun r => ρ (unproxy cond r)) r = (fun r => ρ (unproxy cond r)) r' → Z r → Z r' :=
    fun r r' e => hu r r' (hi _ _ e)
  exact ⟨_, hW _ (poisAnn_of_flatV (hZ.ren hf))⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.poisAnn_rename
#check @Formalization.SkaModel.Opt.poisAnn_toStraight
#print axioms Formalization.SkaModel.Opt.poisAnn_rename
#print axioms Formalization.SkaModel.Opt.poisAnn_toStraight
#check @Formalization.SkaModel.Opt.poisAnn_toStraight_flat
#print axioms Formalization.SkaModel.Opt.poisAnn_of_flatV
#print axioms Formalization.SkaModel.Opt.PoisFlatV.ren
#print axioms Formalization.SkaModel.Opt.poisAnn_toStraight_flat
