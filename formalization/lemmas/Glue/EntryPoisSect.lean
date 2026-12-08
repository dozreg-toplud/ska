import lemmas.Glue.EntryPoisStep

/-!
# `+sect` on a static poison annotation (track H12, 2026-12-09)

`+sect` (`sectThread`, `Ska/CompLazyRun.lean`) re-points each proxy `k` that a branch made outside the
branches' region from its definition `df` to a fresh register `tn` (`cond k := tn`), makes `tn` a new parameter
of the join `jn` in front, and lets the branch's end pass `df` to it and the other end `~`.  In the view (the
proxies read as their definitions) the blocks after the join, `D` (closed under the jumps), are renamed by the
swap `f` of each `df` and its `tn` (`tn` is fresh); the join gets the parameters `tns` in front, the yes end `o0e`
the arguments `x0` in front, the no end `o1e` the arguments `x1`.

* **`poisCtx_ren_on`** (`Glue/EntryPoisCtx.lean`, generalized here): the blocks of `D` renamed (bodies and ends;
  the join's parameters may change), with extra guards `XG` on `D`.
* **`PoisBlk.addGuard`**: a guard `(t, v)` added to a register `q` that the block does not use (`Untouched`)
  wherever its facts do not refute the guard, passed to targets that carry it, `t` neither written nor a target's
  parameter.  At `+sect`: `tn` (`~` from one end) and `df` (passed on by the other) get `(rC, side)`, `rC` the
  fork's flag (`sectG`).
* **`passFactS_ext`**: a fact through a pass whose parameters `tns` are extended in front (the arguments in front
  pass the swapped registers).
* **`PoisBlk.sectEnd`**: an end of the branches against the new join, from its old conditions.
* **`poisCtx_sect`**: the static annotation after `+sect`'s threading, on the lookup.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path

/-! ## A guard on a register the block does not use -/

/-- `q` is not used in `b`: no op reads it or moves it, its end reads it not, and no jump passes it. -/
def Untouched (b : Blob) (q : Nat) : Prop :=
  (∀ (i : Nat) (p : Pole), b.body[i]? = some p → q ∉ poleReads (A 1) p ∧ movSrc p ≠ some q) ∧ q ∉ finReads b.fin ∧
    ∀ j ∈ getJmps b.fin, some q ∉ j.args

/-- `~` from a register that no op moves from stays in that register. -/
theorem poisAt_self {body : List Pole} {q : Nat} (hm : ∀ (i : Nat) (p : Pole), body[i]? = some p → movSrc p ≠ some q) :
    ∀ {i r}, poisAt body (· = q) i r → r = q
  | 0, r, h => h
  | i + 1, r, h => by
    cases hb : body[i]? with
    | none => simp only [poisAt, hb] at h; exact poisAt_self hm h
    | some p =>
      simp only [poisAt, hb] at h
      by_cases ha : aliasDst p = some r
      · rw [if_pos ha] at h
        obtain ⟨s, hs, h⟩ := h
        have e := poisAt_self hm h
        rw [e] at hs
        exact absurd hs (hm i p hb)
      · rw [if_neg ha] at h; exact poisAt_self hm h

/-- **A guard added on registers the block does not use** wherever its facts do not refute the guard; its
targets carry the guard, whose register the block does not write and is no target's parameter. -/
theorem PoisBlk.addGuard {bl : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G X : Nat → Nat → Bool → Prop} {b : Blob} (H : PoisBlk bl ctx gd F G b)
    (hU : ∀ q t v, X q t v → F t ≠ some (!v) → Untouched b q)
    (hT : ∀ q t v j bo bt, X q t v → F t ≠ some (!v) → (j, bo) ∈ edgeOuts b.fin → bl j.there = some bt →
      gd j.there q t v ∧ t ∉ bt.par ∧ NoWriteBefore b.body b.body.length t) :
    PoisBlk bl ctx gd F (fun q t v => G q t v ∨ X q t v) b where
  body := fun i p r q t v hp hr hpo hg => by
    rcases hg with hg | hg
    · exact H.body i p r q t v hp hr hpo hg
    · by_cases hc : F t = some (!v)
      · exact hc
      · have hu := hU q t v hg hc
        have e := poisAt_self (fun i p h => (hu.1 i p h).2) hpo
        rw [e] at hr
        exact absurd hr (hu.1 i p hp).1
  fin := fun r q t v hr hpo hg => by
    rcases hg with hg | hg
    · exact H.fin r q t v hr hpo hg
    · by_cases hc : F t = some (!v)
      · exact hc
      · have hu := hU q t v hg hc
        have e := poisAt_self (fun i p h => (hu.1 i p h).2) hpo
        rw [e] at hr
        exact absurd hr hu.2.1
  edgeCtx := H.edgeCtx
  edgeNone := H.edgeNone
  edgeGuard := fun j bo bt q t v x hj hg hne hcon hbt hx => by
    rcases hg with hg | hg
    · exact H.edgeGuard j bo bt q t v x hj hg hne hcon hbt hx
    · have hu := hU q t v hg hne
      have hm : ∀ (i : Nat) (p : Pole), b.body[i]? = some p → movSrc p ≠ some q := fun i p h => (hu.1 i p h).2
      obtain ⟨hgt, htp, hw⟩ := hT q t v j bo bt hg hne hj hbt
      rcases hx with ⟨hxp, hpo⟩ | ⟨r, hm', hpo⟩
      · have e := poisAt_self hm hpo
        rw [e]
        have h1 : factAt b.body b.body.length (addFact F (some (t, v))) t = some v := by
          unfold factAt; rw [if_pos hw]; simp [addFact]
        refine ⟨t, v, hgt, Or.inl ⟨htp, ?_⟩, fun h => absurd h htp⟩
        cases bo with
        | none => exact h1
        | some sb =>
          obtain ⟨s, w⟩ := sb
          simp only [addFact]
          by_cases hts : t = s
          · rw [if_pos hts]
            subst hts
            have hc : factAt b.body b.body.length (addFact F (some (t, v))) t ≠ some (!w) := hcon
            rw [h1] at hc
            cases v <;> cases w <;> first | rfl | exact absurd rfl hc
          · rw [if_neg hts]; exact h1
      · have e := poisAt_self hm hpo
        rw [e] at hm'
        exact absurd (List.of_mem_zip hm').2 (hu.2.2 j (edgeOuts_mem hj))

/-! ## The pass with parameters in front -/

/-- In a zip whose keys are distinct, a key has one value. -/
theorem mem_zip_nodup : ∀ {l : List Nat} {m : List (Option Nat)}, l.Nodup → ∀ {k : Nat} {y y' : Option Nat},
    (k, y) ∈ l.zip m → (k, y') ∈ l.zip m → y = y'
  | [], _, _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp at h1
  | a :: l, c :: m, hnd, k, y, y', h1, h2 => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    rcases h1 with ⟨e1, f1⟩ | h1 <;> rcases h2 with ⟨e2, f2⟩ | h2
    · rw [f1, f2]
    · rw [e1] at h2; exact absurd (List.of_mem_zip h2).1 ha
    · rw [e2] at h1; exact absurd (List.of_mem_zip h1).1 ha
    · exact mem_zip_nodup (List.nodup_cons.mp hnd).2 h1 h2

/-- **A fact through a pass with the parameters `tns` in front** (`+sect`'s join): the swap `f` fixes the old
parameters and moves the new ones; a register the facts tell and `f` moves is passed in front to its image. -/
theorem passFactS_ext {G : BrFacts} {par : List Nat} {as : List (Option Nat)} {s : Nat} {v : Bool}
    (h : PassFactS G par as s v) {f : Nat → Nat} (hf : Comp.Inj f) {tns : List Nat} {xs : List (Option Nat)}
    (hlen : tns.length = xs.length) (hnd : tns.Nodup) (hfix : ∀ r ∈ par, f r = r) (htp : ∀ r ∈ tns, r ∉ par)
    (htf : ∀ r ∈ tns, f r ≠ r) (hA : ∀ s v, G s = some v → f s ≠ s → (f s, some s) ∈ tns.zip xs) :
    PassFactS G (tns ++ par) (xs ++ as) (f s) v := by
  unfold PassFactS PassFact
  rw [List.zip_append hlen]
  rcases h with ⟨⟨hn, hg⟩ | ⟨hp, hall⟩, h2⟩
  · by_cases fs : f s = s
    · rw [fs]
      have hst : s ∉ tns := fun hs => htf s hs fs
      refine ⟨Or.inl ⟨fun hm => ?_, hg⟩, fun hm => ?_⟩ <;>
        rcases List.mem_append.mp hm with hm | hm <;> first | exact (hst hm).elim | exact (hn hm).elim
    · have hz := hA s v hg fs
      have hft : f s ∈ tns := (List.of_mem_zip hz).1
      refine ⟨Or.inr ⟨List.mem_append.mpr (Or.inl hft), fun c hc e => ?_⟩,
        fun _ => ⟨_, List.mem_append.mpr (Or.inl hz), rfl⟩⟩
      obtain ⟨c1, c2⟩ := c
      simp only at e; subst e
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨s, mem_zip_nodup hnd hc hz, hg⟩
      · exact absurd (hf _ _ (hfix _ (List.of_mem_zip hc).1)) fs
  · have fs : f s = s := hfix s hp
    rw [fs]
    have hst : s ∉ tns := fun hs => htp s hs hp
    refine ⟨Or.inr ⟨List.mem_append.mpr (Or.inr hp), fun c hc e => ?_⟩, fun _ => ?_⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact absurd (e ▸ (List.of_mem_zip hc).1) hst
      · exact hall c hc e
    · obtain ⟨c, hc, e⟩ := h2 hp
      exact ⟨c, List.mem_append.mpr (Or.inr hc), e⟩

/-! ## An end of the branches against the new join -/

/-- **An end of the branches against `+sect`'s join** (`o0e` / `o1e`): the end `b` hops to `jn` with `as`; after
`+sect` it passes `xs ++ as` and the join has the parameters `tns ++ bj.par`, its facts and guards renamed by `f`
(`hctx`, `hgd`) and the extra guards `hN` on the registers the end passes `~` or passes on.  The facts, guard facts
and poisoned registers of the end that `f` moves are the definitions it passes (`hA`, `hAg`, `hP`). -/
theorem PoisBlk.sectEnd {bl bl' : Nat → Option Blob} {ctx ctx' : Nat → BrFacts}
    {gd gd' : Nat → Nat → Nat → Bool → Prop} {F : BrFacts} {G : Nat → Nat → Bool → Prop} {b : Blob}
    (H : PoisBlk bl ctx gd F G b) {f : Nat → Nat} (hf : Comp.Inj f) {jn : Nat} {as : List (Option Nat)}
    (hfin : b.fin = Termin.hop ⟨as, jn⟩) {bj bj' : Blob} (hbj : bl jn = some bj) (hbj' : bl' jn = some bj')
    {tns : List Nat} {xs : List (Option Nat)} (hpar : bj'.par = tns ++ bj.par) (hlen : tns.length = xs.length)
    (hnd : tns.Nodup) (hfix : ∀ r ∈ bj.par, f r = r) (htp : ∀ r ∈ tns, r ∉ bj.par) (htf : ∀ r ∈ tns, f r ≠ r)
    (hctx : ∀ t v, ctx' jn t = some v → ∃ s, f s = t ∧ ctx jn s = some v)
    (hgd : ∀ x t v, gd jn x t v → gd' jn (f x) (f t) v)
    (hxs : ∀ x r, (x, some r) ∈ tns.zip xs → f r = x)
    (hA : ∀ s v, F s = some v → f s ≠ s → (f s, some s) ∈ tns.zip xs)
    (hAg : ∀ q t v, G q t v → f t ≠ t → (f t, some t) ∈ tns.zip xs)
    (hP : ∀ q t v x, G q t v → poisAt b.body (· = q) b.body.length x → f x ≠ x → (f x, some x) ∈ tns.zip xs)
    (hN : ∀ x, ((x, Option.none) ∈ tns.zip xs ∨ (f x, some x) ∈ tns.zip xs) → ∃ t v, gd' jn x t v ∧ t ∉ tns ∧
      t ∉ bj.par ∧ NoWriteBefore b.body b.body.length t ∧ F t = some v) :
    PoisBlk bl' ctx' gd' F G { b with fin := Termin.hop ⟨xs ++ as, jn⟩ } := by
  have hj0 : (⟨as, jn⟩, Option.none) ∈ edgeOuts b.fin := by rw [hfin]; simp [edgeOuts, getJmps]
  have hedge : ∀ j bo, (j, bo) ∈ edgeOuts (Termin.hop ⟨xs ++ as, jn⟩) → j = ⟨xs ++ as, jn⟩ ∧ bo = Option.none :=
    fun j bo h => by simp [edgeOuts, getJmps] at h; exact ⟨h.1, h.2⟩
  have hnp : ∀ x, x ∉ tns ++ bj.par → x ∉ bj.par := fun x h hx => h (List.mem_append.mpr (Or.inr hx))
  -- the facts after the body, with a guard fact or not: what `f` moves is passed in front
  have hAF : ∀ s v, factAt b.body b.body.length F s = some v → f s ≠ s → (f s, some s) ∈ tns.zip xs :=
    fun s v e => hA s v (factAt_some e).2
  have hAG : ∀ q t v, G q t v → ∀ s w, factAt b.body b.body.length (addFact F (some (t, v))) s = some w →
      f s ≠ s → (f s, some s) ∈ tns.zip xs := fun q t v hg s w e fs => by
    have e' := (factAt_some e).2
    simp only [addFact] at e'
    by_cases hs : s = t
    · subst hs; exact hAg q s v hg fs
    · rw [if_neg hs] at e'; exact hA s w e' fs
  refine ⟨H.body, fun r q t v hr => absurd hr (by simp [finReads]), ?_, ?_, ?_⟩
  · intro j bo bt t v hj hcon hbt hct
    obtain ⟨rfl, rfl⟩ := hedge j bo hj
    change bl' jn = some bt at hbt
    rw [hbj'] at hbt; cases hbt
    obtain ⟨s, rfl, hs⟩ := hctx t v hct
    have hp := H.edgeCtx ⟨as, jn⟩ Option.none bj s v hj0 trivial hbj hs
    rw [hpar]
    exact passFactS_ext hp hf hlen hnd hfix htp htf hAF
  · intro j bo bt x hj hcon hbt hx
    obtain ⟨rfl, rfl⟩ := hedge j bo hj
    change bl' jn = some bt at hbt
    rw [hbj'] at hbt; cases hbt
    rw [hpar] at hx ⊢
    have hx' : (x, Option.none) ∈ tns.zip xs ++ bj.par.zip as := by rw [← List.zip_append hlen]; exact hx
    rcases List.mem_append.mp hx' with hx' | hx'
    · obtain ⟨t, v, hg, htn, htj, hw, hF⟩ := hN x (Or.inl hx')
      refine ⟨t, v, hg, Or.inl ⟨fun hm => ?_, ?_⟩, fun hm => ?_⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact htn hm
        · exact htj hm
      · show factAt b.body b.body.length F t = some v
        unfold factAt; rw [if_pos hw]; exact hF
      · exfalso; rcases List.mem_append.mp hm with hm | hm
        · exact htn hm
        · exact htj hm
    · obtain ⟨t, v, hg, hp⟩ := H.edgeNone ⟨as, jn⟩ Option.none bj x hj0 trivial hbj hx'
      have fx : f x = x := hfix x (List.of_mem_zip hx').1
      exact ⟨f t, v, fx ▸ hgd x t v hg, passFactS_ext hp hf hlen hnd hfix htp htf hAF⟩
  · intro j bo bt q t v x hj hg hne hcon hbt hx
    obtain ⟨rfl, rfl⟩ := hedge j bo hj
    change bl' jn = some bt at hbt
    rw [hbj'] at hbt; cases hbt
    rw [hpar] at hx ⊢
    have ext := fun {s : Nat} {w : Bool} (hp : PassFactS (factAt b.body b.body.length (addFact F (some (t, v))))
        bj.par as s w) => passFactS_ext hp hf hlen hnd hfix htp htf (hAG q t v hg)
    rcases hx with ⟨hxp, hpo⟩ | ⟨r, hm, hpo⟩
    · by_cases fx : f x = x
      · obtain ⟨t', v', hg', hp⟩ := H.edgeGuard ⟨as, jn⟩ Option.none bj q t v x hj0 hg hne trivial hbj
          (Or.inl ⟨hnp x hxp, hpo⟩)
        exact ⟨f t', v', fx ▸ hgd x t' v' hg', ext hp⟩
      · obtain ⟨t2, v2, hg2, htn, htj, hw, hF⟩ := hN x (Or.inr (hP q t v x hg hpo fx))
        refine ⟨t2, v2, hg2, Or.inl ⟨fun hm => ?_, ?_⟩, fun hm => ?_⟩
        · rcases List.mem_append.mp hm with hm | hm
          · exact htn hm
          · exact htj hm
        · show factAt b.body b.body.length (addFact F (some (t, v))) t2 = some v2
          unfold factAt; rw [if_pos hw]
          simp only [addFact]
          by_cases ht : t2 = t
          · rw [if_pos ht]; subst ht
            cases v <;> cases v2 <;> first | rfl | exact absurd hF hne
          · rw [if_neg ht]; exact hF
        · exfalso; rcases List.mem_append.mp hm with hm | hm
          · exact htn hm
          · exact htj hm
    · have hm' : (x, some r) ∈ tns.zip xs ++ bj.par.zip as := by rw [← List.zip_append hlen]; exact hm
      rcases List.mem_append.mp hm' with hm' | hm'
      · have fr : f r = x := hxs x r hm'
        have hrp : r ∉ bj.par := fun hr => by
          rw [hfix r hr] at fr; subst fr
          exact htp r (List.of_mem_zip hm').1 hr
        obtain ⟨t', v', hg', hp⟩ := H.edgeGuard ⟨as, jn⟩ Option.none bj q t v r hj0 hg hne trivial hbj
          (Or.inl ⟨hrp, hpo⟩)
        exact ⟨f t', v', fr ▸ hgd r t' v' hg', ext hp⟩
      · obtain ⟨t', v', hg', hp⟩ := H.edgeGuard ⟨as, jn⟩ Option.none bj q t v x hj0 hg hne trivial hbj
          (Or.inr ⟨r, hm', hpo⟩)
        have fx : f x = x := hfix x (List.of_mem_zip hm').1
        exact ⟨f t', v', fx ▸ hgd x t' v' hg', ext hp⟩

/-! ## `+sect` on the lookup -/

/-- **The guards `+sect` adds after the join**: a register that may hold `~` there because the yes end (arguments
in front `x0`, where `rC` is `v0`) passes `~` to it or passes it on (a definition `df` whose image `f df` it
passes `df` to), has the guard `(rC, v0)`; the same for the no end (`x1`, `v1`). -/
def sectG (f : Nat → Nat) (rC : Nat) (tns : List Nat) (x0 x1 : List (Option Nat)) (v0 v1 : Bool) :
    Nat → Nat → Bool → Prop := fun x t v => t = rC ∧
  ((v = v0 ∧ ((x, Option.none) ∈ tns.zip x0 ∨ (f x, some x) ∈ tns.zip x0)) ∨
    (v = v1 ∧ ((x, Option.none) ∈ tns.zip x1 ∨ (f x, some x) ∈ tns.zip x1)))

/-- **The static annotation after `+sect`'s threading**, on the lookup.  Old: `bl` with `PoisCtx bl Rq ctx gd`;
`D` the blocks after the join `jn` (closed under the jumps; no block of `D` jumps to `jn`), the ends `o0e`, `o1e`
outside `D` hop to `jn` with `a0`, `a1`.  New: `bl'`, the blocks of `D` renamed by the swap `f` (injective,
fixes the join's parameters, moves the new ones `tns`), the join with the parameters `tns ++ bj.par`, the ends
with the arguments `x0 ++ a0`, `x1 ++ a1` (each `some df` passes a definition to its image), the rest unchanged.
Facts and guards renamed on `D`, with the guards `sectG` (the fork's flag `rC`, `v0` at the yes end, `v1` at the
no end).  Carried from the run: `rC` neither written nor a parameter on `D` (`hrD`), its side told and kept at
the ends (`hr0`, `hw0`, `hr1`, `hw1`); on `D` a register with a guard of `sectG` is not used where the facts do not
refute it (`hU`: the reads of a re-pointed proxy are in the blocks behind the fork's re-test); at the ends, what
`f` moves among the facts, guard facts and poisoned registers is passed (`hA*`, `hAg*`, `hP*`); the other blocks
that jump into `D` are the caller's (`hB`). -/
theorem poisCtx_sect {bl bl' : Nat → Option Blob} {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts}
    {gd : Nat → Nat → Nat → Bool → Prop} (h : PoisCtx bl Rq ctx gd) {f : Nat → Nat} (hf : Comp.Inj f)
    {D : Nat → Prop} [DecidablePred D]
    (hD : ∀ o b, D o → bl o = some b → ∀ j bo, (j, bo) ∈ edgeOuts b.fin → D j.there)
    {jn o0e o1e : Nat} (hjD : D jn) (h0D : ¬ D o0e) (h1D : ¬ D o1e)
    (hnj : ∀ o b j bo, D o → bl o = some b → (j, bo) ∈ edgeOuts b.fin → j.there ≠ jn)
    {bj b0 b1 : Blob} {a0 a1 : List (Option Nat)} (hbj : bl jn = some bj) (hb0 : bl o0e = some b0)
    (hb1 : bl o1e = some b1) (hf0 : b0.fin = Termin.hop ⟨a0, jn⟩) (hf1 : b1.fin = Termin.hop ⟨a1, jn⟩)
    {tns : List Nat} {x0 x1 : List (Option Nat)} (hl0 : tns.length = x0.length) (hl1 : tns.length = x1.length)
    (hnd : tns.Nodup) (hfix : ∀ r ∈ bj.par, f r = r) (htp : ∀ r ∈ tns, r ∉ bj.par) (htf : ∀ r ∈ tns, f r ≠ r)
    (hx0 : ∀ x r, (x, some r) ∈ tns.zip x0 → f r = x) (hx1 : ∀ x r, (x, some r) ∈ tns.zip x1 → f r = x)
    (hbl0 : bl' o0e = some { b0 with fin := Termin.hop ⟨x0 ++ a0, jn⟩ })
    (hbl1 : bl' o1e = some { b1 with fin := Termin.hop ⟨x1 ++ a1, jn⟩ })
    (hblj : bl' jn = some { Comp.renBlob f bj with par := tns ++ bj.par })
    (hblD : ∀ o, D o → o ≠ jn → bl' o = (bl o).map (Comp.renBlob f))
    (hblO : ∀ o, ¬ D o → o ≠ o0e → o ≠ o1e → bl' o = bl o)
    {rC : Nat} {v0 v1 : Bool} (hfr : f rC = rC)
    (hrD : ∀ o b, D o → bl o = some b → rC ∉ b.par ∧ NoWriteBefore b.body b.body.length rC)
    (hrt : rC ∉ tns) (hrj : rC ∉ bj.par)
    (hr0 : ctx o0e rC = some v0) (hw0 : NoWriteBefore b0.body b0.body.length rC)
    (hr1 : ctx o1e rC = some v1) (hw1 : NoWriteBefore b1.body b1.body.length rC)
    (hA0 : ∀ s v, ctx o0e s = some v → f s ≠ s → (f s, some s) ∈ tns.zip x0)
    (hA1 : ∀ s v, ctx o1e s = some v → f s ≠ s → (f s, some s) ∈ tns.zip x1)
    (hAg0 : ∀ q t v, gd o0e q t v → f t ≠ t → (f t, some t) ∈ tns.zip x0)
    (hAg1 : ∀ q t v, gd o1e q t v → f t ≠ t → (f t, some t) ∈ tns.zip x1)
    (hP0 : ∀ q t v x, gd o0e q t v → poisAt b0.body (· = q) b0.body.length x → f x ≠ x → (f x, some x) ∈ tns.zip x0)
    (hP1 : ∀ q t v x, gd o1e q t v → poisAt b1.body (· = q) b1.body.length x → f x ≠ x → (f x, some x) ∈ tns.zip x1)
    (hU : ∀ o b' x v, D o → bl' o = some b' → sectG f rC tns x0 x1 v0 v1 x rC v → ctx o rC ≠ some (!v) →
      Untouched b' x)
    (hB : ∀ o b, ¬ D o → o ≠ o0e → o ≠ o1e → bl o = some b → (∃ j bo, (j, bo) ∈ edgeOuts b.fin ∧ D j.there) →
      PoisBlk bl' (renOn D ctx fun o => renFacts f (ctx o))
        (renOn D gd fun o x t v => renGd f gd o x t v ∨ sectG f rC tns x0 x1 v0 v1 x t v) (ctx o) (gd o) b) :
    PoisCtx bl' (renOn D Rq fun o => (Rq o).map (renFacts f)) (renOn D ctx fun o => renFacts f (ctx o))
      (renOn D gd fun o x t v => renGd f gd o x t v ∨ sectG f rC tns x0 x1 v0 v1 x t v) := by
  have hjc : renOn D ctx (fun o => renFacts f (ctx o)) jn = renFacts f (ctx jn) := if_pos hjD
  have hctx : ∀ t v, renOn D ctx (fun o => renFacts f (ctx o)) jn t = some v → ∃ s, f s = t ∧ ctx jn s = some v :=
    fun t v e => by rw [hjc] at e; exact renF_some (renF_renFacts hf (ctx jn)) e
  have hgd : ∀ x t v, gd jn x t v →
      renOn D gd (fun o x t v => renGd f gd o x t v ∨ sectG f rC tns x0 x1 v0 v1 x t v) jn (f x) (f t) v :=
    fun x t v e => by unfold renOn; rw [if_pos hjD]; exact Or.inl ⟨x, t, rfl, rfl, e⟩
  have hgX : ∀ o x t v, D o → sectG f rC tns x0 x1 v0 v1 x t v →
      renOn D gd (fun o x t v => renGd f gd o x t v ∨ sectG f rC tns x0 x1 v0 v1 x t v) o x t v :=
    fun o x t v hDo e => by unfold renOn; rw [if_pos hDo]; exact Or.inr e
  have hjD' : ∀ o b j bo, D o → bl o = some b → (j, bo) ∈ edgeOuts b.fin → bl' j.there = (bl j.there).map (Comp.renBlob f) :=
    fun o b j bo hDo hb hj => hblD j.there (hD o b hDo hb j bo hj) (hnj o b j bo hDo hb hj)
  refine poisCtx_ren_on h hf hD (fun o b' hDo hb' => ?_) hjD' (fun o b' hDo hb' => ?_) (fun o b' hDo hb' H => ?_)
    (fun o b' hDo hb' hc => ?_)
  · -- the blocks of `D`: renamed (the join with its new parameters)
    by_cases hoj : o = jn
    · subst hoj; rw [hblj] at hb'; cases hb'; exact ⟨bj, hbj, rfl, rfl⟩
    · rw [hblD o hDo hoj] at hb'
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact ⟨b, hb, rfl, rfl⟩
  · -- the blocks outside keep their parameters
    by_cases h0 : o = o0e
    · subst h0; rw [hbl0] at hb'; cases hb'; exact ⟨b0, hb0, rfl⟩
    by_cases h1 : o = o1e
    · subst h1; rw [hbl1] at hb'; cases hb'; exact ⟨b1, hb1, rfl⟩
    · rw [hblO o hDo h0 h1] at hb'; exact ⟨b', hb', rfl⟩
  · -- the guards of `sectG` on `D`
    have hrf : renFacts f (ctx o) rC = ctx o rC := by
      have := (renF_renFacts hf (ctx o)).1 rC; rwa [hfr] at this
    obtain ⟨b, hb, eb, ef⟩ : ∃ b, bl o = some b ∧ b'.body = (Comp.renBlob f b).body ∧
        b'.fin = (Comp.renBlob f b).fin := by
      by_cases hoj : o = jn
      · subst hoj; rw [hblj] at hb'; cases hb'; exact ⟨bj, hbj, rfl, rfl⟩
      · rw [hblD o hDo hoj] at hb'
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
        exact ⟨b, hb, rfl, rfl⟩
    refine H.addGuard (fun q t v hX hne => ?_) fun q t v j bo bt hX hne hj hbt => ?_
    · have ht : t = rC := hX.1
      rw [ht] at hX hne
      exact hU o b' q v hDo hb' hX (by rw [← hrf]; exact hne)
    · have ht : t = rC := hX.1
      rw [ht] at hX hne ⊢
      rw [ef] at hj
      obtain ⟨j0, bo0, hj0, rfl, -⟩ := edgeOuts_renFin (f := f) (fin := b.fin) hj
      change bl' j0.there = some bt at hbt
      have hDt := hD o b hDo hb j0 bo0 hj0
      rw [hjD' o b j0 bo0 hDo hb hj0] at hbt
      obtain ⟨bt0, hbt0, rfl⟩ := Option.map_eq_some_iff.mp hbt
      refine ⟨hgX _ q rC v hDt hX, fun hm => ?_, ?_⟩
      · obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
        rw [← hfr] at e
        rw [hf _ _ e] at hy
        exact (hrD _ bt0 hDt hbt0).1 hy
      · rw [eb]
        have := (nwb_ren_iff hf b.body b.body.length rC).mpr (hrD o b hDo hb).2
        rw [hfr] at this
        simpa [Comp.renBlob] using this
  · -- the ends, against the new join; the other blocks unchanged or the caller's
    by_cases h0 : o = o0e
    · subst h0; rw [hbl0] at hb'; cases hb'
      refine (h.blk o b0 hb0).sectEnd hf hf0 hbj hblj rfl hl0 hnd hfix htp htf hctx hgd hx0 hA0 hAg0 hP0
        fun x hx => ⟨rC, v0, hgX jn x rC v0 hjD ⟨rfl, Or.inl ⟨rfl, hx⟩⟩, hrt, hrj, hw0, hr0⟩
    by_cases h1 : o = o1e
    · subst h1; rw [hbl1] at hb'; cases hb'
      refine (h.blk o b1 hb1).sectEnd hf hf1 hbj hblj rfl hl1 hnd hfix htp htf hctx hgd hx1 hA1 hAg1 hP1
        fun x hx => ⟨rC, v1, hgX jn x rC v1 hjD ⟨rfl, Or.inr ⟨rfl, hx⟩⟩, hrt, hrj, hw1, hr1⟩
    · have e := hblO o hDo h0 h1
      rw [e] at hb'
      rcases hc with hc | hc
      · exact absurd hb' hc
      · exact hB o b' hDo h0 h1 hb' hc

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.Untouched
open Formalization SkaModel Glue in
#check @Glue.poisAt_self
open Formalization SkaModel Glue in
#check @Glue.PoisBlk.addGuard
open Formalization SkaModel Glue in
#check @Glue.mem_zip_nodup
open Formalization SkaModel Glue in
#check @Glue.passFactS_ext
open Formalization SkaModel Glue in
#check @Glue.PoisBlk.sectEnd
open Formalization SkaModel Glue in
#check @Glue.sectG
open Formalization SkaModel Glue in
#check @Glue.poisCtx_sect
