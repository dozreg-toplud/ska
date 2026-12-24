import lemmas.Link.ModelEq.SwitchC

/-!
# The walk of `+switch-chains`: the case lemmas for the entry of the bell `^9` (helper k31, for track L2M)

On the twin `switchWalkC`, `switchTagC`, `switchPlainC` of `lemmas/Link/ModelEq/SwitchC.lean` as it stands:

* `switchWalkC_cases`: one step of the walk as its four ways, in the order of the Nock's tests;
* `switchTagC_some`, `switchPlainC_some`: where the two steps return, their list is a cons, every bind returned, and
  the result is written out.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon
open SkaModel.TotOpt.Opt (STest SPlain SCase stree)

section sets

variable {S : Type} [HoonSet S]

/-- **One step of the walk**, where it returns: the block is in `done`; a tag chain of four tests or more; no such
chain and a short plain chain; no such chain and a plain chain of four or more.  (Four ways and not five: a tag chain
that is short always goes on to the plain chain.) -/
theorem switchWalkC_cases {u : Nat → Nat} {bl : BlM} {rev : RevM} {fuel o : Nat} {rest : List Nat} {out : BlM}
    {done : S} {nex : Nat} {rs : BlM} (h : switchWalkC u bl rev fuel (o :: rest) out done nex = some rs) :
    (o ∈ HoonSet.toList done ∧ switchWalkC u bl rev fuel rest out done nex = some rs) ∨
    (¬ o ∈ HoonSet.toList done ∧ ∃ cs, chainOfU u bl rev fuel o = some cs ∧
      ((cs.length ≥ 4 ∧ ∃ out' done', switchTagC bl out fuel o cs done = some (out', done') ∧
          switchWalkC u bl rev fuel rest out' done' nex = some rs) ∨
       (¬ cs.length ≥ 4 ∧ ∃ ps, plainsOfU u bl rev fuel o = some ps ∧
          ((ps.length < 4 ∧ switchWalkC u bl rev fuel rest out done nex = some rs) ∨
           (¬ ps.length < 4 ∧ ∃ out' done' nex', switchPlainC bl out fuel o ps done nex = some (out', done', nex') ∧
              switchWalkC u bl rev fuel rest out' done' nex' = some rs))))) := by
  rw [switchWalkC] at h
  by_cases h1 : o ∈ HoonSet.toList done
  · rw [if_pos h1] at h; exact Or.inl ⟨h1, h⟩
  · rw [if_neg h1] at h
    refine Or.inr ⟨h1, ?_⟩
    obtain ⟨cs, h2, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨cs, h2, ?_⟩
    by_cases h3 : cs.length ≥ 4
    · rw [if_pos h3] at h
      obtain ⟨⟨out', done'⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
      exact Or.inl ⟨h3, out', done', h4, h⟩
    · rw [if_neg h3] at h
      obtain ⟨ps, h4, h⟩ := Option.bind_eq_some_iff.1 h
      refine Or.inr ⟨h3, ps, h4, ?_⟩
      by_cases h5 : ps.length < 4
      · rw [if_pos h5] at h; exact Or.inl ⟨h5, h⟩
      · rw [if_neg h5] at h
        obtain ⟨⟨out', done', nex'⟩, h6, h⟩ := Option.bind_eq_some_iff.1 h
        exact Or.inr ⟨h5, out', done', nex', h6, h⟩

/-- **The step of a tag chain**, where it returns. -/
theorem switchTagC_some {bl out : BlM} {fuel o : Nat} {cs : List STest} {done : S} {r : BlM × S}
    (h : switchTagC bl out fuel o cs done = some r) :
    ∃ t0 tl nb nf ids' nout b, cs = t0 :: tl ∧
      stree t0.d ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss fuel
          (casesC S ((t0 :: tl).map fun t => ⟨t.c, t.hit, t.r⟩))
          (tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss)
          ((tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss).foldl HoonMap.del out)
        = some (nb, nf, ids', nout) ∧
      HoonMap.get bl o = some b ∧
      r = (HoonMap.put (HoonMap.put nout t0.y ⟨[], Pole.hed t0.s t0.d :: nb, nf⟩) o
            { b with fin := Termin.clq t0.s ⟨[], t0.y⟩
                              ⟨[], ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss⟩ },
          (tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss).foldl HoonSet.put done) := by
  cases cs with
  | nil => cases h
  | cons t0 tl =>
    unfold switchTagC at h
    obtain ⟨⟨nb, nf, ids', nout⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, h2, h⟩ := Option.map_eq_some_iff.1 h
    exact ⟨t0, tl, nb, nf, ids', nout, b, rfl, h1, h2, h.symm⟩

/-- **The step of a plain chain**, where it returns. -/
theorem switchPlainC_some {bl out : BlM} {fuel o : Nat} {ps : List (Nat × SPlain)} {done : S} {nex : Nat}
    {r : BlM × S × Nat} (h : switchPlainC bl out fuel o ps done nex = some r) :
    ∃ p0 pl ids nex' nb nf ids' nout b, ps = p0 :: pl ∧
      ¬ 2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length < 2 ∧
      freshIdsC (2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length - 2 + 1)
          ((pl.map Prod.fst).take
            (2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length - 2))
          (2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length - 2) nex
        = some (ids, nex') ∧
      stree p0.2.d ((p0 :: pl).getLast (List.cons_ne_nil _ _)).2.miss fuel
          (casesC S ((p0 :: pl).map fun t => ⟨t.2.c, t.2.hit, t.2.r⟩)) ids
          ((pl.map Prod.fst).foldl HoonMap.del out)
        = some (nb, nf, ids', nout) ∧
      HoonMap.get bl o = some b ∧
      r = (HoonMap.put nout o ⟨b.par, (b.body.filter fun op => match op with
              | Pole.imm _ dd => !(dd = p0.2.r)
              | _ => true) ++ nb, nf⟩,
          (pl.map Prod.fst).foldl HoonSet.put done, nex') := by
  cases ps with
  | nil => cases h
  | cons p0 pl =>
    unfold switchPlainC at h
    by_cases hl : 2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length < 2
    · simp only [if_pos hl] at h; cases h
    · simp only [if_neg hl] at h
      obtain ⟨⟨ids, nex'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨nb, nf, ids', nout⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h3, h⟩ := Option.map_eq_some_iff.1 h
      exact ⟨p0, pl, ids, nex', nb, nf, ids', nout, b, rfl, hl, h1, h2, h3, h.symm⟩

/-- **One step of the walk with both steps written out**: the form that the generated script splits by one `rcases`.
The lengths and the members of `done` are written as the run leaves them, so that its tests are settled where they stand. -/
theorem switchWalkC_step {u : Nat → Nat} {bl : BlM} {rev : RevM} {fuel o : Nat} {rest : List Nat} {out : BlM}
    {done : S} {nex : Nat} {rs : BlM} (h : switchWalkC u bl rev fuel (o :: rest) out done nex = some rs) :
    (o ∈ HoonSet.toList done ∧ switchWalkC u bl rev fuel rest out done nex = some rs) ∨
    (¬ o ∈ HoonSet.toList done ∧ ∃ cs, chainOfU u bl rev fuel o = some cs ∧
      ((∃ t0 tl nb nf ids' nout b, 3 ≤ tl.length ∧ cs = t0 :: tl ∧
          stree t0.d ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss fuel
              (casesC S ((t0 :: tl).map fun t => ⟨t.c, t.hit, t.r⟩))
              (tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss)
              ((tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss).foldl HoonMap.del out)
            = some (nb, nf, ids', nout) ∧
          HoonMap.get bl o = some b ∧
          switchWalkC u bl rev fuel rest
            (HoonMap.put (HoonMap.put nout t0.y ⟨[], Pole.hed t0.s t0.d :: nb, nf⟩) o
              ⟨b.par, b.body, Termin.clq t0.s ⟨[], t0.y⟩
                ⟨[], ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss⟩⟩)
            (((t0.miss :: tl.map STest.miss).dropLast).foldl HoonSet.put ((tl.map STest.y).foldl HoonSet.put done)) nex
            = some rs) ∨
       (¬ cs.length ≥ 4 ∧ ∃ ps, plainsOfU u bl rev fuel o = some ps ∧
          ((ps.length < 4 ∧ switchWalkC u bl rev fuel rest out done nex = some rs) ∨
           (∃ p0 pl ids nex' nb nf ids' nout b, 3 ≤ pl.length ∧ ¬ pl.length + 1 < 4 ∧ ps = p0 :: pl ∧
              ¬ 2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length < 2 ∧
              freshIdsC (2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length - 2 + 1)
                  ((pl.map Prod.fst).take
                    (2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length - 2))
                  (2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length - 2) nex
                = some (ids, nex') ∧
              stree p0.2.d ((p0 :: pl).getLast (List.cons_ne_nil _ _)).2.miss fuel
                  (casesC S ((p0 :: pl).map fun t => ⟨t.2.c, t.2.hit, t.2.r⟩)) ids
                  ((pl.map Prod.fst).foldl HoonMap.del out)
                = some (nb, nf, ids', nout) ∧
              HoonMap.get bl o = some b ∧
              switchWalkC u bl rev fuel rest
                (HoonMap.put nout o ⟨b.par, (b.body.filter fun op => match op with
                    | Pole.imm _ dd => !(dd = p0.2.r)
                    | _ => true) ++ nb, nf⟩)
                ((pl.map Prod.fst).foldl HoonSet.put done) nex' = some rs))))) := by
  rcases switchWalkC_cases h with h | ⟨h1, cs, h2, ⟨h3, out', done', h4, h5⟩ | ⟨h3, ps, h4, h | ⟨h5, out', done', nex', h6, h7⟩⟩⟩
  · exact Or.inl h
  · obtain ⟨t0, tl, nb, nf, ids', nout, b, e, hs, hb, hr⟩ := switchTagC_some h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    subst e
    refine Or.inr ⟨h1, _, h2, Or.inl ⟨t0, tl, nb, nf, ids', nout, b, ?_, rfl, hs, hb, ?_⟩⟩
    · simp only [List.length_cons] at h3; omega
    · rw [List.foldl_append, List.map_dropLast, List.map_cons] at h5; exact h5
  · exact Or.inr ⟨h1, cs, h2, Or.inr ⟨h3, ps, h4, Or.inl h⟩⟩
  · obtain ⟨p0, pl, ids, nex2, nb, nf, ids', nout, b, e, hn, hf, hs, hb, hr⟩ := switchPlainC_some h6
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    subst e
    simp only [List.length_cons] at h5
    exact Or.inr ⟨h1, cs, h2, Or.inr ⟨h3, _, h4, Or.inr ⟨p0, pl, ids, _, nb, nf, ids', nout, b, by omega, h5, rfl, hn, hf,
      hs, hb, h7⟩⟩⟩

end sets

end Link
end Formalization

#print axioms Formalization.Link.switchWalkC_cases
#print axioms Formalization.Link.switchTagC_some
#print axioms Formalization.Link.switchPlainC_some
#print axioms Formalization.Link.switchWalkC_step
