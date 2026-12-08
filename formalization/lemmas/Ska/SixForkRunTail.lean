import lemmas.Ska.SixForkRunLay

/-!
# The fork's tail from the run: the state after `+fork` and the kids' goals (track BF3)

`Comp.SixForkRest` (`Ska/SixForkRunLay.lean`) asks, of the `%6` head forking at the parked goal
`[bunt ~ [o ofSure u]]`, that the tail after `+fork` keeps the fork's four blocks (`TailKeep`).
`tailKeep_of` gives it from the tail's steps.  Here the steps' premises are read off the run:

* **`forkL_park_state`**: the state after `+fork` is a state of the class (`drop`, `Clear`, `UpBelow`,
  `CondBelow`), with `bo + 8`.
* **`premG_kid`**: the kids' goals `[[~ lok] ~ [k ofSure [n lok]]]` are in `PremG`, flat and flag-free:
  the goals of SixHead's `Ha` / `Hb`.
* **`kid_tag`**: the kids' entries carry the parked block's tag (`copyTag`), which has the region of the
  `%6` as a suffix; NOT the branches' region `rid :: region` that `NextG7`'s tag premise asks at the run
  of a branch (`checks/Glue/SixForkTest.lean`: false at all 5,160 fork runs of B26's sites per env).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The state after `+fork` at the parked goal -/

/-- **The state after `+fork` at the parked goal is a state of the class** (track BF3): from `PremG` at
`g0`, with the test's register `g0.re` taken, the state `gF` does not drop, is clear above its `bo`
(`g0.bo + 8`), its blocks hop up only below `bo` (the old body of `o`, now at `bo + 5`, hops where `o`
did), and its `cond` keys (the old ones and the proxy `p`) are below `re`. -/
theorem forkL_park_state {u : Sure S} {o : Nat} {th : Jmp} {g0 gF : Gen Map} {x0 x1 : NextL S}
    (G : PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) th g0)
    (h : forkL ⟨mk Sure.bunt [] [(o, ofSure u)], th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF)) :
    gF.drop = false ∧ gF.bo = g0.bo + 8 ∧ g0.re < gF.re ∧ Clear gF ∧ UpBelow gF ∧ CondBelow gF := by
  have he : (o, ofSure u) ∈ entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) := by
    rw [entries_park]; exact List.mem_singleton_self _
  have ho : o < g0.bo := (G.goal.lab _ he).2.1
  obtain ⟨n0, n1, b, tag, p, -, -, -, -, -, -, -, -, -, hp, eF, boF, dF, -, hb, -, ⟨j, hj⟩, -, cF, -,
    b0, b1, b2, b3, b4, b5, b6, b7, bo, keep⟩ := forkL_park h G.drop (by exact ho)
  simp only at hp eF boF dF hb b0 b1 b2 b3 b4 b5 b6 b7 bo keep
  have jt : th.there < g0.bo := G.goal.jmp.2
  refine ⟨dF.trans G.drop, boF, by omega, fun k hk => ?_, ?_, fun k hk => ?_⟩
  · rw [keep k (Or.inr (by omega)) (by omega)]; exact G.clr k (by omega)
  · rintro v t ⟨bb, jj, hbb, hfin, hjt, hlt⟩
    rw [boF]
    rcases (show v < g0.bo ∨ v = g0.bo ∨ v = g0.bo + 1 ∨ v = g0.bo + 2 ∨ v = g0.bo + 3 ∨ v = g0.bo + 4 ∨
        v = g0.bo + 5 ∨ v = g0.bo + 6 ∨ v = g0.bo + 7 ∨ g0.bo + 8 ≤ v by omega) with
      hv | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hv
    · by_cases hvo : v = o
      · subst hvo
        rw [bo] at hbb; obtain rfl := Option.some.inj hbb
        simp only [Termin.hop.injEq] at hfin; subst hfin; simp only [jmp0] at hjt; omega
      · rw [keep v (Or.inl hv) hvo] at hbb
        have := G.up v t ⟨bb, jj, hbb, hfin, hjt, hlt⟩; omega
    · rw [b0] at hbb; obtain rfl := Option.some.inj hbb
      simp only [Termin.hop.injEq] at hfin; subst hfin; simp only [jmp0] at hjt; omega
    · rw [b1] at hbb; obtain rfl := Option.some.inj hbb
      simp only [Termin.hop.injEq] at hfin; subst hfin; simp only [jmp0] at hjt; omega
    · rw [b2] at hbb; obtain rfl := Option.some.inj hbb
      simp only [Termin.hop.injEq] at hfin; subst hfin; simp only [jmp0] at hjt; omega
    · rw [b3] at hbb; obtain rfl := Option.some.inj hbb
      simp only [Termin.hop.injEq] at hfin; subst hfin; simp only at hjt; omega
    · rw [b4] at hbb; obtain rfl := Option.some.inj hbb
      simp only [Termin.hop.injEq] at hfin; subst hfin; simp only at hjt; omega
    · rw [b5] at hbb; obtain rfl := Option.some.inj hbb
      simp only at hfin
      rw [hj, Termin.hop.injEq] at hfin; subst hfin
      have := G.up o t ⟨b, j, hb, hj, hjt, by omega⟩; omega
    · rw [b6] at hbb; obtain rfl := Option.some.inj hbb
      simp only [Termin.hop.injEq] at hfin; subst hfin; simp only [jmp0] at hjt; omega
    · rw [b7] at hbb; obtain rfl := Option.some.inj hbb
      simp at hfin
    · rw [keep v (Or.inr hv) (by omega), G.clr v (by omega)] at hbb; cases hbb
  · rw [cF, HoonMap.get_put] at hk
    by_cases hkp : k = p
    · omega
    · rw [if_neg hkp] at hk; have := G.cb k hk; omega

/-! ## The kids' goals -/

theorem entries_kid (s v : Sure S) (k : Nat) :
    entries (mk s [] [(k, ofSure v)] : Lazy S) = [(k, ofSure v)] := by
  simp [entries, bondEntries, forkEntries, entries_ofSure]

theorem labUniq_kid (s v : Sure S) (k : Nat) : Raw.LabUniq (mk s [] [(k, ofSure v)] : Lazy S) := by
  intro e he
  rw [entries_kid] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [ofSure]

/-- **A kid's goal is in `PremG`, flat and flag-free** (track BF3): the goal `[[~ lok] ~ [k ofSure [n lok]]]`
with the jump to `j`, at a state of the class where `k`'s block is `[[] B [hop _]]` and `n`'s registers are
allocated with no `cond` entry: the goals at which SixHead's `Ha` / `Hb` (`NextG7` at flat flag-free goals)
are asked. -/
theorem premG_kid {u : Sure S} {n : Need} {k j : Nat} {g : Gen Map} (b0 : 1 ≤ g.bo) (hj : 1 ≤ j)
    (hj' : j < g.bo) (hk : 1 ≤ k) (hk' : k < g.bo)
    (hb : ∃ B th', HoonMap.get g.blocks k = some ⟨[], B, Termin.hop th'⟩) (dn : Distinct n)
    (hr : ∀ r, NMem n r → r < g.re ∧ HoonMap.get g.cond r = Option.none) (hcl : Clean n) (d : g.drop = false)
    (hu : UpBelow g) (hc : Clear g) (hcb : CondBelow g) :
    PremG (Map := Map) (mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(k, ofSure ⟨n, u.lok⟩)]) (jmp0 j) g ∧
      Flat (mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(k, ofSure ⟨n, u.lok⟩)] : Lazy S) ∧
      FlagFree (mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(k, ofSure ⟨n, u.lok⟩)] : Lazy S) := by
  have eL := entries_kid (⟨Need.none, (Sure.bunt : Sure S).lok⟩ : Sure S) ⟨n, u.lok⟩ k
  refine ⟨{ goal := ⟨b0, ⟨hj, hj'⟩, ?_, ?_, ?_, trivial, fun r h => by cases h⟩
            nc := fun r h => by cases h
            ec := ?_
            lu := labUniq_kid _ _ _
            cl := trivial
            ecl := ?_
            sa := ?_
            ta := rfl
            bo := b0
            drop := d
            up := hu
            clr := hc
            cb := hcb }, ⟨rfl, ?_⟩, Or.inl rfl⟩
  · intro e he; rw [eL] at he; simp only [List.mem_singleton] at he; subst he; exact ⟨hk, hk', hb⟩
  · intro e he; rw [eL] at he; simp only [List.mem_singleton] at he; subst he
    exact ⟨dn, fun r h => (hr r h).1⟩
  · unfold LabDisj; rw [eL]; exact List.pairwise_singleton _ _
  · intro e he r h; rw [eL] at he; simp only [List.mem_singleton] at he; subst he; exact (hr r h).2
  · intro e he; rw [eL] at he; simp only [List.mem_singleton] at he; subst he; exact hcl
  · intro e he r h hn; cases hn
  · intro e he
    have he' : e = (k, ofSure ⟨n, u.lok⟩) := by simpa using he
    subst he'; rfl

/-- **The kids' tags** (track BF3): after `+fork` at the parked goal, the kids' entries `bo + 3` and
`bo + 4` carry the tag of the parked block `o`, so they are `TagOK region` when `o` is.  The branches run in
the region `gF.id :: region` (`sixNextForkC`'s `+id`), and `NextG7`'s premise there asks the kids' entries
`TagOK (gF.id :: region)`, which this tag is not in general (executed false at all 5,160 fork runs of B26's
sites, `checks/Glue/SixForkTest.lean`). -/
theorem kid_tag {u : Sure S} {o : Nat} {th : Jmp} {g0 gF : Gen Map} {x0 x1 : NextL S} {region : List Nat}
    (G : PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) th g0) (hT : TagOK region g0 o)
    (h : forkL ⟨mk Sure.bunt [] [(o, ofSure u)], th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF)) :
    TagOK region gF (g0.bo + 3) ∧ TagOK region gF (g0.bo + 4) ∧
      HoonMap.get gF.tags (g0.bo + 3) = HoonMap.get g0.tags o ∧
      HoonMap.get gF.tags (g0.bo + 4) = HoonMap.get g0.tags o := by
  have he : (o, ofSure u) ∈ entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) := by
    rw [entries_park]; exact List.mem_singleton_self _
  have ho : o < g0.bo := (G.goal.lab _ he).2.1
  obtain ⟨n0, n1, b, tag, p, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htag, -, tF, -⟩ :=
    forkL_park h G.drop (by exact ho)
  simp only at htag tF
  have e3 : HoonMap.get gF.tags (g0.bo + 3) = some tag := by
    rw [tF, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
  have e4 : HoonMap.get gF.tags (g0.bo + 4) = some tag := by
    rw [tF, HoonMap.get_put, if_pos rfl]
  refine ⟨fun t e => ?_, fun t e => ?_, e3.trans htag.symm, e4.trans htag.symm⟩
  · rw [e3] at e; cases e; exact hT _ htag
  · rw [e4] at e; cases e; exact hT _ htag

/-! ## The branches at the kids: the class they need there -/

/-- **The branches' class at the fork's kids** (track BF3; the NAMED PREMISE a proof of `TailKeep` from the run
needs in place of SixHead's `Ha` / `Hb` there, NOT PROVED, not yet asked by any statement): `NextG7` at flat
flag-free goals, but with the tag premise at the region's TAIL: a run in the region `rid :: region` at a goal
whose entries are `TagOK region` (the kids of `+fork` carry the parked block's tag, `kid_tag`) meets `FrameG`,
grows (`GrowR`), sets only tags in `rid :: region` (`TagStep`) and returns a `LabUniq` lazy.  No `cond` clause:
a branch that is a call adds a key off `rid :: region` there (its `+kern` proxies the kid's block), which
`+sect` threads (`sect_frame`, `tailKeep_of` take that).  EXECUTED (`checks/Glue/SixForkTest.lean`, `kidRuns`):
at all 5,160 fork runs of B26's sites per env, both branches' `FrameG` (its decided parts) and `TagStep` hold;
`TagOK (rid :: region)` at the kids (what `NextG7` asks) fails at every one.  It is `NextG7`'s conclusion
under a weaker tag premise, so a class whose tag premise is at a suffix of the region would give it.
Track B32 (BF3's notes 8.2): RESTATED as that class, the instance of `RunG7` at the tag-region prefix
`[rid]` (`NextG7` is the one at `[]`): at a flat flag-free goal whose entries are `TagOK region`, the run in
`rid :: region` meets `RunOKGen` (so `FrameG`), grows (`GrowR`, by `GrowFrom.toR`), `ResG` (so `LabUniq`),
and `TagCS region` (tags and `cond` within the TAIL `region`: a call's proxy of the kid's block has the
parked block's tag, `TagOK region`; BF3's `TagStep (rid :: region)` is not asked, the tail is what
`premG_kid` needs at the second kid), and tags its result's entries in `region`. -/
abbrev KidG7 (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {rid : Nat},
    RunG7 (S := S) (Map := Map) (fun _ => False) (fun L => Flat L ∧ FlagFree L) lib N P f (runLC env sup nm) [rid]

#check @forkL_park_state
#check @entries_kid
#check @labUniq_kid
#check @premG_kid
#check @kid_tag
#check @KidG7

end Comp
end SkaModel
end Formalization
