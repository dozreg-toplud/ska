import lemmas.Ska.SixForkRunLay

/-!
# The fork's tail from the run: the state after `+fork` and the kids' goals (tracks BF3, BF4)

Of the `%6` head forking at the parked goal `[bunt ~ [o ofSure u]]` the tail after `+fork` keeps the
fork's four blocks (`TailKeep`); `tailKeep_of` (`Ska/SixForkRunLay.lean`) gives it from the tail's steps.
Here the steps' premises are read off the run, and `TailKeep` is the theorem **`tailKeep_run`** (track BF4)
under the branches in **`KidG7`** and the test in `NextGC0`; the NAMED PREMISE **`SixForkRest`** (moved here
by BF4) no longer asks it, and **`runG7_sixFork`** asks `KidG7` and `NextGC0` beside it.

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

/-! ## `TailKeep` from the run (track BF4) -/

/-- **The tail of the `%6` head forking at the parked goal keeps the fork's four blocks** (track BF4): from
`PremG` at the parked goal `[bunt ~ [o ofSure u]]` with `o` in `TagOK region`, the run of `[6 c a b]` that
forks there, and the branches in `KidG7` (`Ka`, `Kb`: the class at the kids' goals, which carry the parked
block's tag) and the test in `NextGC0` (`Hc`, at `%next [this rc]`), the state `gF` after the run's own
`+fork` and the final state meet `TailKeep` at `ForkLabs`: the kids' goals are in `PremG` (`premG_kid`, at
`forkL_park_state`'s state, the no branch's `GrowR` and `FrameG` carried to the yes branch's start), their
tags `TagOK region` (`kid_tag`, the no branch's `TagStep`), the test's start a state of the class
(`tailKeep_of`). -/
theorem tailKeep_run {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fa fb fc : Noun} {c a b : Nomm}
    (Ka : KidG7 (S := S) (Map := Map) lib N env P fa a) (Kb : KidG7 (S := S) (Map := Map) lib N env P fb b)
    (Hc : NextGC0 (S := S) (Map := Map) lib N env P fc c)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {th : Jmp} {nex : NextL S} {u : Sure S} {o : Nat}
    (G : PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) th g0) (hT : TagOK region g0 o)
    (hF : ForkStep (mk (Sure.bunt : Sure S) [] [(o, ofSure u)]) a b)
    (hr : runLC env sup (Nomm.n6 c a b) (CGoalL.next (mk Sure.bunt [] [(o, ofSure u)]) th) region g0 = some (nex, g1))
    {x0 x1 : NextL S} {gF : Gen Map}
    (h : forkL ⟨mk Sure.bunt [] [(o, ofSure u)], th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF)) :
    TailKeep gF g1 nex.laz (ForkLabs o g0.bo) := by
  rw [runLC_six_fork env sup c a b hF] at hr
  obtain ⟨x0', x1', nex1, nex0, nexC, lz, lw, lz3, yes, nuh, gF', gR, gQ, gS, gK, gC, e1, eb, ea, hS, hw, hK, hc,
    hcp⟩ := sixNextForkC_apart hr
  rw [h] at e1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  have he : (o, ofSure u) ∈ entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) := by
    rw [entries_park]; exact List.mem_singleton_self _
  have ho : o < g0.bo := (G.goal.lab _ he).2.1
  obtain ⟨n0, n1, bl, tag, p, -, ex0, ex1, cp0, cp1, dn0, dn1, -, r01, rp, reF, boF, -, idF, -, -, -, -, cF, -,
    b0, -, -, b3, b4, -, -, -, -, -⟩ := forkL_park h G.drop (by exact ho)
  simp only at r01 rp boF b0 b3 b4
  obtain ⟨dF, -, -, clF, uF, cbF⟩ := forkL_park_state G h
  obtain ⟨tk3, tk4, -, -⟩ := kid_tag G hT h
  subst ex0 ex1
  have ucl : Clean u.ned := G.ecl _ he
  have cnd : ∀ r, g0.re ≤ r → r ≠ p → HoonMap.get gF.cond r = Option.none := fun r hr hp => by
    rw [cF, HoonMap.get_put, if_neg hp]; exact condBelow_none G.cb hr
  -- the no branch, at the kid `bo + 4`
  obtain ⟨P1, F1, Z1⟩ := premG_kid (u := u) (n := n1) (k := g0.bo + 4) (j := g0.bo + 1)
    (g := { gF with id := gF.id + 1 }) (by simp only; omega) (by omega) (by simp only; omega) (by omega)
    (by simp only; omega) ⟨[], _, b4⟩ dn1
    (fun r hr => by
      have := r01 r (Or.inr hr)
      exact ⟨by simp only; omega, cnd r (by omega) (by omega)⟩)
    (cp1.clean ucl) dF uF clF cbF
  obtain ⟨Qb, Rb', GFb, -, Sb, TCb, -⟩ := Kb P1 ⟨F1, Z1⟩ (fun e he => by
    rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he; exact tk4) eb
  have Rb := Rb'.toFrameG
  have GRb := GFb.toR fun _ _ h => h
  -- the yes branch, at the kid `bo + 3`
  have dR : gR.drop = false := Rb.drop.trans dF
  have bFR : gF.bo ≤ gR.bo := Rb.bo
  have b3R : HoonMap.get gR.blocks (g0.bo + 3) = HoonMap.get gF.blocks (g0.bo + 3) :=
    Rb.keep _ (by simp only; omega) (by rw [entries_kid]; simp)
  obtain ⟨P0, F0, Z0⟩ := premG_kid (u := u) (n := n0) (k := g0.bo + 3) (j := g0.bo) (g := gR)
    (by omega) (by omega) (by omega) (by omega) (by omega) ⟨[], _, b3R.trans b3⟩ dn0
    (fun r hr => by
      have := r01 r (Or.inl hr)
      refine ⟨by have := Rb.re; simp only at this; omega, ?_⟩
      rw [Rb.cfr.get_lt (by simp only; omega)]
      exact cnd r (by omega) (by omega))
    (cp0.clean ucl) dR (GRb.up uF) (Clear.growR (by exact clF) GRb) (Rb.cfr.below cbF)
  obtain ⟨Qa, Ra', GFa, -, Sa, -, -⟩ := Ka P0 ⟨F0, Z0⟩ (fun e he => by
    rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he
    exact TCb.tags.keep tk3) ea
  have Ra := Ra'.toFrameG
  have GRa := GFa.toR fun _ _ h => h
  -- the tail
  refine tailKeep_of (X := ForkLabs o g0.bo) (fun k hk => by unfold ForkLabs at hk; omega)
    (fun e he => by
      rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he; unfold ForkLabs; omega)
    (fun e he => by
      rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he; unfold ForkLabs; omega)
    (by simp only [jmp0]; omega) (by rw [entries_kid]; simp [jmp0]) (by rw [entries_kid]; simp [jmp0])
    (fun k hk => ⟨by unfold ForkLabs at hk; simp only [jmp0]; omega, by unfold ForkLabs at hk; simp only [jmp0]; omega,
      fun bb t hb hf => by
        simp only [jmp0] at hb; rw [b0] at hb; cases hb
        simp only [Termin.hop.injEq] at hf; subst hf; unfold ForkLabs at hk; simp only [jmp0]; omega⟩)
    (fun e he => by rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he; omega)
    (fun e he => by rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he; omega)
    (fun e he => by rw [entries_kid] at he; simp only [List.mem_singleton] at he; subst he; rw [entries_kid]; simp)
    (fun bb t hb hf e he => by
      simp only [jmp0] at hb; rw [b0] at hb; cases hb
      simp only [Termin.hop.injEq] at hf; subst hf
      rw [entries_kid, entries_kid] at he
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp only [jmp0] <;> omega)
    dF cbF uF clF (by omega) (cnd _ (Nat.le_refl _) (by omega)) Rb GRb Ra GRa Sa.lu Sb.lu hS hw hK
    (fun PK => ?_) hcp
  obtain ⟨Qc, Rc, -, Res, -⟩ := Hc PK (entries_ofSure _) hc
  exact ⟨Qc, Rc.toFrameG, Res.lu⟩

/-! ## The `%6` head at the parked goal where it forks (moved here from `Ska/SixForkRunLay.lean`, track BF4) -/

/-- **The `%6` head forking at the parked goal, but its entry's front** (NAMED PREMISE, kind C, NOT PROVED;
tracks BF1, BF2, BF3, BF4): `[6 c a b]` at the parked goal `[bunt ~ [o ofSure u]]` whose first step is `+fork`
(`ForkStep`) meets `RunOKGen`'s frame, `nec`, `sem` and `semB`, grows as `GrowFrom` from a base below `o`,
meets `ResG` and the tag clauses; and, at the run's own `+fork` (from `g0` with the test's register `g0.re`
taken, `forkL_park`), at the kids' halves `n0`, `n1` the witness's registers are apart from them and the
kids' fronts hold (`KidFronts` at the labels `forkL_park` names).  The fork's layout (`ForkLay`) is the
theorem `forkLay_of_tail`, the front at `o` `frontRG_fork`: `runG7_sixFork` gives `RunG7`.  Track BF2:
`ForkLay` (BF1's clause, EXECUTED) replaced by `TailKeep`.  Track BF3: `TailKeep` EXECUTED at all 5,160 fork
runs of B26's sites per env (`checks/Glue/SixForkTest.lean`).  Track BF4: `TailKeep` DROPPED: it is the theorem
`tailKeep_run` under the branches in `KidG7` and the test in `NextGC0`, which `runG7_sixFork` asks beside this
premise (the fields the B line adds to `Glue.SixHead`). -/
def SixForkRest (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (c a b : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S}
    {u : Sure S} {o : Nat}, PremG (Map := Map) L th g0 → L = mk Sure.bunt [] [(o, ofSure u)] → ForkStep L a b →
    (∀ e ∈ entries L, TagOK region g0 e.1) →
    runLC env sup (Nomm.n6 c a b) (CGoalL.next L th) region g0 = some (nex, g1) →
    ∃ Q : Wit,
      FrameG (Map := Map) L th Q g0 g1 nex ∧
      (∀ s, P s → ¬ FitsS nex.laz.sure s → NecC lib f (CGoal.next L.sure th) s) ∧
      SemG lib N P f L th Q g0 g1 nex ∧ SemGW lib N P f L th Q g0 g1 nex ∧
      GrowFrom (fun _ => True) ((entries L).map Prod.fst) g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      TagCS region g0 g1 ∧ (∀ e ∈ entries nex.laz, TagOK region g1 e.1) ∧
      ∀ (x0 x1 : NextL S) (gF : Gen Map),
        forkL ⟨L, th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF) →
        ∀ n0 n1 : Need,
          x0.laz = mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g0.bo + 3, ofSure ⟨n0, u.lok⟩)] →
          x1.laz = mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g0.bo + 4, ofSure ⟨n1, u.lok⟩)] →
          (∀ s v d w y, Q s v d w → NMem d y → ¬ NMem n0 y ∧ ¬ NMem n1 y) ∧
          KidFronts Q Need.none (GoalReg L) g0 g1 nex u g0.re (g0.bo + 3) (g0.bo + 4) (g0.bo + 6) n0 n1

/-- **`Glue.SixForkPark`'s body from `SixForkRest`**: the `%6` head at the parked goal where it forks
is in `RunG7 (fun _ => True)`; its front at the parked label is `RepointG` (`ForkLay.repoint`) with
`FrontRG` (`frontRG_fork`), the layout read off the run (`forkLay_of_tail`), the tail keeping the fork's
blocks by `tailKeep_run` (track BF4: from the branches in `KidG7`, `Ka`, `Kb`, and the test in `NextGC0`,
`Hc`). -/
theorem runG7_sixFork {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fa fb fc : Noun} {c a b : Nomm}
    (H : SixForkRest (S := S) (Map := Map) lib N env P f c a b)
    (Ka : KidG7 (S := S) (Map := Map) lib N env P fa a) (Kb : KidG7 (S := S) (Map := Map) lib N env P fb b)
    (Hc : NextGC0 (S := S) (Map := Map) lib N env P fc c) {sup : Option Nomm} :
    RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure u)]) ∧ ForkStep L a b)
      lib N P f (runLC env sup (Nomm.n6 c a b)) := by
  intro _ _ _ _ _ _ G hE hT hr
  obtain ⟨⟨u, o, hL⟩, hF⟩ := hE
  subst hL
  obtain ⟨Q, Fr, nec, sem, semB, Gf, Res, T, Et, K⟩ := H G rfl hF hT hr
  have hr' := hr
  rw [runLC_six_fork env sup c a b hF] at hr'
  obtain ⟨x0, x1, -, -, -, -, -, -, -, -, gF, -, -, -, -, -, e1, -⟩ := sixNextForkC_apart hr'
  have TK := tailKeep_run (fa := fa) (fb := fb) (fc := fc) Ka Kb Hc G (hT _ (by rw [entries_park]; exact List.mem_singleton_self _)) hF hr e1
  obtain ⟨n0, n1, p, B, fin, Ly, ex0, ex1⟩ := forkLay_of_tail G e1 TK
  obtain ⟨hQd, KF⟩ := K x0 x1 gF e1 n0 n1 (by rw [ex0]) (by rw [ex1])
  refine ⟨Q, { toFrameG := Fr, nec := nec, front := ?_, sem := sem, semB := semB }, Gf,
    fun _ _ _ => trivial, Res, T, Et⟩
  intro a' ha'
  rw [entries_park] at ha'
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha'
  subst ha'
  right
  refine ⟨Ly.repoint, ?_⟩
  rw [suresAt_park]
  exact frontRG_fork Ly Fr.re (fun s v d w y hq hy => ⟨(Fr.dreg s v d w y hq hy).2, hQd s v d w y hq hy⟩)
    (fun y hy => by simp [gsE, NMem] at hy) KF

#check @tailKeep_run
#check @SixForkRest
#check @runG7_sixFork
#check @forkL_park_state
#check @entries_kid
#check @labUniq_kid
#check @premG_kid
#check @kid_tag
#check @KidG7

end Comp
end SkaModel
end Formalization
