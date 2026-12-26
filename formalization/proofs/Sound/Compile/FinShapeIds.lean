import proofs.Sound.Compile.FinShapeCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arms that take identifiers: `+laze-past`, `+laze-past-if`, `+laze-bound`

The step laws of the relation by blocks (`RelB` of `FinShapeBlocks.lean`) for three arms of `+run-shape` that
take a fresh identifier where `+run` makes a fresh block: `+past` (`past_rel`), `+past-if` (`pastIf_rel`),
`+lazy-bound` (`bound_rel`).  The law of `+sect` is `sect_core` (`FinShapeSix.lean`).

In each law the renaming is given, and the premise says that it renames the fresh identifier `idg` of
`+run-shape` to the fresh block `bo-gen` of `+run`; that the identifier is not in `sofs.gen`, and that
the block is no soft label.  The walk is to grow the renaming by these pairs.

`+past` reads `+hinted` on both sides: the premise is that the two agree on the formula.  `+past-if` reads
`+sound`: the premise is that `+run-shape`'s test answers what `+run`'s does, where the looks are small.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## The blocks `+emit` makes -/

theorem emit_inv {b : Blob} {g g' : Comp.Gen TM} {o : Nat} (h : emit b g = some (o, g')) :
    o = g.bo ∧ g'.bo = g.bo + 1 := by
  have h' : some (g.bo, if g.drop = true then ({ g with bo := g.bo + 1 } : Comp.Gen TM)
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) = some (o, g') := h
  cases h'
  refine ⟨rfl, ?_⟩
  split <;> rfl

theorem setTag_inv {o : Nat} {region : List Nat} {g g' : Comp.Gen TM} {u : Unit}
    (h : setTag o region g = some (u, g')) : g'.bo = g.bo := by
  have h' : some ((), if g.drop = true then g else ({ g with tags := HoonMap.put g.tags o region } : Comp.Gen TM)) =
      some (u, g') := h
  cases h'
  split <;> rfl

/-! ## The side of a fork in front of the ways -/

theorem WayR.cons {R : Nat → Nat → Prop} {f f' : Nat} (y : Bool) {w w' : LazyWay} (hf : R f f')
    (h : WayR R w w') : WayR R ((f, y) :: w) ((f', y) :: w') := F2.cons ⟨hf, rfl⟩ h

/-- **`+side` on the entries**: the side of a fork put in front of every way keeps the relation by blocks, where
the two names of the fork are renamed to each other. -/
theorem BlkE.push {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {f f' : Nat} (y : Bool) (hf : ρ.mf f f')
    {A : List (LazeEnt LS)} {B : List (LazyEnt LS)} (h : BlkE sofs sofp ρ A B) :
    BlkE sofs sofp ρ (A.map fun e => { e with way := (f, y) :: e.way })
      (B.map fun e => { e with way := (f', y) :: e.way }) := by
  induction h with
  | nil => exact BlkE.nil
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    rw [List.map_cons, List.map_cons]
    exact BlkE.one (⟨e.o, (f, y) :: e.way, e.sure⟩ : LazeEnt LS) (⟨x.o, (f', y) :: x.way, x.sure⟩ : LazyEnt LS)
      h1 h2 h3 (WayR.cons y hf h4) h5 h6 ih
  | soft e blk c h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    rw [List.map_cons, List.map_append]
    refine BlkE.soft (⟨e.o, (f, y) :: e.way, e.sure⟩ : LazeEnt LS)
      (blk.map fun e => { e with way := (f', y) :: e.way }) c h1 ?_ h3 ?_ ?_ ?_ ?_ h8 ?_ ih
    · intro e0; exact h2 (List.map_eq_nil_iff.1 e0)
    · intro x hx
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
      exact ⟨(h4 x0 hx0).1, WayR.cons y hf (h4 x0 hx0).2⟩
    · rw [List.map_map]; exact h5
    · rw [List.map_map]; exact h6
    · intro z
      rw [h7 z]
      constructor
      · rintro ⟨x, hx, hz⟩
        exact ⟨_, List.mem_map_of_mem hx, hz⟩
      · rintro ⟨x, hx, hz⟩
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
        exact ⟨x0, hx0, hz⟩
    · intro x hx
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
      exact h9 x0 hx0

theorem relB_bunt {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkE sofs sofp ρ A B) : RelB sofs sofp ρ ⟨SureO.bunt, A⟩ ⟨Sure.bunt, B⟩ :=
  ⟨rfl, fun y => Iff.rfl, h⟩

/-! ## `+past` -/

/-- **The arm `+laze-past` against `+past`.**  Where `+past` answers, `+laze-past` answers, and the results are
related by blocks; either nothing moved on either side, or one identifier and one block were taken, and the new
entry is at the block. -/
theorem past_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {env : ShapeEnv} {cod : Bell → Option Bool}
    {nom : Nomm} {region : List Nat} {l : Laze LS} {nex nex' : NextL LS} {g g' : Comp.Gen TM} {rs : Comp.RSt LS}
    (hR : RelB sofs sofp ρ l nex.laz) (hcod : hinted cod nom = hinted env.pure nom)
    (hfresh : sofsHas sofs rs.idg = false) (hnew : HoonMap.get sofp g.bo = Option.none) (hmo : ρ.mo rs.idg g.bo)
    (hrun : pastL cod nex nom region g = some (nex', g')) :
    ∃ l' rs', lazePast env l nom rs = some (l', rs') ∧ RelB sofs sofp ρ l' nex'.laz ∧ rs'.sofs = rs.sofs ∧
      ((rs' = rs ∧ g' = g ∧ nex' = nex ∧ l' = l) ∨
        (rs'.idg = rs.idg + 1 ∧ g'.bo = g.bo + 1 ∧ nex'.th = jmp0 g.bo ∧ ∃ pre, nex'.laz.ents = pre ++ nex.laz.ents ∧
          ∀ y ∈ pre, y.o = g.bo ∧ sureEmpty y.sure = false)) := by
  have hse := sureEmptyO_eq hR.ned hR.lok
  unfold pastL at hrun
  by_cases he : sureEmpty nex.laz.sure = true
  · rw [ite_eq_left he] at hrun
    have hrun' : some (nex, g) = some (nex', g') := hrun
    cases hrun'
    refine ⟨l, rs, ?_, hR, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    unfold lazePast
    rw [ite_eq_left (by rw [hse]; exact he)]; rfl
  · rw [ite_eq_right he] at hrun
    have he' : ¬ sureEmptyO l.sure = true := by rw [hse]; exact he
    cases hh : hinted cod nom with
    | none =>
      rw [hh] at hrun
      have hrun' : (Option.none : Option (NextL LS × Comp.Gen TM)) = some (nex', g') := hrun
      cases hrun'
    | some b =>
      cases b with
      | false =>
        rw [hh] at hrun
        have hrun' : some (nex, g) = some (nex', g') := hrun
        cases hrun'
        refine ⟨l, rs, ?_, hR, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        unfold lazePast
        rw [ite_eq_right he', ← hcod, hh]; rfl
      | true =>
        rw [hh] at hrun
        dsimp only at hrun
        obtain ⟨o, g1, e1, hrun⟩ := bindC_some hrun
        obtain ⟨u, g2, e2, hrun⟩ := bindC_some hrun
        have hrun' : some ((⟨⟨Sure.bunt, ⟨o, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 o⟩ : NextL LS), g2) =
            some (nex', g') := hrun
        cases hrun'
        obtain ⟨rfl, hb1⟩ := emit_inv e1
        have hb2 := setTag_inv e2
        refine ⟨⟨SureO.bunt, ⟨rs.idg, [], l.sure⟩ :: l.ents⟩, { rs with idg := rs.idg + 1 }, ?_,
          relB_bunt (BlkE.one (⟨rs.idg, [], l.sure⟩ : LazeEnt LS) (⟨g.bo, [], nex.laz.sure⟩ : LazyEnt LS)
            hfresh hnew hmo F2.nil hR.ned hR.lok hR.ents), rfl, Or.inr ⟨rfl, by rw [hb2, hb1], rfl,
              [⟨g.bo, [], nex.laz.sure⟩], rfl, fun y hy => ?_⟩⟩
        · unfold lazePast
          rw [ite_eq_right he', ← hcod, hh]; rfl
        · rw [List.mem_singleton.1 hy]
          exact ⟨rfl, by simpa using he⟩

/-! ## `+past-if` -/

set_option maxHeartbeats 800000 in
/-- **The arm `+laze-past-if` against `+past-if`.** -/
theorem pastIf_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {env : ShapeEnv} {snd : Nomm → NeedOrd → Bool}
    {nom : Nomm} {region : List Nat} {l : Laze LS} {nex nex' : NextL LS} {g g' : Comp.Gen TM} {rs : Comp.RSt LS}
    (hR : RelB sofs sofp ρ l nex.laz)
    (hsnd : HoonSet.small l.sure.lok = true → soundS env nom l.sure.ned = some (snd nom l.sure.ned))
    (hfresh : sofsHas sofs rs.idg = false) (hnew : HoonMap.get sofp g.bo = Option.none) (hmo : ρ.mo rs.idg g.bo)
    (hrun : pastIfL snd nex nom region g = some (nex', g')) :
    ∃ l' rs', lazePastIf env l nom rs = some (l', rs') ∧ RelB sofs sofp ρ l' nex'.laz ∧ rs'.sofs = rs.sofs ∧
      ((rs' = rs ∧ g' = g ∧ nex' = nex ∧ l' = l) ∨
        (rs'.idg = rs.idg + 1 ∧ g'.bo = g.bo + 1 ∧ nex'.th = jmp0 g.bo ∧ ∃ pre, nex'.laz.ents = pre ++ nex.laz.ents ∧
          ∀ y ∈ pre, y.o = g.bo ∧ sureEmpty y.sure = false)) := by
  have hse := sureEmptyO_eq hR.ned hR.lok
  have hsm : HoonSet.small l.sure.lok = HoonSet.small nex.laz.sure.lok :=
    Bool.eq_iff_iff.2 (by rw [HoonSet.small_iff, HoonSet.small_iff, toList_ext hR.lok])
  unfold pastIfL at hrun
  by_cases hc : HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true
  · rw [ite_eq_left hc] at hrun
    have hrun' : some (nex, g) = some (nex', g') := hrun
    cases hrun'
    refine ⟨l, rs, ?_, hR, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    have h1 : HoonSet.small l.sure.lok = true := by rw [hsm]; exact hc.1
    unfold lazePastIf
    rw [ite_eq_left h1, hsnd h1, hR.ned, hc.2]; rfl
  · rw [ite_eq_right hc] at hrun
    obtain ⟨o, g1, e1, hrun⟩ := bindC_some hrun
    obtain ⟨u, g2, e2, hrun⟩ := bindC_some hrun
    obtain ⟨e, g3, e3, hrun⟩ := bindC_some hrun
    have hrun' : some ((⟨⟨Sure.bunt, e :: nex.laz.ents⟩, jmp0 o⟩ : NextL LS), g3) = some (nex', g') := hrun
    cases hrun'
    obtain ⟨rfl, hb1⟩ := emit_inv e1
    have hb2 := setTag_inv e2
    have e3' : (entNe (⟨g.bo, [], nex.laz.sure⟩ : LazyEnt LS)).map (fun a => (a, g2)) = some (e, g') := e3
    obtain ⟨e0, e4, e5⟩ := Option.map_eq_some_iff.1 e3'
    cases e5
    have e4' : (if sureEmpty nex.laz.sure = true then Option.none
        else some (⟨g.bo, [], nex.laz.sure⟩ : LazyEnt LS)) = some e := e4
    by_cases hs : sureEmpty nex.laz.sure = true
    · rw [ite_eq_left hs] at e4'; cases e4'
    · rw [ite_eq_right hs] at e4'
      cases e4'
      have hs' : sureEmptyO l.sure = false := by rw [hse]; simpa using hs
      have eN : lazeEntNe (⟨rs.idg, [], l.sure⟩ : LazeEnt LS) = some ⟨rs.idg, [], l.sure⟩ := by
        show (if sureEmptyO l.sure = true then Option.none else some (⟨rs.idg, [], l.sure⟩ : LazeEnt LS)) = _
        rw [hs']; rfl
      refine ⟨⟨SureO.bunt, ⟨rs.idg, [], l.sure⟩ :: l.ents⟩, { rs with idg := rs.idg + 1 }, ?_,
        relB_bunt (BlkE.one (⟨rs.idg, [], l.sure⟩ : LazeEnt LS) (⟨g.bo, [], nex.laz.sure⟩ : LazyEnt LS)
          hfresh hnew hmo F2.nil hR.ned hR.lok hR.ents), rfl, Or.inr ⟨rfl, by rw [hb2, hb1], rfl,
            [⟨g.bo, [], nex.laz.sure⟩], rfl, fun y hy => ?_⟩⟩
      · have fin : (Option.bind ((lazeEntNe (⟨rs.idg, [], l.sure⟩ : LazeEnt LS)).map
            (fun e => (e, ({ rs with idg := rs.idg + 1 } : Comp.RSt LS))))
            fun p => some ((⟨SureO.bunt, p.1 :: l.ents⟩ : Laze LS), p.2)) =
            some ((⟨SureO.bunt, ⟨rs.idg, [], l.sure⟩ :: l.ents⟩ : Laze LS),
              ({ rs with idg := rs.idg + 1 } : Comp.RSt LS)) := by
          rw [eN]; rfl
        unfold lazePastIf
        by_cases h1 : HoonSet.small l.sure.lok = true
        · have hb : snd nom l.sure.ned = false := by
            cases hv : snd nom l.sure.ned with
            | false => rfl
            | true => exact absurd ⟨by rw [← hsm]; exact h1, by rw [← hR.ned]; exact hv⟩ hc
          rw [ite_eq_left h1, hsnd h1, hb]
          exact fin
        · rw [ite_eq_right h1]
          exact fin
      · rw [List.mem_singleton.1 hy]
        exact ⟨rfl, by simpa using hs⟩

/-! ## `+lazy-bound` -/

/-- **The arm `+laze-bound` against `+lazy-bound`**: with the fresh identifier that `+run-shape` takes at the
call, the results are related by blocks, and one block was taken. -/
theorem bound_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {region : List Nat} {l : Laze LS}
    {nex nex' : NextL LS} {g g' : Comp.Gen TM} {i : Nat} (hR : RelB sofs sofp ρ l nex.laz)
    (hfresh : sofsHas sofs i = false) (hnew : HoonMap.get sofp g.bo = Option.none) (hmo : ρ.mo i g.bo)
    (hrun : lazyBound nex region g = some (nex', g')) :
    RelB sofs sofp ρ (lazeBound i l) nex'.laz ∧ g'.bo = g.bo + 1 ∧ nex'.th = jmp0 g.bo ∧
      ∃ pre, nex'.laz.ents = pre ++ nex.laz.ents ∧ ∀ y ∈ pre, y.o = g.bo ∧ sureEmpty y.sure = false := by
  unfold lazyBound at hrun
  obtain ⟨o, g1, e1, hrun⟩ := bindC_some hrun
  obtain ⟨u, g2, e2, hrun⟩ := bindC_some hrun
  obtain ⟨rfl, hb1⟩ := emit_inv e1
  have hb2 := setTag_inv e2
  by_cases ha : nex.th.args = []
  · rw [ite_eq_left ha] at hrun
    have hrun' : some ((⟨⟨Sure.bunt, entIf g.bo [] nex.laz.sure ++ nex.laz.ents⟩, jmp0 g.bo⟩ : NextL LS), g2) =
        some (nex', g') := hrun
    cases hrun'
    refine ⟨relB_bunt (one_ent (e := (⟨i, [], l.sure⟩ : LazeEnt LS)) (x := (⟨g.bo, [], nex.laz.sure⟩ : LazyEnt LS))
      hfresh hnew hmo F2.nil hR.ned hR.lok hR.ents), by rw [hb2, hb1], rfl, entIf g.bo [] nex.laz.sure, rfl,
      fun y hy => ?_⟩
    unfold entIf at hy
    split at hy
    · exact absurd hy List.not_mem_nil
    · rename_i hs
      rw [List.mem_singleton.1 hy]; exact ⟨rfl, by simpa using hs⟩
  · rw [ite_eq_right ha] at hrun
    have hrun' : (Option.none : Option (NextL LS × Comp.Gen TM)) = some (nex', g') := hrun
    cases hrun'

end Drv
end Formalization.SkaModel.RunSpec
