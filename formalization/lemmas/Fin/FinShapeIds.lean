import lemmas.Fin.FinShapeCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arms that take identifiers: `+laze-past`, `+laze-past-if`, `+laze-bound`, `+laze-sect` (track FIN, run twelve)

The step laws of the relation by blocks (`RelB` of `FinShapeBlocks.lean`) for the four arms of `+run-shape` that
take a fresh identifier where `+run` makes a fresh block: `+past` (`past_rel`), `+past-if` (`pastIf_rel`),
`+lazy-bound` (`bound_rel`), `+sect` (`sect_rel`).

In each law the renaming is given, and the premise says that it renames the fresh identifier `idg` of
`+run-shape` to the fresh block `bo-gen` of `+run` (for `+sect`: the two identifiers to the two blocks, and the
fork of the first identifier to the fork of the first block); that the identifier is not in `sofs.gen`, and that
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

theorem emit_inv {b : Blob} {g g' : Gen TM} {o : Nat} (h : emit b g = some (o, g')) :
    o = g.bo ∧ g'.bo = g.bo + 1 := by
  have h' : some (g.bo, if g.drop = true then ({ g with bo := g.bo + 1 } : Gen TM)
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) = some (o, g') := h
  cases h'
  refine ⟨rfl, ?_⟩
  split <;> rfl

theorem setTag_inv {o : Nat} {region : List Nat} {g g' : Gen TM} {u : Unit}
    (h : setTag o region g = some (u, g')) : g'.bo = g.bo := by
  have h' : some ((), if g.drop = true then g else ({ g with tags := HoonMap.put g.tags o region } : Gen TM)) =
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
    {nom : Nomm} {region : List Nat} {l : Laze LS} {nex nex' : NextL LS} {g g' : Gen TM} {rs : Comp.RSt LS}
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
  · rw [if_pos he] at hrun
    have hrun' : some (nex, g) = some (nex', g') := hrun
    cases hrun'
    refine ⟨l, rs, ?_, hR, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    unfold lazePast
    rw [if_pos (by rw [hse]; exact he)]; rfl
  · rw [if_neg he] at hrun
    have he' : ¬ sureEmptyO l.sure = true := by rw [hse]; exact he
    cases hh : hinted cod nom with
    | none =>
      rw [hh] at hrun
      have hrun' : (Option.none : Option (NextL LS × Gen TM)) = some (nex', g') := hrun
      cases hrun'
    | some b =>
      cases b with
      | false =>
        rw [hh] at hrun
        have hrun' : some (nex, g) = some (nex', g') := hrun
        cases hrun'
        refine ⟨l, rs, ?_, hR, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        unfold lazePast
        rw [if_neg he', ← hcod, hh]; rfl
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
          rw [if_neg he', ← hcod, hh]; rfl
        · rw [List.mem_singleton.1 hy]
          exact ⟨rfl, by simpa using he⟩

/-! ## `+past-if` -/

set_option maxHeartbeats 800000 in
/-- **The arm `+laze-past-if` against `+past-if`.** -/
theorem pastIf_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {env : ShapeEnv} {snd : Nomm → NeedOrd → Bool}
    {nom : Nomm} {region : List Nat} {l : Laze LS} {nex nex' : NextL LS} {g g' : Gen TM} {rs : Comp.RSt LS}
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
  · rw [if_pos hc] at hrun
    have hrun' : some (nex, g) = some (nex', g') := hrun
    cases hrun'
    refine ⟨l, rs, ?_, hR, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    have h1 : HoonSet.small l.sure.lok = true := by rw [hsm]; exact hc.1
    unfold lazePastIf
    rw [if_pos h1, hsnd h1, hR.ned, hc.2]; rfl
  · rw [if_neg hc] at hrun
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
    · rw [if_pos hs] at e4'; cases e4'
    · rw [if_neg hs] at e4'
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
          rw [if_pos h1, hsnd h1, hb]
          exact fin
        · rw [if_neg h1]
          exact fin
      · rw [List.mem_singleton.1 hy]
        exact ⟨rfl, by simpa using hs⟩

/-! ## `+lazy-bound` -/

/-- **The arm `+laze-bound` against `+lazy-bound`**: with the fresh identifier that `+run-shape` takes at the
call, the results are related by blocks, and one block was taken. -/
theorem bound_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {region : List Nat} {l : Laze LS}
    {nex nex' : NextL LS} {g g' : Gen TM} {i : Nat} (hR : RelB sofs sofp ρ l nex.laz)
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
  · rw [if_pos ha] at hrun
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
  · rw [if_neg ha] at hrun
    have hrun' : (Option.none : Option (NextL LS × Gen TM)) = some (nex', g') := hrun
    cases hrun'

/-! ## `+sect` -/

set_option maxHeartbeats 800000 in
/-- **The arm `+laze-sect` against `+sect`.**  The two blocks where the branches begin are the next two blocks;
with the two fresh identifiers renamed to them, and the fork of the first identifier to the fork of the first
block, the need of the fork is related by blocks to the `laze` of the fork. -/
theorem sect_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {l0 l1 : Laze LS} {nex0 nex1 : NextL LS}
    {o0e o1e : Nat} {rb : List Nat} {cB cW : TM (Nat × List Nat)} {g g' : Gen TM} {res : Lazy LS × Nat × Nat}
    {rs : Comp.RSt LS} (hR0 : RelB sofs sofp ρ l0 nex0.laz) (hR1 : RelB sofs sofp ρ l1 nex1.laz)
    (hf0 : sofsHas sofs rs.idg = false) (hf1 : sofsHas sofs (rs.idg + 1) = false)
    (hn0 : HoonMap.get sofp g.bo = Option.none) (hn1 : HoonMap.get sofp (g.bo + 1) = Option.none)
    (hm0 : ρ.mo rs.idg g.bo) (hm1 : ρ.mo (rs.idg + 1) (g.bo + 1)) (hmf : ρ.mf rs.idg g.bo)
    (hrun : sect nex0 nex1 o0e o1e rb cB cW g = some (res, g')) :
    ∃ l' rs', lazeSect l0 l1 rs = some (l', rs') ∧ RelB sofs sofp ρ l' res.1 ∧ rs'.sofs = rs.sofs ∧
      rs'.idg = rs.idg + 2 ∧ res.2.1 = g.bo ∧ res.2.2 = g.bo + 1 ∧
      ∀ y ∈ res.1.ents, y.o = g.bo ∨ y.o = g.bo + 1 ∨ (∃ b ∈ nex0.laz.ents ++ nex1.laz.ents, y.o = b.o) := by
  cases rb with
  | nil =>
    have hrun' : (Option.none : Option ((Lazy LS × Nat × Nat) × Gen TM)) = some (res, g') := hrun
    cases hrun'
  | cons rid rest =>
    simp only [sect] at hrun
    obtain ⟨o0b, g1, e1, hrun⟩ := bindC_some hrun
    obtain ⟨o1b, g2, e2, hrun⟩ := bindC_some hrun
    obtain ⟨u3, g3, e3, hrun⟩ := bindC_some hrun
    obtain ⟨u4, g4, e4, hrun⟩ := bindC_some hrun
    obtain ⟨gg, g5, e5, hrun⟩ := bindC_some hrun
    obtain ⟨rfl, hb1⟩ := emit_inv e1
    obtain ⟨rfl, hb2⟩ := emit_inv e2
    have tail : ∀ (gX : Gen TM), ((if nex0.th.args ≠ [] then (fun _ => Option.none)
        else if nex1.th.args ≠ [] then (fun _ => Option.none)
        else pure ((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++ Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS),
          g.bo, g1.bo)) : CM TM (Lazy LS × Nat × Nat)) gX = some (res, g') →
        res = ((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++ Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS),
          g.bo, g1.bo) := fun gX h => by
      by_cases a0 : nex0.th.args ≠ []
      · rw [if_pos a0] at h
        have h' : (Option.none : Option ((Lazy LS × Nat × Nat) × Gen TM)) = some (res, g') := h
        cases h'
      · rw [if_neg a0] at h
        by_cases a1 : nex1.th.args ≠ []
        · rw [if_pos a1] at h
          have h' : (Option.none : Option ((Lazy LS × Nat × Nat) × Gen TM)) = some (res, g') := h
          cases h'
        · rw [if_neg a1] at h
          have h' : some (((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++
              Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS), g.bo, g1.bo), gX) = some (res, g') := h
          exact (Prod.mk.inj (Option.some.inj h')).1.symm
    have hres : res = ((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++
        Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS), g.bo, g1.bo) := by
      by_cases hd : gg.drop = true
      · rw [if_pos hd] at hrun; exact tail _ hrun
      · rw [if_neg hd] at hrun
        obtain ⟨u6, g6, e6, hrun⟩ := bindC_some hrun
        exact tail _ hrun
    subst hres
    have B0 := one_ent (e := (⟨rs.idg, [(rs.idg, true)], l0.sure⟩ : LazeEnt LS))
      (x := (⟨g.bo, [(g.bo, true)], nex0.laz.sure⟩ : LazyEnt LS)) hf0 hn0 hm0 (WayR.cons true hmf F2.nil)
      hR0.ned hR0.lok (BlkE.push true hmf hR0.ents)
    have B1 := one_ent (e := (⟨rs.idg + 1, [(rs.idg, false)], l1.sure⟩ : LazeEnt LS))
      (x := (⟨g.bo + 1, [(g.bo, false)], nex1.laz.sure⟩ : LazyEnt LS)) hf1 hn1 hm1
      (WayR.cons false hmf F2.nil) hR1.ned hR1.lok (BlkE.push false hmf hR1.ents)
    refine ⟨⟨SureO.bunt, lazeSide rs.idg true rs.idg l0 ++ lazeSide rs.idg false (rs.idg + 1) l1⟩,
      { rs with idg := rs.idg + 1 + 1 }, rfl, ?_, rfl, rfl, rfl, hb1, fun y hy => ?_⟩
    · rw [hb1]
      exact relB_bunt (B0.append B1)
    · have side_o : ∀ (f : Nat) (yy : Bool) (o : Nat) (z : Lazy LS), y ∈ Lazy.side f yy o z →
          y.o = o ∨ ∃ b ∈ z.ents, y.o = b.o := fun f yy o z hy => by
        unfold Lazy.side at hy
        rcases List.mem_append.1 hy with hy | hy
        · unfold entIf at hy
          split at hy
          · exact absurd hy List.not_mem_nil
          · rw [List.mem_singleton.1 hy]; exact Or.inl rfl
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
          exact Or.inr ⟨b, hb, rfl⟩
      rcases List.mem_append.1 hy with hy | hy
      · rcases side_o _ _ _ _ hy with h | ⟨b, hb, e⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨b, List.mem_append_left _ hb, e⟩)
      · rcases side_o _ _ _ _ hy with h | ⟨b, hb, e⟩
        · exact Or.inr (Or.inl (by rw [h, hb1]))
        · exact Or.inr (Or.inr ⟨b, List.mem_append_right _ hb, e⟩)

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms past_rel
open Formalization.SkaModel.RunSpec.Drv in
#print axioms pastIf_rel
open Formalization.SkaModel.RunSpec.Drv in
#print axioms bound_rel
open Formalization.SkaModel.RunSpec.Drv in
#print axioms sect_rel
