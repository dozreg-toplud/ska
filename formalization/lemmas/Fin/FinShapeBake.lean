import lemmas.Fin.FinShapeSum
import lemmas.RunS.RunLaxOrd

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# L3 whole: the bake commutes with the erasure, so (SHAPE-SIM) is (WAY-SUM) alone (track FIN, run ten)

`FinShapeSum.lean` has the collapse and `+sure-of` behind the way-sum.  Here is the last part of L3:

* `bakeGo_ord`, `bakeNeed_ord`: where `+bake-need` returns on a need, `+bake-need-ord` on its shape returns the
  shape of what it returned (the registers and the list of immediates forgotten).  (The fact was proved once on
  the old models, `lemmas/Ska/ShapeDone.lean` of track M2, which this head does not build; this is its statement
  on the models of this head, where the two arms are partial.)
* **`shape_of_sum`**: a `%must` sweep compile and a final compile whose lazy needs have one way-sum give ONE
  shape: `rs.shape = r.needNew`.
* **`shapeSim_of_sum`**: both conjuncts of (SHAPE-SIM) (the Hoon's assert `%shape-mismatch`, and `.sur`) from
  `WaySum`.

So L3 is a theorem, and (SHAPE-SIM) is exactly L2 in its way-sum form (`WaySum` of `FinShapeSum.lean`; the law is
`simAt` of `FinShapeSim.lean`, at the driver's compiles `simAt_member` of `FinShapeSimDrv.lean`).
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

theorem toOrd_eq_none {a : Need} : needToOrd a = NeedOrd.none ↔ a = Need.none := by
  cases a <;> simp [needToOrd]

theorem toOrd_consNeed (a b : Need) : needToOrd (consNeed a b) = consOrd (needToOrd a) (needToOrd b) := by
  unfold consNeed consOrd
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h, if_pos ⟨toOrd_eq_none.2 h.1, toOrd_eq_none.2 h.2⟩]; rfl
  · rw [if_neg h, if_neg (fun h' => h ⟨toOrd_eq_none.1 h'.1, toOrd_eq_none.1 h'.2⟩)]; rfl

/-- `+need-fits` reads the shape of a need. -/
theorem needFits_toOrd : ∀ (ned : Need) (d : Noun), needFits ned d = ordFits (needToOrd ned) d
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.lax _ _ _ _, Noun.atom _ => rfl
  | Need.lax _ _ _ _, Noun.cell (Noun.atom _) _ => rfl
  | Need.lax _ _ _ _, Noun.cell (Noun.cell _ _) _ => rfl
  | Need.pair p q, Noun.atom _ => rfl
  | Need.pair p q, Noun.cell a b => by
    simp only [needFits, needToOrd, ordFits, needFits_toOrd p a, needFits_toOrd q b]
  | Need.both _ h t, Noun.atom _ => rfl
  | Need.both _ h t, Noun.cell a b => by
    simp only [needFits, needToOrd, ordFits, needFits_toOrd h a, needFits_toOrd t b]

theorem bakeTest_toOrd (ned : Need) (k : Sock) :
    bakeTest (needFits ned) k = bakeTest (ordFits (needToOrd ned)) k := by
  cases k with
  | void => rfl
  | mk c d => simp only [bakeTest, needFits_toOrd]

/-- **The loop of `+bake-need` on a need, where it returns, is `+bake-need-ord` on its shape.** -/
theorem bakeGo_ord : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (r : Need × List (Nat × Noun)),
    bakeGo ned k imm = some r → bakeNeedOrd (needToOrd ned) k = some (needToOrd r.1)
  | Need.none, k, imm, r, h => by
    simp only [bakeGo, Option.bind_eq_some_iff] at h
    obtain ⟨fit, hf, h⟩ := h
    rw [bakeTest_toOrd] at hf
    simp only [needToOrd] at hf
    simp only [needToOrd, bakeNeedOrd, hf, Option.bind_some]
    cases fit with
    | true =>
      simp only [if_true, Option.map_eq_some_iff] at h
      obtain ⟨i, -, rfl⟩ := h
      rfl
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
      subst h
      rfl
  | Need.this x, k, imm, r, h => by
    simp only [bakeGo, Option.bind_eq_some_iff] at h
    obtain ⟨fit, hf, h⟩ := h
    rw [bakeTest_toOrd] at hf
    simp only [needToOrd] at hf
    simp only [needToOrd, bakeNeedOrd, hf, Option.bind_some]
    cases fit with
    | true =>
      simp only [if_true, Option.map_eq_some_iff] at h
      obtain ⟨i, -, rfl⟩ := h
      rfl
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
      subst h
      rfl
  | Need.lax g x a b, k, imm, r, h => by
    simp only [bakeGo, Option.bind_eq_some_iff] at h
    obtain ⟨fit, hf, h⟩ := h
    cases fit with
    | true =>
      simp only [if_true, Option.map_eq_some_iff] at h
      obtain ⟨i, hi, -⟩ := h
      simp only [bakeAll] at hi
      cases hi
    | false => simp only [Bool.false_eq_true, if_false] at h; cases h
  | Need.pair p q, k, imm, r, h => by
    simp only [bakeGo, Option.bind_eq_some_iff] at h
    obtain ⟨fit, hf, h⟩ := h
    rw [bakeTest_toOrd] at hf
    simp only [needToOrd] at hf
    simp only [needToOrd, bakeNeedOrd, hf, Option.bind_some]
    cases fit with
    | true =>
      simp only [if_true, Option.map_eq_some_iff] at h
      obtain ⟨i, -, rfl⟩ := h
      rfl
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, r', hr, rfl⟩ := h
      simp only [Bool.false_eq_true, if_false, bakeGo_ord p _ _ l hl, bakeGo_ord q _ _ r' hr, Option.bind_some,
        Option.map_some, toOrd_consNeed]
  | Need.both x a b, k, imm, r, h => by
    simp only [bakeGo, Option.bind_eq_some_iff] at h
    obtain ⟨fit, hf, h⟩ := h
    rw [bakeTest_toOrd] at hf
    simp only [needToOrd] at hf
    simp only [needToOrd, bakeNeedOrd, hf, Option.bind_some]
    cases fit with
    | true =>
      simp only [if_true, Option.map_eq_some_iff] at h
      obtain ⟨i, -, rfl⟩ := h
      rfl
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, r', hr, rfl⟩ := h
      simp only [Bool.false_eq_true, if_false, bakeGo_ord a _ _ l hl, bakeGo_ord b _ _ r' hr, Option.bind_some,
        Option.map_some, ← toOrd_consNeed]
      cases consNeed l.1 r'.1 <;> rfl

/-- **`+bake-need` on a need, where it returns, is `+bake-need-ord` on its shape.** -/
theorem bakeNeed_ord {ned : Need} {k : Sock} {r : Need × List (Nat × Noun)} (h : bakeNeed ned k = some r) :
    bakeNeedOrd (needToOrd ned) k = some (needToOrd r.1) :=
  bakeGo_ord ned k [] r h

/-- **L3, the shape**: one way-sum, one shape. -/
theorem shape_of_sum {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock}
    {rs : SweepRes} {r : MemRes LS} {st : GenSf TM} (h1 : sweepRes senv true nm less = some rs)
    (h2 : memberRes env snd nm less = some (r, st)) (h : WaySum rs.l r.laz) : rs.shape = r.needNew := by
  cases less with
  | void => cases h1
  | mk cape dat =>
    unfold sweepRes at h1
    simp only [if_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨⟨l, st1⟩, -, col, hcol, shape, hshape, sur, -, rfl⟩ := h1
    unfold memberRes at h2
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h2
    obtain ⟨⟨nex, g1⟩, -, ⟨⟨nedF, laz, o⟩, g2⟩, hc, bak, hbak, sur', -, rfl, -⟩ := h2
    unfold collapseShapeS at hc
    split at hc
    · cases hc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨ord, hord, ⟨nedF', g'⟩, halloc, ⟨rfl, rfl, -⟩, -⟩ := hc
      have hw : lazeCollapseT l cape = shapeColT nex.laz cape := collapse_of_sum h cape
      rw [hw, hord] at hcol
      have e : ord = col := Option.some.inj hcol
      subst e
      have hto : needToOrd nedF' = ord := (alloc_sem ord _ _ _ halloc).2.2.2.2.1
      have hb := bakeNeed_ord hbak
      rw [hto] at hb
      rw [hb] at hshape
      exact (Option.some.inj hshape).symm

/-- **(SHAPE-SIM) from (WAY-SUM)**: the shape and `.sur` of the `%must` sweep compile are those of the final
compile. -/
theorem shapeSim_of_sum {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock}
    {rs : SweepRes} {r : MemRes LS} {st : GenSf TM} (h1 : sweepRes senv true nm less = some rs)
    (h2 : memberRes env snd nm less = some (r, st)) (h : WaySum rs.l r.laz) :
    rs.shape = r.needNew ∧ rs.sur = r.sur :=
  ⟨shape_of_sum h1 h2 h, sur_of_sum h1 h2 h⟩

end Drv
end Formalization.SkaModel.RunSpec
