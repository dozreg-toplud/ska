import lemmas.Ska.SccLoopSoft2Shape
import lemmas.Ska.CompTopOK

/-! # The shape equation of `member`, reduced to the two collapses (track M2, 2026-12-01)

The compiler's debug assert `shape-check` (`desk/lib/nock-compilation.hoon`, lines 3552 to 3561;
OFF while `shape-check` is not defined) says, on `%done`:

    (bake-need-ord (laze-collapse l cape.less.b) less.b) = need-new

where `l` is the `laze` of `+run-shape` and `need-new` is `(need-to-ordered ned.bak)`, `bak` the
`+bake-need` of `ned-final`, the registers `+collapse-shape` allocated for the shape
`+shape-collapse` of the lazy need of `+run`.  It is the clause `shape` of `Hyp`
(`Ska/SccLoop.lean`).

PROVED here, the outer half: **`+bake-need` on a need is `+bake-need-ord` on its shape**
(`bakeGo_ord`, `bakeNeed_ord`), and the registers of `+need-ord-alloc-regs` have the shape they
were allocated for (`needOrdAllocRegs_ord`).  So `need-new` of the `%done` compile is
`(bake-need-ord (shape-collapse laz) less.b)` (`memDoneMS2_nn`), the SAME outer function as the
sweeps' compile (`sweepM_nn`), and the shape equation is what is left inside
(**`shape_of_collapse`**): `+shape-collapse` of the lazy need of `+run` is `+laze-collapse` of the
`laze` of `+run-shape`.

The inner equation (`CollapseAgree`) is a simulation of `runLCS2` by `runShape` (one induction on
the nomm, over every goal and `sup`).  It is PROVED for the nomms built from cons, `%0`, `%1`,
`%2` with no known callee, the direct `%2` with key `~` (a soft call included, track M6, where the
two soft tests agree: `SofAgreeAt`), `%3`, `%4`, `%5`, `%7`, `%10`, `%12`, `%6` under `%done` /
`%pick`, and the hints `+run` drops (`%fast`, track M6) (`collapseAgree_frag`,
`Ska/CollapseRun.lean`, tracks M3 to M6); then `%mean` (M7), `%6` under `%next` (M8), and the kept
hints `%11` and the direct `%2` with a memo key (track L7): so for EVERY nomm, under `CallsOK` and
`MeanOK` (README Gaps 35 (g) to (l)). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

theorem needToOrd_eq_none {a : Need} : needToOrd a = NeedOrd.none ↔ a = Need.none := by
  cases a <;> simp [needToOrd]

/-- `+need-fits` reads the shape of a need. -/
theorem needFits_ord : ∀ (ned : Need) (d : Noun), needFits ned d = ordFits (needToOrd ned) d
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair p q, Noun.atom _ => rfl
  | Need.pair p q, Noun.cell a b => by
    simp only [needFits, needToOrd, ordFits, needFits_ord p a, needFits_ord q b]
  | Need.both _ h t, Noun.atom _ => rfl
  | Need.both _ h t, Noun.cell a b => by
    simp only [needFits, needToOrd, ordFits, needFits_ord h a, needFits_ord t b]

theorem bakeTest_ord (ned : Need) (k : Sock) : bakeTest (needFits ned) k = bakeTest (ordFits (needToOrd ned)) k := by
  cases k with
  | void => rfl
  | mk c d => simp only [bakeTest, needFits_ord]

theorem needToOrd_consNeed (a b : Need) : needToOrd (consNeed a b) = consOrdB (needToOrd a) (needToOrd b) := by
  unfold consNeed consOrdB
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h, if_pos ⟨needToOrd_eq_none.2 h.1, needToOrd_eq_none.2 h.2⟩]; rfl
  · rw [if_neg h, if_neg fun h' => h ⟨needToOrd_eq_none.1 h'.1, needToOrd_eq_none.1 h'.2⟩]; rfl

/-- **The loop of `+bake-need` on a need is `+bake-need-ord` on its shape.** -/
theorem bakeGo_ord : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)),
    needToOrd (bakeGo ned k imm).1 = bakeNeedOrd (needToOrd ned) k
  | Need.none, _, _ => rfl
  | Need.this r, k, imm => by
    simp only [bakeGo, needToOrd, bakeNeedOrd]
    rw [show bakeTest (needFits (Need.this r)) k = bakeTest (ordFits NeedOrd.this) k from bakeTest_ord (Need.this r) k]
    split <;> rfl
  | Need.pair p q, k, imm => by
    simp only [bakeGo, needToOrd, bakeNeedOrd]
    rw [show bakeTest (needFits (Need.pair p q)) k = bakeTest (ordFits (NeedOrd.pair (needToOrd p) (needToOrd q))) k
      from bakeTest_ord (Need.pair p q) k]
    split
    · rfl
    · simp only [needToOrd_consNeed, bakeGo_ord p, bakeGo_ord q]
  | Need.both r h t, k, imm => by
    simp only [bakeGo, needToOrd, bakeNeedOrd]
    rw [show bakeTest (needFits (Need.both r h t)) k = bakeTest (ordFits (NeedOrd.both (needToOrd h) (needToOrd t))) k
      from bakeTest_ord (Need.both r h t) k]
    split
    · rfl
    · rw [← bakeGo_ord h (So.hed k) imm, ← bakeGo_ord t (So.tel k) (bakeGo h (So.hed k) imm).2, ← needToOrd_consNeed]
      cases consNeed (bakeGo h (So.hed k) imm).1 (bakeGo t (So.tel k) (bakeGo h (So.hed k) imm).2).1 <;> rfl

/-- **`+bake-need` on a need is `+bake-need-ord` on its shape.** -/
theorem bakeNeed_ord (ned : Need) (k : Sock) : needToOrd (bakeNeed ned k).1 = bakeNeedOrd (needToOrd ned) k :=
  bakeGo_ord ned k []

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The registers of `+need-ord-alloc-regs` have the shape they were allocated for.** -/
theorem needOrdAllocRegs_ord : ∀ (ord : NeedOrd) (g g' : Gen Map) (ned : Need),
    needOrdAllocRegs ord g = some (ned, g') → needToOrd ned = ord
  | NeedOrd.none, g, g', ned, h => by
    simp only [needOrdAllocRegs, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | NeedOrd.this, g, g', ned, h => by
    simp only [needOrdAllocRegs, bind_apply, re_apply, pure_apply, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | NeedOrd.pair p q, g, g', ned, h => by
    obtain ⟨hn, ga, h1, h⟩ := bind_some h
    obtain ⟨tn, gb, h2, h⟩ := bind_some h
    split at h
    · cases h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [needToOrd, needOrdAllocRegs_ord p _ _ _ h1, needOrdAllocRegs_ord q _ _ _ h2]
  | NeedOrd.both p q, g, g', ned, h => by
    obtain ⟨r0, g0', h0, h⟩ := bind_some h
    obtain ⟨hn, ga, h1, h⟩ := bind_some h
    obtain ⟨tn, gb, h2, h⟩ := bind_some h
    split at h
    · cases h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [needToOrd, needOrdAllocRegs_ord p _ _ _ h1, needOrdAllocRegs_ord q _ _ _ h2]

end Comp

namespace SccLoop

open Nock Formalization.Hoon Formalization.SkaModel.Comp Formalization.Compiler

/-- **`need-new` of the `%done` compile is `+bake-need-ord` of the shape of `+shape-collapse`.** -/
theorem memDoneMS2_nn {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {m : MemInfo} {o : Out NeedOrd}
    (h : memDoneMS2 env snd m = some o) :
    ∃ nex g1 ord, runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none m.nm CGoalL.done [] (GenSf.ofGen gen0)
        = some (nex, g1) ∧ shapeColT nex.laz m.cape = some ord ∧
      o.nn = bakeNeedOrd ord (Sock.mk m.cape m.data) := by
  unfold memDoneMS2 at h
  obtain ⟨⟨nex, g1⟩, hrun, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · cases h
  · obtain ⟨ord, hord, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨nedF, g2⟩, hal, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨sur, -, h⟩ := Option.map_eq_some_iff.1 h
    refine ⟨nex, g1, ord, hrun, hord, ?_⟩
    rw [← h]
    show needToOrd (bakeNeed nedF (Sock.mk m.cape m.data)).1 = _
    rw [bakeNeed_ord, needOrdAllocRegs_ord ord _ _ _ hal]

/-- **`need-new` of the sweeps' `%must` compile is `+bake-need-ord` of the shape of
`+laze-collapse`.** -/
theorem sweepM_nn {r : RealCfg} {x : ShapeX} {env : CallEnv} {m : MemInfo} {o : Out NeedOrd}
    (h : sweepM { r with laze := lazeReal x } Mode.must env m = some o) :
    ∃ l st col, runShape (S := CSet) (shapeEnvOf x env) Option.none m.nm GoalS.done rsSt0 = some (l, st) ∧
      lazeCollapseT l m.cape = some col ∧ o.nn = bakeNeedOrd col (Sock.mk m.cape m.data) := by
  unfold sweepM at h
  obtain ⟨⟨col, sur⟩, hl, h⟩ := Option.map_eq_some_iff.1 h
  have hl' : lazeRealG (S := CSet) x Mode.must env m = some (col, sur) := hl
  unfold lazeRealG at hl'
  obtain ⟨⟨l, st⟩, hrun, hl'⟩ := Option.bind_eq_some_iff.1 hl'
  obtain ⟨col', hcol, hl'⟩ := Option.bind_eq_some_iff.1 hl'
  obtain ⟨sur', -, hl'⟩ := Option.map_eq_some_iff.1 hl'
  obtain ⟨rfl, -⟩ := Prod.mk.inj hl'
  exact ⟨l, st, col', hrun, hcol, by rw [← h]⟩

/-- **The inner equation of the shape check**: where the two runs of a member answer,
`+shape-collapse` of the lazy need of `+run` is `+laze-collapse` of the `laze` of `+run-shape`.
PROVED for every nomm under `CallsOK` and `MeanOK` (`collapseAgree_frag`, `Ska/CollapseRun.lean`; on a
fragment of nomms until track L7) (executed: `Ska/RunShapeAgree.lean`, the two lazy needs are equal up to registers and identifiers
on 380 hint-free nomms; `Ska/TabModelCheck.lean`, the whole equation at every key). -/
def CollapseAgree (x : ShapeX) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (m : MemInfo) : Prop :=
  ∀ nex g1 l st, runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none m.nm CGoalL.done [] (GenSf.ofGen gen0)
      = some (nex, g1) →
    runShape (S := CSet) (shapeEnvOf x env) Option.none m.nm GoalS.done rsSt0 = some (l, st) →
    shapeColT nex.laz m.cape = lazeCollapseT l m.cape

/-- **The shape equation from the inner one**: where the `%done` compile and the `%must` compile of
a member both answer and the two collapses agree, they have the same `need-new`. -/
theorem shape_of_collapse {r : RealCfg} {x : ShapeX} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {m : MemInfo}
    {od om : Out NeedOrd} (hd : memDoneMS2 env snd m = some od)
    (hm : sweepM { r with laze := lazeReal x } Mode.must env m = some om) (hc : CollapseAgree x env snd m) :
    od.nn = om.nn := by
  obtain ⟨nex, g1, ord, hrun, hord, hn⟩ := memDoneMS2_nn hd
  obtain ⟨l, st, col, hrs, hcol, hn'⟩ := sweepM_nn hm
  have := hc nex g1 l st hrun hrs
  rw [hord, hcol] at this
  rw [hn, hn', Option.some.inj this]

end SccLoop
end SkaModel
end Formalization
