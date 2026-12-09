import lemmas.Ska.RawInvSix6
import lemmas.Ska.CompLazyRun
import lemmas.Ska.CompMede

/-!
# `ATS6` through `+sect`

README Gaps 14 (b), track D (fork `k6s`).  The `ATS6` part of `ksrSectSpec`
(`RawInvCLCheckSixR.lean`): `+sect` (`sect`, `CompLazyRun.lean`) emits the
two blocks `yes = bo` (`hop nex0.th`) and `nuh = bo + 1` (`hop nex1.th`),
tags them, and `sectThread` gives the join (the common hop target `tgt` of
the two ends `o0end`, `o1end`) new parameters and the two ends' hops as many
new arguments.

* `k6s_acyc_ext`: new blocks that jump only to old ones keep `Acyc`;
  `k6s_jedge_congr`: `JEdge` depends only on the jump targets.
* **`k6s_sect`** (track M45: read off `+sect`'s spec, `Ska/SectSpec.lean`, every block
  after through `SectThr.fin`): from `ATS6` before `+sect`, the halves' jump targets
  blocks with no parameter, the two ends below `bo`, and, of the join `tgt`
  (the hop target of the block at `o0end`), that it is neither half's jump
  target and that only the two ends jump to it: `ATS6` after, `bo` up by
  two, the result `(mk bunt [((bo, nex0.laz), (bo + 1, nex1.laz))] [], bo,
  bo + 1)`, the two new blocks, the halves passing no argument, every old
  block keeping its body and jump targets, and the jump graph after is the
  one before with the two edges `bo -> nex0.th.there`,
  `bo + 1 -> nex1.th.there`.
* `k6s_sect_fresh`: the two new blocks are `Fresh`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The jump graph -/

/-- The jump targets of a block. -/
def k6sT (b : Blob) : List Nat := (finJumps b.fin).map (·.there)

theorem k6s_jedge_iff {bl : Map Blob} {y x : Nat} :
    JEdge bl y x ↔ ∃ b, HoonMap.get bl x = some b ∧ y ∈ k6sT b := by
  unfold JEdge k6sT
  constructor
  · rintro ⟨b, hb, j, hj, rfl⟩
    exact ⟨b, hb, List.mem_map.mpr ⟨j, hj, rfl⟩⟩
  · rintro ⟨b, hb, hy⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact ⟨b, hb, j, hj, rfl⟩

/-- **`JEdge` depends only on the jump targets.** -/
theorem k6s_jedge_congr {bl bl' : Map Blob}
    (h : ∀ k, (HoonMap.get bl' k).map k6sT = (HoonMap.get bl k).map k6sT) (y x : Nat) :
    JEdge bl' y x ↔ JEdge bl y x := by
  rw [k6s_jedge_iff, k6s_jedge_iff]
  have e := h x
  constructor
  · rintro ⟨b, hb, hy⟩
    rw [hb] at e
    cases hx : HoonMap.get bl x with
    | none => rw [hx] at e; cases e
    | some c =>
      rw [hx] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨c, rfl, e ▸ hy⟩
  · rintro ⟨b, hb, hy⟩
    rw [hb] at e
    cases hx : HoonMap.get bl' x with
    | none => rw [hx] at e; cases e
    | some c =>
      rw [hx] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨c, rfl, e.symm ▸ hy⟩

theorem k6s_acc_irrefl {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun hx => ih x hx hx

/-- **New blocks that jump only to old blocks keep `Acyc`.** -/
theorem k6s_acyc_ext {bl bl' : Map Blob} (hA : Acyc bl)
    (hd : ∀ y x, JEdge bl y x → (HoonMap.get bl y).isSome = true)
    (hold : ∀ y x, JEdge bl' y x → (HoonMap.get bl x).isSome = true → JEdge bl y x)
    (hnew : ∀ y x, JEdge bl' y x → (HoonMap.get bl x).isSome = false → (HoonMap.get bl y).isSome = true) :
    Acyc bl' := by
  have key : ∀ k, Acc (JEdge bl) k → (HoonMap.get bl k).isSome = true → Acc (JEdge bl') k := by
    intro k hk
    induction hk with
    | intro x _ ih =>
      intro hx
      exact Acc.intro x fun y hy => ih y (hold y x hy hx) (hd y x (hold y x hy hx))
  intro k
  cases e : (HoonMap.get bl k).isSome with
  | true => exact key k (hA k) e
  | false => exact Acc.intro k fun y hy => key y (hA y) (hnew y k hy e)

/-! ## `+sect` -/

/-- **`ATS6` through `+sect`**, with the frame of the old blocks, the two new
blocks and the jump graph after (track M45: read off `+sect`'s spec, `sect_specF`,
`sectThread_spec` and `SectThr.fin`). -/
theorem k6s_sect {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} {g0 g1 : Comp.Gen Map} {x : Lazy S × Nat × Nat}
    (hA : ATS6 g0) (hp0 : HasPar nex0.th.there [] g0) (hp1 : HasPar nex1.th.there [] g0)
    (he0 : o0end < g0.bo) (he1 : o1end < g0.bo)
    (hJ : ∀ b0 t0, HoonMap.get g0.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      t0.there ≠ nex0.th.there ∧ t0.there ≠ nex1.th.there ∧
      ∀ k b, HoonMap.get g0.blocks k = some b → ∀ j ∈ finJumps b.fin, j.there = t0.there → k = o0end ∨ k = o1end)
    (h : (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) g0 = some (x, g1)) :
    ATS6 g1 ∧ g1.bo = g0.bo + 2 ∧
    x = (mk Sure.bunt [((g0.bo, nex0.laz), (g0.bo + 1, nex1.laz))] [], g0.bo, g0.bo + 1) ∧
    HoonMap.get g1.blocks g0.bo = some ⟨[], [], Termin.hop nex0.th⟩ ∧
    HoonMap.get g1.blocks (g0.bo + 1) = some ⟨[], [], Termin.hop nex1.th⟩ ∧
    nex0.th.args = [] ∧ nex1.th.args = [] ∧
    (∀ k b, HoonMap.get g0.blocks k = some b →
      ∃ b', HoonMap.get g1.blocks k = some b' ∧ b'.body = b.body ∧ k6sT b' = k6sT b) ∧
    (∀ y z, JEdge g1.blocks y z ↔
      JEdge g0.blocks y z ∨ (z = g0.bo ∧ y = nex0.th.there) ∨ (z = g0.bo + 1 ∧ y = nex1.th.there)) := by
  obtain ⟨hd, hbo1, hblk, hacyc⟩ := hA
  obtain ⟨rid, rest, rfl, rfl, a0, a1, -, hF⟩ := sect_specF h
  obtain ⟨b0, b1, bt, t0, t1, ths, d⟩ := sectThread_spec (hF hd)
  generalize hgA : sixGenL g0 nex0.th nex1.th (rid :: rest) = gA at d
  have hbA : ∀ k, HoonMap.get gA.blocks k =
      if k = g0.bo + 1 then some ⟨[], [], Termin.hop nex1.th⟩ else if k = g0.bo then some ⟨[], [], Termin.hop nex0.th⟩
      else HoonMap.get g0.blocks k := fun k => by rw [← hgA]; exact sixGenL_get nex0.th nex1.th (rid :: rest) hd k
  have hlt : ∀ k b, HoonMap.get g0.blocks k = some b → k < g0.bo := fun k b hb => (hblk k b hb).1
  have hold : ∀ k b, HoonMap.get g0.blocks k = some b → HoonMap.get gA.blocks k = some b := fun k b hb => by
    rw [hbA, if_neg (by have := hlt _ _ hb; omega), if_neg (by have := hlt _ _ hb; omega), hb]
  have hb0 : HoonMap.get g0.blocks o0end = some b0 := by
    rw [← d.hb0, hbA, if_neg (by omega), if_neg (by omega)]
  have m0 : t0 ∈ finJumps b0.fin := by rw [d.hf0]; simp [finJumps]
  obtain ⟨b2, hb2, -⟩ := (hblk _ _ hb0).2.1.1 t0 m0
  have hbt : HoonMap.get g0.blocks t0.there = some bt := by
    rw [Option.some.inj (d.hbt.symm.trans (hold _ _ hb2))]; exact hb2
  have tlt := hlt _ _ hbt
  obtain ⟨hJ0, hJ1, hJk⟩ := hJ b0 t0 hb0 d.hf0
  have hbo : g1.bo = g0.bo + 2 := by rw [d.bo, ← hgA, sixGenL_bo]
  -- every block keeps its jump targets, and its parameters off the join
  have hT : ∀ k, (HoonMap.get g1.blocks k).map k6sT = (HoonMap.get gA.blocks k).map k6sT := fun k => by
    cases e : HoonMap.get gA.blocks k with
    | none => rw [d.blocks, e]; rfl
    | some b =>
      obtain ⟨b', e'⟩ := d.fwd e
      rw [e', Option.map_some, Option.map_some]
      rcases (d.fin e e').2.2 with ⟨-, -, f⟩ | ⟨y, t, -, ft, tt, f⟩
      · rw [k6sT, k6sT, f]
      · simp [k6sT, f, ft, finJumps, tt]
  have hpar : ∀ z b2, HoonMap.get g0.blocks z = some b2 → ∃ b2', HoonMap.get g1.blocks z = some b2' ∧
      b2'.par = (if z = t0.there then thTns ths else []) ++ b2.par := fun z b2 hz => by
    obtain ⟨b', e'⟩ := d.fwd (hold _ _ hz)
    exact ⟨b', e', (d.fin (hold _ _ hz) e').2.1⟩
  have keep : ∀ j : Jmp, j.there ≠ t0.there →
      (∃ b2, HoonMap.get g0.blocks j.there = some b2 ∧ j.args.length = b2.par.length) →
      ∃ b2, HoonMap.get g1.blocks j.there = some b2 ∧ j.args.length = b2.par.length := fun j hj ⟨b2, h2, l2⟩ => by
    obtain ⟨b2', e2', p2'⟩ := hpar _ _ h2
    exact ⟨b2', e2', by rw [p2', if_neg hj, List.nil_append, l2]⟩
  -- the jump graph
  have hJA : ∀ y z, JEdge gA.blocks y z ↔
      JEdge g0.blocks y z ∨ (z = g0.bo ∧ y = nex0.th.there) ∨ (z = g0.bo + 1 ∧ y = nex1.th.there) := by
    intro y z
    constructor
    · rintro ⟨b, hb, j, hj, rfl⟩
      rw [hbA] at hb
      split at hb
      · rename_i e
        obtain rfl := Option.some.inj hb
        simp only [finJumps, List.mem_singleton] at hj
        subst hj
        exact Or.inr (Or.inr ⟨e, rfl⟩)
      · split at hb
        · rename_i _ e
          obtain rfl := Option.some.inj hb
          simp only [finJumps, List.mem_singleton] at hj
          subst hj
          exact Or.inr (Or.inl ⟨e, rfl⟩)
        · exact Or.inl ⟨b, hb, j, hj, rfl⟩
    · rintro (⟨b, hb, j, hj, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨b, hold _ _ hb, j, hj, rfl⟩
      · exact ⟨_, by rw [hbA, if_neg (by omega), if_pos rfl], nex0.th, by simp [finJumps], rfl⟩
      · exact ⟨_, by rw [hbA, if_pos rfl], nex1.th, by simp [finJumps], rfl⟩
  have n0 : HoonMap.get g0.blocks g0.bo = Option.none := by
    cases e : HoonMap.get g0.blocks g0.bo with
    | none => rfl
    | some b => exact absurd (hlt _ _ e) (Nat.lt_irrefl _)
  have n1 : HoonMap.get g0.blocks (g0.bo + 1) = Option.none := by
    cases e : HoonMap.get g0.blocks (g0.bo + 1) with
    | none => rfl
    | some b => have := hlt _ _ e; omega
  have hAcA : Acyc gA.blocks := k6s_acyc_ext hacyc
    (fun y x hy => by
      obtain ⟨b, hb, j, hj, e⟩ := hy
      obtain ⟨b2, hb2', -⟩ := (hblk _ _ hb).2.1.1 j hj
      rw [← e, hb2']
      rfl)
    (fun y x hy hx => by
      rcases (hJA y x).mp hy with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h
      · simp [n0] at hx
      · simp [n1] at hx)
    (fun y x hy hx => by
      rcases (hJA y x).mp hy with ⟨b, hb, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp [hb] at hx
      · obtain ⟨bn, hbn, -⟩ := hp0
        rw [hbn]
        rfl
      · obtain ⟨bn, hbn, -⟩ := hp1
        rw [hbn]
        rfl)
  have hJ1' : ∀ y z, JEdge g1.blocks y z ↔ JEdge gA.blocks y z := k6s_jedge_congr hT
  have hAc : Acyc g1.blocks := by
    have e : JEdge g1.blocks = JEdge gA.blocks := funext fun y => funext fun z => propext (hJ1' y z)
    intro k
    rw [e]
    exact hAcA k
  -- `BATC` of every block after
  have hB : ∀ k b', HoonMap.get g1.blocks k = some b' → k < g0.bo + 2 ∧ BATC g1.blocks b' ∧ 1 ≤ k := by
    intro k b' e'
    obtain ⟨b, e⟩ := d.bwd e'
    have f := (d.fin e e').2.2
    rw [hbA] at e
    -- one of the two new blocks: no argument, to a block with no parameter off the join
    have new : ∀ (th : Jmp), th.args = [] → HasPar th.there [] g0 → t0.there ≠ th.there → g0.bo ≤ k →
        b = ⟨[], [], Termin.hop th⟩ → BATC g1.blocks b' := fun th ha hp hn hk eb => by
      subst eb
      rcases f with ⟨-, -, f⟩ | ⟨_, _, ho, -⟩
      · refine ⟨fun j hj => ?_, fun ht => by rw [f] at ht; simp [Compiler.twoWay] at ht⟩
        rw [f] at hj
        simp only [finJumps, List.mem_singleton] at hj
        subst hj
        obtain ⟨bn, hbn, hpn⟩ := hp
        exact keep _ (Ne.symm hn) ⟨bn, hbn, by rw [ha, hpn]; rfl⟩
      · rcases ho with ho | ho <;> omega
    split at e
    · exact ⟨by omega, new _ a1 hp1 hJ1 (by omega) (Option.some.inj e).symm, by omega⟩
    · split at e
      · exact ⟨by omega, new _ a0 hp0 hJ0 (by omega) (Option.some.inj e).symm, by omega⟩
      · have hB0 := hblk _ _ e
        refine ⟨by omega, ?_, hB0.2.2⟩
        rcases f with ⟨n0, n1, f⟩ | ⟨y, t, -, ft, tt, f⟩
        · refine ⟨fun j hj => ?_, fun ht j hj => ?_⟩
          · rw [f] at hj
            refine keep j (fun ej => ?_) (hB0.2.1.1 j hj)
            rcases hJk k b e j hj ej with h | h
            · exact n0 h
            · exact n1 h
          · rw [f] at ht hj
            exact hB0.2.1.2 ht j hj
        · refine ⟨fun j hj => ?_, fun ht => by rw [f] at ht; simp [Compiler.twoWay] at ht⟩
          rw [f] at hj
          simp only [finJumps, List.mem_singleton] at hj
          subst hj
          obtain ⟨bt', ebt, pt⟩ := hpar _ _ hbt
          obtain ⟨b2, h2, l2⟩ := hB0.2.1.1 t (by rw [ft]; simp [finJumps])
          rw [tt, hbt] at h2
          cases h2
          refine ⟨bt', ebt, ?_⟩
          simp only [pt, if_pos, List.length_append, thX_length, l2]
  refine ⟨⟨by rw [d.drop, ← hgA, sixGenL_drop]; exact hd, by omega, fun k b hk => by rw [hbo]; exact hB k b hk, hAc⟩, hbo, rfl,
    ?_, ?_, a0, a1, fun k b hb => ?_, fun y z => (hJ1' y z).trans (hJA y z)⟩
  · rw [d.get_other (by omega) (by omega) (by omega), hbA, if_neg (by omega), if_pos rfl]
  · rw [d.get_other (by omega) (by omega) (by omega), hbA, if_pos rfl]
  · obtain ⟨b', e'⟩ := d.fwd (hold _ _ hb)
    have t := hT k
    rw [e', hold _ _ hb, Option.map_some, Option.map_some] at t
    exact ⟨b', e', (d.fin (hold _ _ hb) e').1, Option.some.inj t⟩

/-- **The two new blocks of `+sect` are `Fresh`.** -/
theorem k6s_sect_fresh {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} {g0 g1 : Comp.Gen Map} {x : Lazy S × Nat × Nat}
    (hA : ATS6 g0) (hp0 : HasPar nex0.th.there [] g0) (hp1 : HasPar nex1.th.there [] g0)
    (he0 : o0end < g0.bo) (he1 : o1end < g0.bo)
    (hJ : ∀ b0 t0, HoonMap.get g0.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      t0.there ≠ nex0.th.there ∧ t0.there ≠ nex1.th.there ∧
      ∀ k b, HoonMap.get g0.blocks k = some b → ∀ j ∈ finJumps b.fin, j.there = t0.there → k = o0end ∨ k = o1end)
    (h : (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) g0 = some (x, g1)) :
    Fresh g1 (jmp0 x.2.1) ∧ Fresh g1 (jmp0 x.2.2) := by
  obtain ⟨-, -, rfl, h0, h1, -⟩ := k6s_sect hA hp0 hp1 he0 he1 hJ h
  exact ⟨⟨_, h0, rfl, rfl⟩, ⟨_, h1, rfl, rfl⟩⟩

end Raw
end SkaModel
end Formalization
