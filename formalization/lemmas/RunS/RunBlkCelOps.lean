import lemmas.RunS.RunBlkCel
import lemmas.RunS.RunLook
import lemmas.RunS.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Ops only in front of blocks, guarded among themselves: `FrontCel` (track W, run one, 2026-12-23)

The walks over requests (`Wk` of `RunMede.lean`, `WkS` of `RunSoftWalk.lean`) hand their ops to the sites as
`∃ K`, with what the ops do and not what they are.  The clause (CEL) of those structures asks `OpsCel (K x)` at
every block `x`; it is proved here from the model functions alone:

* `FrontCel g g'`: every block of `g` is in `g'` with ops in front of its body that are guarded among themselves
  (`OpsCel` of `RunBlkCel.lean`); `frontCel_addOps`, `FrontCel.trans`;
* `FrontCel.opsCel`: with `Prep K g g'` the ops in front are `K x`, so `OpsCel (K x)` at every block;
* the ops of `+sure-require-look` and of the loop of `+mede` hold no `%hed` / `%tal`
  (`sureRequireLook_noSplit`, `medeLoop_front`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **Ops only in front of the old blocks, guarded among themselves.** -/
def FrontCel (g g' : Gen TM) : Prop :=
  ∀ x b, HoonMap.get g.blocks x = some b →
    ∃ K b', HoonMap.get g'.blocks x = some b' ∧ b'.body = K ++ b.body ∧ OpsCel K

theorem FrontCel.ofBlocks {g g' : Gen TM} (e : g'.blocks = g.blocks) : FrontCel g g' :=
  fun x b h => ⟨[], b, by rw [e]; exact h, rfl, opsCel_nil⟩

theorem FrontCel.refl (g : Gen TM) : FrontCel g g := FrontCel.ofBlocks rfl

theorem FrontCel.trans {g g1 g2 : Gen TM} (h1 : FrontCel g g1) (h2 : FrontCel g1 g2) : FrontCel g g2 := by
  intro x b hb
  obtain ⟨K1, b1, hb1, e1, c1⟩ := h1 x b hb
  obtain ⟨K2, b2, hb2, e2, c2⟩ := h2 x b1 hb1
  exact ⟨K2 ++ K1, b2, hb2, by rw [e2, e1, List.append_assoc], c2.append c1⟩

/-- `+add-ops` of ops that are guarded among themselves. -/
theorem frontCel_addOps {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g'))
    (hK : OpsCel K) : FrontCel g g' := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.blocks o).map fun b =>
        ((), ({ g with blocks := HoonMap.put g.blocks o { b with body := K ++ b.body } } : Gen TM))) =
      some ((), g') := h
  split at h'
  · cases h'; exact FrontCel.refl g
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h'; cases h'
    | some b0 =>
      rw [hb] at h'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h'
      subst h'
      intro x b hx
      by_cases hxo : x = o
      · subst hxo
        rw [hb] at hx
        cases hx
        exact ⟨K, ⟨b0.par, K ++ b0.body, b0.fin⟩, by simp [HoonMap.get_put], rfl, hK⟩
      · exact ⟨[], b, by simp [HoonMap.get_put, hxo, hx], rfl, opsCel_nil⟩

/-- **The ops of a `Prep` between states with `FrontCel`** are guarded among themselves at every block. -/
theorem FrontCel.opsCel {K : Nat → List Pole} {g g' g'' : Gen TM} (hf : FrontCel g g'') (hp : Prep K g g')
    (e : g'.blocks = g''.blocks) : ∀ x, (HoonMap.get g.blocks x).isSome = true → OpsCel (K x) := by
  intro x hx
  cases hb : HoonMap.get g.blocks x with
  | none => rw [hb] at hx; cases hx
  | some b =>
    obtain ⟨K', b', hb', eb, c⟩ := hf x b hb
    have := hp.blocks x
    rw [e, hb', hb] at this
    simp only [Option.map_some, Option.some.injEq] at this
    subst this
    have e2 : K x ++ b.body = K' ++ b.body := eb
    rw [List.append_cancel_right e2]
    exact c

/-! ## The ops of `+sure-require-look` hold no `%hed` / `%tal` -/

theorem laxWholeOps_noSplit (w g r : Nat) (h t : Need) : ∀ p ∈ laxWholeOps w g r h t, splitOf p = none := by
  intro p hp
  simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨y, _, rfl⟩ <;> rfl

theorem lookPath_noSplit : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    ∃ K, lop' = K ++ lop ∧ ∀ p ∈ K, splitOf p = none
  | axe, hax, n, lop, g, g', n', lop', h => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      have nilK : ∃ K : List Pole, lop = K ++ lop ∧ ∀ p ∈ K, splitOf p = none :=
        ⟨[], rfl, fun p hp => by cases hp⟩
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact nilK
      | this r => cases h; exact nilK
      | pair p q => cases h; exact nilK
      | both r p q => cases h; exact nilK
      | lax g0 r p q => cases h; exact nilK
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        obtain ⟨K1, hK1, hd1⟩ := lookPath_noSplit axe hax (Need.this g.re) _ _ g' n' lop' h'
        refine ⟨K1 ++ laxWholeOps g.re g0 r hh t, by rw [hK1, List.append_assoc], fun p hp => ?_⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact hd1 p hp
        · exact laxWholeOps_noSplit _ _ _ _ _ p hp
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          exact lookPath_noSplit (mas axe) hm _ lop g g1 x lop1 hx
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          exact lookPath_noSplit (mas axe) hm _ lop g g1 x lop1 hx
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem lookFold_noSplit : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') →
    ∃ K, lop' = K ++ lop ∧ ∀ p ∈ K, splitOf p = none
  | [], n, lop, g, g', n', lop', h => by cases h; exact ⟨[], rfl, fun p hp => by cases hp⟩
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : ∃ K, lop1 = K ++ lop ∧ ∀ p ∈ K, splitOf p = none := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨[], rfl, fun p hp => by cases hp⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          exact lookPath_noSplit a (by omega) n lop g g1 n1 lop1 hs
    obtain ⟨K1, e1, d1⟩ := step
    obtain ⟨K2, e2, d2⟩ := lookFold_noSplit l n1 lop1 g1 g' n' lop' h
    exact ⟨K2 ++ K1, by rw [e2, e1, List.append_assoc], fun p hp =>
      (List.mem_append.1 hp).elim (d2 p) (d1 p)⟩

/-- **The ops of `+sure-require-look` hold no `%hed` / `%tal`.** -/
theorem sureRequireLook_noSplit {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) : ∀ p ∈ lop, splitOf p = none := by
  rw [sureRequireLook_eq] at h
  obtain ⟨K, hK, hd⟩ := lookFold_noSplit _ _ _ g g' ned' lop h
  rw [List.append_nil] at hK
  subst hK
  exact hd

/-- An op without a split in front of immediates: the ops of `+crash-need`. -/
theorem crashOps_noSplit {p0 : Pole} (h0 : splitOf p0 = none) (l : List Nat) (f : Nat → Noun) :
    ∀ p ∈ p0 :: l.map (fun x => Pole.imm (f x) x), splitOf p = none := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h0
  · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
    rfl

/-! ## The loop of `+mede` puts ops without a `%hed` / `%tal` -/

theorem frontCel_crashNeed {o n : Nat} {ned : Need} {g g' : Gen TM}
    (h : crashNeed o (Sum.inl n) ned g = some ((), g')) : FrontCel g g' := by
  have h' : (re >>= fun r => addOps o (Pole.imm (A n) r :: Pole.cel r ::
      (flattenNeed ned).map fun x => Pole.imm (A 0) x)) g = some ((), g') := h
  obtain ⟨r, g1, h1, h2⟩ := bindC_some h'
  have e1 : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h1
  cases e1
  exact (FrontCel.ofBlocks (g := g) (g' := { g with re := g.re + 1 }) rfl).trans
    (frontCel_addOps h2 (OpsCel.of_noSplit (fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
      rfl)))

theorem medeLoop_front (o : Nat) : ∀ (som : Noun) (ned : Need) (g g' : Gen TM),
    medeLoop o som ned g = some ((), g') → FrontCel g g'
  | som, Need.none, g, g', h => by
    simp only [medeLoop] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact FrontCel.refl g
  | som, Need.this r, g, g', h => by
    simp only [medeLoop] at h
    exact frontCel_addOps h (OpsCel.of_noSplit (by simp [splitOf]))
  | som, Need.lax gg r hh t, g, g', h => by
    simp only [medeLoop] at h
    exact frontCel_addOps h (OpsCel.of_noSplit (fun p hp => by
      simp only [laxWholeOps, List.tail_cons, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨y, _, rfl⟩ <;> rfl))
  | Noun.atom n, Need.pair p q, g, g', h => by
    simp only [medeLoop] at h
    exact frontCel_crashNeed h
  | Noun.cell a b, Need.pair p q, g, g', h => by
    simp only [medeLoop] at h
    obtain ⟨u, g1, h1, h2⟩ := bindC_some h
    exact (medeLoop_front o a p g g1 h1).trans (medeLoop_front o b q g1 g' h2)
  | Noun.atom n, Need.both r hh t, g, g', h => by
    simp only [medeLoop] at h
    exact frontCel_crashNeed h
  | Noun.cell a b, Need.both r hh t, g, g', h => by
    simp only [medeLoop] at h
    obtain ⟨u, g0, h0, h⟩ := bindC_some h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    exact ((frontCel_addOps h0 (OpsCel.of_noSplit (by simp [splitOf]))).trans
      (medeLoop_front o a hh g0 g1 h1)).trans (medeLoop_front o b t g1 g' h2)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.FrontCel.opsCel
#print axioms Formalization.SkaModel.RunSpec.sureRequireLook_noSplit
#print axioms Formalization.SkaModel.RunSpec.medeLoop_front
