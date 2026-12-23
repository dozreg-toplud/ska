import lemmas.RunS.RunBlkCelOps
import lemmas.RunS.RunInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The steps of `+split` and `+into` put guarded ops in front (track W, 2026-12-23)

For the field `cel` of `BlkShape` at `split_shape` (`RunSplitSoft.lean`) and `into_shape` (`RunIntoSoft.lean`).
The steps of the two walks (`+split-sure`, `+into-sure`, `+soft-split`, `+soft-into`) are read on the model for
two facts: the ops that they put in front of a block hold no `%hed` and no `%tal` (they are `%con`, `%imm`,
`%mov`), and the registers that those ops write are registers of the need that is taken apart or new ones.

* `FrontD D g g'`: the proxies are as they were, no register is lost, every block keeps its parameters and its
  terminator and gets ops in front without a `%hed` / `%tal`, whose destinations are in `D`.
* `frontD_mustAt`, `frontD_splitNeed`, `frontD_splitSure`, `frontD_intoLoop`, `frontD_intoSure`: the steps without
  soft labels; `softSplit_frontD`, `softInto_frontD`: the steps at a soft label.
* `FrontD.blkCel`: (CEL) after such a step, when `D` is "no proxy".

Theorems; no row.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **Ops in front, without a split, that write registers of `D`.** -/
def FrontD (D : Nat → Prop) (g g' : Gen TM) : Prop :=
  g'.cond = g.cond ∧ g.re ≤ g'.re ∧
  ∀ x, (HoonMap.get g.blocks x = none → HoonMap.get g'.blocks x = none) ∧
    ∀ b, HoonMap.get g.blocks x = some b → ∃ K, HoonMap.get g'.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ ∧
      ∀ p ∈ K, splitOf p = none ∧ ∀ d, Opt.aliasDst p = some d → D d

theorem FrontD.ofEq {D : Nat → Prop} {g g' : Gen TM} (eb : g'.blocks = g.blocks) (ec : g'.cond = g.cond)
    (er : g.re ≤ g'.re) : FrontD D g g' :=
  ⟨ec, er, fun x => ⟨fun h => by rw [eb]; exact h,
    fun b hb => ⟨[], by rw [eb, hb]; rfl, fun p hp => by cases hp⟩⟩⟩

theorem FrontD.refl (D : Nat → Prop) (g : Gen TM) : FrontD D g g := FrontD.ofEq rfl rfl (Nat.le_refl _)

theorem FrontD.trans {D : Nat → Prop} {g g1 g2 : Gen TM} (h1 : FrontD D g g1) (h2 : FrontD D g1 g2) :
    FrontD D g g2 := by
  obtain ⟨c1, r1, b1⟩ := h1
  obtain ⟨c2, r2, b2⟩ := h2
  refine ⟨c2.trans c1, Nat.le_trans r1 r2, fun x => ⟨fun h => (b2 x).1 ((b1 x).1 h), fun b hb => ?_⟩⟩
  obtain ⟨K1, e1, k1⟩ := (b1 x).2 b hb
  obtain ⟨K2, e2, k2⟩ := (b2 x).2 _ e1
  refine ⟨K2 ++ K1, by rw [e2, List.append_assoc], fun p hp => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact k2 p hp
  · exact k1 p hp

theorem frontD_re {D : Nat → Prop} {g g' : Gen TM} {a : Nat} (h : (re : CM TM Nat) g = some (a, g')) :
    FrontD D g g' ∧ a = g.re ∧ g'.re = g.re + 1 := by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'
  exact ⟨FrontD.ofEq rfl rfl (Nat.le_succ _), rfl, rfl⟩

theorem frontD_addOps {D : Nat → Prop} {o : Nat} {K : List Pole} {g g' : Gen TM}
    (h : addOps o K g = some ((), g'))
    (hK : ∀ p ∈ K, splitOf p = none ∧ ∀ d, Opt.aliasDst p = some d → D d) : FrontD D g g' := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.blocks o).map fun b =>
        ((), ({ g with blocks := HoonMap.put g.blocks o { b with body := K ++ b.body } } : Gen TM))) =
      some ((), g') := h
  split at h'
  · cases h'; exact FrontD.refl D g
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h'; cases h'
    | some b0 =>
      rw [hb] at h'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h'
      subst h'
      refine ⟨rfl, Nat.le_refl _, fun x => ⟨fun hn => ?_, fun b hx => ?_⟩⟩
      · by_cases hxo : x = o
        · subst hxo; rw [hb] at hn; cases hn
        · simp [HoonMap.get_put, hxo, hn]
      · by_cases hxo : x = o
        · subst hxo
          rw [hb] at hx
          cases hx
          exact ⟨K, by simp [HoonMap.get_put], hK⟩
        · exact ⟨[], by simp [HoonMap.get_put, hxo, hx], fun p hp => by cases hp⟩

/-- `+must`: no op; the need that it gives names registers of the need or a new one. -/
theorem frontD_must {D : Nat → Prop} {ned n : Need} {r : Nat} {g g' : Gen TM}
    (h : must ned g = some ((r, n), g')) (hn : ∀ x ∈ flattenNeed ned, D x) (hD : ∀ x, g.re ≤ x → D x) :
    FrontD D g g' ∧ ∀ x ∈ flattenNeed n, D x := by
  cases ned with
  | both r0 h0 t0 =>
    have h' : some ((r0, Need.both r0 h0 t0), g) = some ((r, n), g') := h
    cases h'; exact ⟨FrontD.refl D g, hn⟩
  | this r0 =>
    have h' : some ((r0, Need.this r0), g) = some ((r, n), g') := h
    cases h'; exact ⟨FrontD.refl D g, hn⟩
  | pair p q =>
    obtain ⟨a, g1, e1, h⟩ := bindC_some h
    obtain ⟨f1, ea, _⟩ := frontD_re (D := D) e1
    subst ea
    have h' : some ((g.re, Need.both g.re p q), g1) = some ((r, n), g') := h
    cases h'
    refine ⟨f1, fun x hx => ?_⟩
    have hx' : x ∈ g.re :: (flattenNeed p ++ flattenNeed q) := hx
    rcases List.mem_cons.1 hx' with e | hx'
    · rw [e]; exact hD _ (Nat.le_refl _)
    · exact hn x hx'
  | none =>
    obtain ⟨a, g1, e1, h⟩ := bindC_some h
    obtain ⟨f1, ea, _⟩ := frontD_re (D := D) e1
    subst ea
    have h' : some ((g.re, Need.this g.re), g1) = some ((r, n), g') := h
    cases h'
    refine ⟨f1, fun x hx => ?_⟩
    have hx' : x ∈ [g.re] := hx
    rw [List.mem_singleton.1 hx']; exact hD _ (Nat.le_refl _)
  | lax g0 r0 h0 t0 =>
    have h' : (none : Option ((Nat × Need) × Gen TM)) = some ((r, n), g') := h
    cases h'

/-- `+must-at`: for a `%lax` need the ops of `+lax-whole`, which write its registers. -/
theorem frontD_mustAt {D : Nat → Prop} {o : Nat} {ned n : Need} {r : Nat} {g g' : Gen TM}
    (h : mustAt o ned g = some ((r, n), g')) (hn : ∀ x ∈ flattenNeed ned, D x) (hD : ∀ x, g.re ≤ x → D x) :
    FrontD D g g' ∧ ∀ x ∈ flattenNeed n, D x := by
  cases ned with
  | lax g0 r0 h0 t0 =>
    obtain ⟨w, g1, e1, h⟩ := bindC_some h
    obtain ⟨f1, ew, _⟩ := frontD_re (D := D) e1
    subst ew
    obtain ⟨u, g2, e2, h⟩ := bindC_some h
    have h' : some ((g.re, Need.this g.re), g2) = some ((r, n), g') := h
    cases h'
    have hn' : ∀ x ∈ g0 :: r0 :: (flattenNeed h0 ++ flattenNeed t0), D x := hn
    refine ⟨f1.trans (frontD_addOps e2 (fun p hp => ?_)), fun x hx => ?_⟩
    · simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
      · exact ⟨rfl, fun d hd => by
          have e : d = r0 := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hn' r0 (by simp)⟩
      · exact ⟨rfl, fun d hd => by
          have e : d = g0 := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hn' g0 (by simp)⟩
      · exact ⟨rfl, fun d hd => by
          have e : d = y := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hn' y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩
    · have hx' : x ∈ [g.re] := hx
      rw [List.mem_singleton.1 hx']; exact hD _ (Nat.le_refl _)
  | both r0 h0 t0 => exact frontD_must (ned := Need.both r0 h0 t0) h hn hD
  | this r0 => exact frontD_must (ned := Need.this r0) h hn hD
  | pair p q => exact frontD_must (ned := Need.pair p q) h hn hD
  | none => exact frontD_must (ned := Need.none) h hn hD

/-- `+split-need`: a `%con` into a register of the need, or the ops of `+lax-parts`. -/
theorem frontD_splitNeed {D : Nat → Prop} {o : Nat} {ned nh nt : Need} {g g' : Gen TM}
    (h : splitNeed ned o g = some ((nh, nt), g')) (hn : ∀ x ∈ flattenNeed ned, D x)
    (hD : ∀ x, g.re ≤ x → D x) : FrontD D g g' := by
  cases ned with
  | pair p q =>
    have h' : some ((p, q), g) = some ((nh, nt), g') := h
    cases h'; exact FrontD.refl D g
  | none =>
    have h' : some ((Need.none, Need.none), g) = some ((nh, nt), g') := h
    cases h'; exact FrontD.refl D g
  | this r =>
    obtain ⟨a, g1, e1, h⟩ := bindC_some h
    obtain ⟨b, g2, e2, h⟩ := bindC_some h
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((Need.this a, Need.this b), g3) = some ((nh, nt), g') := h
    cases h'
    exact ((frontD_re e1).1.trans (frontD_re e2).1).trans (frontD_addOps e3 (fun p hp => by
      rw [List.mem_singleton.1 hp]
      exact ⟨rfl, fun d hd => by
        have e : d = r := by simpa [Opt.aliasDst] using hd.symm
        rw [e]; exact hn r (by simp [flattenNeed])⟩))
  | both r h0 t0 =>
    have hn' : ∀ x ∈ r :: (flattenNeed h0 ++ flattenNeed t0), D x := hn
    obtain ⟨hed, g1, e1, h⟩ := bindC_some h
    obtain ⟨tel, g2, e2, h⟩ := bindC_some h
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((hed.2, tel.2), g3) = some ((nh, nt), g') := h
    cases h'
    obtain ⟨f1, _⟩ := frontD_mustAt (r := hed.1) (n := hed.2) e1
      (fun x hx => hn' x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hD
    obtain ⟨f2, _⟩ := frontD_mustAt (r := tel.1) (n := tel.2) e2
      (fun x hx => hn' x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
      (fun x hx => hD x (Nat.le_trans f1.2.1 hx))
    exact (f1.trans f2).trans (frontD_addOps e3 (fun p hp => by
      rw [List.mem_singleton.1 hp]
      exact ⟨rfl, fun d hd => by
        have e : d = r := by simpa [Opt.aliasDst] using hd.symm
        rw [e]; exact hn' r (by simp)⟩))
  | lax g0 r h0 t0 =>
    have hn' : ∀ x ∈ g0 :: r :: (flattenNeed h0 ++ flattenNeed t0), D x := hn
    obtain ⟨u, g1, e1, h⟩ := bindC_some h
    have h' : some ((h0, t0), g1) = some ((nh, nt), g') := h
    cases h'
    exact frontD_addOps e1 (fun p hp => by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨rfl, fun d hd => by
          have e : d = g0 := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hn' g0 (by simp)⟩
      · exact ⟨rfl, fun d hd => by
          have e : d = r := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hn' r (by simp)⟩)

theorem frontD_splitSure {D : Nat → Prop} {sur sh st : Sure LS} {o : Nat} {g g' : Gen TM}
    (h : splitSure sur o g = some ((sh, st), g')) (hn : ∀ x ∈ flattenNeed sur.ned, D x)
    (hD : ∀ x, g.re ≤ x → D x) : FrontD D g g' :=
  frontD_splitNeed (splitSure_some h).2 hn hD

/-- The loop of `+into-need`: `%con`s into registers of the need or into registers that the loop made, and the
ops of `+lax-parts`. -/
theorem frontD_intoLoop {D : Nat → Prop} (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need))
    (ops : List Pole) (g : Gen TM) (a : Need × Need) (g' : Gen TM),
    intoLoop o axe ned tack ops g = some (a, g') → (∀ x ∈ flattenNeed ned, D x) → (∀ x, g.re ≤ x → D x) →
    (∀ p ∈ ops, splitOf p = none ∧ ∀ d, Opt.aliasDst p = some d → D d) → FrontD D g g' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ops g a g' h hn hD hops
    by_cases h1 : axe ≤ 1
    · unfold Comp.intoLoop at h
      rw [dif_pos h1] at h
      obtain ⟨u, g1, e1, h⟩ := bindC_some h
      have h' : some ((ned, rollTack tack), g1) = some (a, g') := h
      cases h'
      exact frontD_addOps e1 hops
    · have hm : mas axe < axe := mas_lt axe (by omega)
      unfold Comp.intoLoop at h
      rw [dif_neg h1] at h
      cases ned with
      | none => exact ih _ hm _ _ _ g a g' h hn hD hops
      | this r =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        obtain ⟨f1, el, er1⟩ := frontD_re (D := D) e1
        obtain ⟨f2, er', er2⟩ := frontD_re (D := D) e2
        have hD2 : ∀ x, g2.re ≤ x → D x := fun x hx => hD x (by omega)
        refine (f1.trans f2).trans (ih _ hm _ _ _ g2 a g' h (fun x hx => ?_) hD2 (fun p hp => ?_))
        · simp only [flattenNeed, List.mem_singleton] at hx
          rw [hx]
          split
          · exact hD _ (by omega)
          · exact hD _ (by omega)
        · rcases List.mem_cons.1 hp with e | hp
          · rw [e]
            exact ⟨rfl, fun d hd => by
              have e : d = r := by simpa [Opt.aliasDst] using hd.symm
              rw [e]; exact hn r (by simp [flattenNeed])⟩
          · exact hops p hp
      | pair p q =>
        have hn' : ∀ x ∈ flattenNeed p ++ flattenNeed q, D x := hn
        refine ih _ hm _ _ _ g a g' h (fun x hx => ?_) hD hops
        split at hx
        · exact hn' x (List.mem_append_left _ hx)
        · exact hn' x (List.mem_append_right _ hx)
      | both r hh t =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        have hn' : ∀ x ∈ r :: (flattenNeed hh ++ flattenNeed t), D x := hn
        obtain ⟨f1, n1⟩ := frontD_mustAt (r := l.1) (n := l.2) e1
          (fun x hx => hn' x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hD
        have hD1 : ∀ x, g1.re ≤ x → D x := fun x hx => hD x (Nat.le_trans f1.2.1 hx)
        obtain ⟨f2, n2⟩ := frontD_mustAt (r := r'.1) (n := r'.2) e2
          (fun x hx => hn' x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) hD1
        have hD2 : ∀ x, g2.re ≤ x → D x := fun x hx => hD1 x (Nat.le_trans f2.2.1 hx)
        refine (f1.trans f2).trans (ih _ hm _ _ _ g2 a g' h (fun x hx => ?_) hD2 (fun p hp => ?_))
        · split at hx
          · exact n1 x hx
          · exact n2 x hx
        · rcases List.mem_cons.1 hp with e | hp
          · rw [e]
            exact ⟨rfl, fun d hd => by
              have e : d = r := by simpa [Opt.aliasDst] using hd.symm
              rw [e]; exact hn' r (by simp)⟩
          · exact hops p hp
      | lax g0 r hh t =>
        have hn' : ∀ x ∈ g0 :: r :: (flattenNeed hh ++ flattenNeed t), D x := hn
        refine ih _ hm _ _ _ g a g' h (fun x hx => ?_) hD (fun p hp => ?_)
        · split at hx
          · exact hn' x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
          · exact hn' x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
        · rcases List.mem_append.1 hp with hp | hp
          · simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨rfl, fun d hd => by
                have e : d = g0 := by simpa [Opt.aliasDst] using hd.symm
                rw [e]; exact hn' g0 (by simp)⟩
            · exact ⟨rfl, fun d hd => by
                have e : d = r := by simpa [Opt.aliasDst] using hd.symm
                rw [e]; exact hn' r (by simp)⟩
          · exact hops p hp

theorem frontD_intoSure {D : Nat → Prop} {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g g' : Gen TM}
    (h : intoSure axe sur o g = some ((sd, sr), g')) (hn : ∀ x ∈ flattenNeed sur.ned, D x)
    (hD : ∀ x, g.re ≤ x → D x) : FrontD D g g' := by
  obtain ⟨_, _, _, hn'⟩ := intoSure_some h
  unfold Comp.intoNeed at hn'
  by_cases h0 : axe = 0
  · rw [if_pos h0] at hn'
    have h' : (none : Option ((Need × Need) × Gen TM)) = some ((sd.ned, sr.ned), g') := hn'
    cases h'
  · rw [if_neg h0] at hn'
    by_cases h1 : axe = 1
    · rw [if_pos h1] at hn'
      have h' : some ((sur.ned, Need.none), g) = some ((sd.ned, sr.ned), g') := hn'
      have e : g = g' := congrArg Prod.snd (Option.some.inj h')
      rw [← e]; exact FrontD.refl D g
    · rw [if_neg h1] at hn'
      exact frontD_intoLoop o axe sur.ned [] [] g _ g' hn' hn hD (fun p hp => by cases hp)

/-- A piece at a new label: the blocks, the proxies and the registers are as they were. -/
theorem mkPiece_frontD {D : Nat → Prop} {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS}
    {s s1 : GenSf TM} {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) : FrontD D s.g s1.g := by
  have h1 := (mkPiece_st h).2.1
  exact FrontD.ofEq (by rw [h1]) (by rw [h1]) (by rw [h1]; exact Nat.le_refl _)

/-- `+soft-split`. -/
theorem softSplit_frontD {D : Nat → Prop} {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hn : ∀ x ∈ flattenNeed e.sure.ned, D x)
    (hD : ∀ x, s.g.re ≤ x → D x) : FrontD D s.g s'.g := by
  obtain ⟨p, sh, st, g1, _, _, hs, s3, e3, e4⟩ := softSplit_eq h
  exact ((frontD_splitSure hs hn hD).trans (mkPiece_frontD e3)).trans (mkPiece_frontD e4)

/-- The loop of `+soft-into` makes pieces at new labels. -/
theorem softIntoLoop_frontD {D : Nat → Prop} (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ (rut : Nat) (ned : Need) (s : Nat) (out : List (LazyEnt LS)) (st st' : GenSf TM)
      (res : List (LazyEnt LS) × List (LazyEnt LS)), 1 ≤ s →
      softIntoLoop p way bd ned s rut out st = some (res, st') → FrontD D st.g st'.g := by
  intro rut
  induction rut using Nat.strongRecOn with
  | _ rut ih =>
    intro ned s out st st' res hs h
    by_cases h1 : rut ≤ 1
    · unfold softIntoLoop at h
      rw [dif_pos h1] at h
      have h' : some ((bd, out), st) = some (res, st') := h
      cases h'; exact FrontD.refl D _
    · cases ned with
      | pair pn qn =>
        obtain ⟨b, st1, d, e, _, hrest⟩ := softIntoLoop_pair (by omega) hs rfl h
        exact (mkPiece_frontD e).trans (ih _ (mas_lt rut (by omega)) _ _ _ _ _ _
          (Nat.le_trans (by omega : 1 ≤ 2 * s) (Nat.le_add_right _ _)) hrest)
      | none =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : some ((bd, out), st) = some (res, st') := h
        cases h'; exact FrontD.refl D _
      | this r =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : (none : Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)) = some (res, st') := h
        cases h'
      | both r hh t =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : (none : Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)) = some (res, st') := h
        cases h'
      | lax g r hh t =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : (none : Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)) = some (res, st') := h
        cases h'

/-- `+soft-into`. -/
theorem softInto_frontD {D : Nat → Prop} {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM}
    {bd out : List (LazyEnt LS)} (h : softInto e axe s = some ((bd, out), s'))
    (hn : ∀ x ∈ flattenNeed e.sure.ned, D x) (hD : ∀ x, s.g.re ≤ x → D x) : FrontD D s.g s'.g := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, _, _, hs, e3, _, e4, _, hl⟩ := softInto_eq h
  exact (((frontD_intoSure hs hn hD).trans (mkPiece_frontD e3)).trans (mkPiece_frontD e4)).trans
    (softIntoLoop_frontD p e.way bd' axe rec.ned 1 bl sl s' (bd, out) (Nat.le_refl _) hl)

/-- **(CEL) after ops in front that write no proxy and hold no split.** -/
theorem FrontD.blkCel {s s' : GenSf TM} (h : BlkCel s)
    (hf : FrontD (fun d => HoonMap.get s.g.cond d = none) s.g s'.g) : BlkCel s' := by
  obtain ⟨ec, _, hb⟩ := hf
  refine h.step ec (fun o b' hg => ?_) (fun hs => hs.mono fun o b0 h0 => ?_)
  · cases h0 : HoonMap.get s.g.blocks o with
    | none => rw [(hb o).1 h0] at hg; cases hg
    | some b0 =>
      obtain ⟨K, e, hK⟩ := (hb o).2 b0 h0
      rw [e] at hg
      cases hg
      exact ⟨fun d hd => h.pdef o b0 h0 d (List.mem_append_left _ hd),
        Or.inr ⟨K, o, b0, h0, rfl, OpsCel.of_noSplit (fun p hp => (hK p hp).1), fun d hd => by
          obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
          exact (hK p hp).2 d hpd⟩⟩
  · obtain ⟨K, e, _⟩ := (hb o).2 b0 h0
    exact ⟨o, _, K, e, fun _ => rfl, rfl⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.frontD_splitSure
#print axioms Formalization.SkaModel.RunSpec.frontD_intoSure
#print axioms Formalization.SkaModel.RunSpec.softSplit_frontD
#print axioms Formalization.SkaModel.RunSpec.softInto_frontD
#print axioms Formalization.SkaModel.RunSpec.FrontD.blkCel
