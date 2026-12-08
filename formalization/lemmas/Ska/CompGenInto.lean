import lemmas.Ska.CompGenConsD
import lemmas.Ska.CompClean

/-!
# `+into` per label (track B21)

`+into` at a lazy goal (`intoL`: a fresh hop block, then `intoLoopL`, the
walk of `+into-sure` over the goal's tree, `CompGenWalk.lean`) has the spec
per label of `+split` (`SplitOKD`), over the product `intoK a` (the edit,
donor first) with middle registers (`mid = true`: the walk of `+into-need`
writes the fresh registers of its path, `MidR`).

* `must_fresh`: `+must` allocates at most its one register.
* `intoRec_regs`: the registers the ops of `+into-need` name are the need's
  or fresh, and every fresh one is named.
* `intoK`, **`stepOKD_into`**: `+into-sure` gives a piece (`StepOKD`).
* `intoLoopL_okD`, **`intoL_okD`**: `+into`'s loop and `+into` per label.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`+must` allocates at most its one register.** -/
theorem must_fresh {ned n : Need} {r : Nat} {g g' : Gen Map} (h : must ned g = some ((r, n), g')) :
    ∀ y, g.re ≤ y → y < g'.re → y = r := by
  cases ned with
  | both x p q =>
    simp only [must, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    intro y h1 h2; omega
  | this x =>
    simp only [must, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    intro y h1 h2; omega
  | pair p q =>
    simp only [must, bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    intro y h1 h2; simp only at h2; omega
  | none =>
    simp only [must, bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    intro y h1 h2; simp only at h2; omega

/-- **The registers of the ops of `+into-need`**: each is the need's or fresh,
and every fresh one is named by an op. -/
theorem intoRec_regs : ∀ (axe : Nat) (ned : Need) (g g' : Gen Map) (d r : Need) (ops : List Pole),
    1 ≤ axe → intoRec axe ned g = some ((d, r, ops), g') →
    (∀ q ∈ ops, ∀ y ∈ poleRegs q, NMem ned y ∨ (g.re ≤ y ∧ y < g'.re)) ∧
    (∀ y, g.re ≤ y → y < g'.re → ∃ q ∈ ops, y ∈ poleRegs q) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
  intro ned g g' d r ops ha h
  rw [intoRec] at h
  by_cases h1 : axe ≤ 1
  · rw [dif_pos h1] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨fun q hq => by simp at hq, fun y a b => by omega⟩
  rw [dif_neg h1] at h
  have lt := mas_lt axe (by omega)
  have m1 : 1 ≤ mas axe := mas_pos axe (by omega)
  generalize decide (cap axe = 2) = b at h
  cases ned with
  | none =>
    obtain ⟨⟨d0, r0, ops0⟩, g1, e1, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨W1, W2⟩ := ih _ lt _ _ _ _ _ _ m1 e1
    exact ⟨fun q hq y hy => (W1 q hq y hy).elim (fun e => e.elim) Or.inr, W2⟩
  | this x0 =>
    obtain ⟨l, gl, hl, h⟩ := bind_some h
    rw [re_apply] at hl; simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨l', gl', hl', h⟩ := bind_some h
    rw [re_apply] at hl'; simp only [Option.some.injEq, Prod.mk.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
    obtain ⟨⟨d0, r0, ops0⟩, g1, e1, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    have L : g.re + 2 ≤ g1.re := (intoRec_ok _ _ _ _ _ _ _ m1 e1).le
    obtain ⟨W1, W2⟩ := ih _ lt _ _ _ _ _ _ m1 e1
    refine ⟨fun q hq y hy => ?_, fun y a c => ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · rcases W1 q hq y hy with e | e
        · have : y = if b then g.re else g.re + 1 := e
          exact Or.inr ⟨by cases b <;> simp at this <;> omega, by cases b <;> simp at this <;> omega⟩
        · exact Or.inr ⟨by simp only at e; omega, e.2⟩
      · simp only [List.mem_singleton] at hq; subst hq
        simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact Or.inr ⟨Nat.le_refl _, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl rfl
    · by_cases e : y < g.re + 2
      · refine ⟨Pole.con g.re (g.re + 1) x0, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false]; omega
      · obtain ⟨q, hq, hy⟩ := W2 y (by simp only; omega) c
        exact ⟨q, List.mem_append_left _ hq, hy⟩
  | pair p q =>
    obtain ⟨⟨d0, r0, ops0⟩, g1, e1, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    have sub_new : ∀ y, NMem (if b then p else q) y → NMem (Need.pair p q) y := fun y hy => by
      cases b <;> simp at hy <;> simp [NMem, hy]
    obtain ⟨W1, W2⟩ := ih _ lt _ _ _ _ _ _ m1 e1
    exact ⟨fun q' hq y hy => (W1 q' hq y hy).imp (sub_new y) id, W2⟩
  | both x0 hh tt =>
    obtain ⟨⟨rl, nl⟩, g1, h1', h⟩ := bind_some h
    obtain ⟨⟨rt, nt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨⟨d0, r0, ops0⟩, g3, e1, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨G1, L1, M1, Q1, -⟩ := must_spec h1'
    obtain ⟨G2, L2, M2, Q2, -⟩ := must_spec h2
    have F1 := must_fresh h1'
    have F2 := must_fresh h2
    have L3 := (intoRec_ok _ _ _ _ _ _ _ m1 e1).le
    obtain ⟨W1, W2⟩ := ih _ lt _ _ _ _ _ _ m1 e1
    have sn : ∀ y, NMem (if b then nl else nt) y → NMem (Need.both x0 hh tt) y ∨ (g.re ≤ y ∧ y < g2.re) :=
      fun y hy => by
        cases b
        · rcases M2 y hy with e | e
          · exact Or.inl (Or.inr (Or.inr e))
          · exact Or.inr ⟨by omega, e.2⟩
        · rcases M1 y hy with e | e
          · exact Or.inl (Or.inr (Or.inl e))
          · exact Or.inr ⟨e.1, by omega⟩
    refine ⟨fun q hq y hy => ?_, fun y a c => ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · rcases W1 q hq y hy with e | e
        · rcases sn y e with e | e
          · exact Or.inl e
          · exact Or.inr ⟨e.1, by omega⟩
        · exact Or.inr ⟨by omega, e.2⟩
      · simp only [List.mem_singleton] at hq; subst hq
        simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · rcases Q1 with e | e
          · exact Or.inl (Or.inr (Or.inl e))
          · exact Or.inr ⟨e.1, by omega⟩
        · rcases Q2 with e | e
          · exact Or.inl (Or.inr (Or.inr e))
          · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl (Or.inl rfl)
    · have hc : Pole.con rl rt x0 ∈ ops0 ++ [Pole.con rl rt x0] := List.mem_append_right _ (List.mem_singleton_self _)
      by_cases e1' : y < g1.re
      · exact ⟨_, hc, by rw [F1 y a e1']; simp [poleRegs]⟩
      by_cases e2' : y < g2.re
      · exact ⟨_, hc, by rw [F2 y (by omega) e2']; simp [poleRegs]⟩
      obtain ⟨q, hq, hy⟩ := W2 y (by omega) c
      exact ⟨q, List.mem_append_left _ hq, hy⟩

/-- **The product of `+into`'s halves in its walk's order**: the donor's
value edited into the recipient's at `axe`. -/
def intoK (axe : Nat) (x t : Noun) : Option Noun := edit? axe x t

/-- **`+into-sure` gives a piece** of `intoK axe` with middle registers. -/
theorem stepOKD_into (axe : Nat) : StepOKD (S := S) (Map := Map) (intoK axe) true (intoSure axe) := by
  intro s o g g1 sd sr h hd B0 fin0 hb
  simp only [intoSure] at h
  obtain ⟨⟨ld, lr⟩, hl, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nd, nr⟩, g2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  -- the recursion, its ops at `o`, and the cleanliness of the halves
  have key : 1 ≤ axe ∧ ∃ ops g1', intoRec axe s.ned g = some ((nd, nr, ops), g1') ∧
      Pref g g2 (fun k => if k = o then ops else []) ∧ g2.re = g1'.re ∧
      (Clean s.ned → Clean nd ∧ Clean nr) := by
    simp only [intoNeed] at h3
    by_cases a0 : axe = 0
    · simp [a0] at h3
    rw [if_neg a0] at h3
    by_cases a1 : axe = 1
    · rw [if_pos a1] at h3
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
      subst a1
      exact ⟨Nat.le_refl _, [], g, by rw [intoRec]; rfl,
        (Pref.refl g).congr fun k => by split <;> rfl, rfl, fun hc => ⟨hc, trivial⟩⟩
    rw [if_neg a1] at h3
    have hcl := fun hc => clean_intoLoop _ _ _ _ _ _ _ h3 hc (fun e he => by simp at he)
    obtain ⟨d, r, ops, g1', e1, e2, ex⟩ := intoLoop_rec _ _ _ _ _ _ _ h3
    simp only [List.foldl_nil, Prod.mk.injEq] at ex
    obtain ⟨rfl, rfl⟩ := ex
    rw [List.append_nil] at e2
    have I := intoRec_ok axe s.ned g g1' _ _ ops (by omega) e1
    have P1 : Pref g g1' (fun _ => []) := pref_re I.gen I.le
    have P2 := pref_addOps e2 (by rw [I.gen]; exact hd)
    refine ⟨by omega, ops, g1', e1, (P1.trans P2).congr fun k => by simp, ?_, hcl⟩
    obtain ⟨b, -, rfl⟩ := addOps_spec e2 (by rw [I.gen]; exact hd)
    rfl
  obtain ⟨ha, ops, g1', E1, PA, er, CL⟩ := key
  have I := intoRec_ok axe s.ned g g1' _ _ ops ha E1
  obtain ⟨R1, R2⟩ := intoRec_regs axe s.ned g g1' _ _ ops ha E1
  have lk : ∀ t, Looks (if axe = 1 then lr else HoonSet.put lr axe) t ↔ Looks lr t ∧ (slot? axe t).isSome := by
    intro t
    by_cases e : axe = 1
    · subst e; simp
    · rw [if_neg e]; exact looks_put
  refine ⟨ops, PA, ⟨fun y hy => ?_, fun y hy => ?_, fun Pr hn hm q hq y hy => ?_,
    fun hnb q hq y hy => ?_, fun dn lo => ?_, CL⟩⟩
  · rcases I.md y hy with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e.1, by omega⟩
  · rcases I.mr y hy with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e.1, by omega⟩
  · exact (R1 q hq y hy).elim (hn y) (fun e => hm y e.1)
  · rcases R1 q hq y hy with e | e
    · have := hnb y e; have := I.le; omega
    · omega
  obtain ⟨Dd, Dr, Ddr, F, H⟩ := I.sem dn lo
  refine ⟨Dd, Dr, Ddr, fun x t n he => ?_, fun x t _ hr => ?_, fun lib σ O c gul st' tr R x t n he hdx hrt => ?_⟩
  · simp only [FitsS]
    rw [F x t n he, intoLok_looks hl he, lk t]
    have := (slot_edit he).2
    simp only [this, and_true]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  · exact edit_isSome ((lk t).mp hr.2).2
  · obtain ⟨R', r1, hl', u⟩ := H lib σ O c gul st' tr R x t n he hdx hrt
    refine ⟨R', r1, hl', fun y hy hm => ?_⟩
    by_cases hh : NMem nd y ∨ NMem nr y
    · exact u y (Or.inr hh)
    by_cases hr : g.re ≤ y ∧ y < g1'.re
    · obtain ⟨q, hq, hyq⟩ := R2 y hr.1 hr.2
      exact absurd ⟨⟨q, hq, hyq⟩, hy, fun e => hh (Or.inl e), fun e => hh (Or.inr e)⟩ (hm rfl)
    · exact u y (Or.inl ⟨hy, by omega⟩)

/-- **`+into`'s loop per label**: every entry's need taken apart at its label. -/
theorem intoLoopL_okD (axe o : Nat) (l : Lazy S) (g g' : Gen Map) (x : Lazy S × Lazy S)
    (h : intoLoopL axe l o g = some (x, g')) (hd : g.drop = false)
    (hb : ∀ e ∈ (o, l) :: entries l, ∃ B fin, HoonMap.get g.blocks e.1 = some ⟨[], B, fin⟩) :
    SplitOKD (intoK axe) true g g' ((o, l) :: entries l) ((o, x.1) :: entries x.1) ((o, x.2) :: entries x.2) :=
  walkLoop_okD (intoSure axe) (stepOKD_into axe) o l g g' x (by rw [← intoLoopL_walk]; exact h) hd hb

/-- **`+into` per label**: the fresh block `g.bo` hopping to `th`, then the
loop on the goal's need at it; the donor's halves first. -/
theorem intoL_okD {L : Lazy S} {th : Jmp} {axe : Nat} {g g' : Gen Map} {don rec : Lazy S} {o : Nat}
    (h : intoL ⟨L, th⟩ axe g = some ((don, rec, o), g')) (hd : g.drop = false)
    (hb : ∀ e ∈ entries L, e.1 < g.bo ∧ ∃ B fin, HoonMap.get g.blocks e.1 = some ⟨[], B, fin⟩) :
    o = g.bo ∧ HoonMap.get (g.emitted ⟨[], [], Termin.hop th⟩).blocks g.bo = some ⟨[], [], Termin.hop th⟩ ∧
      SplitOKD (intoK axe) true (g.emitted ⟨[], [], Termin.hop th⟩) g' ((o, L) :: entries L)
        ((o, don) :: entries don) ((o, rec) :: entries rec) := by
  unfold intoL at h
  obtain ⟨o', g1, h1, h⟩ := bind_some h
  rw [emit_apply] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨⟨d', r'⟩, g2, h2, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, walkL_okD (intoSure axe) (stepOKD_into axe) (by rw [← intoLoopL_walk]; exact h2) hd hb⟩


/-! ## At one label, over any product -/

/-- A symmetric pairwise relation holds between two different members. -/
theorem pairwise_of_ne {α : Type} {R : α → α → Prop} (hs : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | _ :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact h.1 _ hb'
    · exact hs (h.1 _ ha')
    · exact pairwise_of_ne hs h.2 ha' hb' hne

/-- **The split (or `+into`) at one label, in the needs of the entries**, over
the product `K` (`SplitOKL.runAt` is the case `consK`, `false`): the ops
`P k` in front of the block at `k` build every need of `es` at `k` for
`K a b` from the needs of `hs` at `k` held by `a` and those of `ts` by `b`,
and keep every register outside them that, with `mid`, is below `g.re`, from
`g'.re`, or a half's at `k`; the fits split alike, and `K a b` has a value
when the halves fit. -/
theorem SplitOKD.runAt {K : Noun → Noun → Option Noun} {mid : Bool} {g g' : Gen Map} {es hs ts : List (Nat × Lazy S)}
    (W : SplitOKD K mid g g' es hs ts)
    (hdj : es.Pairwise fun e e' => e.1 = e'.1 → ∀ r, NMem e.2.sure.ned r → ¬ NMem e'.2.sure.ned r)
    (hreg : ∀ e ∈ es, Distinct e.2.sure.ned ∧ ∀ y, NMem e.2.sure.ned y → y < g.re) :
    ∃ P : Nat → List Pole, Pref g g' P ∧ (∀ k, k ∉ es.map Prod.fst → P k = []) ∧ ∀ k,
      (∀ a b z, K a b = some z →
        ((∀ L ∈ atL es k, FitsS L z) ↔ (∀ H ∈ atL hs k, FitsS H a) ∧ (∀ T ∈ atL ts k, FitsS T b))) ∧
      (∀ a b, atL es k ≠ [] → (∀ H ∈ atL hs k, FitsS H a) → (∀ T ∈ atL ts k, FitsS T b) → (K a b).isSome) ∧
      ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) (gul : Noun) (st' : σ) (t : Trace)
        (R : Map (Option Noun)) (a b z : Noun), K a b = some z → (∀ H ∈ atL hs k, HoldsN H.ned R a) →
        (∀ T ∈ atL ts k, HoldsN T.ned R b) →
        ∃ R', Runs lib O c gul st' t (P k) R R' ∧ (∀ L ∈ atL es k, HoldsN L.ned R' z) ∧
          ∀ y, (∀ L ∈ atL es k, ¬ NMem L.ned y) →
            (mid = true → y < g.re ∨ g'.re ≤ y ∨ (∃ H ∈ atL hs k, NMem H.ned y) ∨ (∃ T ∈ atL ts k, NMem T.ned y)) →
            SkaModel.read y R' = SkaModel.read y R := by
  obtain ⟨P, PP, O, A⟩ := W
  refine ⟨P, PP, O, fun k => ?_⟩
  obtain ⟨ps, eP, pE, dH, dT, sP, aP⟩ := A k
  have hD : ∀ p ∈ ps, Distinct p.1.ned ∧ ∀ y, NMem p.1.ned y → y < g.re := fun p hp => by
    obtain ⟨e, he, -, es'⟩ := mem_atL (pE.mem_iff.mp (List.mem_map_of_mem hp))
    rw [← es']; exact hreg e he
  have pw : (ps.map fun p => p.1).Pairwise fun L L' => ∀ r, NMem L.ned r → ¬ NMem L'.ned r :=
    (pE.pairwise_iff (fun h r hr hr' => h r hr' hr)).mpr (atL_apart hdj k)
  have memE : ∀ L, L ∈ atL es k ↔ ∃ p ∈ ps, p.1 = L := fun L => by
    rw [← pE.mem_iff, List.mem_map]
  have fp := aP pw (fun p hp => (hD p hp).2)
  have allH : ∀ (v : Noun), (∀ H ∈ atL hs k, FitsS H v) → ∀ p ∈ ps, FitsS p.2.1 v := fun v h p hp =>
    dH.all (Q := fun s => FitsS s v) (fun s ts => fitsS_trivial ts.1 ts.2 v) h _ (List.mem_map_of_mem hp)
  have allT : ∀ (v : Noun), (∀ T ∈ atL ts k, FitsS T v) → ∀ p ∈ ps, FitsS p.2.2.1 v := fun v h p hp =>
    dT.all (Q := fun s => FitsS s v) (fun s ts => fitsS_trivial ts.1 ts.2 v) h _ (List.mem_map_of_mem hp)
  refine ⟨fun a b z hz => ?_, fun a b hne ha hb => ?_, fun lib σ O' c gul st' t R a b z hz ha hb => ?_⟩
  · have e1 : (∀ L ∈ atL es k, FitsS L z) ↔ ∀ p ∈ ps, FitsS p.1 z :=
      ⟨fun h p hp => h _ ((memE _).mpr ⟨p, hp, rfl⟩), fun h L hL => by
        obtain ⟨p, hp, rfl⟩ := (memE L).mp hL; exact h p hp⟩
    have e2 : ∀ (l : List (Sure S)) (l' : List (Sure S)), DropT l l' → ∀ v : Noun,
        ((∀ H ∈ l', FitsS H v) ↔ ∀ H ∈ l, FitsS H v) := fun l l' d v =>
      ⟨fun h => d.all (fun s ts => fitsS_trivial ts.1 ts.2 v) h, fun h H hH => h H (d.sub H hH)⟩
    rw [e1, splitPieces_fits (Map := Map) ps sP hD a b z hz, e2 _ _ dH a, e2 _ _ dT b]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨p, hp, -⟩ := (memE L).mp hL
    exact ((sP p hp).sem (hD p hp).1 (hD p hp).2).2.2.2.2.1 a b (allH a ha p hp) (allT b hb p hp)
  · have ha' : ∀ p ∈ ps, HoldsN p.2.1.ned R a := fun p hp =>
      dH.all (Q := fun s => HoldsN s.ned R a) (fun s ts => by rw [ts.1]; trivial) ha _ (List.mem_map_of_mem hp)
    have hb' : ∀ p ∈ ps, HoldsN p.2.2.1.ned R b := fun p hp =>
      dT.all (Q := fun s => HoldsN s.ned R b) (fun s ts => by rw [ts.1]; trivial) hb _ (List.mem_map_of_mem hp)
    obtain ⟨R', r, h1, k1⟩ := splitPieces_run ps sP hD pw (fun _ => fp) lib σ O' c gul st' t R a b z hz ha' hb'
    refine ⟨R', by rw [eP]; exact r, fun L hL => ?_, fun y hy hm => k1 y (fun p hp => hy p.1 ((memE _).mpr ⟨p, hp, rfl⟩))
      (fun hmid p hp hM => ?_)⟩
    · obtain ⟨p, hp, rfl⟩ := (memE L).mp hL
      exact h1 p hp
    · have rg := (sP p hp).midR (hD p hp).2 hM
      have sym : ∀ {p q : SplitE S}, (∀ r, PieceFoot p r → ¬ PieceFoot q r) → ∀ r, PieceFoot q r → ¬ PieceFoot p r :=
        fun h r a b => h r b a
      have other : ∀ q ∈ ps, NMem (Need.pair q.2.1.ned q.2.2.1.ned) y → False := fun q hq hq' => by
        by_cases e : p = q
        · subst e; exact hq'.elim hM.2.2.1 hM.2.2.2
        · exact pairwise_of_ne sym fp hp hq e y (Or.inr hM) (Or.inl hq')
      rcases hm hmid with h | h | ⟨H, hH, hy'⟩ | ⟨T, hT, hy'⟩
      · omega
      · omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (dH.sub H hH)
        exact other q hq (Or.inl hy')
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (dT.sub T hT)
        exact other q hq (Or.inr hy')

/-! ## The halves swapped, and the root of `+into` (track B22) -/

/-- **A piece with its halves swapped**: `+into` walks donor first, the cons
of `[10 [a v] q]` takes the recipient (the edited noun) first. -/
def swapE (p : SplitE S) : SplitE S := (p.1, p.2.2.1, p.2.1, p.2.2.2)

theorem SplitP.swap {K K' : Noun → Noun → Option Noun} (hK : ∀ x y, K' x y = K y x) {mid : Bool} {lo hi : Nat}
    {p : SplitE S} (h : SplitP (Map := Map) K mid lo hi p) : SplitP (Map := Map) K' mid lo hi (swapE p) := by
  obtain ⟨mh, mt, ra, rb, sem, cl⟩ := h
  refine ⟨mt, mh, ra, rb, fun d l => ?_, fun c => ⟨(cl c).2, (cl c).1⟩⟩
  obtain ⟨Dh, Dt, Dht, F, I, Rn⟩ := sem d l
  refine ⟨Dt, Dh, fun y a b => Dht y b a, fun a b z hz => ?_, fun a b ha hb => ?_,
    fun lib σ O c gul st' t R a b z hz ha hb => ?_⟩
  · rw [hK] at hz
    exact (F b a z hz).trans And.comm
  · rw [hK]; exact I b a hb ha
  · rw [hK] at hz
    obtain ⟨R', r, hl, k⟩ := Rn lib σ O c gul st' t R b a z hz hb ha
    exact ⟨R', r, hl, fun y hy hm => k y hy fun hmid hM => hm hmid ⟨hM.1, hM.2.1, hM.2.2.2, hM.2.2.1⟩⟩

theorem pieceFoot_swap {p : SplitE S} {y : Nat} (h : PieceFoot (swapE p) y) : PieceFoot p y := by
  rcases h with h | ⟨a, b, c, d⟩
  · exact Or.inl (Or.symm h)
  · exact Or.inr ⟨a, b, d, c⟩

/-- **The split per label with its halves swapped**, over the flipped product. -/
theorem SplitOKD.swap {K K' : Noun → Noun → Option Noun} (hK : ∀ x y, K' x y = K y x) {mid : Bool}
    {g g' : Gen Map} {es hs ts : List (Nat × Lazy S)} (W : SplitOKD K mid g g' es hs ts) :
    SplitOKD K' mid g g' es ts hs := by
  obtain ⟨P, PP, O, A⟩ := W
  refine ⟨P, PP, O, fun k => ?_⟩
  obtain ⟨ps, eP, pE, dH, dT, sP, aP⟩ := A k
  refine ⟨ps.map swapE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eP, List.map_map]; rfl
  · rw [List.map_map]; exact pE
  · rw [List.map_map]; exact dT
  · rw [List.map_map]; exact dH
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (sP q hq).swap hK
  · intro pw lo
    rw [List.map_map] at pw
    have := aP pw (fun p hp => lo (swapE p) (List.mem_map_of_mem hp))
    exact List.pairwise_map.mpr (this.imp fun h r a b => h r (pieceFoot_swap a) (pieceFoot_swap b))

/-- **A recipient of `+into-sure` that fits has the axis**: the edit is defined
for every donor. -/
theorem intoSure_isSome {axe o : Nat} {s d r : Sure S} {g g' : Gen Map} (h : intoSure axe s o g = some ((d, r), g'))
    (x t : Noun) (hr : FitsS r t) : (edit? axe x t).isSome := by
  simp only [intoSure] at h
  obtain ⟨⟨ld, lr⟩, hl, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nd, nr⟩, g2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  have lk : ∀ t, Looks (if axe = 1 then lr else HoonSet.put lr axe) t ↔ Looks lr t ∧ (slot? axe t).isSome := by
    intro t
    by_cases e : axe = 1
    · subst e; simp
    · rw [if_neg e]; exact looks_put
  exact edit_isSome ((lk t).mp hr.2).2

/-- **The root of a walk is its step on the sure need.** -/
theorem walkLoop_sure {sp : Sure S → Nat → CM Map (Sure S × Sure S)} {l : Lazy S} {o : Nat} {g g' : Gen Map}
    {x : Lazy S × Lazy S} (h : walkLoop sp l o g = some (x, g')) :
    ∃ g1, sp l.sure o g = some ((x.1.sure, x.2.sure), g1) := by
  obtain ⟨s, f, b⟩ := l
  rw [walkLoop] at h
  obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
  refine ⟨g1, ?_⟩
  by_cases hfb : (f.isEmpty && b.isEmpty) = true
  · simp only [hfb, ↓reduceIte, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact h1
  · have hfb' : (f.isEmpty && b.isEmpty) = false := by simpa using hfb
    simp only [hfb', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, g2, -, h⟩ := bind_some h
    obtain ⟨_, g3, -, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact h1

/-- **`+into`'s recipient at the root has the axis**: where the edit fails,
the recipient's sure need does not fit. -/
theorem intoL_isSome {L : Lazy S} {th : Jmp} {axe : Nat} {g g' : Gen Map} {don rec : Lazy S} {o : Nat}
    (h : intoL ⟨L, th⟩ axe g = some ((don, rec, o), g')) (x t : Noun) (hr : FitsS rec.sure t) :
    (edit? axe x t).isSome := by
  unfold intoL at h
  obtain ⟨o', g1, h1, h⟩ := bind_some h
  obtain ⟨⟨d', r'⟩, g2, h2, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  rw [intoLoopL_walk] at h2
  obtain ⟨g3, h3⟩ := walkLoop_sure h2
  exact intoSure_isSome h3 x t hr

#check @SplitOKD.swap
#check @SplitP.swap
#check @intoSure_isSome
#check @walkLoop_sure
#check @intoL_isSome
#check @SplitOKD.runAt
#check @must_fresh
#check @intoRec_regs
#check @stepOKD_into
#check @intoLoopL_okD
#check @intoL_okD

end Comp
end SkaModel
end Formalization
