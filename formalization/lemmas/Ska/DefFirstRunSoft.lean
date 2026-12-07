import lemmas.Ska.DefFirstRunTry

/-!
# `DefFirst` at the finish: what `+soft-cut` emits (track O49e)

The stage `softDone` of `DFStages` (`DefFirstRun.lean`) is stated in the virtual form: each soft
head reads its req sources and then defines its req registers after its body (`Post`, `vOpsL`).  An
entry of `+soft-emit` without tries puts the ops of `+soft-cut` (`softCutsM`, then `softMoves`) after
the head's body, and those ops are a simulation of the virtual ones (`liveK_sim`) when they read
first only sources, define every req register (or it is a source), and define otherwise only fresh
registers.  This file has those facts for `+soft-cut` itself (O49d 7.1's three facts):
* **`SCut`**: what `+soft-cut` from `src` into `ned` emits (only `re` moves; the ops read first only
  `src`; each `tops` entry takes its noun from `src` or from a register the ops define, into a part
  of `ned`; every register of `ned` is defined by the ops or in a `tops` entry; the ops define only
  registers of `ned` and fresh ones);
* `scut_nil`, `scut_top`, `scut_mov`, `scut_go` (the fetch of both sides, the `%pair` and `%both`
  cases as one lemma over a prefix) and **`softCutM_scut`**.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **What `+soft-cut` from `src` into `ned` emits**, from `g` to `g'`. -/
structure SCut (src : Nat) (ned : Need) (g g' : Comp.Gen Map) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) : Prop where
  st : g' = { g with re := g'.re }
  le : g.re ≤ g'.re
  rf : ∀ y, OpsRF ops y → y = src
  src : ∀ t ∈ tops, t.2.1 = src ∨ t.2.1 ∈ defsOf ops
  sub : ∀ t ∈ tops, ∀ y ∈ flattenNeed t.2.2, y ∈ flattenNeed ned
  cov : ∀ y ∈ flattenNeed ned, y ∈ defsOf ops ∨ ∃ t ∈ tops, y ∈ flattenNeed t.2.2
  df : ∀ y ∈ defsOf ops, y ∈ flattenNeed ned ∨ (g.re ≤ y ∧ y < g'.re)

theorem scut_nil {src : Nat} {ned : Need} (g : Comp.Gen Map) (h : flattenNeed ned = []) :
    SCut src ned g g [] [] :=
  ⟨rfl, Nat.le_refl _, fun _ h => h.elim, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun y hy => by rw [h] at hy; exact absurd hy List.not_mem_nil,
    fun y hy => by simp [defsOf] at hy⟩

theorem scut_top {src q : Nat} {ned : Need} (g : Comp.Gen Map) : SCut src ned g g [] [(q, src, ned)] :=
  ⟨rfl, Nat.le_refl _, fun _ h => h.elim, fun t ht => by simp at ht; subst ht; exact Or.inl rfl,
    fun t ht y hy => by simp at ht; subst ht; exact hy, fun y hy => Or.inr ⟨_, List.mem_singleton_self _, hy⟩,
    fun y hy => by simp [defsOf] at hy⟩

theorem scut_mov {src r : Nat} (g : Comp.Gen Map) (hn : src ≠ r) : SCut src (Need.this r) g g [Pole.mov src r] [] :=
  ⟨rfl, Nat.le_refl _, fun y h => by
      rcases opsRF_mov_cons h with h | ⟨-, h⟩
      · exact h
      · exact h.elim,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun y hy => Or.inl (by simp [flattenNeed] at hy; simp [defsOf_mov, hy]),
    fun y hy => Or.inl (by simp [defsOf_mov] at hy; simp [flattenNeed, hy])⟩

theorem mem_erase_pair {s d z : Nat} (hz : z ∈ ([s, d] : List Nat).erase d) : z = s := by
  by_cases e : s = d
  · subst e
    rcases List.mem_cons.mp (List.mem_of_mem_erase hz) with h | h
    · exact h
    · simpa using h
  · have nd : ([s, d] : List Nat).Nodup := by simp [e]
    have := (nd.mem_erase_iff).mp hz
    simp at this; omega

/-- A side of `+soft-cut`: the fetch `p` of `d` from `src` (reading `src` only), then its parts' ops
`ops`, which read first only `d`. -/
theorem softSide_spec {p : Pole} {src d : Nat} (hd : aliasDst p = some d) (hr : ∀ z ∈ aliasReads p, z = src)
    {ops : List Pole} {tops : List (Nat × Nat × Need)} (hops : ∀ y, OpsRF ops y → y = d) :
    (∀ y, OpsRF (softSide p ops tops) y → y = src) ∧
    (∀ y, y ∈ defsOf (softSide p ops tops) → y = d ∨ y ∈ defsOf ops) ∧
    (∀ y, y ∈ defsOf ops → y ∈ defsOf (softSide p ops tops)) ∧
    (tops ≠ [] → d ∈ defsOf (softSide p ops tops)) := by
  unfold softSide
  split
  · rename_i h
    refine ⟨fun _ h => h.elim, fun _ h => by simp [defsOf] at h, fun y hy => ?_, fun ht => absurd h.2 ht⟩
    rw [h.1] at hy; simp [defsOf] at hy
  · have e : defsOf (p :: ops) = d :: defsOf ops := by rw [defsOf_cons, hd]; rfl
    refine ⟨fun y h => ?_, fun y h => ?_, fun y h => ?_, fun _ => ?_⟩
    · rcases h with h | ⟨hn, h⟩
      · exact hr y h
      · exact absurd (by rw [hops y h]; exact hd) hn
    · rw [e] at h; exact List.mem_cons.mp h
    · rw [e]; exact List.mem_cons_of_mem _ h
    · rw [e]; exact List.mem_cons_self

/-- **The fetch of both sides** (`go` of `+soft-cut`), after the prefix `P` (nothing at `%pair`, the
move into `r` at `%both`), which reads first only `src` and defines `R`. -/
theorem scut_go {src rh rt : Nat} {h t N : Need} {P : List Pole} {R : List Nat} {g g2 g3 g4 : Comp.Gen Map}
    {oh ot : List Pole} {th tt : List (Nat × Nat × Need)}
    (hP : ∀ y, OpsRF P y → y = src) (hR : defsOf P = R)
    (hN : ∀ y, y ∈ flattenNeed N ↔ y ∈ R ∨ y ∈ flattenNeed h ∨ y ∈ flattenNeed t)
    (erh : rh = g.re) (ert : rt = g.re + 1) (e2 : g2 = { g with re := g.re + 2 })
    (H : SCut rh h g2 g3 oh th) (T : SCut rt t g3 g4 ot tt) :
    SCut src N g g4 (P ++ Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt))
      (th ++ tt) := by
  have rdH : ∀ z ∈ aliasReads (Pole.hed src rh), z = src := fun z hz => mem_erase_pair (by simpa [aliasReads, aliasDst, Opt.poleRegs] using hz)
  have rdT : ∀ z ∈ aliasReads (Pole.tal src rt), z = src := fun z hz => mem_erase_pair (by simpa [aliasReads, aliasDst, Opt.poleRegs] using hz)
  obtain ⟨Hr, Hd, Hi, Ht⟩ := softSide_spec (p := Pole.hed src rh) (tops := th) rfl rdH H.rf
  obtain ⟨Tr, Td, Ti, Tt⟩ := softSide_spec (p := Pole.tal src rt) (tops := tt) rfl rdT T.rf
  have l2 : g2.re = g.re + 2 := by rw [e2]
  have l3 := H.le
  have l4 := T.le
  have dOps : ∀ y, y ∈ defsOf (P ++ Pole.cel src :: (softSide (Pole.hed src rh) oh th ++
      softSide (Pole.tal src rt) ot tt)) ↔ y ∈ R ∨ y ∈ defsOf (softSide (Pole.hed src rh) oh th) ∨
        y ∈ defsOf (softSide (Pole.tal src rt) ot tt) := fun y => by
    rw [defsOf_append, defsOf_cons, hR, defsOf_append]; simp [aliasDst]
  refine ⟨?_, by omega, fun y hy => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [T.st, H.st, e2]
  · rcases opsRF_append.mp hy with hy | ⟨-, hy⟩
    · exact hP y hy
    · rcases hy with hy | ⟨-, hy⟩
      · simpa [aliasReads, aliasDst, Opt.poleRegs] using hy
      · rcases opsRF_append.mp hy with hy | ⟨-, hy⟩
        · exact Hr y hy
        · exact Tr y hy
  · rcases List.mem_append.mp hx with hx | hx
    · rcases H.src x hx with e | e
      · exact Or.inr ((dOps _).mpr (Or.inr (Or.inl (by rw [e]; exact Ht (List.ne_nil_of_mem hx)))))
      · exact Or.inr ((dOps _).mpr (Or.inr (Or.inl (Hi _ e))))
    · rcases T.src x hx with e | e
      · exact Or.inr ((dOps _).mpr (Or.inr (Or.inr (by rw [e]; exact Tt (List.ne_nil_of_mem hx)))))
      · exact Or.inr ((dOps _).mpr (Or.inr (Or.inr (Ti _ e))))
  · rcases List.mem_append.mp hx with hx | hx
    · exact (hN y).mpr (Or.inr (Or.inl (H.sub x hx y hy)))
    · exact (hN y).mpr (Or.inr (Or.inr (T.sub x hx y hy)))
  · rcases (hN y).mp hy with hy | hy | hy
    · exact Or.inl ((dOps y).mpr (Or.inl hy))
    · rcases H.cov y hy with d | ⟨x, hx, hy⟩
      · exact Or.inl ((dOps y).mpr (Or.inr (Or.inl (Hi y d))))
      · exact Or.inr ⟨x, List.mem_append_left _ hx, hy⟩
    · rcases T.cov y hy with d | ⟨x, hx, hy⟩
      · exact Or.inl ((dOps y).mpr (Or.inr (Or.inr (Ti y d))))
      · exact Or.inr ⟨x, List.mem_append_right _ hx, hy⟩
  · rcases (dOps y).mp hy with hy | hy | hy
    · exact Or.inl ((hN y).mpr (Or.inl hy))
    · rcases Hd y hy with rfl | hy
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases H.df y hy with d | d
        · exact Or.inl ((hN y).mpr (Or.inr (Or.inl d)))
        · exact Or.inr ⟨by omega, by omega⟩
    · rcases Td y hy with rfl | hy
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases T.df y hy with d | d
        · exact Or.inl ((hN y).mpr (Or.inr (Or.inr d)))
        · exact Or.inr ⟨by omega, by omega⟩

theorem softPair_any {x y : SoftAx} (h : softPair x y = SoftAx.any) : x = SoftAx.any ∧ y = SoftAx.any := by
  have ne : ∀ (c : Prop) [Decidable c] (a b : Nat), ((if c then some a else some b) = (none : Option Nat)) = False :=
    fun c _ a b => by split <;> simp
  cases x <;> cases y <;> simp only [softPair] at h ⊢ <;> (repeat' split at h) <;> simp_all

/-- `+soft-axis` is `any` only at a need with no register. -/
theorem flattenNeed_of_softAxis_any (axs : List (Nat × Nat)) : ∀ ned : Need,
    softAxis axs ned = SoftAx.any → flattenNeed ned = []
  | Need.none, _ => rfl
  | Need.this r, h => by
    simp only [softAxis] at h
    split at h <;> cases h
  | Need.pair a b, h => by
    simp only [softAxis] at h
    obtain ⟨ha, hb⟩ := softPair_any h
    simp only [flattenNeed, flattenNeed_of_softAxis_any axs a ha, flattenNeed_of_softAxis_any axs b hb,
      List.append_nil]
  | Need.both r a b, h => by
    simp only [softAxis] at h
    cases hl : axs.lookup r with
    | none =>
      simp only [hl] at h
      split at h
      · cases h
      · exact absurd h ‹_›
    | some q =>
      simp only [hl] at h
      cases hb : softPair (softAxis axs a) (softAxis axs b) <;> simp only [hb] at h <;> (repeat' split at h) <;>
        cases h

/-- **`+soft-cut` emits `SCut`.** -/
theorem softCutM_scut (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (ned : Need) (src : Nat) (g g' : Comp.Gen Map) (ops : List Pole) (tops : List (Nat × Nat × Need)),
      (softCutM axs sur k src ned : CM Map (List Pole × List (Nat × Nat × Need))) g = some ((ops, tops), g') →
      SCut src ned g g' ops tops
  | Need.none, src, g, g', ops, tops, e => by
    unfold softCutM at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact scut_nil g rfl
  | Need.this r, src, g, g', ops, tops, e => by
    unfold softCutM at e
    rcases hl : axs.lookup r with _ | q <;> simp only [hl] at e
    · by_cases hs : src = r
      · rw [if_pos hs] at e; cases e
      · rw [if_neg hs] at e
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
        exact scut_mov g hs
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact scut_top g
  | Need.pair h t, src, g, g', ops, tops, e => by
    have IH1 := softCutM_scut axs sur k h
    have IH2 := softCutM_scut axs sur k t
    have go : ∀ {ops tops g'}, (do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some ((ops, tops), g') →
        SCut src (Need.pair h t) g g' ops tops := by
      intro ops tops g' e
      obtain ⟨rh, g1, e1, e⟩ := bind_some e
      obtain ⟨rt, g2, e2, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      dsimp only at e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      exact scut_go (P := []) (R := []) (fun _ h => h.elim) rfl (fun y => by simp [flattenNeed]) rfl rfl rfl
        (IH1 _ _ _ _ _ e3) (IH2 _ _ _ _ _ e4)
    unfold softCutM at e
    cases ha : softAxis axs (Need.pair h t) with
    | any =>
      simp only [ha, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact scut_nil g (flattenNeed_of_softAxis_any axs _ ha)
    | no => simp only [ha] at e; exact go e
    | «at» q =>
      simp only [ha] at e
      cases hs : sureAt q sur k with
      | none => simp only [hs] at e; cases e
      | some b =>
        cases b
        · simp only [hs, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
          exact scut_top g
        · simp only [hs] at e; exact go e
  | Need.both r h t, src, g, g', ops, tops, e => by
    have IH1 := softCutM_scut axs sur k h
    have IH2 := softCutM_scut axs sur k t
    have hP : ∀ y, OpsRF [Pole.mov src r] y → y = src := fun y h => by
      rcases opsRF_mov_cons h with h | ⟨-, h⟩
      · exact h
      · exact h.elim
    have hR : defsOf [Pole.mov src r] = [r] := by simp [defsOf, aliasDst]
    have hN : ∀ y, y ∈ flattenNeed (Need.both r h t) ↔ y ∈ [r] ∨ y ∈ flattenNeed h ∨ y ∈ flattenNeed t :=
      fun y => by simp [flattenNeed]
    have go : ∀ {ops tops g'}, (if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some ((ops, tops), g') →
        SCut src (Need.both r h t) g g' ops tops := by
      intro ops tops g' e
      by_cases hs : src = r
      · rw [if_pos hs] at e; cases e
      rw [if_neg hs] at e
      obtain ⟨rh, g1, e1, e⟩ := bind_some e
      obtain ⟨rt, g2, e2, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      dsimp only at e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      exact scut_go hP hR hN rfl rfl rfl (IH1 _ _ _ _ _ e3) (IH2 _ _ _ _ _ e4)
    unfold softCutM at e
    cases ha : softAxis axs (Need.both r h t) with
    | any =>
      simp only [ha, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact scut_nil g (flattenNeed_of_softAxis_any axs _ ha)
    | no => simp only [ha] at e; exact go e
    | «at» q =>
      simp only [ha] at e
      cases hs : sureAt q sur k with
      | none => simp only [hs] at e; cases e
      | some b =>
        cases b
        · simp only [hs, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
          exact scut_top g
        · simp only [hs] at e; exact go e

#check @SCut
#check @scut_nil
#check @scut_top
#check @scut_mov
#check @mem_erase_pair
#check @softSide_spec
#check @scut_go
#check @softPair_any
#check @flattenNeed_of_softAxis_any
#check @softCutM_scut

end Raw
end SkaModel
end Formalization
