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

Track O49f: `SCut` over a source and a need predicate, the loop over `req` (**`softCutsM_scut`**), the
ops of an entry without tries (**`softMoves_noTry`**); the step of `+soft-done` at such an entry keeps
`SoftInv` (**`softInv_noTry`**), the loop (**`softInv_softDoneL`**) and the stage
(**`softDone_noDefLive`**) given the step at the entries with tries (`DFStages.softTry`); toward the
tries `+soft-free`'s soundness (**`softFreeF_sound`**), toward `pes` the walk's need
(**`coerceSoftW_nd`**) and `+soft-cons`'s ops (**`softConsM_regs`**).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **What `+soft-cut` emits**, from `g` to `g'`, from sources meeting `Src` into needs whose
registers meet `Nd` (one cut from `src` into `ned`: `(· = src)`, `(· ∈ flattenNeed ned)`; the loop of
`+soft-emit` over `req`: the sources and the registers of the req needs, `softCutsM_scut`). -/
structure SCut (Src Nd : Nat → Prop) (g g' : Comp.Gen Map) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) : Prop where
  st : g' = { g with re := g'.re }
  le : g.re ≤ g'.re
  rf : ∀ y, OpsRF ops y → Src y
  src : ∀ t ∈ tops, Src t.2.1 ∨ t.2.1 ∈ defsOf ops
  sub : ∀ t ∈ tops, ∀ y ∈ flattenNeed t.2.2, Nd y
  cov : ∀ y, Nd y → y ∈ defsOf ops ∨ ∃ t ∈ tops, y ∈ flattenNeed t.2.2
  df : ∀ y ∈ defsOf ops, Nd y ∨ (g.re ≤ y ∧ y < g'.re)

theorem scut_nil {src : Nat} {ned : Need} (g : Comp.Gen Map) (h : flattenNeed ned = []) :
    SCut (· = src) (· ∈ flattenNeed ned) g g [] [] :=
  ⟨rfl, Nat.le_refl _, fun _ h => h.elim, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun y hy => by rw [h] at hy; exact absurd hy List.not_mem_nil,
    fun y hy => by simp [defsOf] at hy⟩

theorem scut_top {src q : Nat} {ned : Need} (g : Comp.Gen Map) : SCut (· = src) (· ∈ flattenNeed ned) g g [] [(q, src, ned)] :=
  ⟨rfl, Nat.le_refl _, fun _ h => h.elim, fun t ht => by simp at ht; subst ht; exact Or.inl rfl,
    fun t ht y hy => by simp at ht; subst ht; exact hy, fun y hy => Or.inr ⟨_, List.mem_singleton_self _, hy⟩,
    fun y hy => by simp [defsOf] at hy⟩

theorem scut_mov {src r : Nat} (g : Comp.Gen Map) (hn : src ≠ r) : SCut (· = src) (· ∈ flattenNeed (Need.this r)) g g [Pole.mov src r] [] :=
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
    (H : SCut (· = rh) (· ∈ flattenNeed h) g2 g3 oh th) (T : SCut (· = rt) (· ∈ flattenNeed t) g3 g4 ot tt) :
    SCut (· = src) (· ∈ flattenNeed N) g g4 (P ++ Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt))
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
      SCut (· = src) (· ∈ flattenNeed ned) g g' ops tops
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
        SCut (· = src) (· ∈ flattenNeed (Need.pair h t)) g g' ops tops := by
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
        SCut (· = src) (· ∈ flattenNeed (Need.both r h t)) g g' ops tops := by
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

/-! ## The loop over `req`, and the ops of an entry without tries -/

/-- `SCut` over equivalent predicates. -/
theorem SCut.congr {Src Nd Src' Nd' : Nat → Prop} {g g' : Comp.Gen Map} {ops : List Pole}
    {tops : List (Nat × Nat × Need)} (hS : ∀ y, Src y ↔ Src' y) (hN : ∀ y, Nd y ↔ Nd' y)
    (H : SCut Src Nd g g' ops tops) : SCut Src' Nd' g g' ops tops :=
  ⟨H.st, H.le, fun y h => (hS y).mp (H.rf y h), fun t ht => (H.src t ht).imp_left (hS _).mp,
    fun t ht y hy => (hN y).mp (H.sub t ht y hy), fun y hy => H.cov y ((hN y).mpr hy),
    fun y hy => (H.df y hy).imp_left (hN y).mp⟩

/-- **Two cuts in a row**, the later one's lists in front (as `softCutsM` accumulates). -/
theorem SCut.cons {S1 N1 S2 N2 : Nat → Prop} {g0 g g' : Comp.Gen Map} {a o : List Pole}
    {ta t : List (Nat × Nat × Need)} (A : SCut S1 N1 g0 g a ta) (B : SCut S2 N2 g g' o t) :
    SCut (fun y => S2 y ∨ S1 y) (fun y => N2 y ∨ N1 y) g0 g' (o ++ a) (t ++ ta) := by
  have l1 := A.le
  have l2 := B.le
  refine ⟨by rw [B.st, A.st], by omega, fun y h => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · rcases opsRF_append.mp h with h | ⟨-, h⟩
    · exact Or.inl (B.rf y h)
    · exact Or.inr (A.rf y h)
  · rw [defsOf_append]
    rcases List.mem_append.mp hx with hx | hx
    · exact (B.src x hx).imp Or.inl (List.mem_append_left _)
    · exact (A.src x hx).imp Or.inr (List.mem_append_right _)
  · rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (B.sub x hx y hy)
    · exact Or.inr (A.sub x hx y hy)
  · rw [defsOf_append]
    rcases hy with hy | hy
    · rcases B.cov y hy with d | ⟨x, hx, hy⟩
      · exact Or.inl (List.mem_append_left _ d)
      · exact Or.inr ⟨x, List.mem_append_left _ hx, hy⟩
    · rcases A.cov y hy with d | ⟨x, hx, hy⟩
      · exact Or.inl (List.mem_append_right _ d)
      · exact Or.inr ⟨x, List.mem_append_right _ hx, hy⟩
  · rw [defsOf_append] at hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases B.df y hy with d | d
      · exact Or.inl (Or.inl d)
      · exact Or.inr ⟨by omega, d.2⟩
    · rcases A.df y hy with d | d
      · exact Or.inl (Or.inr d)
      · exact Or.inr ⟨d.1, by omega⟩

/-- **The loop of `+soft-emit` over `req`** (`softCutsM`) from an accumulator with `SCut`. -/
theorem softCutsM_scutAcc (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (S0 N0 : Nat → Prop) (g0 g g' : Comp.Gen Map)
      (acc : List Pole × List (Nat × Nat × Need)) (ops : List Pole) (tops : List (Nat × Nat × Need)),
      SCut S0 N0 g0 g acc.1 acc.2 →
      (softCutsM axs sur k req acc : CM Map (List Pole × List (Nat × Nat × Need))) g = some ((ops, tops), g') →
      SCut (fun y => (∃ p ∈ req, y = p.1) ∨ S0 y) (fun y => (∃ p ∈ req, y ∈ flattenNeed p.2) ∨ N0 y)
        g0 g' ops tops
  | [], S0, N0, g0, g, g', acc, ops, tops, A, e => by
    simp only [softCutsM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact A.congr (fun y => by simp) (fun y => by simp)
  | (src, ned) :: rest, S0, N0, g0, g, g', acc, ops, tops, A, e => by
    simp only [softCutsM] at e
    obtain ⟨⟨o, t⟩, g1, e1, e⟩ := bind_some e
    have B := A.cons (softCutM_scut axs sur k ned src g g1 o t e1)
    have := softCutsM_scutAcc axs sur k rest _ _ g0 g1 g' (o ++ acc.1, t ++ acc.2) ops tops B e
    refine this.congr (fun y => ?_) (fun y => ?_) <;> simp only [List.mem_cons, exists_eq_or_imp] <;>
      exact ⟨fun h => h.elim (fun h => Or.inl (Or.inr h)) (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr),
        fun h => h.elim (fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl) (fun h => Or.inr (Or.inr h))⟩

/-- **The loop of `+soft-emit` over `req` emits `SCut`** from the req sources into the req needs. -/
theorem softCutsM_scut {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {req : List (Nat × Need)}
    {g g' : Comp.Gen Map} {ops : List Pole} {tops : List (Nat × Nat × Need)}
    (e : (softCutsM axs sur k req ([], []) : CM Map (List Pole × List (Nat × Nat × Need))) g = some ((ops, tops), g')) :
    SCut (fun y => ∃ p ∈ req, y = p.1) (fun y => ∃ p ∈ req, y ∈ flattenNeed p.2) g g' ops tops :=
  (softCutsM_scutAcc axs sur k req (fun _ => False) (fun _ => False) g g g' ([], []) ops tops
    ⟨by cases g; rfl, Nat.le_refl _, fun _ h => h.elim, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => h.elim, fun y hy => by simp [defsOf] at hy⟩ e).congr
    (fun y => by simp) (fun y => by simp)

/-- With no tries every `tops` entry's need is `%none` or `%this`. -/
theorem softTriesP_nil {tops : List (Nat × Nat × Need)} (h : softTriesP tops = []) :
    ∀ t ∈ tops, t.2.2 = Need.none ∨ ∃ d, t.2.2 = Need.this d := by
  intro t ht
  have := List.filterMap_eq_nil_iff.mp h t ht
  obtain ⟨q, r, n⟩ := t
  cases n <;> simp_all

/-- **The ops of an entry without tries** (`softCutsM`, then `softMoves`): they read first only
sources; every register of the needs is defined by them or is a source; they define otherwise only
fresh registers. -/
theorem softMoves_noTry {Src Nd : Nat → Prop} {g g' : Comp.Gen Map} {ops : List Pole}
    {tops : List (Nat × Nat × Need)} (H : SCut Src Nd g g' ops tops) (ht : softTriesP tops = []) :
    (∀ y, OpsRF (ops ++ softMoves tops) y → Src y) ∧
    (∀ y, Nd y → y ∈ defsOf (ops ++ softMoves tops) ∨ Src y) ∧
    (∀ y ∈ defsOf (ops ++ softMoves tops), Nd y ∨ (g.re ≤ y ∧ y < g'.re)) := by
  have T := softTriesP_nil ht
  have mv : ∀ op ∈ softMoves tops, ∃ t ∈ tops, ∃ d, t.2.2 = Need.this d ∧ op = Pole.mov t.2.1 d := by
    intro op hop
    obtain ⟨⟨q, r, n⟩, ht, e⟩ := List.mem_filterMap.mp hop
    rcases T _ ht with h | ⟨d, h⟩ <;> simp only at h <;> subst h
    · cases e
    · simp only at e
      split at e
      · cases e
      · cases e; exact ⟨_, ht, d, rfl, rfl⟩
  refine ⟨fun y h => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rcases opsRF_append.mp h with h | ⟨hn, h⟩
    · exact H.rf y h
    · have := opsRF_reads (fun z => ∃ t ∈ tops, z = t.2.1) _ (fun op hop z hz => by
        obtain ⟨t, ht, d, -, rfl⟩ := mv op hop
        exact ⟨t, ht, mem_erase_pair (by simpa [aliasReads, aliasDst, Opt.poleRegs] using hz)⟩) y h
      obtain ⟨t, ht, rfl⟩ := this
      rcases H.src t ht with e | e
      · exact e
      · exact absurd e hn
  · rw [defsOf_append]
    rcases H.cov y hy with d | ⟨t, ht, hy⟩
    · exact Or.inl (List.mem_append_left _ d)
    · rcases T t ht with h | ⟨d, h⟩
      · rw [h] at hy; simp [flattenNeed] at hy
      · rw [h] at hy; simp only [flattenNeed, List.mem_singleton] at hy
        subst hy
        by_cases e : t.2.1 = y
        · rcases H.src t ht with s | s
          · exact Or.inr (e ▸ s)
          · exact Or.inl (List.mem_append_left _ (e ▸ s))
        · refine Or.inl (List.mem_append_right _ (mem_defsOf.mpr ⟨Pole.mov t.2.1 y, ?_, by simp [aliasDst]⟩))
          refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
          obtain ⟨q, r, n⟩ := t
          simp only at h e ⊢
          subst h
          simp [e]
  · rw [defsOf_append] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact H.df y hy
    · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp hy
      obtain ⟨t, ht, d, hn, rfl⟩ := mv op hop
      simp only [aliasDst, Option.some.injEq] at hd
      subst hd
      exact Or.inl (H.sub t ht _ (by rw [hn]; simp [flattenNeed]))

/-! ## `+soft-done`: the invariant, the step of an entry without tries, the loop -/

section Done

variable [HoonMapKeys Map] [MapKeys Map]


/-- **Liveness in other blocks, with no kills** (`liveK_sim` at `K = M = ⊥`, `X = False`). -/
theorem live_sim {bl1 bl2 : Map Blob}
    (hb : ∀ k b2, HoonMap.get bl2 k = some b2 → ∃ b1, HoonMap.get bl1 k = some b1 ∧ b1.par = b2.par ∧
      b1.fin = b2.fin ∧ (∀ r, OpsRF b2.body r → OpsRF b1.body r) ∧
      ∀ r, r ∈ defsOf b1.body → r ∈ defsOf b2.body ∨ OpsRF b1.body r)
    {k r : Nat} (h : Live bl2 k r) : Live bl1 k r := by
  rcases liveK_sim (K1 := fun _ _ => False) (K2 := fun _ _ => False) (M := fun _ _ => False)
    (X := fun _ => False) (fun k b2 h => by
      obtain ⟨b1, h1, p, f, rf, df⟩ := hb k b2 h
      exact ⟨b1, h1, p, f, fun r h => Or.inl (rf r h), df⟩) (fun _ _ h => h.elim)
    (fun _ _ _ _ _ _ h => h.elim) (liveK_of_live h) id with h | h
  · exact h.live
  · exact h.elim

/-- `Post` of no ops is the blocks themselves. -/
theorem post_nil (m : Map Blob) : Post (fun _ => []) m m := fun k => by
  cases HoonMap.get m k with
  | none => rfl
  | some b => cases b; simp [post]

theorem vOpsL_nil (u : Nat → Nat) (k : Nat) : vOpsL u [] k = [] := by simp [vOpsL, vCels, vImms]

/-- **The virtual form depends on the calls as a set.** -/
theorem live_post_vOpsL {u : Nat → Nat} {cs cs' : List SoftCall} (hm : ∀ c, c ∈ cs ↔ c ∈ cs')
    {m bl bl' : Map Blob} (h : Post (vOpsL u cs) m bl) (h' : Post (vOpsL u cs') m bl') {k r : Nat}
    (hl : Live bl k r) : Live bl' k r := by
  refine live_sim (fun k b2 hk => ?_) hl
  rw [h k] at hk
  cases hm0 : HoonMap.get m k with
  | none => rw [hm0] at hk; cases hk
  | some b =>
    rw [hm0] at hk; cases hk
    refine ⟨post (vOpsL u cs' k) b, by rw [h' k, hm0]; rfl, rfl, rfl, fun r hr => ?_, fun r hr => ?_⟩
    · rcases opsRF_append.mp hr with hr | ⟨n, hr⟩
      · exact opsRF_append.mpr (Or.inl hr)
      · obtain ⟨c, hc, ch, p, hp, rfl⟩ := opsRF_vOpsL.mp hr
        exact opsRF_append.mpr (Or.inr ⟨n, opsRF_vOpsL.mpr ⟨c, (hm c).mp hc, ch, p, hp, rfl⟩⟩)
    · simp only [post, defsOf_append, List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact Or.inl (Or.inl hr)
      · obtain ⟨c, hc, ch, p, hp, y, hy, rfl⟩ := mem_defsOf_vOpsL.mp hr
        exact Or.inl (Or.inr (mem_defsOf_vOpsL.mpr ⟨c, (hm c).mpr hc, ch, p, hp, y, hy, rfl⟩))

theorem get_unpM (g : Comp.Gen Map) (k : Nat) :
    HoonMap.get (unpM g) k = (HoonMap.get g.blocks k).map (renBlob (unproxy g.cond)) := get_mapVals _ _ _

/-- **The step of an entry without tries** (track O49f): `+soft-emit` puts the ops of `+soft-cut`
and the moves after the head's body; they are a simulation of the head's virtual ops
(`softMoves_noTry`, `live_sim`), and they define req registers of the entry and fresh registers,
which `unproxy` keeps. -/
theorem softInv_noTry {e o : Nat} {s : SoftCall} {cs : List SoftCall} {g g' : Comp.Gen Map} {x : Unit}
    (I : SoftInv e (s :: cs) g) (h : (softEmit o s : CM Map Unit) g = some (x, g')) (hT : ¬ SoftTries s g) :
    SoftInv e cs g' := by
  have unpT : ∀ y, (g.re ≤ y ∨ ∃ c ∈ cs, ∃ p ∈ c.req, y ∈ flattenNeed p.2) → unproxy g.cond y = y :=
    fun y hy => I.unp y (hy.imp_right fun ⟨c, hc, hp⟩ => ⟨c, List.mem_cons_of_mem _ hc, hp⟩)
  unfold softEmit at h
  split at h
  · rename_i hr
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hv : ∀ k, vOpsL (unproxy g.cond) (s :: cs) k = vOpsL (unproxy g.cond) cs k := fun k => by
      unfold vOpsL vCels vImms; by_cases hk : s.head = k <;> simp [List.filter_cons, hk, hr]
    refine ⟨I.drop, unpT, fun bl hbl r hl => ?_⟩
    obtain ⟨a, b, c⟩ := I.live bl (fun k => by rw [hv]; exact hbl k) r hl
    exact ⟨a, b, fun c' hc => c c' (List.mem_cons_of_mem _ hc)⟩
  rename_i hr
  obtain ⟨⟨opsC, topsC⟩, g1, e1, h⟩ := bind_some h
  obtain ⟨⟨hed, ht⟩, g2, e2, h⟩ := bind_some h
  obtain ⟨e21, hh, hp, -, -⟩ := hopOf_eq e2
  rw [e21] at h
  have H := softCutsM_scut e1
  have hnt : softTriesP topsC = [] := Classical.byContradiction fun hn => hT ⟨_, _, _, e1, hn⟩
  try dsimp only at h
  split at h
  rotate_left
  · rename_i hn; exact absurd hnt hn
  obtain ⟨N1, N2, N3⟩ := softMoves_noTry H hnt
  have hc : g1.cond = g.cond := by rw [H.st]
  have hbk : g1.blocks = g.blocks := by rw [H.st]
  have hd1 : g1.drop = false := by rw [H.st]; exact I.drop
  have hh1 : HoonMap.get g.blocks s.head = some hed := by rw [← hbk]; exact hh
  unfold emir at h
  split at h
  · rename_i hc; rw [hd1] at hc; cases hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  -- the names
  generalize hA : opsC ++ softMoves topsC = A at N1 N2 N3
  generalize hu : unproxy g.cond = u at unpT I
  have unpI : ∀ y, (g.re ≤ y ∨ ∃ c ∈ s :: cs, ∃ p ∈ c.req, y ∈ flattenNeed p.2) → u y = y :=
    fun y hy => by rw [← hu]; exact I.unp y hy
  have hu' : unproxy g1.cond = u := by rw [hc, hu]
  have gU : ∀ k, HoonMap.get (unpM { g1 with blocks := HoonMap.put g1.blocks s.head ⟨[], hed.body ++ A, hed.fin⟩ }) k =
      if k = s.head then some (renBlob u ⟨[], hed.body ++ A, hed.fin⟩) else HoonMap.get (unpM g) k := fun k => by
    rw [get_unpM, get_unpM, HoonMap.get_put, hbk]
    show Option.map (renBlob (unproxy g1.cond)) _ = _
    rw [hu', hu]
    by_cases ek : k = s.head
    · rw [if_pos ek, if_pos ek]; rfl
    · rw [if_neg ek, if_neg ek]
  have gH : HoonMap.get (unpM g) s.head = some (renBlob u hed) := by rw [get_unpM, hh1, hu]; rfl
  refine ⟨hd1, fun y hy => ?_, fun bl2 hbl2 r hl => ?_⟩
  · show unproxy g1.cond y = y
    rw [hu']
    exact unpT y (hy.imp_left fun h => Nat.le_trans H.le h)
  -- the blocks with the virtual ops of `s :: cs`
  obtain ⟨bl1, hbl1⟩ := post_exists (vOpsL u (s :: cs)) (unpM g)
  have hbl2' : ∀ k, HoonMap.get bl2 k = (HoonMap.get (unpM { g1 with blocks :=
      (HoonMap.put g1.blocks s.head ⟨[], hed.body ++ A, hed.fin⟩) }) k).map (post (vOpsL u cs k)) := fun k => by
    rw [hbl2 k]; show Option.map (post (vOpsL (unproxy g1.cond) cs k)) _ = _; rw [hu']
  have L1 : Live bl1 e r := by
    refine live_sim (fun k b2 hk => ?_) hl
    rw [hbl2' k, gU k] at hk
    by_cases ek : k = s.head
    · subst ek
      rw [if_pos rfl] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      subst hk
      refine ⟨post (vOpsL u (s :: cs) s.head) (renBlob u hed), by rw [hbl1, gH]; rfl,
        by simp [post, renBlob, hp], rfl, fun r h => ?_, fun r h => ?_⟩
      · simp only [post, renBlob, List.map_append, List.append_assoc] at h ⊢
        rcases opsRF_append.mp h with h | ⟨n1, h⟩
        · exact opsRF_append.mpr (Or.inl h)
        · refine opsRF_append.mpr (Or.inr ⟨n1, ?_⟩)
          rcases opsRF_append.mp h with h | ⟨-, h⟩
          · obtain ⟨y, rfl, hy⟩ := opsRF_ren_back A h
            obtain ⟨p, hp, rfl⟩ := N1 y hy
            exact opsRF_vOpsL.mpr ⟨s, List.mem_cons_self, rfl, p, hp, rfl⟩
          · obtain ⟨c, hc, ch, p, hp, rfl⟩ := opsRF_vOpsL.mp h
            exact opsRF_vOpsL.mpr ⟨c, List.mem_cons_of_mem _ hc, ch, p, hp, rfl⟩
      · simp only [post, renBlob, List.map_append, List.append_assoc, defsOf_append, List.mem_append] at h ⊢
        rcases h with h | h
        · exact Or.inl (Or.inl h)
        · obtain ⟨c, hc, ch, p, hp, y, hy, rfl⟩ := mem_defsOf_vOpsL.mp h
          rcases List.mem_cons.mp hc with ec | hc
          · subst ec
            rcases N2 y ⟨p, hp, hy⟩ with d | ⟨q, hq, rfl⟩
            · exact Or.inl (Or.inr (Or.inl (by rw [defsOf_ren]; exact List.mem_map_of_mem d)))
            · by_cases d : u q.1 ∈ defsOf (hed.body.map (renPole u))
              · exact Or.inl (Or.inl d)
              · exact Or.inr (opsRF_append.mpr (Or.inr ⟨d, opsRF_vOpsL.mpr ⟨c, List.mem_cons_self, ch, q, hq, rfl⟩⟩))
          · exact Or.inl (Or.inr (Or.inr (mem_defsOf_vOpsL.mpr ⟨c, hc, ch, p, hp, y, hy, rfl⟩)))
    · rw [if_neg ek] at hk
      have hv : vOpsL u (s :: cs) k = vOpsL u cs k := by
        unfold vOpsL; simp [List.filter_cons, Ne.symm ek]
      refine ⟨b2, by rw [hbl1, hv]; exact hk, rfl, rfl, fun r h => h, fun r h => Or.inl h⟩
  obtain ⟨lt, nd, nr⟩ := I.live bl1 (by rw [hu]; exact hbl1) r L1
  refine ⟨Nat.lt_of_lt_of_le lt H.le, fun hd => ?_, fun c hc => nr c (List.mem_cons_of_mem _ hc)⟩
  obtain ⟨k, b, hk, hb⟩ := defd_iff.mp hd
  rw [gU k] at hk
  by_cases ek : k = s.head
  · subst ek
    rw [if_pos rfl] at hk
    cases hk
    simp only [mem_blockDefs, renBlob, List.map_nil, List.not_mem_nil, false_or, List.map_append,
      defsOf_append, List.mem_append] at hb
    rcases hb with hb | hb
    · exact nd (defd_iff.mpr ⟨_, _, gH, mem_blockDefs.mpr (Or.inr (by simpa [renBlob] using hb))⟩)
    · rw [defsOf_ren] at hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      rcases N3 y hy with ⟨p, hp, hy'⟩ | hf
      · rw [unpI y (Or.inr ⟨s, List.mem_cons_self, p, hp, hy'⟩)] at nr
        exact nr s List.mem_cons_self p hp hy'
      · have := unpI y (Or.inl hf.1)
        omega
  · rw [if_neg ek] at hk
    exact nd (defd_iff.mpr ⟨k, b, hk, hb⟩)

/-- **The loop of `+soft-done` keeps the invariant**, given the step of each entry with tries at the
states the loop reaches (`pre` the entries done). -/
theorem softInv_softDoneL {e : Nat} : ∀ (l : List (Nat × SoftCall)) (g g' : Comp.Gen Map) (x : Unit),
    (∀ pre o s rest (g1 g2 : Comp.Gen Map) (x : Unit), l = pre ++ (o, s) :: rest →
      (softDoneL softEmit pre : CM Map Unit) g = some ((), g1) →
      (softEmit o s : CM Map Unit) g1 = some (x, g2) → SoftTries s g1 →
      SoftInv e (s :: rest.map Prod.snd) g1 → SoftInv e (rest.map Prod.snd) g2) →
    SoftInv e (l.map Prod.snd) g → (softDoneL softEmit l : CM Map Unit) g = some (x, g') → SoftInv e [] g'
  | [], g, g', x, _, I, h => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact I
  | (o, s) :: rest, g, g', x, hT, I, h => by
    simp only [softDoneL] at h
    obtain ⟨x1, g1, e1, e2⟩ := bind_some h
    have I1 : SoftInv e (rest.map Prod.snd) g1 := by
      by_cases ht : SoftTries s g
      · exact hT [] o s rest g g1 x1 rfl rfl e1 ht I
      · exact softInv_noTry I e1 ht
    refine softInv_softDoneL rest g1 g' x (fun pre o' s' rest' g2 g3 x' el ep ee et => ?_) I1 e2
    refine hT ((o, s) :: pre) o' s' rest' g2 g3 x' (by rw [el]; rfl) ?_ ee et
    show ((softEmit o s : CM Map Unit) >>= fun _ => softDoneL softEmit pre) g = _
    rw [bind_apply, e1]; exact ep

/-- **`SoftInv` depends on the calls as a set.** -/
theorem SoftInv.congr {e : Nat} {cs cs' : List SoftCall} {g : Comp.Gen Map} (hm : ∀ c, c ∈ cs ↔ c ∈ cs')
    (I : SoftInv e cs g) : SoftInv e cs' g :=
  ⟨I.drop, fun y hy => I.unp y (hy.imp_right fun ⟨c, hc, h⟩ => ⟨c, (hm c).mpr hc, h⟩), fun bl hbl r hl => by
    obtain ⟨bl0, h0⟩ := post_exists (vOpsL (unproxy g.cond) cs) (unpM g)
    obtain ⟨a, b, c⟩ := I.live bl0 h0 r (live_post_vOpsL (fun c => (hm c).symm) hbl h0 hl)
    exact ⟨a, b, fun c' hc => c c' ((hm c').mpr hc)⟩⟩

/-- **`+soft-done` from the invariant at the soft map** (track O49f), given the step of each entry
with tries (`DFStages.softTry`) and a `tapS` that lists exactly the entries (`+tap:by`,
`TreapMap.mem_tap`): no defined register is live at `e` after it. -/
theorem softDone_noDefLive {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m k v, (k, v) ∈ tapS m ↔ HoonMap.get m k = some v) {e : Nat} {g3 : GenSf Map}
    {g3' : Comp.Gen Map} (hs : softDone softEmit tapS g3 = some g3') (I : SoftInv e (softCalls g3.soft) g3.g)
    (hTry : ∀ pre o s rest (g g' : Comp.Gen Map) (x : Unit), tapS g3.soft = pre ++ (o, s) :: rest →
      (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g) →
      (softEmit o s : CM Map Unit) g = some (x, g') → SoftTries s g →
      SoftInv e (s :: rest.map Prod.snd) g → SoftInv e (rest.map Prod.snd) g') :
    NoDefLive (unpM g3') e := by
  unfold softDone at hs
  rw [if_neg (by rw [I.drop]; exact Bool.false_ne_true)] at hs
  obtain ⟨⟨x, g'⟩, h, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hm : ∀ c, c ∈ softCalls g3.soft ↔ c ∈ (tapS g3.soft).map Prod.snd := fun c => by
    rw [mem_softCalls, List.mem_map]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨(k, c), (hT _ k c).mpr hk, rfl⟩
    · rintro ⟨⟨k, c'⟩, hk, rfl⟩; exact ⟨k, (hT _ k c').mp hk⟩
  have I' := softInv_softDoneL _ _ _ _ hTry (I.congr hm) h
  intro r hl
  have hv : vOpsL (unproxy g'.cond) [] = fun _ => [] := funext (vOpsL_nil _)
  exact (I'.live (unpM g') (by rw [hv]; exact post_nil _) r hl).2.1

/-! ## `+soft-free` is sound (toward the entries with tries) -/

/-- A set of labels closed under `finNext` but at `las`, every one accepted by `+soft-free`: there,
touching no register of `dfn`, with a successor. -/
def FreeSet (bs : Map Blob) (las : Nat) (dfn : List Nat) (S : List Nat) : Prop :=
  ∀ x ∈ S, x ≠ las ∧ ∃ b, HoonMap.get bs x = some b ∧
    b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = false ∧ finNext b.fin ≠ [] ∧
    ∀ y ∈ finNext b.fin, y = las ∨ y ∈ S

/-- **The walk of `+soft-free`**: `some true` gives a closed set of accepted labels holding `seen`
and `todo` (but `las`), when every seen label is accepted with its successors seen, to do or `las`. -/
theorem softFreeF_sound (bs : Map Blob) (las : Nat) (dfn : List Nat) : ∀ (F : Nat) (todo seen : List Nat),
    softFreeF bs las dfn F todo seen = some true →
    (∀ x ∈ seen, x ≠ las ∧ ∃ b, HoonMap.get bs x = some b ∧
      b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = false ∧ finNext b.fin ≠ [] ∧
      ∀ y ∈ finNext b.fin, y = las ∨ y ∈ seen ∨ y ∈ todo) →
    ∃ S, (∀ x ∈ seen, x ∈ S) ∧ (∀ x ∈ todo, x = las ∨ x ∈ S) ∧ FreeSet bs las dfn S
  | 0, _, _, h, _ => by simp [softFreeF] at h
  | _ + 1, [], seen, _, I => ⟨seen, fun _ h => h, fun _ h => absurd h List.not_mem_nil, fun x hx => by
      obtain ⟨n, b, hb, ha, hf, hs⟩ := I x hx
      exact ⟨n, b, hb, ha, hf, fun y hy => (hs y hy).imp_right fun h => h.elim id fun h => absurd h List.not_mem_nil⟩⟩
  | F + 1, i :: todo, seen, h, I => by
    simp only [softFreeF] at h
    by_cases hk : i = las ∨ i ∈ seen
    · rw [if_pos hk] at h
      obtain ⟨S, h1, h2, h3⟩ := softFreeF_sound bs las dfn F todo seen h (fun x hx => by
        obtain ⟨n, b, hb, ha, hf, hs⟩ := I x hx
        refine ⟨n, b, hb, ha, hf, fun y hy => ?_⟩
        rcases hs y hy with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · rcases List.mem_cons.mp e with rfl | e
          · exact hk.imp id Or.inl
          · exact Or.inr (Or.inr e))
      refine ⟨S, h1, fun x hx => ?_, h3⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk.imp id (h1 x)
      · exact h2 x hx
    · rw [if_neg hk] at h
      cases hb : HoonMap.get bs i with
      | none => rw [hb] at h; cases h
      | some b =>
        rw [hb] at h
        simp only at h
        by_cases ha : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = true
        · rw [if_pos ha] at h; cases h
        rw [if_neg ha] at h
        by_cases hf : finNext b.fin = []
        · rw [if_pos hf] at h; cases h
        rw [if_neg hf] at h
        have hni : i ≠ las := fun e => hk (Or.inl e)
        obtain ⟨S, h1, h2, h3⟩ := softFreeF_sound bs las dfn F (finNext b.fin ++ todo) (i :: seen) h
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hni, b, hb, by simpa using ha, hf, fun y hy => Or.inr (Or.inr (List.mem_append_left _ hy))⟩
            · obtain ⟨n, b', hb', ha', hf', hs⟩ := I x hx
              refine ⟨n, b', hb', ha', hf', fun y hy => ?_⟩
              rcases hs y hy with e | e | e
              · exact Or.inl e
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ e))
              · rcases List.mem_cons.mp e with rfl | e
                · exact Or.inr (Or.inl List.mem_cons_self)
                · exact Or.inr (Or.inr (List.mem_append_right _ e)))
        refine ⟨S, fun x hx => h1 x (List.mem_cons_of_mem _ hx), fun x hx => ?_, h3⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (h1 x List.mem_cons_self)
        · exact h2 x (List.mem_append_right _ hx)

/-- **`+soft-free` from the key**: `some true` gives a closed set of accepted labels holding `o`
(unless `o` is `las`). -/
theorem softFree_sound {bs : Map Blob} {las o : Nat} {dfn : List Nat} {F : Nat}
    (h : softFreeF bs las dfn F [o] [] = some true) :
    ∃ S, (o = las ∨ o ∈ S) ∧ FreeSet bs las dfn S := by
  obtain ⟨S, -, h2, h3⟩ := softFreeF_sound bs las dfn F [o] [] h (fun _ h => absurd h List.not_mem_nil)
  exact ⟨S, h2 o List.mem_cons_self, h3⟩

/-! ## `+coerce-soft`'s walk (toward the stage `pes`) -/

/-- **The registers of the walk's need** (track O49f; the added entries are `coerceSoftW_req`'s):
the added entries' registers are below the end's `re`; a register of the need `nd` the walk returns
is one of the entry need in no added entry's need, or fresh. -/
theorem coerceSoftW_nd : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Comp.Gen Map)
    (x : Need × List (Nat × Need)) (g' : Comp.Gen Map), Distinct ned →
    (coerceSoftW np ned req : CM Map (Need × List (Nat × Need))) g = some (x, g') →
    (∀ q ∈ x.2, q ∈ req ∨ q.1 < g'.re) ∧
    ∀ y, NMem x.1 y → (NMem ned y ∧ ∀ q ∈ x.2, NMem q.2 y → q ∈ req) ∨ (g.re ≤ y ∧ y < g'.re)
  | NeedOrd.none, ned, req, g, x, g', _, h => by
    unfold coerceSoftW at h
    split at h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun q hq => Or.inl hq, fun y hy => hy.elim⟩
    · cases h
  | NeedOrd.this, ned, req, g, x, g', _, h => by
    unfold coerceSoftW at h
    have fr : ∀ n : Need, ((do let r ← re; pure (Need.this r, (r, n) :: req)) : CM Map (Need × List (Nat × Need))) g =
        some (x, g') → (∀ q ∈ x.2, q ∈ req ∨ q.1 < g'.re) ∧
        ∀ y, NMem x.1 y → (NMem ned y ∧ ∀ q ∈ x.2, NMem q.2 y → q ∈ req) ∨ (g.re ≤ y ∧ y < g'.re) := by
      intro n h
      simp only [bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun q hq => ?_, fun y hy => Or.inr ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr (Nat.lt_succ_self _)
        · exact Or.inl hq
      · simp only [NMem] at hy; subst hy; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    cases ned with
    | this r =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun q hq => Or.inl hq, fun y hy => Or.inl ⟨hy, fun q hq _ => hq⟩⟩
    | none =>
      simp only [bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun q hq => Or.inl hq, fun y hy => Or.inr ?_⟩
      simp only [NMem] at hy; subst hy; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    | pair a b => exact fr _ h
    | both r a b => exact fr _ h
  | NeedOrd.pair p q, ned, req, g, x, g', dn, h => by
    have go : ∀ (a b : Need) (g0 : Comp.Gen Map), OnlyRe g g0 → Distinct a → Distinct b →
        (∀ r, NMem a r → ¬ NMem b r) → (∀ r, NMem a r → NMem ned r) → (∀ r, NMem b r → NMem ned r) → ((do
          let (hed, req1) ← coerceSoftW p a req
          let (tel, req2) ← coerceSoftW q b req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2) :
            CM Map (Need × List (Nat × Need))) g0 = some (x, g')) →
        (∀ q ∈ x.2, q ∈ req ∨ q.1 < g'.re) ∧
        ∀ y, NMem x.1 y → (NMem ned y ∧ ∀ q ∈ x.2, NMem q.2 y → q ∈ req) ∨ (g.re ≤ y ∧ y < g'.re) := by
      intro a b g0 o0 da db dab ma mb h0
      obtain ⟨⟨hed, req1⟩, g1, e1, h0⟩ := bind_some h0
      obtain ⟨⟨tel, req2⟩, g2, e2, h0⟩ := bind_some h0
      obtain ⟨o1, n1, q1, m1⟩ := coerceSoftW_req p a req g0 _ g1 e1
      obtain ⟨o2, n2, q2, m2⟩ := coerceSoftW_req q b req1 g1 _ g2 e2
      obtain ⟨A1, B1⟩ := coerceSoftW_nd p a req g0 _ g1 da e1
      obtain ⟨A2, B2⟩ := coerceSoftW_nd q b req1 g1 _ g2 db e2
      dsimp only at h0 q1 q2 A1 A2 B1 B2
      split at h0
      · cases h0
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have l0 := o0.le; have l1 := o1.le; have l2 := o2.le
      refine ⟨fun e he => ?_, fun y hy => ?_⟩
      · rcases A2 e he with he | he
        · rcases A1 e he with he | he
          · exact Or.inl he
          · exact Or.inr (by omega)
        · exact Or.inr he
      · simp only [NMem] at hy
        rcases hy with hy | hy
        · rcases B1 y hy with ⟨hn, hq⟩ | hf
          · refine Or.inl ⟨ma y hn, fun e he hm => ?_⟩
            simp only at he
            rw [q2] at he
            rcases List.mem_append.mp he with he | he
            · exact absurd ((m2 e he).2 y hm) (dab y hn)
            · exact hq e he hm
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases B2 y hy with ⟨hn, hq⟩ | hf
          · refine Or.inl ⟨mb y hn, fun e he hm => ?_⟩
            have := hq e he hm
            rw [q1] at this
            rcases List.mem_append.mp this with he' | he'
            · exact absurd hn (dab y ((m1 e he').2 y hm))
            · exact he'
          · exact Or.inr ⟨by omega, by omega⟩
    unfold coerceSoftW at h
    cases ned with
    | none =>
      exact go Need.none Need.none g (OnlyRe.refl g) trivial trivial (fun _ h => False.elim h)
        (fun r hr => hr) (fun r hr => hr) h
    | pair a b => exact go _ _ g (OnlyRe.refl g) dn.1 dn.2.1 dn.2.2 (fun r hr => Or.inl hr) (fun r hr => Or.inr hr) h
    | this _ => cases h
    | both _ _ _ => cases h
  | NeedOrd.both p q, ned, req, g, x, g', dn, h => by
    have go : ∀ (yr : Nat) (a b : Need) (g0 : Comp.Gen Map), OnlyRe g g0 → Distinct a → Distinct b →
        (∀ r, NMem a r → ¬ NMem b r) → (∀ r, NMem a r → NMem ned r) → (∀ r, NMem b r → NMem ned r) →
        ((NMem ned yr ∧ ¬ NMem a yr ∧ ¬ NMem b yr) ∨ (g.re ≤ yr ∧ yr < g0.re)) → ((do
          let (hed, req1) ← coerceSoftW p a req
          let (tel, req2) ← coerceSoftW q b req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both yr hed tel, req2) :
            CM Map (Need × List (Nat × Need))) g0 = some (x, g')) →
        (∀ q ∈ x.2, q ∈ req ∨ q.1 < g'.re) ∧
        ∀ y, NMem x.1 y → (NMem ned y ∧ ∀ q ∈ x.2, NMem q.2 y → q ∈ req) ∨ (g.re ≤ y ∧ y < g'.re) := by
      intro yr a b g0 o0 da db dab ma mb hyr h0
      obtain ⟨⟨hed, req1⟩, g1, e1, h0⟩ := bind_some h0
      obtain ⟨⟨tel, req2⟩, g2, e2, h0⟩ := bind_some h0
      obtain ⟨o1, n1, q1, m1⟩ := coerceSoftW_req p a req g0 _ g1 e1
      obtain ⟨o2, n2, q2, m2⟩ := coerceSoftW_req q b req1 g1 _ g2 e2
      obtain ⟨A1, B1⟩ := coerceSoftW_nd p a req g0 _ g1 da e1
      obtain ⟨A2, B2⟩ := coerceSoftW_nd q b req1 g1 _ g2 db e2
      dsimp only at h0 q1 q2 A1 A2 B1 B2
      split at h0
      · cases h0
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have l0 := o0.le; have l1 := o1.le; have l2 := o2.le
      have inN : ∀ e ∈ req2, ∀ y, NMem e.2 y → e ∈ req ∨ NMem a y ∨ NMem b y := fun e he y hm => by
        rw [q2] at he
        rcases List.mem_append.mp he with he | he
        · exact Or.inr (Or.inr ((m2 e he).2 y hm))
        · rw [q1] at he
          rcases List.mem_append.mp he with he | he
          · exact Or.inr (Or.inl ((m1 e he).2 y hm))
          · exact Or.inl he
      refine ⟨fun e he => ?_, fun y hy => ?_⟩
      · rcases A2 e he with he | he
        · rcases A1 e he with he | he
          · exact Or.inl he
          · exact Or.inr (by omega)
        · exact Or.inr he
      · simp only [NMem] at hy
        rcases hy with rfl | hy | hy
        · rcases hyr with ⟨hn, na, nb⟩ | hf
          · refine Or.inl ⟨hn, fun e he hm => ?_⟩
            rcases inN e he _ hm with h | h | h
            · exact h
            · exact absurd h na
            · exact absurd h nb
          · exact Or.inr ⟨hf.1, by omega⟩
        · rcases B1 y hy with ⟨hn, hq⟩ | hf
          · refine Or.inl ⟨ma y hn, fun e he hm => ?_⟩
            simp only at he
            rw [q2] at he
            rcases List.mem_append.mp he with he | he
            · exact absurd ((m2 e he).2 y hm) (dab y hn)
            · exact hq e he hm
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases B2 y hy with ⟨hn, hq⟩ | hf
          · refine Or.inl ⟨mb y hn, fun e he hm => ?_⟩
            have := hq e he hm
            rw [q1] at this
            rcases List.mem_append.mp this with he' | he'
            · exact absurd hn (dab y ((m1 e he').2 y hm))
            · exact he'
          · exact Or.inr ⟨by omega, by omega⟩
    unfold coerceSoftW at h
    cases ned with
    | none =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact go _ Need.none Need.none _ (OnlyRe.succ g) trivial trivial (fun _ h => False.elim h)
        (fun r hr => False.elim hr) (fun r hr => False.elim hr) (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) e2
    | this r =>
      exact go _ Need.none Need.none g (OnlyRe.refl g) trivial trivial (fun _ h => False.elim h)
        (fun r hr => False.elim hr) (fun r hr => False.elim hr) (Or.inl ⟨rfl, id, id⟩) h
    | pair a b =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact go _ _ _ _ (OnlyRe.succ g) dn.1 dn.2.1 dn.2.2 (fun r hr => Or.inl hr) (fun r hr => Or.inr hr)
        (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) e2
    | both r a b =>
      exact go _ _ _ g (OnlyRe.refl g) dn.1 dn.2.1 dn.2.2.1 (fun r hr => Or.inr (Or.inl hr))
        (fun r hr => Or.inr (Or.inr hr)) (Or.inl ⟨Or.inl rfl, dn.2.2.2.1, dn.2.2.2.2⟩) h

theorem mem_of_lookup {tom : List (Nat × Nat)} {a b : Nat} (h : tom.lookup a = some b) : (a, b) ∈ tom := by
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp h
  rw [e]; exact List.mem_append_right _ List.mem_cons_self

/-- **The ops of `+soft-cons`** (toward the fail block of `pes`, track O49f): only `re` moves; with the
need's registers and `tom`'s below `re`, the ops read first only registers of the need or of `tom`,
define only fresh registers, and the noun's register is one of those or defined by the ops. -/
theorem softConsM_regs (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen Map)
    (ops : List Pole) (rub : Nat), (∀ y, NMem ned y → y < g.re) → (∀ p ∈ tom, p.2 < g.re) →
    (softConsM tom ned axe k : CM Map (List Pole × Nat)) g = some ((ops, rub), g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (∀ y, OpsRF ops y → NMem ned y ∨ ∃ p ∈ tom, y = p.2) ∧
    (∀ y ∈ defsOf ops, g.re ≤ y ∧ y < g'.re) ∧ ((NMem ned rub ∨ ∃ p ∈ tom, rub = p.2) ∨ rub ∈ defsOf ops)
  | ned, axe, k, g, g', ops, rub, hn, ht, h => by
    have triv : ∀ r, (NMem ned r ∨ ∃ p ∈ tom, r = p.2) → ((pure ([], r) : CM Map (List Pole × Nat)) g =
        some ((ops, rub), g')) → g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
        (∀ y, OpsRF ops y → NMem ned y ∨ ∃ p ∈ tom, y = p.2) ∧ (∀ y ∈ defsOf ops, g.re ≤ y ∧ y < g'.re) ∧
        ((NMem ned rub ∨ ∃ p ∈ tom, rub = p.2) ∨ rub ∈ defsOf ops) := fun r hr h => by
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨by cases g; rfl, Nat.le_refl _, fun _ h => h.elim, fun y hy => by simp [defsOf] at hy, Or.inl hr⟩
    unfold softConsM at h
    rcases hl : tom.lookup axe with _ | r <;> simp only [hl] at h
    rotate_left
    · exact triv r (Or.inr ⟨(axe, r), mem_of_lookup hl, rfl⟩) h
    cases ned with
    | this r => exact triv r (Or.inl rfl) h
    | both r a b => exact triv r (Or.inl (Or.inl rfl)) h
    | none =>
      obtain ⟨r, g1, e1, h⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      cases k with
      | void => cases h
      | mk c d =>
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        refine ⟨rfl, Nat.le_succ _, fun y h => ?_, fun y hy => ?_, Or.inr (by simp [defsOf, aliasDst])⟩
        · simp [OpsRF, aliasReads, aliasDst, Opt.poleRegs] at h
        · simp [defsOf, aliasDst] at hy; subst hy; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    | pair a b =>
      obtain ⟨⟨oh, rh⟩, g1, e1, h⟩ := bind_some h
      obtain ⟨⟨ot, rt⟩, g2, e2, h⟩ := bind_some h
      obtain ⟨r, g3, e3, h⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl⟩ := e3
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨s1, l1, r1, d1, o1⟩ := softConsM_regs tom a _ _ g g1 oh rh (fun y hy => hn y (Or.inl hy)) ht e1
      obtain ⟨s2, l2, r2, d2, o2⟩ := softConsM_regs tom b _ _ g1 g2 ot rt
        (fun y hy => Nat.lt_of_lt_of_le (hn y (Or.inr hy)) l1) (fun p hp => Nat.lt_of_lt_of_le (ht p hp) l1) e2
      have hdc : defsOf [Pole.con rh rt g2.re] = [g2.re] := rfl
      refine ⟨by rw [s2, s1], by dsimp only; omega, fun y hy => ?_, fun y hy => ?_, Or.inr (by simp [defsOf_append, hdc])⟩
      · rcases opsRF_append.mp hy with hy | ⟨n2, hy⟩
        · rcases opsRF_append.mp hy with hy | ⟨-, hy⟩
          · exact (r1 y hy).imp_left Or.inl
          · exact (r2 y hy).imp_left Or.inr
        · rw [defsOf_append, List.mem_append, not_or] at n2
          have b1 : rh < g2.re := by
            rcases o1 with (o | ⟨p, hp, rfl⟩) | o
            · have := hn rh (Or.inl o); omega
            · have := ht p hp; omega
            · have := (d1 rh o).2; omega
          have b2 : rt < g2.re := by
            rcases o2 with (o | ⟨p, hp, rfl⟩) | o
            · have := hn rt (Or.inr o); omega
            · have := ht p hp; omega
            · exact (d2 rt o).2
          have hne1 : rh ≠ g2.re := by omega
          have hne2 : rt ≠ g2.re := by omega
          have hy' : y = rh ∨ y = rt := by
            simp [OpsRF, aliasReads, aliasDst, Opt.poleRegs, List.erase_cons, hne1, hne2] at hy
            exact hy
          rcases hy' with rfl | rfl
          · rcases o1 with o | o
            · exact o.imp_left Or.inl
            · exact absurd o n2.1
          · rcases o2 with o | o
            · exact o.imp_left Or.inr
            · exact absurd o n2.2
      · simp only [defsOf_append, hdc, List.mem_append, List.mem_singleton] at hy
        rcases hy with (hy | hy) | rfl
        · have := d1 y hy; dsimp only; omega
        · have := d2 y hy; dsimp only; omega
        · exact ⟨by omega, Nat.lt_succ_self _⟩

end Done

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
#check @SCut.congr
#check @SCut.cons
#check @softCutsM_scutAcc
#check @softCutsM_scut
#check @softTriesP_nil
#check @softMoves_noTry
#check @live_sim
#check @post_nil
#check @vOpsL_nil
#check @live_post_vOpsL
#check @get_unpM
#check @softInv_noTry
#check @softInv_softDoneL
#check @SoftInv.congr
#check @softDone_noDefLive
#check @FreeSet
#check @softFreeF_sound
#check @softFree_sound
#check @coerceSoftW_nd
#check @mem_of_lookup
#check @softConsM_regs

end Raw
end SkaModel
end Formalization
