import lemmas.Ska.DFEndStep
import lemmas.Ska.RawInvKern

/-!
# `DFG` through `+kerf` (track O51k)

`+kern`'s walk (`kernS`): every walked node whose need (after `+sure-require-look`) is not empty gets the ops of
`+kern-need` from the source in front of its block, or, at a soft key, the pair `[src ned]` asked of the soft
map; the source is the walk root's fresh register `r` at the root `o` and a fresh proxy of `r` elsewhere.

* `KNeed`, `kernBoth_w`, `kernLoop_w`: `+kern-need`'s loop reads first only its source, defines registers of the
  need or fresh ones, and every register of the need; no distinctness asked (`kernLoop_raw` asks it).
* `KernPx`, `KernEx`: the exempt reads: a key of the final `cond` with original `r` at a walked label `≠ o`
  (`KernPx`), and `r` itself at `o` (moved into the new tree by `WalkR.rdMove`).
* `nodeW1_kern`: `+kern`'s gate is a `NodeW1` node.
* `dfGS_kerf`: `hkerf` of `kuStepsGS_of` at `DFG` under `CandC` at `KernPx`.
-/

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **What `+kern-need`'s loop makes from `r` into a need with registers `N`** (track O51k): ops `A` in front of
the accumulator, only `re` grown, defining registers of the need or fresh ones and every register of the need,
reading first only `r`. -/
def KNeed (N : Nat → Prop) (r : Nat) (acc : List Pole) (g g' : Comp.Gen Map) (ops : List Pole) : Prop :=
  ∃ A, ops = A ++ acc ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
    (∀ y ∈ defsOf A, N y ∨ (g.re ≤ y ∧ y < g'.re)) ∧ (∀ y, N y → y ∈ defsOf A) ∧ ∀ y, OpsRF A y → y = r

/-- **The case `%both` of `+kern-need`'s loop** at `KNeed` (the shape of `kernBoth_raw`, without its premises). -/
theorem kernBoth_w {r d : Nat} {kh kt : Nat → List Pole → CM Map (List Pole)} {h t : Need}
    {acc ops : List Pole} {g g' : Comp.Gen Map}
    (Kh : ∀ x acc g g' ops, kh x acc g = some (ops, g') → KNeed (NMem h) x acc g g' ops)
    (Kt : ∀ x acc g g' ops, kt x acc g = some (ops, g') → KNeed (NMem t) x acc g g' ops)
    (hk : kernBoth r d kh kt acc g = some (ops, g')) :
    KNeed (fun y => y = d ∨ NMem h y ∨ NMem t y) r acc g g' ops := by
  simp only [kernBoth] at hk
  obtain ⟨rt, g1, h1, hk⟩ := bind_some hk
  rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ops1, g2, h2, hk⟩ := bind_some hk
  obtain ⟨At, eAt, gt, l2, dt, ct, rft⟩ := Kt _ _ _ _ _ h2
  obtain ⟨rh, g3, h3, hk⟩ := bind_some hk
  rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨ops3, g4, h4, hk⟩ := bind_some hk
  obtain ⟨Ah, eAh, gh, l4, dh, ch, rfh⟩ := Kh _ _ _ _ _ h4
  simp only at l2 l4
  by_cases hrd : r = d
  · simp [hrd] at hk; cases hk
  simp only [hrd, if_false, pure_apply, Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  have eT : (if ops1 ≠ acc then Pole.tal d g.re :: ops1 else ops1) =
      (if At = [] then [] else Pole.tal d g.re :: At) ++ acc := by
    rw [eAt]; by_cases e : At = [] <;> simp [e, app_eq_self]
  rw [eT] at eAh
  have eH : (if ops3 ≠ (if At = [] then [] else Pole.tal d g.re :: At) ++ acc then Pole.hed d g2.re :: ops3 else ops3) =
      (if Ah = [] then [] else Pole.hed d g2.re :: Ah) ++ ((if At = [] then [] else Pole.tal d g.re :: At) ++ acc) := by
    rw [eAh]; by_cases e : Ah = [] <;> simp [e, app_eq_self]
  rw [eT, eH]
  refine ⟨Pole.mov r d :: Pole.cel d :: ((if Ah = [] then [] else Pole.hed d g2.re :: Ah) ++
    (if At = [] then [] else Pole.tal d g.re :: At)), by simp, by rw [gh, gt], by omega, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (Or.inl rfl)
    · rcases (defsOf_part (mk := Pole.hed) rfl).mp hy with ⟨-, e | e⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases dh y e with e' | e'
        · exact Or.inl (Or.inr (Or.inl e'))
        · exact Or.inr ⟨by simp at e'; omega, e'.2⟩
    · rcases (defsOf_part (mk := Pole.tal) rfl).mp hy with ⟨-, e | e⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases dt y e with e' | e'
        · exact Or.inl (Or.inr (Or.inr e'))
        · exact Or.inr ⟨by simp at e'; omega, by omega⟩
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append]
    rcases hy with rfl | hy | hy
    · exact Or.inl rfl
    · have := ch y hy
      right; left
      have hne : Ah ≠ [] := fun e => by rw [e] at this; simp [defsOf] at this
      exact (defsOf_part (mk := Pole.hed) rfl).mpr ⟨hne, Or.inr this⟩
    · have := ct y hy
      right; right
      have hne : At ≠ [] := fun e => by rw [e] at this; simp [defsOf] at this
      exact (defsOf_part (mk := Pole.tal) rfl).mpr ⟨hne, Or.inr this⟩
  · rcases opsRF_mov_cons hy with e | ⟨hyd, hy⟩
    · exact e
    · exfalso
      rcases hy with hy | ⟨-, hy⟩
      · exact hyd (reads_cel.mp hy)
      · rcases opsRF_append.mp hy with e | ⟨-, e⟩
        · exact hyd (opsRF_part (mk := Pole.hed) (fun z => reads_hed) rfl rfh e)
        · exact hyd (opsRF_part (mk := Pole.tal) (fun z => reads_tal) rfl rft e)

/-- **`+kern-need`'s loop** at `KNeed` (track O51k; `kernLoop_raw` without its premises, for the conclusions
`DFG` needs). -/
theorem kernLoop_w : ∀ (tgt : Need) (r : Nat) (acc : List Pole) (g g' : Comp.Gen Map) (ops : List Pole),
    kernLoop r tgt acc g = some (ops, g') → KNeed (NMem tgt) r acc g g' ops := by
  intro tgt
  induction tgt with
  | none =>
    intro r acc g g' ops h
    simp only [kernLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, Nat.le_refl _, fun y hy => by simp [defsOf] at hy, fun y hy => hy.elim, fun y hy => hy.elim⟩
  | this d =>
    intro r acc g g' ops h
    simp only [kernLoop] at h
    by_cases e : r = d
    · rw [if_pos e] at h; cases h
    rw [if_neg e] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨[Pole.mov r d], rfl, rfl, Nat.le_refl _, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · simp [defsOf_mov] at hy; exact Or.inl hy
    · simp only [NMem] at hy; simp [defsOf_mov, hy]
    · rcases opsRF_mov_cons hy with e' | ⟨-, e'⟩
      · exact e'
      · exact e'.elim
  | pair p q ihp ihq =>
    intro r acc g g' ops h
    simp only [kernLoop] at h
    obtain ⟨rn, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨A, eA, gA, lA, dA, cA, rA⟩ := kernBoth_w (h := p) (t := q) ihp ihq h
    simp only at lA
    refine ⟨A, eA, by rw [gA], by omega, fun y hy => ?_, fun y hy => cA y (Or.inr hy), rA⟩
    rcases dA y hy with (e | e) | e
    · subst e; exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · exact Or.inl e
    · exact Or.inr ⟨by simp at e; omega, e.2⟩
  | both d h t ihh iht =>
    intro r acc g g' ops hk
    simp only [kernLoop] at hk
    exact kernBoth_w (h := h) (t := t) ihh iht hk

/-- **`+kern`'s proxies as exempt reads** (track O51k): at a walked label `k ≠ o` (`Src`), a key of `c` with
original `r`. -/
def KernPx (Src : Nat × Lazy S → Prop) (o r : Nat) (c : Map (Nat × List Nat)) (k y : Nat) : Prop :=
  k ≠ o ∧ (∃ e, Src e ∧ e.1 = k) ∧ ∃ l, HoonMap.get c y = some (r, l)

/-- **The exempt reads of `+kern`'s walk**: `r` itself at the root `o`, or a proxy (`KernPx`). -/
def KernEx (Src : Nat × Lazy S → Prop) (o r : Nat) (c : Map (Nat × List Nat)) (k y : Nat) : Prop :=
  (k = o ∧ y = r) ∨ KernPx Src o r c k y

theorem kernEx_mono (Src : Nat × Lazy S → Prop) (o r : Nat) :
    ∀ c c' : Map (Nat × List Nat), CExt c c' → ∀ k y, KernEx Src o r c k y → KernEx Src o r c' k y :=
  fun _ _ hc _ y h => h.imp_right fun ⟨h1, h2, l, h3⟩ => ⟨h1, h2, l, hc y _ h3⟩

/-- **`+kern`'s gate is a one-output node** (track O51k): `+sure-require-look` keeps the node's registers and
adds fresh ones; at a non-empty need the source is `r` at the root `o` and elsewhere a fresh proxy of `r` (a new
key, `WKey`: fresh at `re`, no key there before, `CondLt`); at a soft key the pair `[src ned]` is asked of the
soft map (`ReqGrow`, the source exempt), elsewhere `+kern-need`'s ops go in front of the node's block
(`kernLoop_w`: they read first only the source, exempt). `r` is below `lo`, and so is every source register. -/
theorem nodeW1_kern (o r : Nat) (Src : Nat × Lazy S → Prop) (lo : Nat) (hr : r < lo)
    (hS : ∀ e, Src e → ∀ y, NMem e.2.sure.ned y → y < lo) :
    NodeW1 (S := S) (Map := Map) (fun oLaz sur => do
      let ned ← liftS (sureRequireLook sur)
      if ned = Need.none then pure () else do
      let src ← (if oLaz = o then pure r else liftS (proxy r oLaz) : CMS Map Nat)
      withSoft fun sf => if sf oLaz then softAsk oLaz src ned else do
      let ops ← liftS (kernNeed src ned)
      liftS (addOps oLaz ops)) Src (KernEx Src o r) lo := by
  intro oL l s s' h hd hSo hlo hcl
  obtain ⟨ned, s1, h1, h2⟩ := cms_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  have L := sureRequireLook_spec h1'
  obtain ⟨k, rfl⟩ := L.gen
  have le1 : s.g.re ≤ k := L.le
  have hnk : ∀ y, NMem ned y → (∃ e, Src e ∧ e.1 = oL ∧ NMem e.2.sure.ned y) ∨ (s.g.re ≤ y ∧ y < k) :=
    fun y hy => (L.mem y hy).imp_left fun h => ⟨(oL, l), hSo, rfl, h⟩
  have hlt : ∀ y, NMem ned y → y < k := fun y hy => by
    rcases L.mem y hy with h | h
    · have := hS _ hSo y h; omega
    · exact h.2
  by_cases en : ned = Need.none
  · rw [if_pos en] at h2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    refine ⟨fun _ => [], noAsk, ⟨le1, fun y hy => absurd rfl hy, rfl, rfl, prep_nil _,
      fun k d hd => by simp [defsOf] at hd, fun k y hy => hy.elim, fun e he y hy => ?_,
      fun e he => absurd he List.not_mem_nil, fun _ _ _ hp => absurd hp List.not_mem_nil⟩, ReqGrow.refl _ s.soft⟩
    rw [if_pos rfl, List.mem_singleton] at he; subst he
    have := L.old y hy; rw [en] at this; exact this.elim
  rw [if_neg en] at h2
  obtain ⟨src, s2, h3, h4⟩ := cms_bind_some h2
  -- the source, and the state after it: at most one new key, the source, with original `r`
  obtain ⟨k2, c2, rfl, hk2, hsrcE, hc2⟩ : ∃ k2 c2, s2 = ⟨{ s.g with re := k2, cond := c2 }, s.soft⟩ ∧ k ≤ k2 ∧
      KernEx Src o r c2 oL src ∧ ∀ y, HoonMap.get c2 y ≠ HoonMap.get s.g.cond y →
        y = src ∧ k ≤ y ∧ y < k2 ∧ ∃ l, HoonMap.get c2 y = some (r, l) := by
    by_cases e : oL = o
    · rw [if_pos e] at h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
      exact ⟨k, s.g.cond, rfl, Nat.le_refl _, Or.inl ⟨e, rfl⟩, fun y hy => absurd rfl hy⟩
    · rw [if_neg e] at h3
      obtain ⟨g2, h3', rfl⟩ := liftS_some h3
      simp only [proxy] at h3'
      split at h3'
      · rename_i hdd; simp [hd] at hdd
      obtain ⟨tag, -, e3⟩ := Option.map_eq_some_iff.mp h3'
      simp only [Prod.mk.injEq] at e3
      obtain ⟨hsk, rfl⟩ := e3
      subst src
      refine ⟨k + 1, HoonMap.put s.g.cond k (r, tag), rfl, Nat.le_succ _,
        Or.inr ⟨e, ⟨(oL, l), hSo, rfl⟩, tag, by rw [HoonMap.get_put, if_pos rfl]⟩, fun y hy => ?_⟩
      rw [HoonMap.get_put] at hy ⊢
      by_cases ey : y = k
      · subst ey; exact ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _, tag, by rw [if_pos rfl]⟩
      · rw [if_neg ey] at hy; exact absurd rfl hy
  generalize hG : ({ s.g with re := k2, cond := c2 } : Comp.Gen Map) = G at h4
  have hGre : G.re = k2 := by rw [← hG]
  have hGc : G.cond = c2 := by rw [← hG]
  have hGb : G.blocks = s.g.blocks := by rw [← hG]
  have hGbo : G.bo = s.g.bo := by rw [← hG]
  have hGd : G.drop = s.g.drop := by rw [← hG]
  have hd2 : G.drop = false := hGd.trans hd
  -- a new key is no register the node reads from, defines or asks
  have hkey : ∀ y, HoonMap.get c2 y ≠ HoonMap.get s.g.cond y → (k ≤ y ∧ y < k2) ∧ s.g.re ≤ y ∧
      HoonMap.get s.g.cond y = Option.none ∧ (∀ w l, HoonMap.get c2 y = some (w, l) → w < k2) ∧
      (∀ e, Src e → ¬ NMem e.2.sure.ned y) ∧ ¬ NMem ned y := fun y hy => by
    obtain ⟨-, hky, hyk, l0, hl0⟩ := hc2 y hy
    refine ⟨⟨hky, hyk⟩, Nat.le_trans le1 hky, hcl.none (Nat.le_trans le1 hky), fun w l h => ?_,
      fun e he hn => ?_, fun hn => ?_⟩
    · rw [hl0] at h; cases h; omega
    · have := hS e he y hn; omega
    · have := hlt y hn; omega
  simp only [withSoft] at h4
  split at h4
  · -- a soft key: the pair `[src ned]` asked there
    rename_i hso0
    have hso : (HoonMap.get s.soft oL).isSome = true := hso0
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hso
    simp only [softAsk, hd2, Bool.false_eq_true, if_false, hc, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    refine ⟨fun _ => [], fun k' => if k' = oL then [(src, ned)] else [], ⟨by rw [hGre]; omega, fun y hy => ?_, hGbo,
      hGd, by rw [hGb]; exact prep_nil _, fun k' d hd' => by simp [defsOf] at hd', fun k' y hy => hy.elim,
      fun e he y hy => ?_,
      fun e he => absurd he List.not_mem_nil, fun k' p y hp hy => ?_⟩, ⟨fun k' => ?_, fun k' p hp => ?_,
      fun k' c0 p hc0 hp => ?_⟩⟩
    · change HoonMap.get G.cond y ≠ _ at hy
      rw [hGc] at hy
      obtain ⟨⟨hky, hyk⟩, h1, h2, h3, h4, h5⟩ := hkey y hy
      refine ⟨h1, by rw [hGre]; exact hyk, h2, fun w l h => by rw [hGre]; exact h3 w l (by rw [← hGc]; exact h), h4,
        fun k' hk => by simp [defsOf] at hk, fun e he => absurd he List.not_mem_nil,
        fun k' p hp hn => ?_⟩
      (try dsimp only at hp)
      split at hp
      · rw [List.mem_singleton] at hp; subst hp; exact h5 hn
      · cases hp
    · rw [if_pos rfl, List.mem_singleton] at he; subst he
      exact Or.inr (Or.inr ⟨(src, ned), by simp, L.old y hy⟩)
    · (try dsimp only at hp)
      split at hp
      · rename_i ek; subst ek
        rw [List.mem_singleton] at hp; subst hp
        exact (hnk y hy).imp_right fun h => ⟨h.1, by rw [hGre]; omega⟩
      · cases hp
    · try dsimp only
      rw [HoonMap.get_put]
      by_cases e : k' = oL
      · subst e; rw [if_pos rfl, if_pos rfl, hc]; rfl
      · rw [if_neg e, if_neg e]; cases HoonMap.get s.soft k' <;> rfl
    · by_cases e : k' = oL
      · subst e; exact hso
      · (try dsimp only at hp); rw [if_neg e] at hp; cases hp
    · by_cases e : k' = oL
      · subst e
        (try dsimp only at hp)
        rw [if_pos rfl, List.mem_singleton] at hp
        subst hp
        exact Or.inr (by rw [hGc]; exact hsrcE)
      · (try dsimp only at hp); rw [if_neg e] at hp; cases hp
  · -- elsewhere: `+kern-need`'s ops from the source in front of the node's block
    obtain ⟨ops, s3, h5, h6⟩ := cms_bind_some h4
    obtain ⟨g3, h5', rfl⟩ := liftS_some h5
    obtain ⟨Ak, eA, gA, lA, dA, cA, rA⟩ := kernLoop_w ned src [] _ g3 ops h5'
    rw [List.append_nil] at eA; subst ops
    have hd3 : g3.drop = false := by rw [gA]; exact hd2
    obtain ⟨g4, h6', rfl⟩ := liftS_some h6
    obtain ⟨⟨b4, d4, -, r4, -⟩, c4, p4⟩ := addOps_step hd3 h6'
    have hbl : g3.blocks = s.g.blocks := by rw [gA]; exact hGb
    have hcd : g4.cond = c2 := by rw [c4, gA]; exact hGc
    have lA' : k2 ≤ g3.re := by have := lA; simp only at this; omega
    have r4' : g3.re ≤ g4.re := r4
    rw [hbl] at p4
    dsimp only at dA ⊢
    refine ⟨fun k' => if k' = oL then Ak else [], noAsk, ⟨by omega, fun y hy => ?_, by rw [b4, gA]; exact hGbo,
      by rw [d4, gA]; exact hGd, p4,
      fun k' d hd' => ?_, fun k' y hy => ?_, fun e he y hy => ?_, fun e he => absurd he List.not_mem_nil,
      fun _ _ _ hp => absurd hp List.not_mem_nil⟩, ReqGrow.refl _ s.soft⟩
    · rw [hcd] at hy
      obtain ⟨⟨hky, hyk⟩, h1, h2, h3, h4, h5⟩ := hkey y hy
      refine ⟨h1, by omega, h2, fun w l h => ?_, h4, fun k' hk => ?_, fun e he => absurd he List.not_mem_nil,
        fun _ _ hp => absurd hp List.not_mem_nil⟩
      · rw [hcd] at h; have := h3 w l h; omega
      · (try dsimp only at hk)
        split at hk
        · rcases dA y hk with h | h
          · exact h5 h
          · omega
        · simp [defsOf] at hk
    · (try dsimp only at hd')
      split at hd'
      · rename_i ek; subst ek
        rcases dA d hd' with h | h
        · exact (hnk d h).imp_right fun h => ⟨h.1, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · simp [defsOf] at hd'
    · (try dsimp only at hy)
      split at hy
      · rename_i ek; subst ek
        rw [rA y hy]; exact Or.inr (by rw [hcd]; exact hsrcE)
      · exact hy.elim
    · rw [if_pos rfl, List.mem_singleton] at he; subst he
      exact Or.inl (by rw [if_pos rfl]; exact cA y (L.old y hy))

/-- **The registers of a goal's lazy tree are below `re`** (`DFSide.vlt`), at any root label. -/
theorem lazRegs_lt {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s) (o : Nat) :
    ∀ e ∈ (o, laz) :: entries laz, ∀ y, NMem e.2.sure.ned y → y < s.g.re := by
  intro e he y hy
  obtain ⟨e', he', h2⟩ : ∃ e' ∈ treeEs laz th.there, e'.2 = e.2 := by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(th.there, laz), List.mem_cons_self .., rfl⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
  have hm : y ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) e'.1 := by
    rw [mem_elsV_cons]; left
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append]
    exact Or.inl ⟨e', he', rfl, (mem_flatten _ _).mpr (by rw [h2]; exact hy)⟩
  exact St.vlt _ y (Or.inr hm)

/-- **`+kern` as a walk relation** (track O51k; the shared part of `+kerf` and `+lazy-shut`): from a state with
no key at or above `re`, the tree's registers below `re` and the root `o` no soft key, `+kern o laz` takes the
fresh `r` (`re`) and walks the tree: a `WalkR` from the tree to the new tree `(o, %this r)` (the reads of `r` at
`o` moved into it, `WalkR.rdMove`), the proxies of `r` at the other walked labels exempt (`KernPx`), each a key
of the final `cond` other than itself and below the final `re`. -/
theorem kern_walkR [MapKeys Map] {o r : Nat} {laz : Lazy S} {s s' : GenSf Map} (e : kernS o laz s = some (r, s'))
    (hd : s.g.drop = false) (hcl : CondLt s.g)
    (hSl : ∀ e ∈ (o, laz) :: entries laz, ∀ y, NMem e.2.sure.ned y → y < s.g.re)
    (hso : HoonMap.get s.soft o = Option.none) :
    r = s.g.re ∧ ∃ P X, WalkR (fun e => e ∈ (o, laz) :: entries laz) ((o, laz) :: entries laz)
      [(o, ofSure ⟨Need.this r, HoonSet.empty⟩)] P X s.g s'.g (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond) ∧
      ReqGrow X P s.soft s'.soft (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond) ∧
      ∀ k z, KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond k z → unproxy s'.g.cond z ≠ z ∧ z < s'.g.re := by
  unfold kernS at e
  obtain ⟨r0, s3, e3, e2⟩ := cms_bind_some e
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  rw [re_apply] at e3'
  simp only [Option.some.injEq, Prod.mk.injEq] at e3'
  obtain ⟨rfl, rfl⟩ := e3'
  obtain ⟨ss, s4, hg, e2⟩ := cms_bind_some e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  have hd3 : ({ s.g with re := s.g.re + 1 } : Comp.Gen Map).drop = false := hd
  split at e2
  · rename_i hdd; exact absurd hdd (by simp [hd])
  obtain ⟨u, s5, e4, e2⟩ := cms_bind_some e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  cases u
  refine ⟨rfl, ?_⟩
  -- the walk from the state after `r`
  obtain ⟨P, X, M0, A0⟩ := wk_walkLazy
    (nodeW1_kern o s.g.re (fun e => e ∈ (o, laz) :: entries laz) (s.g.re + 1) (Nat.lt_succ_self _)
      fun e he y hy => Nat.lt_succ_of_lt (hSl e he y hy))
    (kernEx_mono _ _ _) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ s5 e4 hd3 (fun e he => he) (Nat.le_refl _)
    (fun y v h => Nat.lt_succ_of_lt (hcl y v h))
  -- `r` itself: the new tree at `o`
  have Ma : WalkR (fun e => e ∈ (o, laz) :: entries laz) [] [(o, ofSure ⟨Need.this s.g.re, HoonSet.empty⟩)]
      (fun _ => []) noAsk s.g { s.g with re := s.g.re + 1 }
      (KernEx (fun e => e ∈ (o, laz) :: entries laz) o s.g.re s5.g.cond) :=
    { le := Nat.le_succ _
      cond := fun y hy => absurd rfl hy
      bo := rfl
      drop := rfl
      prep := prep_nil _
      wr := fun k d hd => by simp [defsOf] at hd
      rd := fun k y hy => hy.elim
      cov := fun e he => absurd he List.not_mem_nil
      ent := fun e he => by
        rw [List.mem_singleton] at he; subst he
        refine ⟨⟨(o, laz), List.mem_cons_self .., rfl⟩, fun y hy => Or.inr ?_⟩
        have hy' : y = s.g.re := hy
        subst hy'
        exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      ask := fun _ _ _ hp => absurd hp List.not_mem_nil }
  have M1 := (Ma.seq M0).congr (La' := (o, laz) :: entries laz)
    (Lc' := [(o, ofSure ⟨Need.this s.g.re, HoonSet.empty⟩)]) (fun e he => by simpa using he) (fun e => by simp)
  have M := M1.rdMove (E' := KernPx (fun e => e ∈ (o, laz) :: entries laz) o s.g.re s5.g.cond)
    fun k y _ h => h.imp_left fun ⟨hk, hy⟩ =>
      ⟨(o, ofSure ⟨Need.this s.g.re, HoonSet.empty⟩), List.mem_singleton_self _, hk.symm, hy⟩
  have A := ((ReqGrow.refl (fun _ => []) s.soft).seq A0).mono
    (E' := KernPx (fun e => e ∈ (o, laz) :: entries laz) o s.g.re s5.g.cond)
    fun k c p hc _ h => h.elim (fun ⟨hk, _⟩ => by rw [hk, hso] at hc; cases hc) Or.inr
  refine ⟨_, _, M, A, ?_⟩
  rintro k z ⟨-, -, l, hz⟩
  have hu : unproxy s5.g.cond z = s.g.re := by simp [unproxy, hz]
  refine ⟨fun e => ?_, M.condLt hcl z _ hz⟩
  rw [hu] at e
  subst e
  have h0 : HoonMap.get s5.g.cond s.g.re = HoonMap.get ({ s.g with re := s.g.re + 1 } : Comp.Gen Map).cond s.g.re :=
    Classical.byContradiction fun e2 => absurd (M0.cond _ e2).1 (by simp)
  rw [hz] at h0
  have h1 : HoonMap.get s.g.cond s.g.re = Option.none := hcl.none (Nat.le_refl _)
  rw [← h0] at h1; cases h1

/-- **`hkerf` of `kuStepsGS_of` at `DFG`, with `DFSide` kept and the new target an entry** (track O51k):
`+kerf` is `dfG_hop` to the fresh `o` (`nex.th`'s target an entry: `hent`), then `+kern` at `o`
(`kern_walkR`); `dfGS_hopWalk` over them.  ONE premise `hC`: `CandC` at `KernPx` (KIND: run fact; EXECUTED as
`candL`, track O51j, 646 of 646 walked calls). -/
theorem dfGS_kerf [MapKeys Map] {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (e : kerfS nex s = some (x, s'))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s)
    (hent : GEntry s.g.blocks ((nex.goal, R, γ) :: Gs) nex.th.there)
    (hC : CandC ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s'.g s'.soft
      (KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond)) :
    DFG ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' ∧
      GEntry s'.g.blocks ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) x.1 := by
  unfold kerfS at e
  obtain ⟨o1, s1, e1', e⟩ := cms_bind_some e
  obtain ⟨g1, e1, rfl⟩ := liftS_some e1'
  obtain ⟨r1, s2, e2, e⟩ := cms_bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hg1 := (emit_eq e1 St.drop).2
  have ho1 : o1 = s.g.bo := (emit_eq e1 St.drop).1
  have hbo1 : g1.bo = s.g.bo + 1 := by rw [hg1]
  have hcl0 : CondLt s.g := condLt_of D.toDFSt St
  obtain ⟨-, P, X, M, A, hEp⟩ := kern_walkR (s := ⟨g1, s.soft⟩) e2 (by rw [hg1]; exact St.drop)
    (by show CondLt g1; rw [hg1]; exact hcl0)
    (fun e he y hy => by
      have := lazRegs_lt (laz := nex.laz) (th := nex.th) St o1 e he y hy
      show y < g1.re
      rw [hg1]; exact this)
    (by
      cases hc : HoonMap.get s.soft o1 with
      | none => rfl
      | some c => exact absurd (St.soft o1 c hc).1 (by rw [ho1]; exact Nat.lt_irrefl _))
  exact dfGS_hopWalk nex R R γ Gs hn s (Rest := fEs R o1) e1 M A
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs]
      exact Iff.rfl)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs, entries_ofSure]
      exact Iff.rfl)
    (fun e he => by rw [List.mem_singleton] at he; subst he; rw [hbo1, ho1]; exact Nat.lt_succ_self _)
    D St hent hEp hC

/-- **`hlazyShut` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51k): a small rider stays; a big
one is `+kern` at the goal's target `o` (`kern_walkR`; `o` is a target, so no soft key, `DFSt.ent`), the
rider's tree replaced by `(o, %this r)`: `dfGS_merge`.  ONE premise `hC`: `CandC` at `KernPx` for the run of
`+kern` (KIND: run fact; EXECUTED as `candL`, track O51j, the 158 walked `+lazy-shut` calls among 646). -/
theorem dfGS_lazyShut [MapKeys Map] {Γ : Type} (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map) (e : lazyShutS o laz s = some (x, s'))
    (D : DFG ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s)
    (St : DFSide ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s)
    (hC : ∀ r, kernS o laz s = some (r, s') →
      CandC ((CGoalL.next l0 (jmp0 o), ofSure ⟨Need.this r, HoonSet.empty⟩ :: R, γ) :: Gs) s'.g s'.soft
        (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond)) :
    DFG ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' ∧ DFSide ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' := by
  simp only [lazyShutS, withSoft] at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨D, St⟩
  obtain ⟨r, s1, e1, e⟩ := cms_bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have ht : o ∈ gTgts (CGoalL.next l0 (jmp0 o)) := List.mem_singleton_self _
  obtain ⟨hr, P, X, M, A, hEp⟩ := kern_walkR e1 St.drop (condLt_of D.toDFSt St)
    (fun e he y hy => St.vlt _ y (Or.inr (by
      rw [mem_elsV_cons]; left
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append]
      exact Or.inr (Or.inl ⟨e, he, rfl, (mem_flatten _ _).mpr hy⟩))))
    (D.ent _ List.mem_cons_self o ht)
  exact dfGS_merge (Rest := treeEs l0 o ++ fEs R o) D St M A
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, tw_append, ← fEs]
      simp only [treeEs]
      exact or_left_comm)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, tw_append, ← fEs]
      simp only [treeEs, entries_ofSure]
      exact or_left_comm)
    (fun e he => by rw [List.mem_singleton] at he; subst he; exact St.tgt _ List.mem_cons_self o ht) rfl hEp
    (hC r e1)

#check @KNeed
#check @kernBoth_w
#check @kernLoop_w
#check @KernPx
#check @KernEx
#check @kernEx_mono
#check @nodeW1_kern
#check @lazRegs_lt
#check @kern_walkR
#check @dfGS_kerf
#check @dfGS_lazyShut
#print axioms dfGS_kerf
#print axioms dfGS_lazyShut

end Raw
end SkaModel
end Formalization
