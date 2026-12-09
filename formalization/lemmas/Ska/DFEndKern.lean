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
* **`KerfSpec`**, **`kerf_spec`** (track M11): the family-free spec of `+kerf` (the hop at the fresh label, the
  fresh register, `Quiet`, the soft entries but their `req`, the keys of `cond` it writes proxies of `r` (`kernS_cnd`),
  and at a sane state the walk `WalkR` / `ReqGrow` of `kern_walkR`); `tw_nextTop`, `tw_nextTopS`: the trees of the top
  before and after.  `dfGS_kerf`, `candC_kerf`, `condFam_kerfU` read it.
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

/-- **The exempt reads of `+kern`'s walk**: `r` itself at the root `o`, or a proxy (`KernPx`), at or above `lo`
(track O51l: the walk's proxies are fresh; `+collapse-lazy-atom`'s `r` may be an old register). -/
def KernEx (Src : Nat × Lazy S → Prop) (o r lo : Nat) (c : Map (Nat × List Nat)) (k y : Nat) : Prop :=
  (k = o ∧ y = r) ∨ (KernPx Src o r c k y ∧ lo ≤ y)

theorem kernEx_mono (Src : Nat × Lazy S → Prop) (o r lo : Nat) :
    ∀ c c' : Map (Nat × List Nat), CExt c c' → ∀ k y, KernEx Src o r lo c k y → KernEx Src o r lo c' k y :=
  fun _ _ hc _ y h => h.imp_right fun ⟨⟨h1, h2, l, h3⟩, h4⟩ => ⟨⟨h1, h2, l, hc y _ h3⟩, h4⟩

/-- **The source of a walked node** (track O51l; `+kern`'s gate and `+collapse-gate`): `r` itself at the root `o`,
elsewhere a fresh proxy of `r` at `re` (the one new key, with original `r`). -/
theorem srcStep_spec {Src : Nat × Lazy S → Prop} {o r oL src lo : Nat} {g g2 : Comp.Gen Map} (hd : g.drop = false)
    (hSo : oL ≠ o → ∃ e, Src e ∧ e.1 = oL) (hlo : lo ≤ g.re)
    (h : (if oL = o then pure r else proxy r oL : CM Map Nat) g = some (src, g2)) :
    ∃ k2 c2, g2 = { g with re := k2, cond := c2 } ∧ g.re ≤ k2 ∧ KernEx Src o r lo c2 oL src ∧
      ∀ y, HoonMap.get c2 y ≠ HoonMap.get g.cond y →
        y = src ∧ g.re ≤ y ∧ y < k2 ∧ ∃ l, HoonMap.get c2 y = some (r, l) := by
  by_cases e : oL = o
  · rw [if_pos e] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨g.re, g.cond, rfl, Nat.le_refl _, Or.inl ⟨e, rfl⟩, fun y hy => absurd rfl hy⟩
  · rw [if_neg e] at h
    simp only [proxy] at h
    split at h
    · rename_i hdd; simp [hd] at hdd
    obtain ⟨tag, -, e3⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e3
    obtain ⟨hsk, rfl⟩ := e3
    subst src
    refine ⟨g.re + 1, HoonMap.put g.cond g.re (r, tag), rfl, Nat.le_succ _,
      Or.inr ⟨⟨e, hSo e, tag, by rw [HoonMap.get_put, if_pos rfl]⟩, hlo⟩, fun y hy => ?_⟩
    rw [HoonMap.get_put] at hy ⊢
    by_cases ey : y = g.re
    · subst ey; exact ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _, tag, by rw [if_pos rfl]⟩
    · rw [if_neg ey] at hy; exact absurd rfl hy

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
      liftS (addOps oLaz ops)) Src (KernEx Src o r lo) lo := by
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
      KernEx Src o r lo c2 oL src ∧ ∀ y, HoonMap.get c2 y ≠ HoonMap.get s.g.cond y →
        y = src ∧ k ≤ y ∧ y < k2 ∧ ∃ l, HoonMap.get c2 y = some (r, l) := by
    have h3c : (if oL = o then pure r else proxy r oL : CM Map Nat) { s.g with re := k } = some (src, s2.g) ∧
        s2.soft = s.soft := by
      by_cases e : oL = o
      · rw [if_pos e] at h3 ⊢; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h3); exact ⟨rfl, rfl⟩
      · rw [if_neg e] at h3 ⊢; obtain ⟨g2, h3', rfl⟩ := liftS_some h3; exact ⟨h3', rfl⟩
    obtain ⟨k2, c2, e2, hk2, hE2, hc2⟩ := srcStep_spec (Src := Src) (lo := lo) (g := { s.g with re := k }) hd (fun _ => ⟨(oL, l), hSo, rfl⟩)
      (Nat.le_trans hlo le1) h3c.1
    have hsf := h3c.2
    obtain ⟨g2, sf2⟩ := s2
    simp only at e2 hsf
    subst e2; subst hsf
    exact ⟨k2, c2, rfl, hk2, hE2, hc2⟩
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
    (kernEx_mono _ _ _ _) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ s5 e4 hd3 (fun e he => he) (Nat.le_refl _)
    (fun y v h => Nat.lt_succ_of_lt (hcl y v h))
  -- `r` itself: the new tree at `o`
  have Ma : WalkR (fun e => e ∈ (o, laz) :: entries laz) [] [(o, ofSure ⟨Need.this s.g.re, HoonSet.empty⟩)]
      (fun _ => []) noAsk s.g { s.g with re := s.g.re + 1 }
      (KernEx (fun e => e ∈ (o, laz) :: entries laz) o s.g.re (s.g.re + 1) s5.g.cond) :=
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
    fun k y _ h => h.imp (fun ⟨hk, hy⟩ =>
      ⟨(o, ofSure ⟨Need.this s.g.re, HoonSet.empty⟩), List.mem_singleton_self _, hk.symm, hy⟩) And.left
  have A := ((ReqGrow.refl (fun _ => []) s.soft).seq A0).mono
    (E' := KernPx (fun e => e ∈ (o, laz) :: entries laz) o s.g.re s5.g.cond)
    fun k c p hc _ h => h.elim (fun ⟨hk, _⟩ => by rw [hk, hso] at hc; cases hc) fun h => Or.inr h.1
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

/-! ## The spec of `+kerf` (track M11) -/

/-- **`+kern`'s register is the old `re`, and every key of `cond` it changes holds a proxy of it** (track M11), at
any soft map: the gate's `+proxy` is the one step that writes `cond`. -/
theorem kernS_cnd {o r : Nat} {laz : Lazy S} {s s' : GenSf Map} (e : kernS o laz s = some (r, s')) :
    r = s.g.re ∧
      ∀ y, HoonMap.get s'.g.cond y ≠ HoonMap.get s.g.cond y → ∃ tag, HoonMap.get s'.g.cond y = some (r, tag) := by
  let I : GenSf Map → Prop := fun t => ∀ y, HoonMap.get t.g.cond y ≠ HoonMap.get s.g.cond y →
    ∃ tag, HoonMap.get t.g.cond y = some (s.g.re, tag)
  have hl : ∀ {α : Type} {m : CM Map α}, (∀ g x g', m g = some (x, g') → g'.cond = g.cond) → KCS I (liftS m) :=
    fun hm => ⟨fun t x t' et hI y hy => by
      obtain ⟨g', em, rfl⟩ := liftS_some et
      have hc : g'.cond = t.g.cond := hm _ _ _ em
      simp only [hc] at hy ⊢; exact hI y hy⟩
  unfold kernS at e
  obtain ⟨r0, s3, e3, e2⟩ := cms_bind_some e
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  rw [re_apply] at e3'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3')
  obtain ⟨ss, s4, hg, e2⟩ := cms_bind_some e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  have I0 : I ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ := fun y hy => absurd rfl hy
  split at e2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2); exact ⟨rfl, I0⟩
  obtain ⟨u, s5, e4, e2⟩ := cms_bind_some e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  refine ⟨rfl, (kcsN_walkLazyS (I := I) (Q := fun _ _ => True) (fun oL sur _ => ?_) o laz
    ⟨trivial, fun _ _ => trivial⟩).keep _ _ _ e4 I0⟩
  refine KCS.bind' (hl fun g x g' h => by obtain ⟨k, rfl⟩ := (sureRequireLook_spec h).gen; rfl) fun ned =>
    KCS.ite' _ (KCS.pure' _) (KCS.bind' (KCS.ite' _ (KCS.pure' _) ⟨fun t x t' et hI y hy => ?_⟩) fun src =>
      KCS.withSoft' fun sf => KCS.ite' _ ⟨fun t x t' et hI => ?_⟩
        (KCS.bind' (hl fun g x g' h => by obtain ⟨A, -, hg, -⟩ := kernLoop_w _ _ _ _ _ _ h; rw [hg])
          fun ops => hl fun g x g' h => ?_))
  · obtain ⟨g', em, rfl⟩ := liftS_some et
    simp only [proxy] at em
    split at em
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj em); exact hI y hy
    · obtain ⟨tag, -, he⟩ := Option.map_eq_some_iff.mp em
      obtain ⟨-, rfl⟩ := Prod.mk.inj he
      by_cases hp : y = t.g.re
      · subst hp; exact ⟨tag, by simp [HoonMap.get_put]⟩
      · simp only [HoonMap.get_put, hp, if_false] at hy ⊢; exact hI y hy
  · unfold softAsk at et
    split at et
    · cases et; exact hI
    · obtain ⟨c, -, hc⟩ := Option.map_eq_some_iff.mp et
      cases hc; exact hI
  · unfold addOps at h
    split at h
    · cases h; rfl
    · obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.mp h
      cases hb; rfl

/-- **The spec of `+kerf`** (track M11; family-free: a relation of the state before, the goal, the answer `(o, r)`
and the state after).  The fresh label `o = bo` gets the hop to the goal's jump (`hop`: the state `g.emitted`); `r`
is the fresh register `re`; from the hop's state the run makes no label and keeps every block's parameters and end
(`quiet`), keeps the soft entries but their `req` (`bare`), and every key of `cond` it changes holds a proxy of `r`
(`cnd`).  At a state with no `drop`, every key of `cond` below `re`, the goal's registers below `re` and no soft
entry at `o` (`walk`): the run is a walk of ops in front (`WalkR`) from the goal's tree at `o` to the tree `%this r`
at `o`, whose exempt reads are the proxies of `r` at the other walked labels (`KernPx`), each a key of the final
`cond` other than itself and below the final `re`; the soft map grows by asks (`ReqGrow`). -/
structure KerfSpec (nex : NextL S) (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) : Prop where
  lab : x.1 = s.g.bo
  reg : x.2 = s.g.re
  hop : (emit ⟨[], [], Termin.hop nex.th⟩ : CM Map Nat) s.g = some (x.1, s.g.emitted ⟨[], [], Termin.hop nex.th⟩)
  quiet : Comp.Quiet (s.g.emitted ⟨[], [], Termin.hop nex.th⟩) s'.g
  bare : ∀ k, (HoonMap.get s'.soft k).map softBare = (HoonMap.get s.soft k).map softBare
  cnd : ∀ y, HoonMap.get s'.g.cond y ≠ HoonMap.get s.g.cond y → ∃ tag, HoonMap.get s'.g.cond y = some (x.2, tag)
  walk : ∀ [MapKeys Map], s.g.drop = false → CondLt s.g →
    (∀ e ∈ (s.g.bo, nex.laz) :: entries nex.laz, ∀ y, NMem e.2.sure.ned y → y < s.g.re) →
    HoonMap.get s.soft s.g.bo = Option.none →
    ∃ P X, WalkR (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) ((x.1, nex.laz) :: entries nex.laz)
      [(x.1, ofSure ⟨Need.this x.2, HoonSet.empty⟩)] P X (s.g.emitted ⟨[], [], Termin.hop nex.th⟩) s'.g
      (KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond) ∧
    ReqGrow X P s.soft s'.soft (KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond) ∧
    ∀ k z, KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond k z →
      unproxy s'.g.cond z ≠ z ∧ z < s'.g.re

/-- **`+kerf` meets its spec** (track M11). -/
theorem kerf_spec {nex : NextL S} {s s' : GenSf Map} {x : Nat × Nat} (e : kerfS nex s = some (x, s')) :
    KerfSpec nex s x s' := by
  unfold kerfS at e
  obtain ⟨o1, s1, e1', e⟩ := cms_bind_some e
  obtain ⟨g1, e1, rfl⟩ := liftS_some e1'
  obtain ⟨r1, s2, e2, e⟩ := cms_bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  rw [emit_apply] at e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  obtain ⟨hr, hc⟩ := kernS_cnd e2
  refine ⟨rfl, hr, emit_apply _ _, (qs_kernS _ _).q _ _ _ e2,
    softAs_step (s := ⟨s.g.emitted _, s.soft⟩) (fun M0 => Compiler.kcs_kernS (keptAsk_softAs M0) _ _) e2, hc,
    fun hd hcl hlt hso => ?_⟩
  obtain ⟨-, P, X, M, A, hEp⟩ := kern_walkR (s := ⟨s.g.emitted _, s.soft⟩) e2 hd hcl hlt hso
  exact ⟨P, X, M, A, hEp⟩

/-- The trees of the top `%next laz (jmp0 o)` with riders `R`: the tree at `o`, then the riders' (track M11). -/
theorem tw_nextTop {Γ : Type} (laz : Lazy S) (o : Nat) (R : List (Lazy S)) (γ : Γ) (z q : Nat) :
    TW (elEs ((CGoalL.next laz (jmp0 o), R, γ) : GEl S Γ)) z q ↔ TW ((o, laz) :: entries laz) z q ∨ TW (fEs R o) z q := by
  rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
  simp only [treeEs]
  exact Iff.rfl

/-- `tw_nextTop` at the sure tree `%this r` (track M11). -/
theorem tw_nextTopS {Γ : Type} (r o : Nat) (R : List (Lazy S)) (γ : Γ) (z q : Nat) :
    TW (elEs ((CGoalL.next (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o), R, γ) : GEl S Γ)) z q ↔
      TW [(o, (ofSure ⟨Need.this r, HoonSet.empty⟩ : Lazy S))] z q ∨ TW (fEs R o) z q := by
  rw [tw_nextTop, entries_ofSure]

/-- **`hkerf` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51k):
`+kerf` is `dfG_hop` to the fresh `o`, then `+kern` at `o`; `dfGS_hopWalk` over the spec's hop and walk (track M11:
`kerf_spec`).  ONE premise `hC`: `CandC` at `KernPx` (KIND: run fact; EXECUTED as
`candL`, track O51j, 646 of 646 walked calls).  Track DF2: no `hent`, and no entry in the conclusion. -/
theorem dfGS_kerf [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (e : kerfS nex s = some (x, s'))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s)
    (hC : CandC ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s'.g s'.soft
      (KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond)) :
    DFG ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' := by
  have K := kerf_spec e
  obtain ⟨P, X, M, A, hEp⟩ := K.walk St.drop (condLt_of D.toDFSt St) (lazRegs_lt (laz := nex.laz) (th := nex.th) St _)
    (by cases hc : HoonMap.get s.soft s.g.bo with
      | none => rfl
      | some c => exact absurd (St.soft _ c hc).1 (Nat.lt_irrefl _))
  exact dfGS_hopWalk nex R R γ Gs hn s K.hop M A (tw_nextTop _ _ _ _) (tw_nextTopS _ _ _ _)
    (fun e he => by rw [List.mem_singleton.mp he]; show x.1 < s.g.bo + 1; rw [K.lab]; exact Nat.lt_succ_self _)
    D St hEp hC

/-- **`hlazyShut` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51k): a small rider stays; a big
one is `+kern` at the goal's target `o` (`kern_walkR`; `o` is a target, so no soft key, `DFSt.ent`), the
rider's tree replaced by `(o, %this r)`: `dfGS_merge`.  ONE premise `hC`: `CandC` at `KernPx` for the run of
`+kern` (KIND: run fact; EXECUTED as `candL`, track O51j, the 158 walked `+lazy-shut` calls among 646).
Track DF2: the new top has the fresh register `r` at its target `o`, which is no fresh label; if the old top has a
register, the old `DFApart` gives the new one (`DFApart.topGain`); if it has none (a big rider all of whose needs are
`%none`: `+lazy-big` counts nodes), the lemma cannot know that no unmarked target of the rest is or reaches `o`:
premise `hfr` (KIND: run fact; implied by `DFApart` after the step, EXECUTED as clause `B` of `track-df2/mk3.py`). -/
theorem dfGS_lazyShut [MapKeys Map] {Γ : Type} [GMark Γ] (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map) (e : lazyShutS o laz s = some (x, s'))
    (D : DFG ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s)
    (St : DFSide ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s)
    (hC : ∀ r, kernS o laz s = some (r, s') →
      CandC ((CGoalL.next l0 (jmp0 o), ofSure ⟨Need.this r, HoonSet.empty⟩ :: R, γ) :: Gs) s'.g s'.soft
        (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond))
    (hfr : (¬ ∃ x q, TW (elEs ((CGoalL.next l0 (jmp0 o), laz :: R, γ) : GEl S Γ)) x q) →
      ∀ a ∈ Gs, UnM a → ∀ t ∈ gTgts a.1, ¬ RFrom s.g.blocks t o) :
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
    (hC r e1) D.mk0
    (D.apart.topGain (fun _ => D.top _ rfl) (fun _ h => h) fun hreg a ha hua t hta x hx => by
      rw [List.mem_singleton.mp hx]; exact hfr hreg a ha hua t hta)

/-! ## `+collapse-lazy-atom` (tracks O51l, M47) -/

/-- **The walk of `+collapse-lazy-atom` is a walk with no cover** (track M47, read off the records of
`collapseLS_spec`): in front of a walked block the ops of its calls that do not ask, which read first `r` at the
root `o` and a fresh proxy of `r` elsewhere (`KernEx`), and define registers of the block's entries or fresh ones;
at a soft key the asked pairs `[src ned]`, whose source is such a proxy; the proxies are the new keys. -/
theorem colWalkS_walkR {r o : Nat} {lok : S} {laz : Lazy S} {g1 : Comp.Gen Map} {sf : Map SoftCall}
    {s' : GenSf Map} {vs : List (ColV S)} (W : ColWalkS r o ⟨g1, sf⟩ s' vs)
    (hvs : vs.map (fun v => (v.o, v.s)) = visits o (mk ⟨Need.this r, lok⟩ laz.fork laz.bond))
    (hr : r < g1.re) (hS : ∀ e ∈ entries laz, ∀ y, NMem e.2.sure.ned y → y < g1.re) (hcl : CondLt g1)
    (hso : HoonMap.get sf o = Option.none) :
    ∃ P X, WalkR (fun e => e ∈ entries laz) [] [] P X g1 s'.g (KernEx (fun e => e ∈ entries laz) o r g1.re s'.g.cond) ∧
      ReqGrow X P sf s'.soft (KernEx (fun e => e ∈ entries laz) o r g1.re s'.g.cond) := by
  obtain ⟨v0, vs', rfl, h0o, h0s, -, -, hent⟩ := colRecs hvs
  have R : g1.re ≤ s'.g.re ∧ ∀ v ∈ v0 :: vs', g1.re ≤ v.lo ∧ v.lo ≤ v.mid ∧ v.mid ≤ v.hi ∧ v.hi ≤ s'.g.re :=
    W.chain.vrng W.vis
  -- a register of a call's need: `r` at the root, an entry's at the call's block, or fresh in the call's range
  have hn : ∀ v ∈ v0 :: vs', ∀ y, NMem v.ned y →
      (v = v0 ∧ y = r) ∨ (∃ e ∈ entries laz, e.1 = v.o ∧ NMem e.2.sure.ned y) ∨ (v.lo ≤ y ∧ y < v.mid) := by
    intro v hv y hy
    rcases ((W.vis v hv).sureOK ({ g1 with re := v.lo } : Comp.Gen Map) rfl).mem y hy with h | h
    · rcases List.mem_cons.mp hv with rfl | hv
      · rw [h0s] at h; exact Or.inl ⟨rfl, h⟩
      · obtain ⟨e, he, h1, h2⟩ := hent v hv
        exact Or.inr (Or.inl ⟨e, he, h1.symm, h2 ▸ h⟩)
    · exact Or.inr (Or.inr h)
  -- a proxy is no register of a call's need
  have hpx : ∀ v ∈ v0 :: vs', v.hi = v.mid + 1 → ∀ w ∈ v0 :: vs', ∀ y, NMem w.ned y → y ≠ v.mid := by
    intro v hv hh w hw y hy e; subst e
    have Rv := R.2 v hv; have Rw := R.2 w hw
    rcases hn w hw _ hy with ⟨-, h⟩ | ⟨e, he, -, h⟩ | h
    · omega
    · have := hS e he _ h; omega
    · rcases W.chain.apart (fun u hu => Nat.le_trans (R.2 u hu).2.1 (R.2 u hu).2.2.1) v hv w hw with rfl | h' | h' <;>
        omega
  -- away from the root a call that puts ops reads a fresh proxy of `r` at an entry's block
  have hpr : ∀ v ∈ v0 :: vs', v.o ≠ o → colPut r v.ned = true →
      KernEx (fun e => e ∈ entries laz) o r g1.re s'.g.cond v.o v.src := by
    intro v hv ho hp
    obtain ⟨e1, -, tag, -, h6⟩ := (W.vis v hv).proxied ho hp
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact absurd h0o ho
    obtain ⟨e, he, h1, -⟩ := hent v hv'
    have := R.2 v hv
    exact Or.inr ⟨⟨ho, ⟨e, he, h1.symm⟩, tag, by rw [e1]; exact h6⟩, by omega⟩
  have hdef : ∀ k d, d ∈ defsOf (colOpsAt r k ((v0 :: vs').filter fun v =>
      !colAsk (⟨g1, sf⟩ : GenSf Map).isSoft v.o v.ned)) →
      ∃ w ∈ v0 :: vs', w.o = k ∧ colPut r w.ned = true ∧ NMem w.ned d ∧ (d = w.src → w.ned = Need.this d) := by
    intro k d hd
    obtain ⟨op, hop, ed⟩ := mem_defsOf.mp hd
    obtain ⟨w, hw, hwk, hpw⟩ := colOpsAt_mem hop
    exact ⟨w, (List.mem_filter.mp hw).1, hwk, defsOf_colOps.mp (mem_defsOf.mpr ⟨op, hpw, ed⟩)⟩
  have hroot : ∀ v : ColV S, colAsk (⟨g1, sf⟩ : GenSf Map).isSoft v.o v.ned = true → v.o ≠ o := fun v ha e => by
    simp [colAsk, GenSf.isSoft, e, hso] at ha
  refine ⟨_, _, ⟨R.1, fun y hy => ?_, W.bo, W.drop, W.blocks, fun k d hd => ?_, fun k y hy => ?_,
    fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil, fun k p y hp hy => ?_⟩,
    ⟨W.soft, fun k p hp => ?_, fun k c p hc hp => ?_⟩⟩
  · -- a new key is a proxy
    rcases W.cond y with e | ⟨v, hv, h1, h2, rfl⟩
    · exact absurd e hy
    obtain ⟨-, hh, tag, -, h6⟩ := (W.vis v hv).proxied h1 h2
    have Rv := R.2 v hv
    refine ⟨by omega, by omega, hcl.none (by omega), fun w l hw => ?_, fun e he hn' => ?_, fun k hk => ?_,
      fun e he => absurd he List.not_mem_nil, fun k p hp hn' => ?_⟩
    · rw [h6] at hw; cases hw; omega
    · have := hS e he _ hn'; omega
    · obtain ⟨w, hw, -, -, hn', -⟩ := hdef k _ hk
      exact hpx v hv hh w hw _ hn' rfl
    · obtain ⟨w, hw, -, -, rfl⟩ := colReq_mem hp
      exact hpx v hv hh w hw _ hn' rfl
  · -- what the ops define: an entry's register or a fresh one, not `r` at the root
    obtain ⟨w, hw, rfl, hp, hn', hs⟩ := hdef k d hd
    rcases hn w hw d hn' with ⟨rfl, rfl⟩ | h | h
    · have e : w.src = d := by
        rcases (W.vis _ hw).src with ⟨e, -⟩ | ⟨h1, -⟩
        · exact e
        · exact absurd h0o h1
      rw [hs e.symm] at hp; simp [colPut] at hp
    · exact Or.inl h
    · have := R.2 w hw; exact Or.inr ⟨by omega, by omega⟩
  · -- what they read first: `r` at the root, a proxy elsewhere
    obtain ⟨w, hw, rfl, hp, rfl⟩ := colOpsAt_reads hy
    replace hw := (List.mem_filter.mp hw).1
    by_cases ho : w.o = o
    · rcases (W.vis w hw).src with ⟨e, -⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inl ⟨ho, e⟩)
      · exact absurd ho h1
    · exact Or.inr (hpr w hw ho hp)
  · -- what they ask: an entry's register or a fresh one
    obtain ⟨w, hw, rfl, ha, rfl⟩ := colReq_mem hp
    rcases hn w hw y hy with ⟨rfl, -⟩ | h | h
    · exact absurd h0o (hroot _ ha)
    · exact Or.inl h
    · have := R.2 w hw; exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨w, -, rfl, ha, -⟩ := colReq_mem hp
    simp only [colAsk, GenSf.isSoft, Bool.and_eq_true] at ha; exact ha.1
  · obtain ⟨w, hw, rfl, ha, rfl⟩ := colReq_mem hp
    exact Or.inr (hpr w hw (hroot w ha) (colAsk_put ha))

theorem entries_mk (l : Lazy S) (sr : Sure S) : entries (mk sr l.fork l.bond) = entries l := by cases l; rfl

/-- **`hcollapse` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51l): the stack is kept.  The register
`r` is a register of the goal's root need (killed at the target) or fresh; the block is the target or a fresh bomb
block (`ColHead.spec`).  The walk (`colWalkS_walkR`, from the records of `collapseLS_spec`; no cover) puts in front
of walked blocks ops that read first `r` at the root and fresh proxies of `r` elsewhere, and define tree registers
or fresh ones; at the bomb block they are a new block's.  `dfG_neutral` over the same stack: a read of `r` at the
target is killed there or (`r` fresh) an orphan's (`OrphA`), every proxy read is exempt under `CandC`
(`CandC.mono`); `dfSide_walk` with the bomb block new.  ONE premise `hC`: `CandC` at `KernPx` of the walked labels
(KIND: run fact; EXECUTED as O51j's `candL`, the 145 walked `+collapse-lazy-atom` calls among 646, in the stronger
form without the orphan exception).  Track DF6: `hC` is asked only when `r` is a register of the root need (a fresh
`r` is an orphan and so is every proxy of it: `CandC` holds with no exempt read asked); the bundle gives it from the
reach clause (`candC_collapse`, `Ska/DFEndReachStep.lean`). -/
theorem dfGS_collapse [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Option (Nat × Nat)) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : collapseLazyAtomLS nex s = some (x, s'))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s)
    (hC : ∀ r o, x = some (r, o) → NMem nex.laz.sure.ned r → CandC ((nex.goal, R, γ) :: Gs) s'.g s'.soft
      (KernPx (fun e => e ∈ entries nex.laz) o r s'.g.cond)) :
    DFG ((nex.goal, R, γ) :: Gs) s' ∧ DFSide ((nex.goal, R, γ) :: Gs) s' := by
  obtain ⟨-, ⟨-, -, rfl⟩ | ⟨-, ned0, k0, r, o, g1, rfl, e0', HH, -, hW⟩⟩ := collapseLS_spec e
  · exact ⟨D, St⟩
  have L0 := sureRequireLook_spec e0'
  obtain ⟨hrm, hle1, hcase⟩ := HH.spec (show ({ s.g with re := k0 } : Comp.Gen Map).drop = false from St.drop)
  have hk01 : s.g.re ≤ g1.re := Nat.le_trans L0.le hle1
  have hgc : g1.cond = s.g.cond := by rcases hcase with ⟨-, k1, rfl⟩ | ⟨-, k1, rfl⟩ <;> rfl
  have hd1 : g1.drop = false := by rcases hcase with ⟨-, k1, rfl⟩ | ⟨-, k1, rfl⟩ <;> exact St.drop
  obtain ⟨vs, hvs, W⟩ := hW hd1
  -- the stack, its trees, and the state facts
  have hcl0 : CondLt s.g := condLt_of D.toDFSt St
  have hcl1 : CondLt g1 := fun y v hv => by rw [hgc] at hv; exact Nat.lt_of_lt_of_le (hcl0 y v hv) hk01
  have hSlt : ∀ e, e ∈ entries nex.laz → ∀ y, NMem e.2.sure.ned y → y < s.g.re := fun e he y hy =>
    lazRegs_lt (laz := nex.laz) (th := nex.th) St nex.th.there e (List.mem_cons_of_mem _ he) y hy
  have hSV : ∀ e ∈ (nex.th.there, nex.laz) :: entries nex.laz, ∀ y, NMem e.2.sure.ned y →
      y ∈ elsV ((nex.goal, R, γ) :: Gs) e.1 := fun e he y hy => by
    rw [mem_elsV_cons]; left
    show TW (elEs ((CGoalL.next nex.laz nex.th, R, γ) : GEl S Γ)) e.1 y
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append]
    exact Or.inl ⟨e, he, rfl, (mem_flatten _ _).mpr hy⟩
  have hrc : NMem nex.laz.sure.ned r ∨ (s.g.re ≤ r ∧ r < g1.re) := by
    rcases hrm with h | h
    · rcases L0.mem r h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 hle1⟩
    · exact Or.inr ⟨Nat.le_trans L0.le h.1, h.2⟩
  have hr1 : r < g1.re := by
    rcases hrc with h | h
    · exact Nat.lt_of_lt_of_le (lazRegs_lt (laz := nex.laz) (th := nex.th) St nex.th.there _
        List.mem_cons_self r h) hk01
    · exact h.2
  have hso : HoonMap.get s.soft o = Option.none := by
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact D.ent _ List.mem_cons_self _ (by simp [NextL.goal, gTgts])
    · show HoonMap.get s.soft s.g.bo = Option.none
      cases hc : HoonMap.get s.soft s.g.bo with
      | none => rfl
      | some c => exact absurd (St.soft _ c hc).1 (Nat.lt_irrefl _)
  have hbl : ∀ k, k < s.g.bo → HoonMap.get g1.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rcases hcase with ⟨-, k1, rfl⟩ | ⟨-, k1, rfl⟩
    · rfl
    · exact get_put_ne (Nat.ne_of_lt hk)
  have hnewb : ∀ k b, s.g.bo ≤ k → HoonMap.get g1.blocks k = some b →
      k = s.g.bo ∧ b = ⟨[], [], Termin.bom Option.none⟩ ∧ o = s.g.bo ∧ g1.bo = s.g.bo + 1 := fun k b hk hb => by
    rcases hcase with ⟨-, k1, rfl⟩ | ⟨ho, k1, rfl⟩
    · exact absurd (St.lab k b hb) (Nat.not_lt.mpr hk)
    · rcases get_put_cases hb with ⟨rfl, rfl⟩ | ⟨-, hb1⟩
      · exact ⟨rfl, rfl, ho, rfl⟩
      · exact absurd (St.lab k b hb1) (Nat.not_lt.mpr hk)
  have hbo1 : s.g.bo ≤ g1.bo := by rcases hcase with ⟨-, k1, rfl⟩ | ⟨-, k1, rfl⟩ <;> simp
  -- the walk: the root (`coll_node`), then the forks and the bonds (`nodeW1_coll`)
  have hS1 : ∀ e, e ∈ entries nex.laz → ∀ y, NMem e.2.sure.ned y → y < g1.re := fun e he y hy =>
    Nat.lt_of_lt_of_le (hSlt e he y hy) hk01
  obtain ⟨P, X, M, A⟩ := colWalkS_walkR W hvs hr1 hS1 hcl1 hso
  have hkeep : ∀ y, y < g1.re → HoonMap.get s'.g.cond y = HoonMap.get s.g.cond y := fun y hy =>
    hgc ▸ Classical.byContradiction fun ne => absurd (M.cond y ne).1 (Nat.not_le.mpr hy)
  have hdefk : ∀ k d, d ∈ defsOf (P k) → HoonMap.get s'.g.cond d = HoonMap.get s.g.cond d := fun k d hd =>
    hgc ▸ Classical.byContradiction fun ne => (M.cond d ne).2.2.2.2.2.1 k hd
  have hwr : ∀ k d, d ∈ defsOf (P k) → (d ∈ elsV ((nex.goal, R, γ) :: Gs) k ∧ d < s.g.re ∧
      unproxy s'.g.cond d = d) ∨ (g1.re ≤ d ∧ d < s'.g.re ∧ HoonMap.get s'.g.cond d = Option.none) := fun k d hd => by
    rcases M.wr k d hd with ⟨e, he, he1, hn⟩ | ⟨h1, h2⟩
    · have hl := hSlt e he d hn
      have hm : d ∈ elsV ((nex.goal, R, γ) :: Gs) k := he1 ▸ hSV e (List.mem_cons_of_mem _ he) d hn
      exact Or.inl ⟨hm, hl, by rw [unproxy_of_get (hdefk k d hd)]; exact D.unp d (Or.inr ⟨k, Or.inl hm⟩)⟩
    · exact Or.inr ⟨h1, h2, by rw [hdefk k d hd]; exact hcl0.none (by omega)⟩
  -- the bomb block, if any, is the only new one
  have hnew3 : ∀ k b, s.g.bo ≤ k → HoonMap.get s'.g.blocks k = some b →
      k = s.g.bo ∧ b = pre (P k) ⟨[], [], Termin.bom Option.none⟩ ∧ o = s.g.bo ∧ s'.g.bo = s.g.bo + 1 := fun k b hk hb => by
    rw [M.prep k] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl, rfl, ho, hb1⟩ := hnewb k b0 hk hb0
    exact ⟨rfl, rfl, ho, by rw [M.bo, hb1]⟩
  have hnodef : ∀ k d, s.g.bo ≤ k → d ∈ defsOf (P k) → g1.re ≤ d ∧ d < s'.g.re ∧ HoonMap.get s'.g.cond d = Option.none :=
    fun k d hk hd => by
      rcases M.wr k d hd with ⟨e, he, he1, -⟩ | ⟨h1, h2⟩
      · exact absurd (he1 ▸ hL.2 e he) (Nat.not_lt.mpr hk)
      · exact ⟨h1, h2, by rw [hdefk k d hd]; exact hcl0.none (by omega)⟩
  -- an orphan `r`: fresh, never defined, of no tree, of no req need
  have hOr : s.g.re ≤ r → OrphA ((nex.goal, R, γ) :: Gs) s'.g s'.soft r := fun hr0 => by
    have hu : unproxy s'.g.cond r = r := unproxy_none (by rw [hkeep r hr1]; exact hcl0.none hr0)
    unfold OrphA; rw [hu]
    refine ⟨Nat.lt_of_lt_of_le hr1 M.le, fun hd => ?_, fun x0 => ⟨fun hm => ?_, fun hm => ?_⟩⟩
    · obtain ⟨y0, hy0, hd0⟩ := defd_unpM_back hd
      obtain ⟨x1, b1, hb1, hm1⟩ := defd_iff.mp hd0
      by_cases hx1 : x1 < s.g.bo
      · rw [M.prep x1, hbl x1 hx1] at hb1
        obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
        rcases mem_blockDefs_pre.mp hm1 with hm | hm
        · have hlt : y0 < s.g.re := St.ment x1 b0 y0 hb0 (Or.inr (mem_blockDefs_post.mpr (Or.inl hm)))
          have e1 : unproxy s'.g.cond y0 = unproxy s.g.cond y0 := unproxy_of_get (hkeep y0 (by omega))
          have h2 := D.defLt _ (defd_unpM_of (defd_iff.mpr ⟨x1, b0, hb0, hm⟩))
          omega
        · rcases hwr x1 y0 hm with ⟨-, h1, h2⟩ | ⟨h1, -, h3⟩
          · omega
          · rw [unproxy_none h3] at hy0; omega
      · obtain ⟨-, rfl, -, -⟩ := hnew3 x1 b1 (Nat.not_lt.mp hx1) hb1
        rcases mem_blockDefs_pre.mp hm1 with hm | hm
        · simp [blockDefs, defsOf] at hm
        · obtain ⟨h1, -, h3⟩ := hnodef x1 y0 (Nat.not_lt.mp hx1) hm
          rw [unproxy_none h3] at hy0; omega
    · exact absurd (St.vlt x0 r (Or.inr hm)) (by omega)
    · rcases softV_grow A hm with hm | ⟨k, c, -, -, p, hp, hy⟩
      · exact absurd (St.vlt x0 r (Or.inl hm)) (by omega)
      · rcases M.ask k p r hp hy with ⟨e, he, -, hn⟩ | h
        · have := hSlt e he r hn; omega
        · omega
  -- the step at `dfG_neutral`: ops in front below the old `bo`, the bomb block new
  obtain ⟨F, hF⟩ : ∃ F : Nat → List Pole, ∀ k, F k = if k < s.g.bo then P k else [] := ⟨_, fun _ => rfl⟩
  have hFk : ∀ k, k < s.g.bo → F k = P k := fun k hk => by rw [hF, if_pos hk]
  have hFn : ∀ k, ¬ k < s.g.bo → F k = [] := fun k hk => by rw [hF, if_neg hk]
  have hbody : ∀ k, k < s.g.bo → HoonMap.get s'.g.blocks k = (HoonMap.get s.g.blocks k).map (pre (F k)) :=
    fun k hk => by rw [M.prep k, hbl k hk, hFk k hk]
  have hrdP : ∀ k z, OpsRF (P k) z → (k = o ∧ z = r) ∨ (z < s'.g.re ∧ g1.re ≤ z ∧
      ∃ l, HoonMap.get s'.g.cond z = some (r, l) ∧ KernPx (fun e => e ∈ entries nex.laz) o r s'.g.cond k z) :=
    fun k z hz => by
      rcases M.rd k z hz with ⟨_, he, -⟩ | h | ⟨hp, hz1⟩
      · exact absurd he List.not_mem_nil
      · exact Or.inl h
      · obtain ⟨-, -, l, hl⟩ := id hp
        exact Or.inr ⟨(M.condLt hcl1) z _ hl, hz1, l, hl, hp⟩
  let E : Nat → Nat → Prop := fun k z =>
    (KernPx (fun e => e ∈ entries nex.laz) o r s'.g.cond k z ∧ g1.re ≤ z) ∨ (z = r ∧ OrphA ((nex.goal, R, γ) :: Gs) s'.g s'.soft r)
  have N : DFNeu (elsV ((nex.goal, R, γ) :: Gs)) (elsV ((nex.goal, R, γ) :: Gs))
      (fun t => ∃ e ∈ (nex.goal, R, γ) :: Gs, t ∈ gTgts e.1) F s.g s'.g E := {
    bo := by rw [M.bo]; exact hbo1
    re := Nat.le_trans hk01 M.le
    body := hbody
    newDef := fun k b hk hb d hd => by
      obtain ⟨rfl, rfl, -, -⟩ := hnew3 k b hk hb
      rcases mem_blockDefs_pre.mp hd with hd | hd
      · simp [blockDefs, defsOf] at hd
      · obtain ⟨h1, h2, h3⟩ := hnodef _ d hk hd
        exact ⟨by omega, h2, h3⟩
    frontDef := fun k d hd => by
      by_cases hk : k < s.g.bo
      · rw [hFk k hk] at hd
        rcases hwr k d hd with ⟨hm, -, hu⟩ | ⟨h1, h2, h3⟩
        · exact ⟨Or.inr hm, hu⟩
        · exact ⟨Or.inl ⟨by omega, h2⟩, unproxy_none h3⟩
      · rw [hFn k hk] at hd; simp [defsOf] at hd
    key := fun y hy => by
      rw [← hgc] at hy
      obtain ⟨h1, h2, h3, -⟩ := M.cond y hy
      exact ⟨by omega, h2, hgc ▸ h3⟩
    read := fun k z hz => by
      by_cases hk : k < s.g.bo
      · rw [hFk k hk] at hz
        rcases hrdP k z hz with ⟨hko, hzr⟩ | ⟨-, hz1, -, -, hp⟩
        · rcases hrc with hn | ⟨hr0, -⟩
          · -- `r` is the root's register: the target is `o` (no bomb), whose tree kills it
            left
            have ho : o = nex.th.there := by
              rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
              · exact h
              · rw [hko, h] at hk; exact absurd hk (Nat.lt_irrefl _)
            have hm : r ∈ elsV ((nex.goal, R, γ) :: Gs) k := by
              rw [hko, ho]; exact hSV _ List.mem_cons_self r hn
            rw [hzr, unproxy_of_get (hkeep r hr1), D.unp r (Or.inr ⟨k, Or.inl hm⟩)]; exact hm
          · exact Or.inr (Or.inr ⟨hzr, hOr hr0⟩)
        · exact Or.inr (Or.inl ⟨hp, hz1⟩)
      · rw [hFn k hk] at hz; exact hz.elim
    jmp := fun k b hk hb j hj => by
      obtain ⟨rfl, rfl, -, -⟩ := hnew3 k b hk hb
      simp [getJmps, pre] at hj }
  have A' : ReqGrow X F s.soft s'.soft E :=
    ⟨A.grow, A.key, fun k c p hc hp => by
      have hhd : c.head < s.g.bo := by obtain ⟨b0, hb0, -⟩ := St.head k c hc; exact St.lab _ b0 hb0
      rw [hFk _ hhd]
      rcases A.src k c p hc hp with h | ⟨hko, -⟩ | h
      · exact Or.inl h
      · rw [hko, hso] at hc; cases hc
      · exact Or.inr (Or.inl h)⟩
  have hX : ∀ k p y, p ∈ X k → NMem p.2 y → y ∈ elsV ((nex.goal, R, γ) :: Gs) k ∨
      (s.g.re ≤ y ∧ y < s'.g.re ∧ unproxy s'.g.cond y = y) := fun k p y hp hy => by
    rcases M.ask k p y hp hy with ⟨e, he, he1, hn⟩ | ⟨h1, h2⟩
    · exact Or.inl (he1 ▸ hSV e (List.mem_cons_of_mem _ he) y hn)
    · refine Or.inr ⟨by omega, h2, unproxy_none ?_⟩
      rw [show HoonMap.get s'.g.cond y = HoonMap.get g1.cond y from Classical.byContradiction fun ne =>
        (M.cond y ne).2.2.2.2.2.2.2 k p hp hy, hgc]
      exact hcl0.none (by omega)
  have hEp : ∀ k z, E k z → OrphA ((nex.goal, R, γ) :: Gs) s'.g s'.soft z ∨ unproxy s'.g.cond z ≠ z :=
    fun k z h => by
      rcases h with ⟨⟨-, -, l, hz⟩, hz1⟩ | ⟨rfl, h⟩
      · right
        have : unproxy s'.g.cond z = r := by simp [unproxy, hz]
        omega
      · exact Or.inl h
  have hC' : CandC ((nex.goal, R, γ) :: Gs) s'.g s'.soft E := by
    rcases hrc with hn | ⟨hr0, -⟩
    · exact (hC r o rfl hn).mono fun k z h => h.elim (fun h => Or.inl h.1) fun h => Or.inr (h.1 ▸ h.2)
    · -- a fresh `r` is an orphan, and so is every proxy of it: no exempt read is asked
      have hu : unproxy s'.g.cond r = r := unproxy_none (by rw [hkeep r hr1]; exact hcl0.none hr0)
      have hO := hOr hr0
      refine (candC_false _ _ _).mono fun k z h => Or.inr ?_
      rcases h with ⟨⟨-, -, l, hz⟩, -⟩ | ⟨rfl, h⟩
      · have hzr : unproxy s'.g.cond z = r := by simp [unproxy, hz]
        unfold OrphA at hO ⊢
        rw [hzr]; rw [hu] at hO; exact hO
      · exact h
  refine ⟨dfG_neutral D St N A' hX (fun _ => Iff.rfl) (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h) hEp hC'
    (MarkSub.refl _) D.apart, ?_⟩
  refine dfSide_walk St hbody (fun k b hk hb => ?_) (by rw [M.bo]; exact hbo1) (Nat.le_trans hk01 M.le)
    (M.drop.trans hd1) (fun y w l h => ?_) A' (fun k z h => ?_)
    (fun k p y hp hy => (hX k p y hp hy).imp_right fun h => ⟨h.1, h.2.1⟩) (fun _ => Iff.rfl) (fun _ _ h => Or.inl h)
    (fun z q hz => (St.vbo z q (by rw [M.bo] at hz; omega)).2) (fun k z h => ?_)
  · obtain ⟨rfl, rfl, -, hb3⟩ := hnew3 k b hk hb
    refine ⟨by omega, fun j hj => by simp [getJmps, pre] at hj, fun z hz => ?_⟩
    rcases hz with hz | hz
    · rcases blockRF_pre hz with hz | ⟨-, hz⟩
      · rcases hrdP _ z hz with ⟨-, rfl⟩ | ⟨h, -⟩
        · exact Nat.lt_of_lt_of_le hr1 M.le
        · exact h
      · simp [BlockRF, OpsRF, finRegs] at hz
    · rcases mem_blockDefs_pre.mp hz with hz | hz
      · simp [blockDefs, defsOf] at hz
      · exact (hnodef _ z hk hz).2.1
  · by_cases e : HoonMap.get s'.g.cond y = HoonMap.get s.g.cond y
    · exact Or.inl (e ▸ h)
    · rw [← hgc] at e; exact Or.inr ((M.cond y e).2.2.2.1 w l h)
  · rcases h with ⟨⟨-, -, l, hz⟩, -⟩ | ⟨rfl, -⟩
    · exact (M.condLt hcl1) z _ hz
    · exact Nat.lt_of_lt_of_le hr1 M.le
  · by_cases hk : k < s.g.bo
    · rw [hFk k hk] at h
      rcases h with h | h
      · rcases hrdP k z h with ⟨-, rfl⟩ | ⟨h, -⟩
        · exact Nat.lt_of_lt_of_le hr1 M.le
        · exact h
      · rcases hwr k z h with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact Nat.lt_of_lt_of_le h (Nat.le_trans hk01 M.le)
        · exact h
    · rw [hFn k hk] at h; simp [OpsRF, defsOf] at h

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
#check @srcStep_spec
#check @colWalkS_walkR
#check @entries_mk
#check @dfGS_collapse
#print axioms colWalkS_walkR
#print axioms dfGS_collapse

end Raw
end SkaModel
end Formalization
