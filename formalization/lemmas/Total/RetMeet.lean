import lemmas.Total.RetFork
import lemmas.Total.TermHop
import lemmas.Total.LaxOrd
import lemmas.RunS.RunMeetLax

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run`: `+meet`, `+meet-moves`, `+whole-into`, `+meet-lax` return (track TOT, run seven, 2026-12-20)

The walk of `+lerf` (Hoon 4909) meets the need of each lazy block from the need that `+lax-ord` allocated.  This
file says when the three mutually recursive arms return, on the shapes of run six (`LaxOrd.lean`):

* `lookPath_ord`, `sureRequireLook_ord`: the shape of what `+sure-require-look` hands back is `+look-ord` of the
  shape of the need (row `totLerfLook`: 87,933 of 87,933 sub-runs of the recorded sets in each mode, run T22).
* `meetMoves_ret`: `+meet-moves` returns in a block with a tag when the pair of shapes is `+movable`.
* `meet_all`, `meet_ret`, `wholeInto_ret`: `+meet` returns at a lazy block with `PlainOK` (a tag, no parameter,
  a hop, below `bo-gen`) when `MeetO` holds of the two shapes and the registers of `t` are below `re-gen`; the
  frame is `KeepsR`.  One induction on the measure of the definition, shaped like `meet_all` of track RN1.
* `laxPre`: the prelude of `+meet-lax` (three labels, `+copy-tag`, `+fork-need`, `+proxy`, the `%brz` block,
  `+insert-hop`): it returns at a block with `PlainOK`, and the two new blocks have `PlainOK`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap sureLook ordHalves ordRebuild consOrd)
open Lazy

/-! ## The shape of `+sure-require-look` -/

theorem needToOrd_eq_none {n : Need} : needToOrd n = NeedOrd.none ↔ n = Need.none := by
  cases n <;> simp [needToOrd]

theorem needToOrd_consNeed (a b : Need) : needToOrd (consNeed a b) = consOrd (needToOrd a) (needToOrd b) := by
  unfold consNeed consOrd
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h, if_pos ⟨needToOrd_eq_none.2 h.1, needToOrd_eq_none.2 h.2⟩]; rfl
  · rw [if_neg h, if_neg (fun h' => h ⟨needToOrd_eq_none.1 h'.1, needToOrd_eq_none.1 h'.2⟩)]; rfl

theorem needToOrd_wrap (n a b : Need) :
    needToOrd (wrapN (split3 n).1 (consNeed a b)) = ordRebuild (needToOrd n) (needToOrd (consNeed a b)) := by
  unfold consNeed
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h]; cases n <;> rfl
  · rw [if_neg h]; cases n <;> rfl

theorem ordHalves_ord (n : Need) :
    ordHalves (needToOrd n) = (if n.isLax then (NeedOrd.none, NeedOrd.none)
      else (needToOrd (split3 n).2.1, needToOrd (split3 n).2.2)) := by
  cases n <;> rfl

theorem sureLook_step (axe : Nat) (h1 : ¬ axe ≤ 1) (new : NeedOrd) :
    sureLook axe new = ordRebuild new (if cap axe = 2 then consOrd (sureLook (mas axe) (ordHalves new).1)
      (ordHalves new).2 else consOrd (ordHalves new).1 (sureLook (mas axe) (ordHalves new).2)) := by
  rw [sureLook]; rw [dif_neg h1]

/-- **The shape of one look**: `+sure-require-look` at one axis does on the need what the trap of `+look-ord`
does on its shape. -/
theorem lookPath_ord : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    needToOrd n' = sureLook axe (needToOrd n) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' lop' h
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      rw [sureLook]
      simp only [Nat.le_refl, dite_true]
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl
      | this r => cases h; rfl
      | pair p q => cases h; rfl
      | both r p q => cases h; rfl
      | lax g0 r p q => cases h; rfl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      have key : ∀ (n : Need), n.isLax = false → ∀ (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
          lookPath n axe lop g = some ((n', lop'), g') → needToOrd n' = sureLook axe (needToOrd n) := by
        intro n hnl lop g g' n' lop' h
        rw [lookPath_step n hnl axe h1] at h
        rw [sureLook_step axe h1, ordHalves_ord, hnl]
        simp only [Bool.false_eq_true, if_false]
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h ⊢
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          rw [needToOrd_wrap, needToOrd_consNeed, ih (mas axe) hml hm _ lop g g1 x lop1 hx]
        · simp only [hc, if_false] at h ⊢
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          rw [needToOrd_wrap, needToOrd_consNeed, ih (mas axe) hml hm _ lop g g1 x lop1 hx]
      cases n with
      | lax g0 r p q =>
        rw [lookPath.eq_def] at h
        simp only [dif_neg h1] at h
        obtain ⟨w, g1, -, h⟩ := bindC_some h
        rw [key (Need.this w) rfl _ _ _ _ _ h, sureLook_step axe h1, sureLook_step axe h1]
        rfl
      | none => exact key _ rfl lop g g' n' lop' h
      | this r => exact key _ rfl lop g g' n' lop' h
      | pair p q => exact key _ rfl lop g g' n' lop' h
      | both r p q => exact key _ rfl lop g g' n' lop' h

theorem lookFold_ord : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → l.foldlM Comp.lookStep (needToOrd n) = some (needToOrd n')
  | [], n, lop, g, g', n', lop', h => by cases h; rfl
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : Comp.lookStep (needToOrd n) a = some (needToOrd n1) := by
      unfold RunSpec.lookStep at hs
      unfold Comp.lookStep
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        rfl
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          rw [if_neg ha1, if_neg ha0, lookPath_ord a (by omega) n lop g g1 n1 lop1 hs]
    rw [List.foldlM_cons, step]
    exact lookFold_ord l n1 lop1 g1 g' n' lop' h

/-- **The shape of `+sure-require-look`** is `+look-ord` of the shape of the need (row `totLerfLook`). -/
theorem sureRequireLook_ord {sur : Sure LS} {g g' : Gen TM} {nl : Need × List Pole}
    (h : sureRequireLook sur g = some (nl, g')) :
    lookOrd (needToOrd sur.ned) sur.lok = some (needToOrd nl.1) := by
  rw [sureRequireLook_eq] at h
  exact lookFold_ord _ _ _ _ _ nl.1 nl.2 h

/-- `+look-ord` is defined under (LOOK0). -/
theorem lookOrd_some {sur : Sure LS} (h0 : Look0 sur) : ∃ w, lookOrd (needToOrd sur.ned) sur.lok = some w := by
  obtain ⟨nl, g', e, -⟩ := sureRequireLook_ret h0 (⟨0, 0, 0, true, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩ : Gen TM)
  exact ⟨_, sureRequireLook_ord e⟩

/-! ## `+meet-moves` -/

/-- **`+meet-moves` returns** in a block with a tag at a pair of shapes that is `+movable`. -/
theorem meetMoves_ret {o : Nat} : ∀ (t l : Need) (g : Gen TM), Tag g o →
    movable (needToOrd l) (needToOrd t) = true → RetR (meetMoves o l t : CM TM (List Pole)) g := by
  intro t
  induction t with
  | none => intro l g _ _; cases l <;> exact Ret.pure (KeepsR.refl g)
  | both rt th tt _ _ => intro l g _ hm; cases l <;> simp [movable, needToOrd] at hm
  | this rt =>
    intro l g ht hm
    cases l with
    | this rl =>
      simp only [meetMoves]
      exact Ret.bind (proxy_retR ht rl) fun s g1 h1 => Ret.pure h1.1
    | none => simp [movable, needToOrd] at hm
    | pair _ _ => simp [movable, needToOrd] at hm
    | both _ _ _ => simp [movable, needToOrd] at hm
    | lax _ _ _ _ => simp [movable, needToOrd] at hm
  | pair tp tq ihp ihq =>
    intro l g ht hm
    cases l with
    | pair lp lq =>
      simp only [movable, needToOrd, Bool.and_eq_true] at hm
      simp only [meetMoves]
      refine Ret.bind (ihp lp g ht hm.1) fun a g1 k1 => ?_
      exact Ret.bind (ihq lq g1 (ht.keep k1.keep) hm.2) fun b g2 k2 => Ret.pure (k1.trans k2)
    | none => simp [movable, needToOrd] at hm
    | this _ => simp [movable, needToOrd] at hm
    | both _ _ _ => simp [movable, needToOrd] at hm
    | lax _ _ _ _ => simp [movable, needToOrd] at hm
  | lax gt rt th tt ihh iht =>
    intro l g ht hm
    cases l with
    | this rl =>
      simp only [meetMoves]
      exact Ret.bind (proxy_retR ht rl) fun s g1 h1 => Ret.pure h1.1
    | pair lp lq =>
      simp only [movable, needToOrd, Bool.and_eq_true] at hm
      simp only [meetMoves]
      refine Ret.bind (ihh lp g ht hm.1) fun a g1 k1 => ?_
      exact Ret.bind (iht lq g1 (ht.keep k1.keep) hm.2) fun b g2 k2 => Ret.pure (k1.trans k2)
    | lax gl rl lh lt =>
      simp only [movable, needToOrd, Bool.and_eq_true] at hm
      simp only [meetMoves]
      refine Ret.bind (proxy_retR ht gl) fun g' g1 h1 => ?_
      have t1 := ht.keep h1.1.keep
      refine Ret.bind (proxy_retR t1 rl) fun s g2 h2 => ?_
      have t2 := t1.keep h2.1.keep
      refine Ret.bind (ihh lh g2 t2 hm.1) fun a g3 k3 => ?_
      exact Ret.bind (iht lt g3 (t2.keep k3.keep) hm.2) fun b g4 k4 =>
        Ret.pure (((h1.1.trans h2.1).trans k3).trans k4)
    | none => simp [movable, needToOrd] at hm
    | both _ _ _ => simp [movable, needToOrd] at hm

/-! ## The prelude of `+meet-lax` -/

theorem shape_ord {a b : Need} (h : Shape a b) : needToOrd a = needToOrd b := by
  induction h with
  | none => rfl
  | this a b => rfl
  | pair _ _ ihp ihq => simp only [needToOrd, ihp, ihq]
  | both a b _ _ ihh iht => simp only [needToOrd, ihh, iht]
  | lax g0 r0 g r _ _ ihh iht => simp only [needToOrd, ihh, iht]

/-- The two needs of `+fork-need` have the shape of the need forked. -/
theorem forkNeed_shape {t : Need} {oin o0 o1 : Nat} {g g' : Gen TM} {r : Need × Need}
    (h : forkNeed t oin o0 o1 g = some (r, g')) : Shape r.1 t ∧ Shape r.2 t := by
  unfold forkNeed at h
  obtain ⟨⟨n0, n1⟩, g1, ef, h⟩ := bindC_some h
  have hs := forkNeedGo_sem t g g1 n0 n1 ef
  dsimp only at h
  obtain ⟨barg, g2, eb, h⟩ := bindC_some h
  obtain ⟨_, g3, e0, h⟩ := bindC_some h
  obtain ⟨_, g4, e1, h⟩ := bindC_some h
  have h' : some ((n0, n1), g4) = some (r, g') := h
  cases h'
  exact ⟨hs.2.2.1, hs.2.2.2.1⟩

theorem proxy_frame {r o p : Nat} {g g' : Gen TM} (e : proxy r o g = some (p, g')) :
    g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ g'.bo = g.bo ∧ g'.drop = g.drop := by
  unfold proxy at e
  by_cases hd : g.drop = true
  · rw [if_pos hd] at e
    cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg hd] at e
    obtain ⟨t, -, et⟩ := Option.map_eq_some_iff.mp e
    cases et; exact ⟨rfl, rfl, rfl, rfl⟩

theorem emit_eq (b : Blob) (g : Gen TM) : emit b g = some (g.bo, if g.drop = true then { g with bo := g.bo + 1 }
    else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) := rfl

/-- `+emit` by the fields of the state. -/
theorem emit_fields (b : Blob) (g : Gen TM) :
    Ret (emit b : CM TM Nat) g (fun o g' => o = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.drop = g.drop ∧
      g'.tags = g.tags ∧ (g.drop = true → g'.blocks = g.blocks) ∧
      (g.drop = false → g'.blocks = HoonMap.put g.blocks g.bo b)) := by
  refine ⟨_, _, emit_eq b g, rfl, ?_⟩
  by_cases hd : g.drop = true
  · rw [if_pos hd]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun h => by rw [hd] at h; cases h⟩
  · rw [if_neg hd]
    exact ⟨rfl, rfl, rfl, rfl, fun h => absurd h hd, fun _ => rfl⟩

/-- `+copy-tag` to two labels by the fields of the state, at a block with a tag. -/
theorem copyTag2_fields {o o0 o1 : Nat} {g : Gen TM} (ht : Tag g o) :
    Ret (copyTag o [o0, o1] : CM TM Unit) g (fun _ g' => g'.bo = g.bo ∧ g'.re = g.re ∧ g'.drop = g.drop ∧
      g'.blocks = g.blocks ∧ (g.drop = true → g'.tags = g.tags) ∧
      (g.drop = false → ∃ tag, HoonMap.get g.tags o = some tag ∧
        g'.tags = HoonMap.put (HoonMap.put g.tags o0 tag) o1 tag)) := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [copyTag, hd], rfl, rfl, rfl, rfl, fun _ => rfl, fun h => by rw [hd] at h; cases h⟩
  · have hd' : g.drop = false := by simpa using hd
    obtain ⟨tag, et⟩ := Option.isSome_iff_exists.mp (ht.resolve_left hd)
    exact ⟨(), { g with tags := HoonMap.put (HoonMap.put g.tags o0 tag) o1 tag }, by simp [copyTag, hd', et],
      rfl, rfl, rfl, rfl, fun h => absurd h hd, fun _ => ⟨tag, et, rfl⟩⟩

theorem insertHop_eq {a o1 o2 : Nat} {g : Gen TM} {b : Blob} {j : Jmp} (hd : g.drop = false)
    (hb : HoonMap.get g.blocks a = some b) (hp : b.par = []) (hf : b.fin = Termin.hop j) :
    insertHop a o1 o2 g = some ((), ({ g with blocks := HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a ({ b with body := [], fin := Termin.hop ⟨[], o1⟩ } : Blob) } : Gen TM)) := by
  simp [insertHop, hd, hb, hf, hp]

/-- `+insert-hop` by the fields of the state, at a block with no parameter that hops. -/
theorem insertHop_fields {a o1 o2 : Nat} {g : Gen TM} (hh : HopB g a) :
    Ret (insertHop a o1 o2 : CM TM Unit) g (fun _ g' => g'.bo = g.bo ∧ g'.re = g.re ∧ g'.drop = g.drop ∧
      g'.tags = g.tags ∧ (g.drop = true → g'.blocks = g.blocks) ∧
      (g.drop = false → ∃ b j, HoonMap.get g.blocks a = some b ∧ b.par = [] ∧ b.fin = Termin.hop j ∧
        g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
          { b with body := [], fin := Termin.hop ⟨[], o1⟩ })) := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [insertHop, hd], rfl, rfl, rfl, rfl, fun _ => rfl, fun h => by rw [hd] at h; cases h⟩
  · have hd' : g.drop = false := by simpa using hd
    obtain ⟨b, j, hb, hp, hf⟩ := hh.resolve_left hd
    exact ⟨(), _, insertHop_eq hd' hb hp hf, rfl, rfl, rfl, rfl, fun h => absurd h hd,
      fun _ => ⟨b, j, hb, hp, hf, rfl⟩⟩

private theorem gpn {ν : Type} (m : TM ν) (v : ν) {k k' : Nat} (h : k' ≠ k) :
    HoonMap.get (HoonMap.put m k v) k' = HoonMap.get m k' := by rw [HoonMap.get_put, if_neg h]

private theorem gpe {ν : Type} (m : TM ν) (v : ν) (k : Nat) :
    HoonMap.get (HoonMap.put m k v) k = some v := by rw [HoonMap.get_put, if_pos rfl]

private theorem gps {ν : Type} (m : TM ν) (v : ν) (k k' : Nat) (h : (HoonMap.get m k').isSome = true) :
    (HoonMap.get (HoonMap.put m k v) k').isSome = true := by
  rw [HoonMap.get_put]; split
  · rfl
  · exact h

/-- **The prelude of `+meet-lax`** (Hoon 5078 to 5085) at a lazy block `o` with `PlainOK`: three labels, the tag
of `o` at the first two, `+fork-need` of `t`, the proxy of the flag, the `%brz` block and `+insert-hop`.  It
returns; the frame is `KeepsR`; the two blocks have `PlainOK`; the two needs have the shape of `t` and registers
below `re-gen`. -/
theorem laxPre_ret {α : Type} {o gl : Nat} {t : Need} {g : Gen TM} (hP : PlainOK g o)
    {k : Nat → Nat → Need → Need → CM TM α} {Q : α → Gen TM → Prop}
    (hk : ∀ (t0 t1 : Need) (g' : Gen TM), KeepsR g g' → PlainOK g' g.bo → PlainOK g' (g.bo + 1) →
      needToOrd t0 = needToOrd t → needToOrd t1 = needToOrd t → (∀ x ∈ flattenNeed t0, x < g'.re) →
      (∀ x ∈ flattenNeed t1, x < g'.re) → Ret (k g.bo (g.bo + 1) t0 t1) g' Q) :
    Ret (do
      let o0 ← oo
      let o1 ← oo
      let oin ← oo
      copyTag o [o0, o1]
      let (t0, t1) ← forkNeed t oin o0 o1
      let p ← proxy gl o
      let oif ← emit ⟨[], [], Termin.brz p (jmp0 o0) (jmp0 o1)⟩
      insertHop o oif oin
      k o0 o1 t0 t1 : CM TM α) g Q := by
  obtain ⟨hT, hH, hlt⟩ := hP
  refine Ret.bind (P := fun o0 g1 => o0 = g.bo ∧ g1 = { g with bo := g.bo + 1 }) ⟨_, _, rfl, rfl, rfl⟩
    fun o0 g1 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (P := fun o1 g2 => o1 = g.bo + 1 ∧ g2 = { g with bo := g.bo + 1 + 1 }) ⟨_, _, rfl, rfl, rfl⟩
    fun o1 g2 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (P := fun oin g3 => oin = g.bo + 1 + 1 ∧ g3 = { g with bo := g.bo + 1 + 1 + 1 })
    ⟨_, _, rfl, rfl, rfl⟩ fun oin g3 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (copyTag2_fields (o0 := g.bo) (o1 := g.bo + 1) (g := { g with bo := g.bo + 1 + 1 + 1 }) hT)
    fun _ g4 h4 => ?_
  obtain ⟨hbo4, hre4, hd4, hb4, htd4, htn4⟩ := h4
  have hbo4' : g4.bo = g.bo + 3 := hbo4
  have hre4' : g4.re = g.re := hre4
  have hd4' : g4.drop = g.drop := hd4
  have hb4' : g4.blocks = g.blocks := hb4
  refine Ret.bind ((forkNeed_ret t (g.bo + 1 + 1) g.bo (g.bo + 1) g4).of_law
    (Q := fun r _ => Shape r.1 t ∧ Shape r.2 t) fun r g' e => forkNeed_shape e) fun tt g5 h5 => ?_
  obtain ⟨t0, t1⟩ := tt
  obtain ⟨⟨F, hre5, hbo5, hd5, ht5, hbd5, hbn5, -⟩, sh0, sh1⟩ := h5
  dsimp only at F hbn5 sh0 sh1 ⊢
  have hT5 : Tag g5 o := by
    by_cases hd : g.drop = true
    · exact Or.inl (by rw [hd5, hd4']; exact hd)
    · have hd' : g.drop = false := by simpa using hd
      obtain ⟨tag, et, e4⟩ := htn4 hd'
      refine Or.inr ?_
      rw [ht5, e4, gpn _ _ (by omega), gpn _ _ (by omega)]
      exact hT.resolve_left hd
  refine Ret.bind ((proxy_retR hT5 gl).of_law (Q := fun _ g' => g'.blocks = g5.blocks ∧ g'.tags = g5.tags ∧
    g'.bo = g5.bo ∧ g'.drop = g5.drop) fun p g' e => proxy_frame e) fun p g6 h6 => ?_
  obtain ⟨⟨k6, rfl, hre6⟩, hb6, ht6, hbo6, hd6⟩ := h6
  refine Ret.bind (emit_fields _ g6) fun oif g7 h7 => ?_
  obtain ⟨rfl, hbo7, hre7, hd7, ht7, hbd7, hbn7⟩ := h7
  have hH7 : HopB g7 o := by
    by_cases hd : g.drop = true
    · exact Or.inl (by rw [hd7, hd6, hd5, hd4']; exact hd)
    · have hd' : g.drop = false := by simpa using hd
      obtain ⟨b, j, hb, hp, hf⟩ := hH.resolve_left hd
      refine Or.inr ⟨b, j, ?_, hp, hf⟩
      rw [hbn7 (by rw [hd6, hd5, hd4']; exact hd'), gpn _ _ (by omega), hb6, hbn5 (by rw [hd4']; exact hd'),
        gpn _ _ (by omega), gpn _ _ (by omega), gpn _ _ (by omega), hb4']
      exact hb
  refine Ret.bind (insertHop_fields (o1 := g6.bo) (o2 := g.bo + 1 + 1) hH7) fun _ g8 h8 => ?_
  obtain ⟨hbo8, hre8, hd8, ht8, hbd8, hbn8⟩ := h8
  have hre : g.re ≤ g8.re := by omega
  have hbo : g8.bo = g.bo + 5 := by omega
  have hdd : g8.drop = g.drop := by rw [hd8, hd7, hd6, hd5, hd4']
  refine hk t0 t1 g8 ⟨?_, hre⟩ ?_ ?_ (shape_ord sh0) (shape_ord sh1)
    (fun x hx => by have := (F.rng0 x hx).2; omega) (fun x hx => by have := (F.rng1 x hx).2; omega)
  · -- the frame
    by_cases hd : g.drop = true
    · refine Keeps.same hdd ?_ ?_ (by omega)
      · rw [hbd8 (by rw [hd7, hd6, hd5, hd4']; exact hd), hbd7 (by rw [hd6, hd5, hd4']; exact hd), hb6,
          hbd5 (by rw [hd4']; exact hd), hb4']
      · rw [ht8, ht7, ht6, ht5, htd4 hd]
    · have hd' : g.drop = false := by simpa using hd
      obtain ⟨tag, et, e4⟩ := htn4 hd'
      obtain ⟨b, j, hb, hp, hf, e8⟩ := hbn8 (by rw [hd7, hd6, hd5, hd4']; exact hd')
      have e7 := hbn7 (by rw [hd6, hd5, hd4']; exact hd')
      have e5 := hbn5 (by rw [hd4']; exact hd')
      have hbo6' : g6.bo = g.bo + 4 := by omega
      have T8 : g8.tags = HoonMap.put (HoonMap.put g.tags g.bo tag) (g.bo + 1) tag := by
        rw [ht8, ht7, ht6, ht5, e4]
      have B8 : ∀ x, x ≠ o → x < g.bo → HoonMap.get g8.blocks x = HoonMap.get g.blocks x := fun x hx hxb => by
        rw [e8, gpn _ _ hx, gpn _ _ (by omega), e7, gpn _ _ (by omega), hb6, e5, gpn _ _ (by omega),
          gpn _ _ (by omega), gpn _ _ (by omega), hb4']
      have hb00 : HoonMap.get g.blocks o = some b := by
        rw [← hb, e7, gpn _ _ (by omega), hb6, e5, gpn _ _ (by omega), gpn _ _ (by omega), gpn _ _ (by omega),
          hb4']
      have JF := Join.frame (g := g) (g' := g8) (fun x hxb => by
          by_cases hxo : x = o
          · refine Or.inr ⟨b, ({ b with body := [], fin := Termin.hop ⟨[], g6.bo⟩ } : Blob), by rw [hxo]; exact hb00,
              by rw [hxo, e8, gpe], rfl, fun t' ht' => Or.inr (Or.inl ?_)⟩
            cases ht'
            show g.bo ≤ g6.bo
            omega
          · exact Or.inl (B8 x hxo hxb))
        (fun x hxb hn => by rw [T8, gpn _ _ (by omega), gpn _ _ (by omega)] at hn; exact hn)
      refine ⟨hdd, fun x hx => ?_, fun x hx => ?_, by omega, fun x b' t' hxb hb' hf' => ?_, fun x hx hn => ?_,
        fun hT => ?_, JF.1, JF.2⟩
      rotate_right
      · -- (TERM): the six blocks of the prelude
        have hb0 : HoonMap.get g.blocks o = some b := by
          rw [← hb, e7, gpn _ _ (by omega), hb6, e5, gpn _ _ (by omega), gpn _ _ (by omega), gpn _ _ (by omega),
            hb4']
        show TermB g8.blocks g8.bo
        rw [e8, e7, hb6, e5, hb4', hbo]
        exact hT.insertHop hb0 hf rfl rfl rfl hbo4' hbo6' _ (shape_args sh0) (shape_args sh1)
      · rw [e8, e7, hb6, e5, hb4']
        exact gps _ _ _ _ (gps _ _ _ _ (gps _ _ _ _ (gps _ _ _ _ (gps _ _ _ _ (gps _ _ _ _ hx)))))
      · rw [T8]; exact gps _ _ _ _ (gps _ _ _ _ hx)
      · by_cases hxo : x = o
        · subst hxo
          have hbo' : HoonMap.get g7.blocks x = HoonMap.get g.blocks x := by
            rw [e7, gpn _ _ (by omega), hb6, e5, gpn _ _ (by omega), gpn _ _ (by omega), gpn _ _ (by omega), hb4']
          rw [hbo', hb'] at hb
          cases hb
          refine ⟨({ b with body := [], fin := Termin.hop ⟨[], g6.bo⟩ } : Blob), ⟨[], g6.bo⟩, by rw [e8, gpe], rfl,
            Or.inr ?_, fun _ hp' => hp'⟩
          rw [T8]; exact gps _ _ _ _ (gps _ _ _ _ (hT.resolve_left hd))
        · exact ⟨b', t', by rw [B8 x hxo hxb]; exact hb', hf', Or.inl rfl, fun _ hp' => hp'⟩
      · rw [T8, gpn _ _ (by omega), gpn _ _ (by omega)]; exact hn
  · -- the block of the noun whole
    by_cases hd : g.drop = true
    · exact ⟨Or.inl (by rw [hdd]; exact hd), Or.inl (by rw [hdd]; exact hd), by omega⟩
    · have hd' : g.drop = false := by simpa using hd
      obtain ⟨tag, et, e4⟩ := htn4 hd'
      obtain ⟨b, j, hb, hp, hf, e8⟩ := hbn8 (by rw [hd7, hd6, hd5, hd4']; exact hd')
      have e7 := hbn7 (by rw [hd6, hd5, hd4']; exact hd')
      have e5 := hbn5 (by rw [hd4']; exact hd')
      refine ⟨Or.inr ?_, Or.inr ⟨⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, g4.bo⟩⟩,
        ⟨(flattenNeed t0).map some, g4.bo⟩, ?_, rfl, rfl⟩, by omega⟩
      · rw [ht8, ht7, ht6, ht5, e4, gpn _ _ (by omega), gpe]; rfl
      · rw [e8, gpn _ _ (by omega), gpn _ _ (by omega), e7, gpn _ _ (by omega), hb6, e5, gpn _ _ (by omega), gpe]
  · -- the block of the parts
    by_cases hd : g.drop = true
    · exact ⟨Or.inl (by rw [hdd]; exact hd), Or.inl (by rw [hdd]; exact hd), by omega⟩
    · have hd' : g.drop = false := by simpa using hd
      obtain ⟨tag, et, e4⟩ := htn4 hd'
      obtain ⟨b, j, hb, hp, hf, e8⟩ := hbn8 (by rw [hd7, hd6, hd5, hd4']; exact hd')
      have e7 := hbn7 (by rw [hd6, hd5, hd4']; exact hd')
      have e5 := hbn5 (by rw [hd4']; exact hd')
      refine ⟨Or.inr ?_, Or.inr ⟨⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, g4.bo⟩⟩,
        ⟨(flattenNeed t1).map some, g4.bo⟩, ?_, rfl, rfl⟩, by omega⟩
      · rw [ht8, ht7, ht6, ht5, e4, gpe]; rfl
      · rw [e8, gpn _ _ (by omega), gpn _ _ (by omega), e7, gpn _ _ (by omega), hb6, e5, gpe]

/-! ## The three arms -/

/-- **`+meet`, `+whole-into` and `+meet-lax` return**, by induction on the measure of their definition
(`3 * lsize l` and 2, 1, 0, as `meet_all` of track RN1): at a lazy block with `PlainOK`; `+meet` when `MeetO`
holds of the shapes and the registers of `t` are below `re-gen` (`+kern-need` asserts that its source is not
the register it fills: the source is a new proxy), `+whole-into` when no `%none` and no `%both` is inside. -/
theorem meet_all : ∀ n : Nat,
    (∀ (o : Nat) (l t : Need) (g : Gen TM), 3 * Need.lsize l + 2 ≤ n → PlainOK g o →
      (∀ x ∈ flattenNeed t, x < g.re) → MeetO (needToOrd l) (needToOrd t) = true →
      RetR (meet o l t : CM TM Unit) g) ∧
    (∀ (o : Nat) (l : Need) (d : Nat) (g : Gen TM), 3 * Need.lsize l + 1 ≤ n → PlainOK g o →
      WholeO (needToOrd l) = true → RetR (wholeInto o l d : CM TM Unit) g) ∧
    (∀ (o gl r : Nat) (h tt t : Need) (g : Gen TM), 3 * Need.lsize (Need.lax gl r h tt) ≤ n → PlainOK g o →
      MeetO (NeedOrd.pair (needToOrd h) (needToOrd tt)) (needToOrd t) = true →
      RetR (meetLax o gl r h tt t : CM TM Unit) g)
  | 0 => ⟨fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega,
      fun _ _ _ _ _ _ _ h => by simp only [Need.lsize] at h; omega⟩
  | n + 1 => by
    obtain ⟨ihM, ihW, ihL⟩ := meet_all n
    refine ⟨?_, ?_, ?_⟩
    · intro o l t g hn hP hlt hO
      rw [meet.eq_def]
      by_cases ht : t = Need.none
      · rw [if_pos ht]; exact Ret.pure (KeepsR.refl g)
      rw [if_neg ht]
      by_cases hmv : movable (needToOrd l) (needToOrd t) = true
      · rw [if_pos hmv]
        refine Ret.bind (meetMoves_ret t l g hP.1 hmv) fun ops g1 k1 => ?_
        exact (addOps_retR ((hP.keep k1.keep).2.1.blk) ops).mono fun _ _ h => k1.trans h.1
      rw [if_neg hmv]
      have htn : needToOrd t ≠ NeedOrd.none := fun h => ht (needToOrd_eq_none.1 h)
      cases l with
      | none => simp [needToOrd, MeetO, htn] at hO
      | both _ _ _ => simp [needToOrd, MeetO, htn] at hO
      | lax gl r h tt =>
        refine ihL o gl r h tt t g (by omega) hP ?_
        simp only [needToOrd] at hO hmv
        simp only [MeetO, Bool.or_eq_true, beq_iff_eq] at hO ⊢
        rcases hO with ((h1 | h1) | h1) | h1
        · exact absurd h1 htn
        · exact absurd h1 hmv
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      | this r =>
        refine Ret.bind (proxy_retR hP.1 r) fun src g1 h1 => ?_
        obtain ⟨k1, rfl, hre1⟩ := h1
        refine Ret.bind (kernNeed_ret (r := g.re) (by omega) (fun hx => by have := hlt _ hx; omega)
          (fun x hx => by have := hlt x hx; omega)) fun ops g2 h2 => ?_
        have k2 := h2.keepsR
        exact (addOps_retR (((hP.keep k1.keep).keep k2.keep).2.1.blk) ops).mono
          fun _ _ h => (k1.trans k2).trans h.1
      | pair p q =>
        have hp : 3 * Need.lsize p + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        have hq : 3 * Need.lsize q + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        simp only [needToOrd] at hO hmv
        simp only [MeetO, Bool.or_eq_true, beq_iff_eq] at hO
        have hPO : PairO (MeetO (needToOrd p)) (MeetO (needToOrd q)) (needToOrd p) (needToOrd q)
            (needToOrd t) = true := by
          rcases hO with (h1 | h1) | h1
          · exact absurd h1 htn
          · exact absurd h1 hmv
          · exact h1
        cases t with
        | none => exact (ht rfl).elim
        | this rt =>
          simp only [needToOrd, PairO, Bool.and_eq_true] at hPO
          exact ihW o (Need.pair p q) rt g (by omega) hP
            (by simp only [needToOrd, WholeO, Bool.and_eq_true]; exact hPO)
        | pair tp tq =>
          simp only [needToOrd, PairO, Bool.and_eq_true] at hPO
          have hlt1 : ∀ x ∈ flattenNeed tp, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
          have hlt2 : ∀ x ∈ flattenNeed tq, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
          refine Ret.bind (ihM o p tp g hp hP hlt1 hPO.1) fun _ g1 k1 => ?_
          exact (ihM o q tq g1 hq (hP.keep k1.keep) (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) k1.re)
            hPO.2).mono fun _ _ k2 => k1.trans k2
        | both rt th tt =>
          simp only [needToOrd, PairO, Bool.and_eq_true] at hPO
          have hlt1 : ∀ x ∈ flattenNeed th, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
          have hlt2 : ∀ x ∈ flattenNeed tt, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
          refine Ret.bind (ihW o (Need.pair p q) rt g (by omega) hP
            (by simp only [needToOrd, WholeO, Bool.and_eq_true]; exact hPO.1.1)) fun _ g0 k0 => ?_
          refine Ret.bind (ihM o p th g0 hp (hP.keep k0.keep)
            (fun x hx => Nat.lt_of_lt_of_le (hlt1 x hx) k0.re) hPO.1.2) fun _ g1 k1 => ?_
          exact (ihM o q tt g1 hq ((hP.keep k0.keep).keep k1.keep)
            (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) (Nat.le_trans k0.re k1.re)) hPO.2).mono
            fun _ _ k2 => (k0.trans k1).trans k2
        | lax gt rt th tt =>
          simp only [needToOrd, PairO, Bool.and_eq_true] at hPO
          have hlt1 : ∀ x ∈ flattenNeed th, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
          have hlt2 : ∀ x ∈ flattenNeed tt, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
          refine Ret.bind (addOps_retR hP.2.1.blk (laxPartsOps gt rt)) fun _ g0 h0 => ?_
          have k0 := h0.1
          refine Ret.bind (ihM o p th g0 hp (hP.keep k0.keep)
            (fun x hx => Nat.lt_of_lt_of_le (hlt1 x hx) k0.re) hPO.1) fun _ g1 k1 => ?_
          exact (ihM o q tt g1 hq ((hP.keep k0.keep).keep k1.keep)
            (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) (Nat.le_trans k0.re k1.re)) hPO.2).mono
            fun _ _ k2 => (k0.trans k1).trans k2
    · intro o l d g hn hP hW
      cases l with
      | none => simp [needToOrd, WholeO] at hW
      | both _ _ _ => simp [needToOrd, WholeO] at hW
      | lax gl r h tt =>
        rw [wholeInto]
        simp only [needToOrd, WholeO, Bool.and_eq_true] at hW
        exact ihL o gl r h tt (Need.this d) g (by omega) hP (by simp [MeetO, PairO, needToOrd, hW.1, hW.2])
      | this r =>
        rw [wholeInto]
        refine Ret.bind (proxy_retR hP.1 r) fun s g1 h1 => ?_
        exact (addOps_retR ((hP.keep h1.1.keep).2.1.blk) _).mono fun _ _ h => h1.1.trans h.1
      | pair p q =>
        rw [wholeInto]
        simp only [needToOrd, WholeO, Bool.and_eq_true] at hW
        refine Ret.bind (re_retRR g) fun h g1 k1 => ?_
        refine Ret.bind (re_retRR g1) fun t g2 k2 => ?_
        have P2 := (hP.keep k1.keep).keep k2.keep
        refine Ret.bind (addOps_retR P2.2.1.blk _) fun _ g3 h3 => ?_
        have P3 := P2.keep h3.1.keep
        refine Ret.bind (ihW o p h g3 (by simp only [Need.lsize] at hn; omega) P3 hW.1) fun _ g4 k4 => ?_
        exact (ihW o q t g4 (by simp only [Need.lsize] at hn; omega) (P3.keep k4.keep) hW.2).mono
          fun _ _ k5 => (((k1.trans k2).trans h3.1).trans k4).trans k5
    · intro o gl r h tt t g hn hP hO
      rw [meetLax]
      refine laxPre_ret hP (k := fun o0 o1 t0 t1 => do
        meet o0 (Need.this r) t0
        meet o1 (Need.pair h tt) t1) fun t0 t1 g' k P0 P1 e0 e1 l0 l1 => ?_
      refine Ret.bind (ihM _ (Need.this r) t0 g' (by simp only [Need.lsize] at hn ⊢; omega) P0 l0
        (by simp [MeetO, needToOrd])) fun _ g1 k1 => ?_
      exact (ihM _ (Need.pair h tt) t1 g1 (by simp only [Need.lsize] at hn ⊢; omega) (P1.keep k1.keep)
        (fun x hx => Nat.lt_of_lt_of_le (l1 x hx) k1.re) (by rw [e1]; exact hO)).mono
        fun _ _ k2 => (k.trans k1).trans k2

/-- **`+meet` returns** at a lazy block with `PlainOK`, for a pair of shapes with `MeetO`, the registers of `t`
below `re-gen`. -/
theorem meet_ret {o : Nat} {l t : Need} {g : Gen TM} (hP : PlainOK g o) (hlt : ∀ x ∈ flattenNeed t, x < g.re)
    (hO : MeetO (needToOrd l) (needToOrd t) = true) : RetR (meet o l t : CM TM Unit) g :=
  (meet_all (3 * Need.lsize l + 2)).1 o l t g (Nat.le_refl _) hP hlt hO

/-- **`+whole-into` returns** at a lazy block with `PlainOK`, for a need with no `%none` and no `%both`. -/
theorem wholeInto_ret {o d : Nat} {l : Need} {g : Gen TM} (hP : PlainOK g o)
    (hW : WholeO (needToOrd l) = true) : RetR (wholeInto o l d : CM TM Unit) g :=
  (meet_all (3 * Need.lsize l + 1)).2.1 o l d g (Nat.le_refl _) hP hW

/-- **`+meet-lax` returns** at a lazy block with `PlainOK`. -/
theorem meetLax_ret {o gl r : Nat} {h tt t : Need} {g : Gen TM} (hP : PlainOK g o)
    (hO : MeetO (NeedOrd.pair (needToOrd h) (needToOrd tt)) (needToOrd t) = true) :
    RetR (meetLax o gl r h tt t : CM TM Unit) g :=
  (meet_all (3 * Need.lsize (Need.lax gl r h tt))).2.2 o gl r h tt t g (Nat.le_refl _) hP hO

end Formalization.SkaModel.Total
