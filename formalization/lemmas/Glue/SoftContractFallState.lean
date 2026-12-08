import lemmas.Glue.SoftContractFallEntry
import lemmas.Glue.SoftContractFallFrame
import lemmas.Ska.DefFirstRunCoerce
import lemmas.Ska.RawStSoftEmit

/-! # F1's state facts from the state `+coerce-soft` starts in (track S9)

`fallRun_of` (`Glue/SoftContractFallEntry.lean`, S8) asks six facts of the compile state around
`+coerce-soft`: `drop` off, the code's need distinct and below `re`, the entry need distinct and fixed by
`unproxy`, the blocks going down in a rank after it, and the blocks it emitted fixed by unproxying.  They
were EXECUTED at every pessimized `finish` of the registered corpus and of `pess0` (`softrun.py --falls
--state`, 0 failures).  Here the four about the entry need and the new blocks are theorems from facts of
the state BEFORE `+coerce-soft`:

* `NewIn`: the blocks made between two states mention only registers of `P`; `softConsM_in`,
  `monoTryLoop_in`, `tries_in`, **`coerceSoftM_in`**: `+coerce-soft` keeps `cond`, its entry need is
  distinct with registers of the code's need or fresh, and its blocks mention only those.
* **`fallRun_of_start`**: `FallRun` from `drop` off, the code's need distinct and below `re`, `unproxy`
  fixing the code's need and every register from `re` on (before), and `DownRk` (after).
* **`fallRun_finishLFCS2_treap`**: at the final pass on treaps (`finishLFCS2` at a pessimized need),
  `FallRun` of its straight at the need of the same finish at `~` (the bake of the allocated need, of shape
  `ord`: track S10), from `DFRunEnd` (the run's end, the
  named premise of the `DefFirst` line, kind I, open) and `BakeRegs` of the bake: `drop` and `DownRk`
  by `RG` (`softDoneSt_treap`, `runLFSt_treap`), the need by `+need-ord-alloc-regs` and `bake_need`,
  `unproxy` by `DFCoEnd.unp` and `cond` kept.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Raw SccLoop

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The blocks made from `g` to `g'`** (at the labels `[g.bo, g'.bo)`) mention only registers of
`P`. -/
def NewIn (P : Nat → Prop) (g g' : Comp.Gen Map) : Prop :=
  ∀ k, g.bo ≤ k → k < g'.bo → ∀ bl, HoonMap.get g'.blocks k = some bl → BlobIn P bl

theorem newIn_of_bo {P : Nat → Prop} {g g' : Comp.Gen Map} (h : g'.bo = g.bo) : NewIn P g g' :=
  fun _ h1 h2 => absurd h2 (by omega)

theorem NewIn.trans {P : Nat → Prop} {g g1 g2 : Comp.Gen Map} (A : NewIn P g g1) (B : NewIn P g1 g2)
    (hb : g.bo ≤ g1.bo) (hf : ∀ k, k < g1.bo → HoonMap.get g2.blocks k = HoonMap.get g1.blocks k) :
    NewIn P g g2 := fun k h1 h2 bl hk => by
  by_cases e : k < g1.bo
  · rw [hf k e] at hk; exact A k h1 e bl hk
  · exact B k (Nat.not_lt.mp e) h2 bl hk

theorem newIn_emit {P : Nat → Prop} {g : Comp.Gen Map} {b : Blob} (hd : g.drop = false) (hb : BlobIn P b) :
    NewIn P g (g.emitted b) := fun k h1 h2 bl hk => by
  simp only [emitted_bo] at h2
  have e : k = g.bo := by omega
  subst e
  rw [emitted_get_self g b hd] at hk
  cases hk
  exact hb

theorem jmpIn_jmp0 (P : Nat → Prop) (o : Nat) : JmpIn P (jmp0 o) := fun x hx => by simp [jmp0] at hx

/-- **The poles of `+soft-cons`** mention registers of the need or fresh ones, and so does the register
it answers. -/
theorem softConsM_in : ∀ (nd : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen Map) (kon : List Pole) (rub : Nat),
    softConsM [] nd axe k g = some ((kon, rub), g') → g.re ≤ g'.re ∧
      RegsIn (fun y => NMem nd y ∨ g.re ≤ y) kon ∧ (NMem nd rub ∨ g.re ≤ rub)
  | Need.none, axe, k, g, g', kon, rub, h => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨r, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    cases k with
    | void => simp [crashM] at h
    | mk cp d =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨by simp, fun p hp x hx => ?_, Or.inr (Nat.le_refl _)⟩
      simp only [List.mem_singleton] at hp; subst hp
      simp only [poleRegs, List.mem_singleton] at hx; subst hx
      exact Or.inr (Nat.le_refl _)
  | Need.this r, axe, k, g, g', kon, rub, h => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, RegsIn.nil _, Or.inl rfl⟩
  | Need.both r p q, axe, k, g, g', kon, rub, h => by
    simp only [softConsM, List.lookup, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, RegsIn.nil _, Or.inl (Or.inl rfl)⟩
  | Need.pair p q, axe, k, g, g', kon, rub, h => by
    simp only [softConsM, List.lookup] at h
    obtain ⟨⟨oh, rh⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨ot, rt⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨r, g3, h3, h⟩ := bind_some h
    rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨l1, A1, B1⟩ := softConsM_in p _ _ g g1 oh rh h1
    obtain ⟨l2, A2, B2⟩ := softConsM_in q _ _ g1 g2 ot rt h2
    refine ⟨by (try simp only); omega, ((A1.mono fun y hy => ?_).append (A2.mono fun y hy => ?_)).append ?_,
      Or.inr (by (try simp only); omega)⟩
    · rcases hy with hy | hy
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
    · rcases hy with hy | hy
      · exact Or.inl (Or.inr hy)
      · exact Or.inr (by omega)
    · intro p' hp x hx
      simp only [List.mem_singleton] at hp; subst hp
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rcases B1 with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr h'
      · rcases B2 with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (by omega)
      · exact Or.inr (by (try simp only); omega)

/-- **The blocks of `+mono-try-call`** mention its register, registers of its need and fresh ones;
`cond` is kept. -/
theorem monoTryLoop_in {fail : Nat} {P : Nat → Prop} : ∀ (n : Need) (r o : Nat) (g g' : Comp.Gen Map) (o' : Nat),
    monoTryLoop fail n r o g = some (o', g') → g.drop = false → P r → (∀ y, NMem n y → P y) →
    (∀ y, g.re ≤ y → P y) → g'.cond = g.cond ∧ NewIn P g g'
  | Need.none, r, o, g, g', o', h, _, _, _, _ => by
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, newIn_of_bo rfl⟩
  | Need.this rn, r, o, g, g', o', h, hd, hr, hn, _ => by
    simp only [monoTryLoop] at h
    split at h
    · simp [crashM] at h
    · rw [emit_apply] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, newIn_emit hd ⟨by simp, fun p hp x hx => ?_, jmpIn_jmp0 P o⟩⟩
      simp only [List.mem_singleton] at hp; subst hp
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact hr
      · exact hn _ rfl
  | Need.pair hn' tn, r, o, g, g', o', h, hd, hr, hn, hf => by
    simp only [monoTryLoop] at h
    obtain ⟨rt, ga, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rh, gb, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨ot, g1, ht, h⟩ := bind_some h
    obtain ⟨oh, g2, hh, h⟩ := bind_some h
    obtain ⟨os, g3, he, h⟩ := bind_some h
    rw [emit_apply] at he h; simp only [Option.some.injEq, Prod.mk.injEq] at he h
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ ht
    obtain ⟨d2, r2, b2, k2⟩ := monoTryLoop_mono _ _ _ _ _ _ hh
    simp only at d1 r1 b1 k1
    obtain ⟨c1, N1⟩ := monoTryLoop_in tn _ _ _ _ _ ht hd (hf _ (Nat.le_refl _)) (fun y hy => hn y (Or.inr hy))
      (fun y hy => hf y (by (try simp only at hy); omega))
    have dg1 : g1.drop = false := d1.trans hd
    obtain ⟨c2, N2⟩ := monoTryLoop_in hn' _ _ _ _ _ hh dg1 (hf _ (by omega)) (fun y hy => hn y (Or.inl hy))
      (fun y hy => hf y (by omega))
    have dg2 : g2.drop = false := d2.trans dg1
    refine ⟨by simp only [Gen.emitted]; rw [c2, c1], ?_⟩
    have N12 : NewIn P g g2 := NewIn.trans (g1 := g1) N1 N2 b1 k2
    refine NewIn.trans (NewIn.trans N12 (newIn_emit dg2 ?_) (by omega)
      (fun k hk => emitted_get_ne _ _ (by omega)))
      (newIn_emit (by simp only [emitted_drop]; exact dg2) ?_)
      (by simp only [emitted_bo]; omega) (fun k hk => emitted_get_ne _ _ (by simp only [emitted_bo] at hk ⊢; omega))
    rotate_left
    · exact ⟨by simp, RegsIn.nil _, ⟨hr, jmpIn_jmp0 P _, jmpIn_jmp0 P _⟩⟩
    refine ⟨by simp, fun p hp x hx => ?_, jmpIn_jmp0 P _⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;>
        (simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
         rcases hx with rfl | rfl
         · exact hr
         · exact hf _ (by omega))
  | Need.both rn hn' tn, r, o, g, g', o', h, hd, hr, hn, hf => by
    simp only [monoTryLoop] at h
    obtain ⟨rt, ga, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rh, gb, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨ot, g1, ht, h⟩ := bind_some h
    obtain ⟨oh, g2, hh, h⟩ := bind_some h
    split at h
    · simp [crashM] at h
    obtain ⟨os, g3, he, h⟩ := bind_some h
    rw [emit_apply] at he h; simp only [Option.some.injEq, Prod.mk.injEq] at he h
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ ht
    obtain ⟨d2, r2, b2, k2⟩ := monoTryLoop_mono _ _ _ _ _ _ hh
    simp only at d1 r1 b1 k1
    obtain ⟨c1, N1⟩ := monoTryLoop_in tn _ _ _ _ _ ht hd (hf _ (Nat.le_refl _))
      (fun y hy => hn y (Or.inr (Or.inr hy))) (fun y hy => hf y (by (try simp only at hy); omega))
    have dg1 : g1.drop = false := d1.trans hd
    obtain ⟨c2, N2⟩ := monoTryLoop_in hn' _ _ _ _ _ hh dg1 (hf _ (by omega))
      (fun y hy => hn y (Or.inr (Or.inl hy))) (fun y hy => hf y (by omega))
    have dg2 : g2.drop = false := d2.trans dg1
    refine ⟨by simp only [Gen.emitted]; rw [c2, c1], ?_⟩
    have N12 : NewIn P g g2 := NewIn.trans (g1 := g1) N1 N2 b1 k2
    refine NewIn.trans (NewIn.trans N12 (newIn_emit dg2 ?_) (by omega)
      (fun k hk => emitted_get_ne _ _ (by omega)))
      (newIn_emit (by simp only [emitted_drop]; exact dg2) ?_)
      (by simp only [emitted_bo]; omega) (fun k hk => emitted_get_ne _ _ (by simp only [emitted_bo] at hk ⊢; omega))
    rotate_left
    · exact ⟨by simp, RegsIn.nil _, ⟨hr, jmpIn_jmp0 P _, jmpIn_jmp0 P _⟩⟩
    refine ⟨by simp, fun p hp x hx => ?_, jmpIn_jmp0 P _⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        (simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
         rcases hx with rfl | rfl
         · exact hr
         · first | exact hf _ (by omega) | exact hn _ (Or.inl rfl))

/-- **The tries of `+coerce-soft`** (the fold of `+mono-try-call` over `req`): `cond` kept, the blocks
mention the tries' registers, their needs' registers and fresh ones. -/
theorem tries_in {fail : Nat} {P : Nat → Prop} : ∀ (l : List (Nat × Need)) (o : Nat) (g g' : Comp.Gen Map) (o' : Nat),
    (l.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) o : CM Map Nat) g = some (o', g') → g.drop = false →
    (∀ e ∈ l, P e.1 ∧ ∀ y, NMem e.2 y → P y) → (∀ y, g.re ≤ y → P y) → g'.cond = g.cond ∧ NewIn P g g'
  | [], o, g, g', o', h, _, _, _ => by
    rw [List.foldlM_nil, pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, newIn_of_bo rfl⟩
  | (r, n) :: l, o, g, g', o', h, hd, hl, hf => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bind_some h
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ h1
    obtain ⟨c1, N1⟩ := monoTryLoop_in (P := P) n r o g g1 o1 h1 hd (hl _ List.mem_cons_self).1
      (hl _ List.mem_cons_self).2 hf
    obtain ⟨d2, r2, b2, k2⟩ := tries_mono l o1 g1 g' o' h2
    obtain ⟨c2, N2⟩ := tries_in l o1 g1 g' o' h2 (d1.trans hd) (fun e he => hl e (List.mem_cons_of_mem _ he))
      (fun y hy => hf y (by omega))
    exact ⟨c2.trans c1, N1.trans N2 b1 k2⟩

/-- **What `+coerce-soft` makes, by its registers**: `cond` is kept; the entry need is distinct and each
of its registers is the code's or fresh; not dropping, the blocks it emits mention only registers of the
code's need and fresh ones. -/
theorem coerceSoftM_in {b : Bell} {rin : Option Noun} {np : NeedOrd} {ned nd : Need} {o first : Nat}
    {g g' : Comp.Gen Map} (h : coerceSoftM b rin np ned o g = some ((nd, first), g'))
    (dn : NDist ned) (hl : ∀ y, NMem ned y → y < g.re) :
    g'.cond = g.cond ∧ NDist nd ∧ (∀ y, NMem nd y → NMem ned y ∨ g.re ≤ y) ∧
      (g.drop = false → NewIn (fun y => NMem ned y ∨ g.re ≤ y) g g') := by
  unfold coerceSoftM at h
  obtain ⟨⟨nd1, req⟩, g1, h1, h⟩ := bind_some h
  obtain ⟨k, rfl, l1, new, rq, W⟩ := coerceSoftW_spec np ned [] g g1 nd1 req h1 dn hl
  rw [List.append_nil] at rq; subst rq
  obtain ⟨g0, g1', hget, h⟩ := bind_some h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Option.some.injEq,
    Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  have regs : ∀ y, NMem nd1 y → NMem ned y ∨ g.re ≤ y := fun y hy => by
    rcases W.regs y hy with ⟨_, h'⟩ | ⟨h', _⟩
    · exact Or.inl h'
    · exact Or.inr h'
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, W.dist, regs, fun _ => newIn_of_bo rfl⟩
  rename_i hn
  obtain ⟨⟨kon, rub⟩, g2, h2, h⟩ := bind_some h
  obtain ⟨fail, g3, h3, h⟩ := bind_some h
  rw [emit_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨first', g4, h4, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨m, e2⟩ := softConsM_frame _ 1 b.less _ g2 _ h2
  subst e2
  obtain ⟨lm, A, B⟩ := softConsM_in nd1 1 b.less _ _ kon rub h2
  simp only at lm
  obtain ⟨d4, r4, b4, k4⟩ := tries_mono req _ _ _ _ h4
  have T := fun (hd : g.drop = false) => tries_in (P := fun y => NMem ned y ∨ g.re ≤ y) req _ _ _ _ h4
    (by simp only [emitted_drop]; exact hd)
    (fun e he => by
      obtain ⟨_, s, e1, _, _⟩ := W.tries e he
      exact ⟨Or.inr e1, fun y hy => Or.inl (s y hy)⟩)
    (fun y hy => Or.inr (by simp only [emitted_re] at hy; omega))
  have hc : g4.cond = g.cond := by
    cases hd : g.drop
    · rw [(T hd).1]; rfl
    · exact absurd (Or.inr (by simpa using hd)) hn
  refine ⟨hc, W.dist, regs, fun hd => ?_⟩
  have Nf : NewIn (fun y => NMem ned y ∨ g.re ≤ y) g (({ { g with re := k } with re := m } : Comp.Gen Map).emitted
      ⟨[], kon, jumpOpR b rin (some rub) []⟩) :=
    newIn_emit hd ⟨by simp, A.mono fun y hy => hy.elim (fun h' => regs y h') (fun h' => Or.inr (by simp only at h'; omega)),
      finIn_jumpOpR b rin (B.elim (fun h' => regs rub h') (fun h' => Or.inr (by simp only at h'; omega)))⟩
  exact Nf.trans (T hd).2 (by simp only [emitted_bo]; omega) k4

end

section
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **F1 `FallRun` from the state `+coerce-soft` starts in**: not dropping, the code's need distinct
and below `re`, `unproxy` fixing the code's need and every register from `re` on, and the blocks after
it going down in a rank.  The entry need's facts and the unproxying of the new blocks are
`coerceSoftM_in`. -/
theorem fallRun_of_start {lib : Lib} {ρ : Nat → Nat} {b : Bell} {rin : Option Noun} {np : NeedOrd}
    {ned nd : Need} {o first : Nat} {g g' : Comp.Gen Map} {c' : Straight Map}
    (h : coerceSoftM b rin np ned o g = some ((nd, first), g'))
    (hs : toStraightF g'.cond g'.blocks nd first = some c')
    (hd : g.drop = false) (dn : NDist ned) (hl : ∀ y, NMem ned y → y < g.re)
    (hu : ∀ y, NMem ned y ∨ g.re ≤ y → unproxy g.cond y = y) (hD : DownRk ρ g'.blocks) :
    FallRun lib b (needToOrd ned) c' := by
  obtain ⟨hc, dnd, regs, N⟩ := coerceSoftM_in h dn hl
  refine fallRun_of h hs hd dn hl dnd (fun y hy => by rw [hc]; exact hu y (regs y hy)) hD (fun k h1 h2 => ?_)
  cases e : HoonMap.get g'.blocks k with
  | none => rfl
  | some bl =>
    simp only [Option.map_some]
    rw [unproxyBlob, renBlob_congr (v := id) (fun x hx => by rw [hc]; exact hu x hx) (N hd k h1 h2 bl e),
      renBlob_id]

end

/-! ## The passing subjects (track S11): `PassRun` from the state the final pass leaves -/

section Pass
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **Step (d), the plain code's frame from its entry** (kind C: a model of the run of the plain code;
OPEN; EXECUTED through `PassRun`, `softrun.py --pass`: there the pessimized run goes on at `o` in a
program with more blocks, on registers with more values, and ends as the plain one): from the entry
`o`, in any two programs that hold the unproxied blocks of `g` below `g.bo`, on any registers that hold
`x` as the code's need `ned` asks, the run is the same.  It holds when every register live at `o` is a
register of `ned` and the blocks reached from `o` lie below `g.bo` (`PesOpen.jmpLt`). -/
def PlainFrame (lib : Lib) (g : Comp.Gen Map) (ned : Need) (o : Nat) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun) (c1 c2 : Straight Map)
    (R1 R2 : Map (Option Noun)) (x : Noun),
    (∀ k, k < g.bo → HoonMap.get c1.blocks k = (HoonMap.get g.blocks k).map (unproxyBlob g.cond)) →
    (∀ k, k < g.bo → HoonMap.get c2.blocks k = (HoonMap.get g.blocks k).map (unproxyBlob g.cond)) →
    HoldsN ned R1 x → HoldsN ned R2 x →
    goJ lib O c1 gul st R1 t (jmp0 o) = goJ lib O c2 gul st R2 t (jmp0 o)

/-- (track S12) **The static facts that give `PlainFrame`** (kind C: facts of the compile state, decidable;
EXECUTED, `softrun.py --state` `ent` `jlt` `live`, 0 failures at the 112 pessimized finishes of the
registered corpus and the 10 of `pess0`): the entry `o` a label below `bo`, every jump below `bo`
(`JmpLt`, a field of `PesOpen`), and every register live at `o` in the unproxied blocks a register of
the code's need `ned`. -/
def PlainLive (g : Comp.Gen Map) (ned : Need) (o : Nat) : Prop :=
  o < g.bo ∧ JmpLt g ∧ ∀ y, Live (unpM g) o y → NMem ned y

/-- (track S12) **`PlainFrame` IS A THEOREM** of the static facts `PlainLive` (`goJ_live`, the frame by
liveness: the registers that hold the subject as `ned` asks agree on every register live at `o`). -/
theorem plainFrame_of {lib : Lib} {g : Comp.Gen Map} {ned : Need} {o : Nat} (h : PlainLive g ned o) :
    PlainFrame lib g ned o := by
  intro σ O st t gul c1 c2 R1 R2 x h1 h2 H1 H2
  refine goJ_live (bl := unpM g) (bo := g.bo) ?_ h.1 (fun k hk => by rw [h1 k hk, unpM, get_mapVals]; rfl)
    (fun k hk => by rw [h2 k hk, unpM, get_mapVals]; rfl) (fun y hy => holdsN_get ned H1 H2 (h.2.2 y hy))
  intro k b j hb hj
  rw [unpM, get_mapVals] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp only [renBlob, getJmps_renFin, List.mem_map] at hj
  obtain ⟨j0, hj0, rfl⟩ := hj
  exact h.2.1 k b0 j0 hb0 hj0

/-- **`PassRun` AS A THEOREM over the state the final pass leaves** (S10 7.1): the straight `c'` that
`+to-straight` makes of what `+coerce-soft` returns and the plain straight `c0` it makes of the state
before (`(finish ~)`) run alike at every subject both needs split: (a) both entries by `fallEntry_of`,
(b) the tries all fit (`coerceSoftM_go`, the pass half: the run reaches `o` on registers that hold the
subject as the code's need asks), (c) the blocks below `g.bo` are kept and `cond` too, (d) the plain
code's frame `PlainFrame` (kind C, open).  The state facts are those of `fallRun_of_start`, and the
plain blocks going down in a rank. -/
theorem passRun_of {lib : Lib} {ρ ρ0 : Nat → Nat} {b : Bell} {rin : Option Noun} {np : NeedOrd}
    {ned nd : Need} {o first : Nat} {g g' : Comp.Gen Map} {c' c0 : Straight Map}
    (h : coerceSoftM b rin np ned o g = some ((nd, first), g'))
    (hs : toStraightF g'.cond g'.blocks nd first = some c') (hs0 : toStraightF g.cond g.blocks ned o = some c0)
    (hd : g.drop = false) (dn : NDist ned) (hl : ∀ y, NMem ned y → y < g.re)
    (hu : ∀ y, NMem ned y ∨ g.re ≤ y → unproxy g.cond y = y) (hD : DownRk ρ g'.blocks)
    (hD0 : DownRk ρ0 g.blocks) (F : PlainFrame lib g ned o) :
    PassRun lib b c0 c' := by
  obtain ⟨hc, dnd, regs, N⟩ := coerceSoftM_in h dn hl
  have hU : ∀ k, g.bo ≤ k → k < g'.bo →
      (HoonMap.get g'.blocks k).map (unproxyBlob g'.cond) = HoonMap.get g'.blocks k := fun k h1 h2 => by
    cases e : HoonMap.get g'.blocks k with
    | none => rfl
    | some bl =>
      simp only [Option.map_some]
      rw [unproxyBlob, renBlob_congr (v := id) (fun x hx => by rw [hc]; exact hu x hx) (N hd k h1 h2 bl e),
        renBlob_id]
  have E := fallEntry_of (lib := lib) hs dnd (fun y hy => by rw [hc]; exact hu y (regs y hy)) hD hU
  have E0 := fallEntry_of (lib := lib) (g := g) hs0 dn (fun y hy => hu y (Or.inl hy)) hD0
    (fun k h1 h2 => absurd h2 (by omega))
  intro x _ a0 ha0 args ha σ O st t gul
  obtain ⟨cP, R, hR, hP, -, he⟩ := E σ O st x args t gul ha
  obtain ⟨cQ, R0, hR0, hQ, -, he0⟩ := E0 σ O st x a0 t gul ha0
  obtain ⟨-, P, hkeep⟩ := coerceSoftM_go (lib := lib) (O := O) (c := cP) (gul := gul) (st := st) h hd dn hl
    (fun k h1 h2 => by rw [hP, hU k h1 h2]) hR t
  obtain ⟨R', hR', -, e1⟩ := P (Comp.fits_of_holds ned hR0)
  rw [he, he0, e1]
  exact F σ O st t gul cP cQ R' R0 x (fun k hk => by rw [hP, hc, hkeep k hk]) (fun k _ => hQ k) hR' hR0

end Pass

/-! ## At the final pass -/

section Fin
variable {S : Type} [HoonSet S]

/-- **`PlainLive` at the final pass** (kind C; OPEN; EXECUTED, `softrun.py --state` `ent` `jlt` `live`, 0
failures; track S12: it was `PlainFrame` there, executed through `PassRun`, now a theorem of this,
`plainFrame_of`): the static facts of the state the final pass hands to `+to-straight` at `~` (after the
run, the input need, `+coerce-lazy`, `+soft-done` and the baked immediates; the stages of `RunLFSt`),
at its entry and the bake of its input need. -/
def PassFrame (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (tapS : Compiler.TreapMap Hoon.mugF SoftCall → List (Nat × SoftCall)) (nm : Nomm) (ord : NeedOrd)
    (less : Cape) (bake : Need → Need × List (Nat × Noun)) : Prop :=
  ∀ nex g1 nedFinal g2 u g3 g3' u' g4,
    runLCS2 (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) = some (nex, g1) →
    needOrdAllocRegs ord g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    softDone softEmit tapS g3 = some g3' →
    addOps nex.th.there ((bake nedFinal).2.map fun (r, v) => Pole.imm v r) g3' = some (u', g4) →
    PlainLive g4 (bake nedFinal).1 nex.th.there

/-- **F1 at the final pass on treaps**: the straight `finishLFCS2` makes at a pessimized need runs as
`FallRun` says at the need of the same finish at `~` (the code's need: the bake of a need of shape `ord`,
track S10), given the run's end
(`DFRunEnd`, the named premise of the `DefFirst` line: here only its `unp` field, `+coerce-lazy`'s
`re` and `cond` through `dfStages_coerce`) and `BakeRegs` of the bake; and (track S11) `PassRun` of
the finish at `~` and this one from the static facts `PassFrame` of the final state (kind C, open, executed; track S12: they give the plain code's frame, `plainFrame_of`). -/
theorem fallRun_finishLFCS2_treap {lib : Lib} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {b : Bell} {np : NeedOrd}
    {c' : Straight (Compiler.TreapMap Hoon.mugF)}
    (hR : DFRunEnd (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm) (hB : BakeRegs bake)
    (h : finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake (some (b, np)) = some c') :
    ∃ ned : Need, (∀ c0 : Straight (Compiler.TreapMap Hoon.mugF),
        finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake Option.none = some c0 →
        c0.need = needToOrd ned) ∧ (∃ nedF : Need, needToOrd nedF = ord ∧ ned = (bake nedF).1) ∧
      FallRun lib b (needToOrd ned) c' ∧
      (PassFrame (S := S) env snd Compiler.TreapMap.tap nm ord less bake →
        ∀ c0 : Straight (Compiler.TreapMap Hoon.mugF),
        finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake Option.none = some c0 →
        PassRun lib b c0 c') := by
  have h' := h
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  obtain ⟨⟨nedF, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, l2, dF, mF⟩ := needOrdAllocRegs_spec ord g1.g g2 nedF h2
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  have hD := (runLFSt_treap (S := S) (bake := bake) (pes := some (b, np)) nex g1 nedF g2 u g3 g3' u' g4
    h1 h2 h3 h4 h5)
  obtain ⟨⟨ρ0, D0⟩, -⟩ := (runLFSt_treap (S := S) (bake := bake) (pes := Option.none) nex g1 nedF g2 u g3 g3' u' g4
    h1 h2 h3 h4 h5)
  have PF := fun (F : PassFrame (S := S) env snd Compiler.TreapMap.tap nm ord less bake) =>
    plainFrame_of (lib := lib) (F nex g1 nedF g2 u g3 g3' u' g4 h1 h2 h3 h4 h5)
  have hc0 : ∀ c0 : Straight (Compiler.TreapMap Hoon.mugF),
      finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake Option.none = some c0 →
      toStraightF g4.cond g4.blocks (bake nedF).1 nex.th.there = some c0 := fun c0 h0 => by
    unfold finishLFCS2 at h0
    rw [h1] at h0
    dsimp only [Option.bind_some] at h0
    rw [if_neg ha, h2] at h0
    dsimp only [Option.bind_some] at h0
    rw [h3] at h0
    dsimp only [Option.bind_some] at h0
    rw [h4] at h0
    dsimp only [Option.bind_some] at h0
    rw [h5] at h0
    dsimp only [Option.bind_some] at h0
    exact h0
  obtain ⟨⟨⟨nd, first⟩, g'⟩, hc, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ρ, D⟩, -⟩ := hD _ _ hc
  obtain ⟨-, eC, lC⟩ := dfStages_coerce h1 h2 h3 (hR nex g1 h1)
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, -, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) P.rg h2
  obtain ⟨R3, -⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedF less _ _).q _ _ _ h3)
  obtain ⟨R3', -⟩ := softDoneSt_treap (S := S) nex g1 nedF g2 u g3 g3' h1 h2 h3 h4 R3
  have d3 : g3'.drop = false := R3'.drop
  have r3 : g3.g.re ≤ g3'.re := softDone_re h4
  have c3 : g3'.cond = g1.g.cond := by
    rw [kc_softDone softEmit (fun o s => kc_softEmit o s) _ g3 g3' h4, eC]
  obtain ⟨bl, -, rfl⟩ := addOps_spec h5 d3
  obtain ⟨dB, mB⟩ := bake_need hB dF
  have hl4 : ∀ y, NMem (bake nedF).1 y → y < g3'.re := fun y hy => by
    have := (mF y (mB y hy)).2; show y < g3'.re; omega
  have hu4 : ∀ y, NMem (bake nedF).1 y ∨ g3'.re ≤ y → unproxy g3'.cond y = y := fun y hy => by
    show unproxy g3'.cond y = y
    rw [c3]
    refine (hR nex g1 h1).unp y (Or.inl ?_)
    rcases hy with hy | hy
    · exact (mF y (mB y hy)).1
    · show g1.g.re ≤ y
      omega
  exact ⟨(bake nedF).1, fun c0 h0 => SccLoop.toStraightF_need _ _ _ _ _ (hc0 c0 h0),
    ⟨nedF, Comp.needOrdAllocRegs_ord ord g1.g g2 nedF h2, rfl⟩,
    fallRun_of_start hc hs d3 (nDist_of_distinct dB) hl4 hu4 D,
    fun F c0 h0 => passRun_of hc hs (hc0 c0 h0) d3 (nDist_of_distinct dB) hl4 hu4 D D0 (PF F)⟩

end Fin

#check @NewIn
#check @newIn_of_bo
#check @NewIn.trans
#check @newIn_emit
#check @jmpIn_jmp0
#check @softConsM_in
#check @monoTryLoop_in
#check @tries_in
#check @coerceSoftM_in
#check @fallRun_of_start
#check @fallRun_finishLFCS2_treap
#check @PassFrame
#print axioms coerceSoftM_in
#print axioms fallRun_of_start
#print axioms fallRun_finishLFCS2_treap
#check @PlainFrame
#check @PlainLive
#check @plainFrame_of
#print axioms plainFrame_of
#check @passRun_of
#print axioms passRun_of

end Glue
end SkaModel
end Formalization
