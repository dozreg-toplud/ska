import lemmas.Ska.DefFirstRunCoerce

/-!
# `DefFirst` at the finish: the blocks of `+mono-try-call` (track O49d)

README Gaps (track O49).  The tries of `+coerce-soft` (`coerceSoftM`, the stage `pes`) and of
`+soft-emit` (the stage `softDone`, the try path) are chains of `monoTryLoop` blocks: at each part a
`%clq` of the register to `fail` or to a block that takes it apart (`%hed`, `%tal`, the move into a
`%both`'s register) and goes on to the parts, the last part to `o`.  `tryLoop_live`: in any later map
that keeps these blocks, a register live at the chain's first block is the register tried, or live
at `fail`, or live at `o` and no register of the need (every path to `o` defines all of them).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `+emit` with `drop` off (`emit_eq` of `DownParVSoft.lean`, by fields). -/
theorem emit_put {g g' : Comp.Gen Map} {b : Blob} {o : Nat} (hd : g.drop = false)
    (h : (emit b : CM Map Nat) g = some (o, g')) :
    o = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.drop = g.drop ∧ g'.blocks = HoonMap.put g.blocks g.bo b ∧ g'.cond = g.cond := by
  obtain ⟨rfl, rfl⟩ := emit_eq h hd; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem emit_re {g g' : Comp.Gen Map} {b : Blob} {o : Nat} (hd : g.drop = false)
    (h : (emit b : CM Map Nat) g = some (o, g')) : g'.re = g.re := by
  obtain ⟨rfl, rfl⟩ := emit_eq h hd; rfl

/-- **A relation with the inversion of `Live`** at the blocks of `bl` (track O49i): `Live bl` itself
(`liveInv_live`), or liveness by paths of bounded length (`liveInv_depth`, `DefFirstRunTryStep.lean`),
for an induction on the path.  The chain lemmas below hold for any such relation. -/
def LiveInv (bl : Map Blob) (Lv : Nat → Nat → Prop) : Prop :=
  ∀ k y, Lv k y → ∃ b, HoonMap.get bl k = some b ∧
    (BlockRF b y ∨ ∃ j ∈ getJmps b.fin, Lv j.there y ∧ y ∉ blockDefs b)

theorem liveInv_live (bl : Map Blob) : LiveInv bl (Live bl) := fun _ _ h => live_iff.mp h

/-- The block a try emits last: `%clq` of `r` to `os` or to `fail`. -/
theorem live_clq {bl : Map Blob} {Lv : Nat → Nat → Prop} (hL : LiveInv bl Lv) {x r os fail y : Nat}
    (hb : HoonMap.get bl x = some ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩) (h : Lv x y) :
    y = r ∨ Lv os y ∨ Lv fail y := by
  rcases hL _ _ h with ⟨b, hb', hr | ⟨j, hj, hl, -⟩⟩ <;> rw [hb] at hb' <;> cases hb'
  · rcases hr.2 with h | ⟨-, h⟩
    · exact h.elim
    · exact Or.inl (by simpa [finRegs, jmpRegs, jmp0] using h)
  · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hl)

/-- A block of ops reading only `r`, hopping to `nx` with no argument. -/
theorem live_hop {bl : Map Blob} {Lv : Nat → Nat → Prop} (hL : LiveInv bl Lv) {x r nx y : Nat} {A : List Pole}
    (hb : HoonMap.get bl x = some ⟨[], A, Termin.hop (jmp0 nx)⟩) (hA : ∀ op ∈ A, ∀ z, z ∈ aliasReads op → z = r)
    (h : Lv x y) : y = r ∨ (Lv nx y ∧ y ∉ defsOf A) := by
  rcases hL _ _ h with ⟨b, hb', hr | ⟨j, hj, hl, hd⟩⟩ <;> rw [hb] at hb' <;> cases hb'
  · rcases hr.2 with h | ⟨-, h⟩
    · exact Or.inl (opsRF_reads (· = r) A hA y h)
    · simp [finRegs, jmpRegs, jmp0] at h
  · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst hj
    exact Or.inr ⟨hl, fun e => hd (by simp only [blockDefs, List.nil_append]; exact e)⟩

/-- `re` keeps the blocks, `bo` and `drop`. -/
theorem re_keep {g g' : Comp.Gen Map} {r : Nat} (h : (re : CM Map Nat) g = some (r, g')) :
    g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g'.cond = g.cond := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The blocks of `monoTryLoop fail n r o`**: the blocks below the start's `bo` kept, and in any
map `bl` that has the blocks the loop emitted, a register live at the label it returns is `r`, or
live at `fail`, or live at `o` and no register of `n`. -/
theorem tryLoop_live (fail : Nat) : ∀ (n : Need) (r o : Nat) (g g' : Comp.Gen Map) (x : Nat),
    g.drop = false → (monoTryLoop fail n r o : CM Map Nat) g = some (x, g') →
    g'.cond = g.cond ∧ (∀ k, (k < g.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧ g.bo ≤ g'.bo ∧
    g'.drop = g.drop ∧ (g.re ≤ g'.re ∧ ∀ k b, g.bo ≤ k → k < g'.bo → HoonMap.get g'.blocks k = some b →
      BlobIn (fun y => y = r ∨ NMem n y ∨ g.re ≤ y) b ∧ ∀ y ∈ blockDefs b, NMem n y ∨ g.re ≤ y) ∧
    ∀ (u : Nat → Nat) (bl : Map Blob) (Lv : Nat → Nat → Prop), LiveInv bl Lv →
      (∀ y, (NMem n y ∨ g.re ≤ y) → u y = y) →
      (∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get bl k = (HoonMap.get g'.blocks k).map (renBlob u)) →
      ∀ y, Lv x y → y = u r ∨ Lv fail y ∨ (Lv o y ∧ ¬ NMem n y) := by
  intro n
  induction n with
  | none =>
    intro r o g g' x _ h
    simp only [monoTryLoop, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, ⟨Nat.le_refl _, fun k b h1 h2 => absurd h2 (by omega)⟩,
      fun _ _ _ _ _ _ y hy => Or.inr (Or.inr ⟨hy, id⟩)⟩
  | this rn =>
    intro r o g g' x hd h
    simp only [monoTryLoop] at h
    split at h
    · cases h
    have er := emit_re hd h
    obtain ⟨rfl, e1, e3, e5, c5⟩ := emit_put hd h
    refine ⟨c5, fun k hk => by rw [e5, HoonMap.get_put, if_neg (by omega)], by omega, e3,
      ⟨by omega, fun k b h1 h2 hb => ?_⟩, fun u bl Lv hL hu hbl y hy => ?_⟩
    · have ek : k = g.bo := by omega
      subst ek
      rw [e5, HoonMap.get_put, if_pos rfl] at hb
      cases hb
      refine And.intro (And.intro (fun x hx => absurd hx List.not_mem_nil) (And.intro ?_ (jmpIn_jmp0 _ _)))
        fun y hy => ?_
      · intro p hp z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        simp only [Comp.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
      · simp [blockDefs, aliasDst] at hy
        exact Or.inl hy
    have hb : HoonMap.get bl g.bo = some ⟨[], [Pole.mov (u r) rn], Termin.hop (jmp0 o)⟩ := by
      rw [hbl _ (Nat.le_refl _) (by omega), e5, HoonMap.get_put, if_pos rfl]
      simp [renBlob, renPole, renFin, renJmp, jmp0, hu rn (Or.inl (by simp [NMem]))]
    rcases live_hop hL hb (fun op hop z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop; subst hop; exact reads_mov.mp hz) hy with
      e | ⟨hl, hd'⟩
    · exact Or.inl e
    · exact Or.inr (Or.inr ⟨hl, fun e => hd' (by simp only [NMem] at e; simp [defsOf_mov, e])⟩)
  | pair h t ihh iht =>
    intro r o g g' x hd hs
    simp only [monoTryLoop] at hs
    obtain ⟨rt, g1, h1, hs⟩ := bind_some hs
    obtain ⟨rh, g2, h2, hs⟩ := bind_some hs
    obtain ⟨ot, g3, h3, hs⟩ := bind_some hs
    obtain ⟨oh, g4, h4, hs⟩ := bind_some hs
    obtain ⟨os, g5, h5, hs⟩ := bind_some hs
    obtain ⟨b1, bo1, d1, c1⟩ := re_keep h1
    obtain ⟨b2, bo2, d2, c2⟩ := re_keep h2
    have r1 : rt = g.re ∧ g1.re = g.re + 1 := by
      rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨e1, e2⟩ := h1; subst e2; exact ⟨e1.symm, rfl⟩
    have r2 : rh = g1.re ∧ g2.re = g1.re + 1 := by
      rw [re_apply] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨e1, e2⟩ := h2; subst e2; exact ⟨e1.symm, rfl⟩
    have d2' : g2.drop = false := by rw [d2, d1]; exact hd
    obtain ⟨Tc, T1, T2, T3, ⟨TN1, TN2⟩, TL⟩ := iht rt o g2 g3 ot d2' h3
    obtain ⟨Hc, H1, H2, H3, ⟨HN1, HN2⟩, HL⟩ := ihh rh ot g3 g4 oh (by rw [T3]; exact d2') h4
    have d4 : g4.drop = false := by rw [H3, T3]; exact d2'
    have er5 := emit_re d4 h5
    obtain ⟨rfl, e51, e53, e55, c55⟩ := emit_put d4 h5
    have er6 := emit_re (by rw [e53]; exact d4) hs
    obtain ⟨rfl, e61, e63, e65, c65⟩ := emit_put (by rw [e53]; exact d4) hs
    have k4 : ∀ k, (k < g4.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g4.blocks k := fun k hk => by
      rw [e65, HoonMap.get_put, if_neg (by omega), e55, HoonMap.get_put, if_neg (by omega)]
    refine ⟨by rw [c65, c55, Hc, Tc, c2, c1], fun k hk => ?_, by omega, by rw [e63, e53, H3, T3, d2, d1], ⟨by omega, fun k b k1 k2 hb => ?_⟩,
      fun u bl Lv hL hu hbl y hy => ?_⟩
    · rw [k4 k (by omega), H1 k (by omega), T1 k (by omega), b2, b1]
    · by_cases c5 : k = g5.bo
      · subst c5
        rw [e65, HoonMap.get_put, if_pos rfl] at hb; cases hb
        exact And.intro (And.intro (fun x hx => absurd hx List.not_mem_nil)
          (And.intro (fun p hp => absurd hp List.not_mem_nil)
            (And.intro (Or.inl rfl) (And.intro (jmpIn_jmp0 _ _) (jmpIn_jmp0 _ _)))))
          fun y hy => by simp [blockDefs] at hy
      by_cases c4 : k = g4.bo
      · subst c4
        rw [e65, HoonMap.get_put, if_neg (by omega), e55, HoonMap.get_put, if_pos rfl] at hb; cases hb
        refine And.intro (And.intro (fun x hx => absurd hx List.not_mem_nil) (And.intro ?_ (jmpIn_jmp0 _ _)))
          fun y hy => ?_
        · intro p hp z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> simp only [Comp.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
            rcases hz with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inl rfl | (right; right; omega)
        · simp only [blockDefs, List.nil_append, List.filterMap_cons, aliasDst, List.filterMap_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> first | exact Or.inl rfl | (right; omega)
      rw [k4 k (by omega)] at hb
      by_cases c3 : g3.bo ≤ k
      · obtain ⟨Bi, Bd⟩ := HN2 k b c3 (by omega) hb
        refine ⟨Bi.mono fun y e => ?_, fun y hy => ?_⟩
        · rcases e with e | e | e
          · right; right; omega
          · exact Or.inr (Or.inl (Or.inl e))
          · right; right; omega
        · rcases Bd y hy with e | e
          · exact Or.inl (Or.inl e)
          · right; omega
      · rw [H1 k (Or.inl (by omega))] at hb
        obtain ⟨Bi, Bd⟩ := TN2 k b (by omega) (by omega) hb
        refine ⟨Bi.mono fun y e => ?_, fun y hy => ?_⟩
        · rcases e with e | e | e
          · right; right; omega
          · exact Or.inr (Or.inl (Or.inr e))
          · right; right; omega
        · rcases Bd y hy with e | e
          · exact Or.inl (Or.inr e)
          · right; omega
    have uh : u rh = rh := hu rh (Or.inr (by omega))
    have ut : u rt = rt := hu rt (Or.inr (by omega))
    have hx : HoonMap.get bl g5.bo = some ⟨[], [], Termin.clq (u r) (jmp0 g4.bo) (jmp0 fail)⟩ := by
      rw [hbl _ (by omega) (by omega), e65, HoonMap.get_put, if_pos rfl]
      simp [renBlob, renFin, renJmp, jmp0]
    have hos : HoonMap.get bl g4.bo = some ⟨[], [Pole.hed (u r) rh, Pole.tal (u r) rt], Termin.hop (jmp0 oh)⟩ := by
      rw [hbl _ (by omega) (by omega), e65, HoonMap.get_put, if_neg (by omega), e55, HoonMap.get_put, if_pos rfl]
      simp [renBlob, renPole, renFin, renJmp, jmp0, uh, ut]
    have FH : ∀ k, g3.bo ≤ k → k < g4.bo → HoonMap.get bl k = (HoonMap.get g4.blocks k).map (renBlob u) := fun k _ b =>
      by rw [hbl k (by omega) (by omega), k4 k (Or.inl b)]
    have FT : ∀ k, g2.bo ≤ k → k < g3.bo → HoonMap.get bl k = (HoonMap.get g3.blocks k).map (renBlob u) := fun k _ b =>
      by rw [hbl k (by omega) (by omega), k4 k (by omega), H1 k (Or.inl b)]
    rcases live_clq hL hx hy with e | hl | hl
    · exact Or.inl e
    · rcases live_hop hL hos (fun op hop z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl
        · exact reads_hed.mp hz
        · exact reads_tal.mp hz) hl with e | ⟨hl, hd'⟩
      · exact Or.inl e
      · have hdy : y ≠ rh ∧ y ≠ rt := by simpa [defsOf, aliasDst] using hd'
        rcases HL u bl Lv hL (fun y hy => hu y (hy.imp (fun m => by simp only [NMem]; first | exact Or.inl m | exact Or.inr m | exact Or.inr (Or.inl m) | exact Or.inr (Or.inr m)) (fun h => by omega)))
          FH y hl with e | hf | ⟨hl, nh⟩
        · exact absurd (e.trans uh) hdy.1
        · exact Or.inr (Or.inl hf)
        rcases TL u bl Lv hL (fun y hy => hu y (hy.imp (fun m => by simp only [NMem]; first | exact Or.inl m | exact Or.inr m | exact Or.inr (Or.inl m) | exact Or.inr (Or.inr m)) (fun h => by omega)))
          FT y hl with e | hf | ⟨hl, nt⟩
        · exact absurd (e.trans ut) hdy.2
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr ⟨hl, fun e => e.elim nh nt⟩)
    · exact Or.inr (Or.inl hl)
  | both rn h t ihh iht =>
    intro r o g g' x hd hs
    simp only [monoTryLoop] at hs
    obtain ⟨rt, g1, h1, hs⟩ := bind_some hs
    obtain ⟨rh, g2, h2, hs⟩ := bind_some hs
    obtain ⟨ot, g3, h3, hs⟩ := bind_some hs
    obtain ⟨oh, g4, h4, hs⟩ := bind_some hs
    split at hs
    · cases hs
    obtain ⟨os, g5, h5, hs⟩ := bind_some hs
    obtain ⟨b1, bo1, d1, c1⟩ := re_keep h1
    obtain ⟨b2, bo2, d2, c2⟩ := re_keep h2
    have r1 : rt = g.re ∧ g1.re = g.re + 1 := by
      rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨e1, e2⟩ := h1; subst e2; exact ⟨e1.symm, rfl⟩
    have r2 : rh = g1.re ∧ g2.re = g1.re + 1 := by
      rw [re_apply] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨e1, e2⟩ := h2; subst e2; exact ⟨e1.symm, rfl⟩
    have d2' : g2.drop = false := by rw [d2, d1]; exact hd
    obtain ⟨Tc, T1, T2, T3, ⟨TN1, TN2⟩, TL⟩ := iht rt o g2 g3 ot d2' h3
    obtain ⟨Hc, H1, H2, H3, ⟨HN1, HN2⟩, HL⟩ := ihh rh ot g3 g4 oh (by rw [T3]; exact d2') h4
    have d4 : g4.drop = false := by rw [H3, T3]; exact d2'
    have er5 := emit_re d4 h5
    obtain ⟨rfl, e51, e53, e55, c55⟩ := emit_put d4 h5
    have er6 := emit_re (by rw [e53]; exact d4) hs
    obtain ⟨rfl, e61, e63, e65, c65⟩ := emit_put (by rw [e53]; exact d4) hs
    have k4 : ∀ k, (k < g4.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g4.blocks k := fun k hk => by
      rw [e65, HoonMap.get_put, if_neg (by omega), e55, HoonMap.get_put, if_neg (by omega)]
    refine ⟨by rw [c65, c55, Hc, Tc, c2, c1], fun k hk => ?_, by omega, by rw [e63, e53, H3, T3, d2, d1], ⟨by omega, fun k b k1 k2 hb => ?_⟩,
      fun u bl Lv hL hu hbl y hy => ?_⟩
    · rw [k4 k (by omega), H1 k (by omega), T1 k (by omega), b2, b1]
    · by_cases c5 : k = g5.bo
      · subst c5
        rw [e65, HoonMap.get_put, if_pos rfl] at hb; cases hb
        exact And.intro (And.intro (fun x hx => absurd hx List.not_mem_nil)
          (And.intro (fun p hp => absurd hp List.not_mem_nil)
            (And.intro (Or.inl rfl) (And.intro (jmpIn_jmp0 _ _) (jmpIn_jmp0 _ _)))))
          fun y hy => by simp [blockDefs] at hy
      by_cases c4 : k = g4.bo
      · subst c4
        rw [e65, HoonMap.get_put, if_neg (by omega), e55, HoonMap.get_put, if_pos rfl] at hb; cases hb
        refine And.intro (And.intro (fun x hx => absurd hx List.not_mem_nil) (And.intro ?_ (jmpIn_jmp0 _ _)))
          fun y hy => ?_
        · intro p hp z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp only [Comp.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
            rcases hz with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl (Or.inl rfl)) | (right; right; omega)
        · simp only [blockDefs, List.nil_append, List.filterMap_cons, aliasDst, List.filterMap_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> first | exact Or.inl (Or.inl rfl) | (right; omega)
      rw [k4 k (by omega)] at hb
      by_cases c3 : g3.bo ≤ k
      · obtain ⟨Bi, Bd⟩ := HN2 k b c3 (by omega) hb
        refine ⟨Bi.mono fun y e => ?_, fun y hy => ?_⟩
        · rcases e with e | e | e
          · right; right; omega
          · exact Or.inr (Or.inl (Or.inr (Or.inl e)))
          · right; right; omega
        · rcases Bd y hy with e | e
          · exact Or.inl (Or.inr (Or.inl e))
          · right; omega
      · rw [H1 k (Or.inl (by omega))] at hb
        obtain ⟨Bi, Bd⟩ := TN2 k b (by omega) (by omega) hb
        refine ⟨Bi.mono fun y e => ?_, fun y hy => ?_⟩
        · rcases e with e | e | e
          · right; right; omega
          · exact Or.inr (Or.inl (Or.inr (Or.inr e)))
          · right; right; omega
        · rcases Bd y hy with e | e
          · exact Or.inl (Or.inr (Or.inr e))
          · right; omega
    have uh : u rh = rh := hu rh (Or.inr (by omega))
    have ut : u rt = rt := hu rt (Or.inr (by omega))
    have hx : HoonMap.get bl g5.bo = some ⟨[], [], Termin.clq (u r) (jmp0 g4.bo) (jmp0 fail)⟩ := by
      rw [hbl _ (by omega) (by omega), e65, HoonMap.get_put, if_pos rfl]
      simp [renBlob, renFin, renJmp, jmp0]
    have hos : HoonMap.get bl g4.bo =
        some ⟨[], [Pole.hed (u r) rh, Pole.tal (u r) rt, Pole.mov (u r) rn], Termin.hop (jmp0 oh)⟩ := by
      rw [hbl _ (by omega) (by omega), e65, HoonMap.get_put, if_neg (by omega), e55, HoonMap.get_put, if_pos rfl]
      simp [renBlob, renPole, renFin, renJmp, jmp0, uh, ut, hu rn (Or.inl (by simp [NMem]))]
    have FH : ∀ k, g3.bo ≤ k → k < g4.bo → HoonMap.get bl k = (HoonMap.get g4.blocks k).map (renBlob u) := fun k _ b =>
      by rw [hbl k (by omega) (by omega), k4 k (Or.inl b)]
    have FT : ∀ k, g2.bo ≤ k → k < g3.bo → HoonMap.get bl k = (HoonMap.get g3.blocks k).map (renBlob u) := fun k _ b =>
      by rw [hbl k (by omega) (by omega), k4 k (by omega), H1 k (Or.inl b)]
    rcases live_clq hL hx hy with e | hl | hl
    · exact Or.inl e
    · rcases live_hop hL hos (fun op hop z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl | rfl
        · exact reads_hed.mp hz
        · exact reads_tal.mp hz
        · exact reads_mov.mp hz) hl with e | ⟨hl, hd'⟩
      · exact Or.inl e
      · have hdy : y ≠ rh ∧ y ≠ rt ∧ y ≠ rn := by simpa [defsOf, aliasDst] using hd'
        rcases HL u bl Lv hL (fun y hy => hu y (hy.imp (fun m => by simp only [NMem]; first | exact Or.inl m | exact Or.inr m | exact Or.inr (Or.inl m) | exact Or.inr (Or.inr m)) (fun h => by omega)))
          FH y hl with e | hf | ⟨hl, nh⟩
        · exact absurd (e.trans uh) hdy.1
        · exact Or.inr (Or.inl hf)
        rcases TL u bl Lv hL (fun y hy => hu y (hy.imp (fun m => by simp only [NMem]; first | exact Or.inl m | exact Or.inr m | exact Or.inr (Or.inl m) | exact Or.inr (Or.inr m)) (fun h => by omega)))
          FT y hl with e | hf | ⟨hl, nt⟩
        · exact absurd (e.trans ut) hdy.2.1
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr ⟨hl, fun e => e.elim hdy.2.2 fun e => e.elim nh nt⟩)
    · exact Or.inr (Or.inl hl)

/-- **A chain of tries** (`+coerce-soft`'s over `req`, `+soft-emit`'s over `tries`): each element `a`
tried in `R a` for `Nd a`, the first one going on to `o`, all failing to `fail`.  In any map that has
the blocks emitted, a register live at the chain's last label is a tried register, or live at
`fail`, or live at `o` and of no tried need. -/
theorem tryFold_live {α : Type} (R : α → Nat) (Nd : α → Need) (fail : Nat) : ∀ (l : List α) (o : Nat)
    (g g' : Comp.Gen Map) (x : Nat), g.drop = false →
    (l.foldlM (fun nxt a => monoTryCall (Nd a) nxt (R a) fail) o : CM Map Nat) g = some (x, g') →
    g'.cond = g.cond ∧ (∀ k, (k < g.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧ g.bo ≤ g'.bo ∧
    g'.drop = g.drop ∧ (g.re ≤ g'.re ∧ ∀ k b, g.bo ≤ k → k < g'.bo → HoonMap.get g'.blocks k = some b →
      BlobIn (fun y => (∃ a ∈ l, y = R a ∨ NMem (Nd a) y) ∨ g.re ≤ y) b ∧
      ∀ y ∈ blockDefs b, (∃ a ∈ l, NMem (Nd a) y) ∨ g.re ≤ y) ∧
    ∀ (u : Nat → Nat) (bl : Map Blob) (Lv : Nat → Nat → Prop), LiveInv bl Lv →
      (∀ y, ((∃ a ∈ l, NMem (Nd a) y) ∨ g.re ≤ y) → u y = y) →
      (∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get bl k = (HoonMap.get g'.blocks k).map (renBlob u)) →
      ∀ y, Lv x y → (∃ a ∈ l, y = u (R a)) ∨ Lv fail y ∨ (Lv o y ∧ ∀ a ∈ l, ¬ NMem (Nd a) y) := by
  intro l
  induction l with
  | nil =>
    intro o g g' x _ h
    simp only [List.foldlM_nil, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, ⟨Nat.le_refl _, fun k b h1 h2 => absurd h2 (by omega)⟩,
      fun _ _ _ _ _ _ y hy => Or.inr (Or.inr ⟨hy, nofun⟩)⟩
  | cons a rest ih =>
    intro o g g' x hd h
    simp only [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h⟩ := bind_some h
    obtain ⟨Ac, A1, A2, A3, ⟨AN1, AN2⟩, AL⟩ := tryLoop_live fail (Nd a) (R a) o g g1 o1 hd h1
    obtain ⟨Bc, B1, B2, B3, ⟨BN1, BN2⟩, BL⟩ := ih o1 g1 g' x (by rw [A3]; exact hd) h
    refine ⟨by rw [Bc, Ac], fun k hk => by rw [B1 k (by omega), A1 k (by omega)], by omega, by rw [B3, A3],
      ⟨by omega, fun k b k1 k2 hb => ?_⟩, fun u bl Lv hL hu hbl y hy => ?_⟩
    · by_cases c : g1.bo ≤ k
      · obtain ⟨Bi, Bd⟩ := BN2 k b c k2 hb
        refine ⟨Bi.mono fun y e => ?_, fun y hy => ?_⟩
        · rcases e with ⟨a', ha', e⟩ | e
          · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', e⟩
          · right; omega
        · rcases Bd y hy with ⟨a', ha', e⟩ | e
          · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', e⟩
          · right; omega
      · rw [B1 k (Or.inl (by omega))] at hb
        obtain ⟨Bi, Bd⟩ := AN2 k b k1 (by omega) hb
        refine ⟨Bi.mono fun y e => ?_, fun y hy => ?_⟩
        · rcases e with e | e | e
          · exact Or.inl ⟨a, List.mem_cons_self, Or.inl e⟩
          · exact Or.inl ⟨a, List.mem_cons_self, Or.inr e⟩
          · exact Or.inr e
        · rcases Bd y hy with e | e
          · exact Or.inl ⟨a, List.mem_cons_self, e⟩
          · exact Or.inr e
    rcases BL u bl Lv hL (fun y hy => hu y (hy.imp (fun ⟨a', ha', e⟩ => ⟨a', List.mem_cons_of_mem _ ha', e⟩)
        (fun h => by omega))) (fun k a b => hbl k (by omega) b) y hy with ⟨a', ha', e⟩ | hf | ⟨hl, hn⟩
    · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', e⟩
    · exact Or.inr (Or.inl hf)
    rcases AL u bl Lv hL (fun y hy => hu y (hy.imp (fun h => ⟨a, List.mem_cons_self, h⟩) id))
      (fun k a b => by rw [hbl k a (by omega), B1 k (Or.inl b)]) y hl with e | hf | ⟨hl, hn1⟩
    · exact Or.inl ⟨a, List.mem_cons_self, e⟩
    · exact Or.inr (Or.inl hf)
    · refine Or.inr (Or.inr ⟨hl, fun a' ha' => ?_⟩)
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact hn1
      · exact hn a' ha'

#check @emit_put
#check @emit_re
#check @LiveInv
#check @liveInv_live
#check @live_clq
#check @live_hop
#check @re_keep
#check @tryLoop_live
#check @tryFold_live

end Raw
end SkaModel
end Formalization
