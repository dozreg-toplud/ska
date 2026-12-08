import lemmas.Ska.DefFirstRunRegion

/-!
# The flag branch of `+soft-emit`, and the parts of the try step both branches share (track O49k)

At an entry with tries whose `+soft-free` fails, `+soft-emit` puts the tries BEFORE the key (`flag`,
`softFlag`): the head sets the flag `f0` and hops to the first try; each try (`+soft-try`, `softTry`)
fetches its need into fresh registers and on success passes them and the previous flag to its merge
block, on failure zeros and `1`; the merges take the tried need's registers and the next flag as
parameters, the last one hops to the key; `last` tests the last flag.  **`softFlagLoop_live`**: a
register live at the first try is a tried source, `f0`, or live at the key and of no tried need and no
flag (over any `LiveInv` relation and a renaming, as `tryFold_live`).

The rest is shared by both branches of the step (`softInv_k1`, `DefFirstRunK1.lean`):
`softFreeF_agree` (the walk of `+soft-free` reads only the labels of a predicate closed under the
jumps: below `bo`, and at kind 0 not `plain`), `softClaim_of` (the induction on the path over the old
labels: outside the region and `last` a register live in the new virtual form is live in the old one,
in the region or at `last` it is that or one of the branch's own reads; the special labels, the head
and at kind 0 `plain`, and `last` are the branch's own cases), and
`softInv_of_step` (`SoftInv` after the entry from the claim at the entry and the new definitions).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The chain of `flag` -/

/-- **One try of `flag`** (`+soft-try src ned pre f nxt`): the blocks below the start's `bo` kept; the
new blocks define registers of `ned`, the flag `f`, or fresh ones; in any map `bl` that has the blocks
emitted, renamed by `u` (which keeps `ned`'s registers, `f`, `pre` and the fresh ones), a register live
at the label returned is the source `u src`, the previous flag `pre`, or live at `nxt` and neither a
register of `ned` nor `f`. -/
theorem softTry_live {src : Nat} {ned : Need} {pre f nxt : Nat} {g g' : Comp.Gen Map} {x : Nat}
    (hd : g.drop = false) (h : (softTry src ned pre f nxt : CM Map Nat) g = some (x, g')) :
    g'.cond = g.cond ∧ (∀ k, (k < g.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧
    g.bo ≤ g'.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧
    (∀ k b, g.bo ≤ k → k < g'.bo → HoonMap.get g'.blocks k = some b →
      ∀ y ∈ blockDefs b, NMem ned y ∨ y = f ∨ g.re ≤ y) ∧
    ∀ (u : Nat → Nat) (bl : Map Blob) (Lv : Nat → Nat → Prop), LiveInv bl Lv →
      (∀ y, (NMem ned y ∨ y = f ∨ y = pre ∨ g.re ≤ y) → u y = y) →
      (∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get bl k = (HoonMap.get g'.blocks k).map (renBlob u)) →
      ∀ y, Lv x y → y = u src ∨ y = pre ∨ (Lv nxt y ∧ ¬ NMem ned y ∧ y ≠ f) := by
  unfold softTry at h
  obtain ⟨mg, g1, h1, h⟩ := bind_some h
  obtain ⟨tem, g2, h2, h⟩ := bind_some h
  obtain ⟨good, g3, h3, h⟩ := bind_some h
  obtain ⟨zero, g4, h4, h⟩ := bind_some h
  obtain ⟨one, g5, h5, h⟩ := bind_some h
  obtain ⟨bad, g6, h6, h⟩ := bind_some h
  have r1 := emit_re hd h1
  obtain ⟨rfl, o1, d1, b1, c1⟩ := emit_put hd h1
  obtain ⟨⟨k2, e2⟩, -, -, T2⟩ := needOrdAllocRegs_spec _ _ _ _ h2
  have o2 : g2.bo = g1.bo := by rw [e2]
  have d2 : g2.drop = false := by rw [e2]; exact d1.trans hd
  have b2 : g2.blocks = g1.blocks := by rw [e2]
  have c2 : g2.cond = g1.cond := by rw [e2]
  have r2 : g1.re ≤ g2.re := (needOrdAllocRegs_spec _ _ _ _ h2).2.1
  have r3 := emit_re d2 h3
  obtain ⟨rfl, o3, d3, b3, c3⟩ := emit_put d2 h3
  obtain ⟨b4, o4, d4, c4⟩ := re_keep h4
  obtain ⟨b5, o5, d5, c5⟩ := re_keep h5
  have v4 : zero = g3.re ∧ g4.re = g3.re + 1 := by
    rw [re_apply] at h4; simp only [Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨e1, e2⟩ := h4; subst e2; exact ⟨e1.symm, rfl⟩
  have v5 : one = g4.re ∧ g5.re = g4.re + 1 := by
    rw [re_apply] at h5; simp only [Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨e1, e2⟩ := h5; subst e2; exact ⟨e1.symm, rfl⟩
  obtain ⟨rfl, v4⟩ := v4
  obtain ⟨rfl, v5⟩ := v5
  have d5' : g5.drop = false := by rw [d5, d4, d3]; exact d2
  have r6 := emit_re d5' h6
  obtain ⟨rfl, o6, d6, b6, c6⟩ := emit_put d5' h6
  have d6' : g6.drop = false := by rw [d6]; exact d5'
  obtain ⟨Tc, T1, T2', T3, ⟨TN1, TN2⟩, TL⟩ := tryLoop_live _ tem src _ g6 g' x d6' h
  have tem0 : ∀ y, NMem tem y → g.re ≤ y := fun y hy => by have := (T2 y hy).1; omega
  -- the blocks
  have old6 : ∀ k, (k < g.bo ∨ g6.bo ≤ k) → HoonMap.get g6.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [b6, HoonMap.get_put, if_neg (by omega), b5, b4, b3, HoonMap.get_put, if_neg (by omega), b2, b1,
      HoonMap.get_put, if_neg (by omega)]
  have gM : HoonMap.get g'.blocks g.bo = some ⟨flattenNeed ned ++ [f], [], Termin.hop (jmp0 nxt)⟩ := by
    rw [T1 _ (Or.inl (by omega)), b6, HoonMap.get_put, if_neg (by omega), b5, b4, b3, HoonMap.get_put, if_neg (by omega),
      b2, b1, HoonMap.get_put, if_pos rfl]
  have gG : HoonMap.get g'.blocks g2.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], g.bo⟩⟩ := by
    rw [T1 _ (Or.inl (by omega)), b6, HoonMap.get_put, if_neg (by omega), b5, b4, b3, HoonMap.get_put, if_pos rfl]
  have gB : HoonMap.get g'.blocks g5.bo = some ⟨[], [Pole.imm (A 0) g3.re, Pole.imm (A 1) g4.re],
      Termin.hop ⟨(flattenNeed ned).map (fun _ => some g3.re) ++ [some g4.re], g.bo⟩⟩ := by
    rw [T1 _ (Or.inl (by omega)), b6, HoonMap.get_put, if_pos rfl]
  have rr : g.re ≤ g3.re := by omega
  refine ⟨by rw [Tc, c6, c5, c4, c3, c2, c1], fun k hk => ?_, by omega, by rw [T3, d6', hd],
    by omega, fun k b k1 k2 hb y hy => ?_, fun u bl Lv hL hu hbl y hy => ?_⟩
  · rw [T1 k (by omega), old6 k (by omega)]
  · by_cases c0 : k = g.bo
    · subst c0; rw [gM] at hb; cases hb
      simp only [blockDefs, defsOf, List.filterMap_nil, List.append_nil, List.mem_append, List.mem_singleton] at hy
      exact hy.elim (fun h => Or.inl ((mem_flatten _ _).mp h)) (fun h => Or.inr (Or.inl h))
    by_cases c2' : k = g2.bo
    · subst c2'; rw [gG] at hb; cases hb; simp [blockDefs, defsOf] at hy
    by_cases c3' : k = g5.bo
    · subst c3'; rw [gB] at hb; cases hb
      simp [blockDefs, defsOf, aliasDst] at hy
      right; right; omega
    have c6' : g6.bo ≤ k := by omega
    obtain ⟨-, Bd⟩ := TN2 k b c6' k2 hb
    rcases Bd y hy with e | e
    · exact Or.inr (Or.inr (tem0 y e))
    · right; right; omega
  have ue : ∀ y, g.re ≤ y → u y = y := fun y h => hu y (Or.inr (Or.inr (Or.inr h)))
  have uN : ∀ y, NMem ned y → u y = y := fun y h => hu y (Or.inl h)
  have uf : u f = f := hu f (Or.inr (Or.inl rfl))
  have up : u pre = pre := hu pre (Or.inr (Or.inr (Or.inl rfl)))
  have lM : ∀ y, Lv g.bo y → Lv nxt y ∧ ¬ NMem ned y ∧ y ≠ f := fun y h => by
    obtain ⟨b, hb, hr⟩ := hL _ _ h
    rw [hbl _ (Nat.le_refl _) (by omega), gM] at hb; cases hb
    rcases hr with ⟨-, hr | ⟨-, hr⟩⟩ | ⟨j, hj, hl, hd⟩
    · simp [renBlob, OpsRF] at hr
    · simp [renBlob, renFin, renJmp, jmp0, finRegs, jmpRegs] at hr
    · simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      refine ⟨hl, fun hn => hd ?_, fun e => hd ?_⟩
      · simp only [blockDefs, renBlob, List.mem_append, List.map_append, List.mem_map]
        exact Or.inl (Or.inl ⟨y, (mem_flatten _ _).mpr hn, uN y hn⟩)
      · subst e; simp only [blockDefs, renBlob, List.mem_append, List.map_append, List.mem_map]
        exact Or.inl (Or.inr ⟨y, List.mem_singleton_self _, uf⟩)
  rcases TL u bl Lv hL (fun y hy => ue y (hy.elim (tem0 y) (fun h => by omega)))
    (fun k k1 k2 => hbl k (by omega) k2) y hy with e | hb' | ⟨hg, hn⟩
  · exact Or.inl e
  · obtain ⟨b, hb, hr⟩ := hL _ _ hb'
    rw [hbl _ (by omega) (by omega), gB] at hb; cases hb
    have z0 := ue g3.re rr
    have z1 := ue g4.re (by omega)
    rcases hr with ⟨-, hr | ⟨hn, hr⟩⟩ | ⟨j, hj, hl, hd⟩
    · simp [renBlob, renPole, OpsRF, aliasReads, aliasDst, Opt.poleRegs] at hr
    · exfalso
      simp only [renBlob, renFin, renJmp, finRegs, jmpRegs] at hr
      obtain ⟨o', ho', e'⟩ := List.mem_filterMap.mp hr
      obtain ⟨o'', ho'', rfl⟩ := List.mem_map.mp ho'
      apply hn
      rcases List.mem_append.mp ho'' with ho'' | ho''
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho''; simp at e'; subst e'; simp [renBlob, renPole, defsOf, aliasDst]
      · rw [List.mem_singleton] at ho''; subst ho''; simp at e'; subst e'; simp [renBlob, renPole, defsOf, aliasDst]
    · simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inr (Or.inr (lM y hl))
  · obtain ⟨b, hb, hr⟩ := hL _ _ hg
    rw [hbl _ (by omega) (by omega), gG] at hb; cases hb
    rcases hr with ⟨-, hr | ⟨-, hr⟩⟩ | ⟨j, hj, hl, -⟩
    · simp [renBlob, OpsRF] at hr
    · simp only [renBlob, renFin, renJmp, finRegs, jmpRegs] at hr
      obtain ⟨o', ho', e'⟩ := List.mem_filterMap.mp hr
      obtain ⟨o'', ho'', rfl⟩ := List.mem_map.mp ho'
      rcases List.mem_append.mp ho'' with ho'' | ho''
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ho''; simp at e'; subst e'
        have hz' := (mem_flatten _ _).mp hz
        exact absurd (by rw [ue z (tem0 z hz')]; exact hz') hn
      · rw [List.mem_singleton] at ho''; subst ho''; simp at e'; subst e'; exact Or.inr (Or.inl up)
    · simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inr (Or.inr (lM y hl))

/-- **The chain of `flag`** (`softFlagLoop f0 tops fla nxt`, `tops` and `fla` of one length, the flags
in front of the tries they set): the blocks below the start's `bo` kept; the new blocks define registers
of the tried needs, flags, or fresh ones; the flag returned is `f0` or one of `fla`; in any map `bl`
that has the blocks emitted, renamed by `u` (which keeps those registers and `f0`), a register live at
the first try is a tried source `u r`, `f0`, or live at `nxt` and of no tried need and no flag. -/
theorem softFlagLoop_live (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat)
    (g g' : Comp.Gen Map) (x : Nat × Nat), fla.length = tops.length → g.drop = false →
    (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) g = some (x, g') →
    g'.cond = g.cond ∧ (∀ k, (k < g.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧
    g.bo ≤ g'.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧ (x.2 = f0 ∨ x.2 ∈ fla) ∧
    (∀ k b, g.bo ≤ k → k < g'.bo → HoonMap.get g'.blocks k = some b →
      ∀ y ∈ blockDefs b, (∃ a ∈ tops, NMem a.2.2 y) ∨ y ∈ fla ∨ g.re ≤ y) ∧
    ∀ (u : Nat → Nat) (bl : Map Blob) (Lv : Nat → Nat → Prop), LiveInv bl Lv →
      (∀ y, ((∃ a ∈ tops, NMem a.2.2 y) ∨ y ∈ fla ∨ y = f0 ∨ g.re ≤ y) → u y = y) →
      (∀ k, g.bo ≤ k → k < g'.bo → HoonMap.get bl k = (HoonMap.get g'.blocks k).map (renBlob u)) →
      ∀ y, Lv x.1 y → (∃ a ∈ tops, y = u a.2.1) ∨ y = f0 ∨
        (Lv nxt y ∧ (∀ a ∈ tops, ¬ NMem a.2.2 y) ∧ y ∉ fla)
  | [], fla, nxt, g, g', x, hl, _, h => by
    simp only [softFlagLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl : fla = [] := List.eq_nil_of_length_eq_zero hl
    exact ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, Nat.le_refl _, Or.inl rfl,
      fun k b h1 h2 => absurd h2 (by omega), fun _ _ _ _ _ _ y hy => Or.inr (Or.inr ⟨hy, nofun, nofun⟩)⟩
  | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl
  | (q, r, ned) :: tops, fl :: fla, nxt, g, g', x, hl, hd, h => by
    simp only [softFlagLoop] at h
    obtain ⟨n, g1, h1, h⟩ := bind_some h
    obtain ⟨pre, hpre, h1⟩ : ∃ pre, (pre = f0 ∨ pre ∈ fla) ∧
        (softTry r ned pre fl nxt : CM Map Nat) g = some (n, g1) := by
      cases fla with
      | nil => exact ⟨f0, Or.inl rfl, h1⟩
      | cons p _ => exact ⟨p, Or.inr List.mem_cons_self, h1⟩
    obtain ⟨⟨fir, f'⟩, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨Ac, A1, A2, A3, A4, AD, AL⟩ := softTry_live hd h1
    obtain ⟨Bc, B1, B2, B3, B4, -, BD, BL⟩ :=
      softFlagLoop_live f0 tops fla n g1 g2 (fir, f') (by simpa using hl) (by rw [A3]; exact hd) h2
    refine ⟨by rw [Bc, Ac], fun k hk => by rw [B1 k (by omega), A1 k (by omega)], by omega, by rw [B3, A3],
      by omega, Or.inr List.mem_cons_self, fun k b k1 k2 hb y hy => ?_, fun u bl Lv hL hu hbl y hy => ?_⟩
    · by_cases c : g1.bo ≤ k
      · rcases BD k b c k2 hb y hy with ⟨a, ha, e⟩ | e | e
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, e⟩
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ e))
        · right; right; omega
      · rw [B1 k (Or.inl (by omega))] at hb
        rcases AD k b k1 (by omega) hb y hy with e | e | e
        · exact Or.inl ⟨_, List.mem_cons_self, e⟩
        · exact Or.inr (Or.inl (by rw [e]; exact List.mem_cons_self))
        · exact Or.inr (Or.inr e)
    rcases BL u bl Lv hL (fun y hy => hu y (by
        rcases hy with ⟨a, ha, e⟩ | e | e | e
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, e⟩
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ e))
        · exact Or.inr (Or.inr (Or.inl e))
        · right; right; right; omega))
      (fun k k1 k2 => hbl k (by omega) k2) y hy with ⟨a, ha, e⟩ | e | ⟨hn, hT, hF⟩
    · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, e⟩
    · exact Or.inr (Or.inl e)
    rcases AL u bl Lv hL (fun y hy => hu y (by
        rcases hy with e | e | e | e
        · exact Or.inl ⟨_, List.mem_cons_self, e⟩
        · exact Or.inr (Or.inl (by rw [e]; exact List.mem_cons_self))
        · rcases hpre with p | p
          · exact Or.inr (Or.inr (Or.inl (e.trans p)))
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (by rw [e]; exact p)))
        · exact Or.inr (Or.inr (Or.inr e))))
      (fun k k1 k2 => by rw [hbl k k1 (by omega), B1 k (Or.inl k2)]) y hn with e | e | ⟨hn', hN, hf⟩
    · exact Or.inl ⟨_, List.mem_cons_self, e⟩
    · rcases hpre with p | p
      · exact Or.inr (Or.inl (e.trans p))
      · exact absurd (by rw [e]; exact p) hF
    · refine Or.inr (Or.inr ⟨hn', fun a ha => ?_, fun hm => ?_⟩)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hN
        · exact hT a ha
      · rcases List.mem_cons.mp hm with e | e
        · exact hf e
        · exact hF e

/-! ## The walk of `+soft-free` on the labels below `bo` -/

theorem mem_finNext {t : Termin} {i : Nat} (h : i ∈ finNext t) : ∃ j ∈ getJmps t, j.there = i := by
  cases t <;> simp only [finNext, getJmps, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  all_goals first
    | exact h.elim
    | exact ⟨_, rfl, h.symm⟩
    | (rcases h with h | h
       · exact ⟨_, Or.inl rfl, h.symm⟩
       · exact ⟨_, Or.inr rfl, h.symm⟩)

/-- **The walk of `+soft-free` reads only the labels of `P`** when it starts there and the blocks of
`bs` at labels of `P` but `las` jump only there (track O49l: a label predicate; it was `· < B`): on
blocks that agree on `P` it gives the same answer. -/
theorem softFreeF_agree {bs bs' : Map Blob} {P : Nat → Prop} (hx : ∀ k, P k → HoonMap.get bs' k = HoonMap.get bs k)
    (las : Nat) (hj : ∀ k b (j : Jmp), P k → k ≠ las → HoonMap.get bs k = some b → j ∈ getJmps b.fin → P j.there)
    (dfn : List Nat) : ∀ (F : Nat) (todo seen : List Nat), (∀ i ∈ todo, P i) →
      softFreeF bs' las dfn F todo seen = softFreeF bs las dfn F todo seen
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | n + 1, i :: todo, seen, ht => by
    simp only [softFreeF]
    by_cases c : i = las ∨ i ∈ seen
    · rw [if_pos c, if_pos c]
      exact softFreeF_agree hx las hj dfn n todo seen fun i h => ht i (List.mem_cons_of_mem _ h)
    · rw [if_neg c, if_neg c, hx i (ht i List.mem_cons_self)]
      cases hb : HoonMap.get bs i with
      | none => rfl
      | some b =>
        dsimp only
        by_cases h1 : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = true
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : finNext b.fin = []
          · rw [if_pos h2, if_pos h2]
          · rw [if_neg h2, if_neg h2]
            refine softFreeF_agree hx las hj dfn n _ _ fun k hk => ?_
            rcases List.mem_append.mp hk with hk | hk
            · obtain ⟨j, hj', rfl⟩ := mem_finNext hk
              exact hj i b j (ht i List.mem_cons_self) (fun e => c (Or.inl e)) hb hj'
            · exact ht k (List.mem_cons_of_mem _ hk)

/-! ## The induction on the path over the old labels -/

/-- **The claim of a try step at the label `k`** for the register `y` (`bs` the raw blocks before the
entry, `bl1` the old virtual form): outside the region of the key `o` and `last`, `y` is live in the old
virtual form; in the region or at `last`, it is that or `X y` (the branch's own reads), and `Q y`. -/
def SoftClaim (bs bl1 : Map Blob) (o las : Nat) (X Q : Nat → Prop) (k y : Nat) : Prop :=
  (¬ (SoftReg bs o las k ∨ k = las) → Live bl1 k y) ∧
  ((SoftReg bs o las k ∨ k = las) → (Live bl1 k y ∨ X y) ∧ Q y)

/-- **The induction on the path** (track O49k; it was the body of `softInv_k1`): in the new virtual
form `bl2`, which agrees with the old one `bl1` at the old labels but the head `hd` and `last`, and
whose old blocks jump as the raw ones `bs`, a register live at an old label by a path of `d` jumps
meets `SoftClaim`, given the case of each special label (`Sp`: the head, and at kind 0 `plain`, track
O49l) and `last`'s case from the claim on shorter paths, and `Q` at the region's direct reads.  Both
branches of the try step use it (`softInv_k1`). -/
theorem softClaim_of {bs bl1 bl2 : Map Blob} {o las hd bo : Nat} {Sp X Q : Nat → Prop}
    (EQ : ∀ k, k < bo → ¬ Sp k → k ≠ las → HoonMap.get bl2 k = HoonMap.get bl1 k)
    (JB : ∀ k b (j : Jmp), k < bo → ¬ Sp k → k ≠ las → HoonMap.get bl2 k = some b → j ∈ getJmps b.fin →
      ∃ (b0 : Blob) (j0 : Jmp), HoonMap.get bs k = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = j.there)
    (jmp : ∀ k b (j : Jmp), HoonMap.get bs k = some b → j ∈ getJmps b.fin → j.there < bo)
    (into : ∀ k b (j : Jmp), HoonMap.get bs k = some b → j ∈ getJmps b.fin →
      (SoftReg bs o las j.there ∨ j.there = las) → SoftReg bs o las k ∨ (k = hd ∧ j.there = o))
    (hSp : Sp hd) (hdR : ∀ k, Sp k → ¬ (SoftReg bs o las k ∨ k = las))
    (rd : ∀ k b y, SoftReg bs o las k → k < bo → HoonMap.get bl2 k = some b → BlockRF b y → Q y)
    (HD : ∀ k, Sp k → ∀ D y, (∀ d < D, ∀ k y, LiveD bl2 d k y → k < bo → SoftClaim bs bl1 o las X Q k y) →
      LiveD bl2 D k y → Live bl1 k y)
    (LS : ∀ D y, (∀ d < D, ∀ k y, LiveD bl2 d k y → k < bo → SoftClaim bs bl1 o las X Q k y) →
      LiveD bl2 D las y → (Live bl1 las y ∨ X y) ∧ Q y) :
    ∀ d k y, LiveD bl2 d k y → k < bo → SoftClaim bs bl1 o las X Q k y := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro k y hL hk
  by_cases kl : k = las
  · subst kl; exact ⟨fun hn => absurd (Or.inr rfl) hn, fun _ => LS d y ih hL⟩
  by_cases kh : Sp k
  · exact ⟨fun _ => HD k kh d y ih hL, fun h => absurd h (hdR k kh)⟩
  have E := EQ k hk kh kl
  cases hL with
  | here hb hr =>
    have l1 : Live bl1 k y := Live.here (by rw [← E]; exact hb) hr
    exact ⟨fun _ => l1, fun hin => ⟨Or.inl l1, rd k _ y (hin.resolve_right kl) hk hb hr⟩⟩
  | @next d0 _ b j _ hb hj hl hdf =>
    obtain ⟨b0, j0, hb0, hj0, ej⟩ := JB k b j hk kh kl hb hj
    have hjb : j.there < bo := by rw [← ej]; exact jmp k b0 j0 hb0 hj0
    obtain ⟨B1, B2⟩ := ih d0 (by omega) j.there y hl hjb
    have hb1 : HoonMap.get bl1 k = some b := by rw [← E]; exact hb
    refine ⟨fun hn => ?_, fun hin => ?_⟩
    · have : ¬ (SoftReg bs o las j.there ∨ j.there = las) := fun hin' => by
        rw [← ej] at hin'
        exact (into k b0 j0 hb0 hj0 hin').elim (fun h => hn (Or.inl h)) (fun h => kh (h.1 ▸ hSp))
      exact Live.next hb1 hj (B1 this) hdf
    · have hreg : SoftReg bs o las k := hin.resolve_right kl
      have hin' : SoftReg bs o las j.there ∨ j.there = las := by
        by_cases e : j.there = las
        · exact Or.inr e
        · have := SoftReg.step hreg hb0 hj0 (by rw [ej]; exact e)
          rw [ej] at this; exact Or.inl this
      obtain ⟨C1, C2⟩ := B2 hin'
      exact ⟨C1.imp_left fun h => Live.next hb1 hj h hdf, C2⟩

/-! ## The invariant after the step -/

/-- **`SoftInv` after an entry with tries** (track O49k; it was the end of `softInv_k1`): from the
claim at the entry (a register live in the new virtual form of the entries after it is live in the
old virtual form of the entry and those after it) and the new definitions (old ones at any label,
track O49l; req registers of the entry, or fresh). -/
theorem softInv_of_step [MapKeys Map] {e o : Nat} {s : SoftCall} {rest : List (Nat × SoftCall)}
    {g g' : Comp.Gen Map} (I : SoftInv e ((o, s) :: rest) g) (dr : g'.drop = false) (hc : g'.cond = g.cond)
    (hre : g.re ≤ g'.re)
    (DF : ∀ k b z, HoonMap.get g'.blocks k = some b → z ∈ blockDefs b →
      (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ z ∈ blockDefs b0) ∨ (∃ p ∈ s.req, z ∈ flattenNeed p.2) ∨ g.re ≤ z)
    (LV : ∀ bl2, Post (vOpsL (unproxy g.cond) (rest.map Prod.snd)) (unpM g') bl2 → ∀ r, Live bl2 e r →
      ∃ bl1, Post (vOpsL (unproxy g.cond) (s :: rest.map Prod.snd)) (unpM g) bl1 ∧ Live bl1 e r)
    (SE : ∀ c ∈ rest, SoftSese g'.blocks e c.1 c.2) : SoftInv e rest g' := by
  have unpI : ∀ y, (g.re ≤ y ∨ ∃ c ∈ s :: rest.map Prod.snd, ∃ p ∈ c.req, y ∈ flattenNeed p.2) →
      unproxy g.cond y = y := fun y hy => I.unp y hy
  refine ⟨dr, fun y hy => ?_, fun bl2 hbl2 r hl => ?_, SE⟩
  · rw [hc]
    exact unpI y (hy.elim (fun h => Or.inl (Nat.le_trans hre h))
      fun ⟨c, hc', h⟩ => Or.inr ⟨c, List.mem_cons_of_mem _ hc', h⟩)
  rw [hc] at hbl2
  obtain ⟨bl1, hbl1, L⟩ := LV bl2 hbl2 r hl
  obtain ⟨lt0, nd0, nr0⟩ := I.live bl1 hbl1 r L
  refine ⟨Nat.lt_of_lt_of_le lt0 hre, fun hD' => ?_, fun c hc' => nr0 c (List.mem_cons_of_mem _ hc')⟩
  obtain ⟨k, b, hk, hb⟩ := defd_iff.mp hD'
  rw [get_unpM] at hk
  change Option.map (renBlob (unproxy g'.cond)) _ = _ at hk
  rw [hc] at hk
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hk
  rw [blockDefs_renBlob] at hb
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
  rcases DF k b0 z hb0 hz with ⟨k1, b1, hb1, hz1⟩ | ⟨p, hp, hz'⟩ | hf
  · exact nd0 (defd_iff.mpr ⟨k1, renBlob (unproxy g.cond) b1, by rw [get_unpM, hb1]; rfl, by
      rw [blockDefs_renBlob]; exact List.mem_map_of_mem hz1⟩)
  · rw [unpI z (Or.inr ⟨s, List.mem_cons_self, p, hp, hz'⟩)] at nr0
    exact nr0 s List.mem_cons_self p hp hz'
  · rw [unpI z (Or.inl hf)] at lt0; omega

#check @softTry_live
#check @softFlagLoop_live
#check @mem_finNext
#check @softFreeF_agree
#check @SoftClaim
#check @softClaim_of
#check @softInv_of_step

end Raw
end SkaModel
end Formalization
