import lemmas.Ska.DFEndIsland

/-! # `DFG` through the steps of `+fork`'s loop (track O51p)

`+fork`'s loop (`forkLoop` / `forkForks` / `forkBonds`) runs, per lazy entry `a` of the forked tree: six `+oo`,
two `+copy-tag`, the nested loop at the entry's sure need (its `+fork-sure` at labels reserved before it), a
`+proxy` of `rc` in `a`'s region, the `%brz` emit of the island's head, and `+insert-hop a i1 o2`
(`dfGS_island`, `Ska/DFEndIsland.lean`).  This file has the other steps at `DFG` and `DFSide`:

* `dfGS_proxy`: `+proxy` is a neutral step (`dfG_neutral` with nothing in front, the one new key fresh and
  no key before), at any stack.  The keys' pseudo-definitions (`keysTo`) grow by the fresh key only
  (`keysTo_grow`), so the order of `HoonMapKeys.keys` after `put` does not matter.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+proxy` -/

/-- **`+proxy`'s state** (no drop): the key is the old `re`, `re` one more, `cond` gets the key with the
original `r`, and nothing else changes. -/
theorem proxy_gen {g g' : Comp.Gen Map} {r o p : Nat} (hd : g.drop = false)
    (e : (proxy r o : CM Map Nat) g = some (p, g')) :
    ∃ tag, p = g.re ∧ g' = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } := by
  unfold proxy at e
  simp only [hd, Bool.false_eq_true, if_false] at e
  obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨tag, rfl, by rw [hd]⟩

/-- `re` is no key of `cond` under `DFSt` and `DFSide` (the fresh registers are their own originals, every
original is below `re`). -/
theorem cond_re_none {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DFSt Gs s) (St : DFSide Gs s) :
    HoonMap.get s.g.cond s.g.re = Option.none := by
  cases h : HoonMap.get s.g.cond s.g.re with
  | none => rfl
  | some v =>
    obtain ⟨w, l⟩ := v
    have hw := St.cond _ w l h
    have hu := D.unp s.g.re (Or.inl (Nat.le_refl _))
    simp only [unproxy, h] at hu
    omega

/-- **`DFG` and `DFSide` through `+proxy r o`** (track O51p), at any stack, `r` below `re`: a neutral step
(`dfG_neutral`): no block changes, the one new key `re` was no key. -/
theorem dfGS_proxy [MapKeys Map] {Γ : Type} {Gs : List (GEl S Γ)} {s s' : GenSf Map} {r o p : Nat}
    (e : liftS (proxy r o : CM Map Nat) s = some (p, s')) (D : DFG Gs s) (St : DFSide Gs s) (hr : r < s.g.re) :
    DFG Gs s' ∧ DFSide Gs s' ∧ p = s.g.re ∧ s'.g.re = s.g.re + 1 ∧ s'.g.blocks = s.g.blocks ∧
      s'.g.bo = s.g.bo ∧ s'.soft = s.soft ∧ (∃ tag, HoonMap.get s'.g.cond p = some (r, tag)) ∧
      ∀ k, k ≠ p → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k := by
  obtain ⟨e', hsf⟩ := liftS_run e
  obtain ⟨tag, rfl, hg⟩ := proxy_gen St.drop e'
  obtain ⟨g', sf⟩ := s'
  dsimp only at hsf hg ⊢
  subst hsf hg
  have hnone := cond_re_none D.toDFSt St
  have N : DFNeu (elsV Gs) (elsV Gs) (fun t => ∃ e ∈ Gs, t ∈ gTgts e.1) (fun _ => []) s.g
      { s.g with re := s.g.re + 1, cond := HoonMap.put s.g.cond s.g.re (r, tag) } (fun _ _ => False) := {
    bo := Nat.le_refl _
    re := Nat.le_succ _
    body := fun k hk => by
      show HoonMap.get s.g.blocks k = _
      cases HoonMap.get s.g.blocks k <;> simp [pre]
    newDef := fun k b' hk hb' => absurd (St.lab k b' hb') (Nat.not_lt.mpr hk)
    frontDef := fun k d hd => by simp [defsOf] at hd
    key := fun k h => by
      show s.g.re ≤ k ∧ k < s.g.re + 1 ∧ _
      by_cases hk : k = s.g.re
      · subst hk; exact ⟨Nat.le_refl _, Nat.lt_succ_self _, hnone⟩
      · exact absurd (by simp only [HoonMap.get_put, if_neg hk]) h
    read := fun k z h => (h : False).elim
    jmp := fun k b' hk hb' => absurd (St.lab k b' hb') (Nat.not_lt.mpr hk) }
  have D1 := dfG_neutral D St N (ReqGrow.refl _ s.soft) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ => Iff.rfl)
    (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h) (fun _ _ h => h.elim) (candC_false _ _ _)
  refine ⟨D1, ?_, rfl, rfl, rfl, rfl, rfl, ⟨tag, by simp [HoonMap.get_put]⟩, fun k hk => by simp [HoonMap.get_put, hk]⟩
  exact {
    drop := St.drop
    lab := St.lab
    jmp := St.jmp
    tgt := St.tgt
    vlt := fun z q h => Nat.lt_succ_of_lt (St.vlt z q h)
    vbo := St.vbo
    soft := St.soft
    ment := fun x b z hb h => Nat.lt_succ_of_lt (St.ment x b z hb h)
    cond := fun k w l h => by
      dsimp only at h
      rw [HoonMap.get_put] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact Nat.lt_succ_of_lt hr
      · exact Nat.lt_succ_of_lt (St.cond k w l h)
    head := St.head }

/-! ## An isolated zone of labels -/

/-- A soft region from a label of `P` stays in `P` when `P` is closed under the jumps. -/
theorem softReg_closed {P : Nat → Prop} {bl : Map Blob}
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) {o las x : Nat}
    (ho : P o) (h : SoftReg bl o las x) : P x := by
  induction h with
  | key _ => exact ho
  | step _ hb hjm _ ih => exact hj _ _ _ ih hb hjm

/-- **A soft region from a label of `P`** is the same in blocks that agree on `P`, `P` closed under the jumps
(the predicate form of `softReg_sameAt`). -/
theorem softReg_on {P : Nat → Prop} {bl bl' : Map Blob} (hs : ∀ k, P k → HoonMap.get bl' k = HoonMap.get bl k)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) {o las x : Nat}
    (ho : P o) : SoftReg bl' o las x ↔ SoftReg bl o las x := by
  have hj' := closed_of_agree hs hj
  constructor
  · intro h
    induction h with
    | key hn => exact SoftReg.key hn
    | @step k b' j h hb' hjm hn ih =>
      exact SoftReg.step ih (by rw [← hs k (softReg_closed hj' ho h)]; exact hb') hjm hn
  · intro h
    induction h with
    | key hn => exact SoftReg.key hn
    | @step k b j h hb hjm hn ih =>
      exact SoftReg.step ih (by rw [hs k (softReg_closed hj ho h)]; exact hb) hjm hn

/-- **The structural facts of a soft entry across blocks that agree on `P`** (track O51p): `P` closed under
the jumps both ways (no block off `P` jumps into `P`), the soft labels in `P`. -/
theorem SoftSese.on {P : Nat → Prop} {bl bl' : Map Blob} {e o : Nat} {c : SoftCall} (h : SoftSese bl e o c)
    (hs : ∀ k, P k → HoonMap.get bl' k = HoonMap.get bl k)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there)
    (hn : ∀ k b (j : Jmp), ¬ P k → HoonMap.get bl' k = some b → j ∈ getJmps b.fin → ¬ P j.there)
    (ho : P o) (hh : P c.head) (hl : P c.last) (hp : P c.plain) : SoftSese bl' e o c := by
  have hR : ∀ x, SoftReg bl' o c.last x ↔ SoftReg bl o c.last x := fun x => softReg_on hs hj ho
  obtain ⟨⟨b, j, hb, ef, ej⟩, ⟨d1, d2⟩, ⟨n1, n2, n3⟩, hi, hpl⟩ := h
  refine ⟨⟨b, j, by rw [hs _ hh]; exact hb, ef, ej⟩, ⟨d1, fun r => d2 ((hR _).mp r)⟩,
    ⟨fun r => n1 ((hR _).mp r), n2, n3⟩, fun k b' j' hb' hj' r => ?_, fun k b' j' hb' hj' r => ?_⟩
  · by_cases hk : P k
    · rw [hs k hk] at hb'
      rcases hi k b' j' hb' hj' (r.imp_left (hR _).mp) with r' | r'
      · exact Or.inl ((hR _).mpr r')
      · exact Or.inr r'
    · have hnj := hn k b' j' hk hb' hj'
      rcases r with r | r
      · exact absurd (softReg_closed hj ho ((hR _).mp r)) hnj
      · exact absurd (by rw [r]; exact hl) hnj
  · by_cases hk : P k
    · rw [hs k hk] at hb'; exact hpl k b' j' hb' hj' r
    · exact absurd (by rw [r]; exact hp) (hn k b' j' hk hb' hj')

/-- **The entries of two stacks with the same targets, in blocks that agree on `P`**, `P` closed under the
jumps and holding at every target. -/
theorem gEntry_on {Γ Γ' : Type} {P : Nat → Prop} {bl bl' : Map Blob} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')}
    (hs : ∀ k, P k → HoonMap.get bl' k = HoonMap.get bl k)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there)
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (hP : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, P t) (t : Nat) : GEntry bl' Gs' t ↔ GEntry bl Gs t := by
  have hj' := closed_of_agree hs hj
  constructor
  · intro h e he t' ht' b j hb hjm hr
    obtain ⟨e', he', ht''⟩ := (htg t').mpr ⟨e, he, ht'⟩
    have hPt := hP e he t' ht'
    exact h e' he' t' ht'' b j (by rw [hs t' hPt]; exact hb) hjm
      (rFrom_of_below (bl := bl') (bl' := bl) (fun k hk => (hs k hk).symm) hj' hr (hj t' b j hPt hb hjm))
  · intro h e he t' ht' b j hb hjm hr
    obtain ⟨e', he', ht''⟩ := (htg t').mp ⟨e, he, ht'⟩
    have hPt := hP e' he' t' ht''
    have hb0 : HoonMap.get bl t' = some b := by rw [← hs t' hPt]; exact hb
    exact h e' he' t' ht'' b j hb0 hjm (rFrom_of_below hs hj hr (hj t' b j hPt hb0 hjm))

/-- **`DFG` and `DFSide` through blocks put in an ISOLATED zone `U`** (track O51p): the blocks change only at
`U`; in the new blocks a jump is into `U` exactly when it is from `U` (no block off `U` jumps in, the new
blocks jump only within `U`); no target of the stack and no soft label in `U`; the new blocks read first and
define registers below the new `re`, and define tree registers of the stack or fresh ones; `cond` and the soft
map are kept.  The stack may grow by FRESH registers at labels of `U` (`W1`), keeping its trees off `U`
(`W2`) and its targets.  No path from a label off `U` enters `U`, so liveness, paths, entries and the soft
regions from the stack's targets are the old ones.  Instances: the nested `+fork-sure` at labels reserved
for an island, and the island's `%brz` (`dfGS_forkSureAt`, `dfGS_brz`). -/
theorem dfGS_iso [MapKeys Map] {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s s' : GenSf Map} {U : Nat → Prop}
    (D : DFG Gs s) (St : DFSide Gs s)
    (hsf : s'.soft = s.soft) (hcd : s'.g.cond = s.g.cond) (hdr : s'.g.drop = s.g.drop)
    (hre : s.g.re ≤ s'.g.re) (hbo : s.g.bo ≤ s'.g.bo)
    (hsame : ∀ k, ¬ U k → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k)
    (hiso : ∀ k b (j : Jmp), HoonMap.get s'.g.blocks k = some b → j ∈ getJmps b.fin → (U k ↔ U j.there))
    (hlab : LabLt s'.g) (hjmp : JmpLt s'.g) (hUb : ∀ x, U x → x < s'.g.bo)
    (hUt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ¬ U t)
    (hUs : ∀ o c, HoonMap.get s.soft o = some c → ¬ U o ∧ ¬ U c.head ∧ ¬ U c.last ∧ ¬ U c.plain)
    (hment : ∀ x b z, U x → HoonMap.get s'.g.blocks x = some b → BlockRF b z ∨ z ∈ blockDefs b → z < s'.g.re)
    (hdef : ∀ x b d, U x → HoonMap.get s'.g.blocks x = some b → d ∈ blockDefs b →
      (∃ y, d ∈ elsV Gs y) ∨ s.g.re ≤ d)
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (W1 : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x ∨ (U x ∧ s.g.re ≤ q ∧ q < s'.g.re))
    (W2 : ∀ x q, ¬ U x → q ∈ elsV Gs x → q ∈ elsV Gs' x) :
    DFG Gs' s' ∧ DFSide Gs' s' := by
  obtain ⟨g', sf⟩ := s'
  dsimp only at hsf hcd hdr hre hbo hsame hiso hlab hjmp hUb hment hdef W1 ⊢
  subst hsf
  have hjN : ∀ k b (j : Jmp), ¬ U k → HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin → ¬ U j.there :=
    fun k b j hk hb hjm hu => hk ((hiso k b j (by rw [hsame k hk]; exact hb) hjm).mpr hu)
  have hjU : ∀ k b (j : Jmp), U k → HoonMap.get g'.blocks k = some b → j ∈ getJmps b.fin → U j.there :=
    fun k b j hk hb hjm => (hiso k b j hb hjm).mp hk
  have hUt' : ∀ e ∈ Gs', ∀ t ∈ gTgts e.1, ¬ U t := fun e he t ht => by
    obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    exact hUt e0 he0 t ht0
  have hunp : ∀ k, ¬ U k → HoonMap.get (unpM g') k = HoonMap.get (unpM s.g) k := fun k hk => by
    simp only [unpM, get_mapVals, hsame k hk, hcd]
  -- the definitions after: the old ones, tree registers, fresh registers
  have hdefd : ∀ y, Defd (unpM g') y →
      Defd (unpM s.g) y ∨ (((∃ x, y ∈ elsV Gs x) ∨ s.g.re ≤ y) ∧ y < g'.re) := fun y hy => by
    obtain ⟨o, b, hb1, hm⟩ := defd_iff.mp hy
    simp only [unpM, get_mapVals] at hb1
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    rw [blockDefs_renBlob] at hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    by_cases hU : U o
    · have hdd := hdef o b0 d hU hb0 hd
      have hud : unproxy g'.cond d = d := by
        rw [hcd]; exact D.unp d (hdd.elim (fun ⟨x, hx⟩ => Or.inr ⟨x, Or.inl hx⟩) Or.inl)
      rw [hud]; exact Or.inr ⟨hdd, hment o b0 d hU hb0 (Or.inr hd)⟩
    · rw [hsame o hU] at hb0
      rw [hcd]; exact Or.inl (defd_unpM_of (defd_iff.mpr ⟨o, b0, hb0, hd⟩))
  -- the orphan part
  have orph : DFOrph Gs' ⟨g', s.soft⟩ := by
    intro bl' hp' e he t ht hen z hl
    dsimp only at hp' hen hl ⊢
    rw [hcd] at hl ⊢
    obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    have htU : ¬ U t := hUt e0 he0 t ht0
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    have hAg : ∀ k, ¬ U k → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') k =
        HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k := fun k hk => by
      rw [get_mapVals, get_mapVals, hp' k, hp k, hsame k hk]
    have hAj : ∀ k b (j : Jmp), ¬ U k → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k = some b →
        j ∈ getJmps b.fin → ¬ U j.there := fun k b j hk hb hjm => by
      have e1 := fin_augPost (ks := keysTo s.g.cond) hp k
      rw [hb] at e1
      obtain ⟨b0, hb0, ef⟩ := Option.map_eq_some_iff.mp e1.symm
      exact hjN k b0 j hk hb0 (by rw [ef]; exact hjm)
    have hAj' := closed_of_agree hAg hAj
    have hen0 : GEntry s.g.blocks Gs t := (gEntry_on hsame hjN htg hUt t).mp hen
    have hl1 : LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs' x) t z :=
      liveK_of_below hAg hAj hl htU
    have hl2 : LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t z :=
      LiveK.mono_on hl1 fun x hx hk => W2 x _ (rFrom_closed hAj hx htU) hk
    rcases D.orph bl hp e0 he0 t ht0 hen0 z hl2 with ⟨h1, h2, h3⟩ | ⟨hu, e2, he2, t2, ht2, hn2, hr2, hl3⟩
    · left
      refine ⟨Nat.lt_of_lt_of_le h1 hre, fun hd => ?_, fun x => ⟨fun hm => ?_, (h3 x).2⟩⟩
      · rw [← hcd] at hd
        rcases hdefd _ hd with hd | ⟨⟨x, hx⟩ | hx, -⟩
        · rw [hcd] at hd; exact h2 hd
        · rw [hcd] at hx; exact (h3 x).1 hx
        · rw [hcd] at hx; omega
      · rcases W1 x _ hm with hm | ⟨-, hm, -⟩
        · exact (h3 x).1 hm
        · omega
    · right
      obtain ⟨e3, he3, ht3⟩ := (htg t2).mpr ⟨e2, he2, ht2⟩
      have ht2U : ¬ U t2 := hUt e2 he2 t2 ht2
      refine ⟨hu, e3, he3, t2, ht3, fun h' => hn2 ((gEntry_on hsame hjN htg hUt t2).mp h'),
        rFrom_of_below (fun k hk => (hsame k hk).symm) (closed_of_agree hsame hjN) hr2 htU, ?_⟩
      have hl4 := liveK_of_below (fun k hk => (hAg k hk).symm) hAj' hl3 ht2U
      exact LiveK.mono_on hl4 fun x hx hk => by
        rcases W1 x _ hk with hk | ⟨hU, -⟩
        · exact hk
        · exact absurd hU (rFrom_closed hAj' hx ht2U)
  refine ⟨⟨⟨fun y hy => ?_, fun y hy => ?_, fun k b j c hb hj hc => ?_, fun e he t ht => ?_,
    fun e he t ht o c hc => ?_⟩, orph⟩, ?_⟩
  · rcases hdefd y hy with h | ⟨-, h⟩
    · exact Nat.lt_of_lt_of_le (D.defLt y h) hre
    · exact h
  · rw [hcd]
    rcases hy with hy | ⟨x, hy | hy⟩
    · exact D.unp y (Or.inl (Nat.le_trans hre hy))
    · rcases W1 x y hy with hy | ⟨-, hy, -⟩
      · exact D.unp y (Or.inr ⟨x, Or.inl hy⟩)
      · exact D.unp y (Or.inl hy)
    · exact D.unp y (Or.inr ⟨x, Or.inr hy⟩)
  · by_cases hk : U k
    · simp only [unpM, get_mapVals] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      exact absurd (hjU k b0 j0 hk hb0 hj0) (hUs _ c hc).1
    · rw [hunp k hk] at hb; exact D.into k b j c hb hj hc
  · obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    exact D.ent e0 he0 t ht0
  · obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    obtain ⟨n1, n2, n3, n4⟩ := hUs o c hc
    exact (D.sese e0 he0 t ht0 o c hc).on (P := fun k => ¬ U k) hsame hjN
      (fun k b j hk hb hjm hnu => hk fun hu => hnu (hjU k b j hu hb hjm)) n1 n2 n3 n4
  · exact {
      drop := by rw [hdr]; exact St.drop
      lab := hlab
      jmp := hjmp
      tgt := fun e he t ht => by
        obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
        exact Nat.lt_of_lt_of_le (St.tgt e0 he0 t ht0) hbo
      vlt := fun x q h => by
        rcases h with h | h
        · exact Nat.lt_of_lt_of_le (St.vlt x q (Or.inl h)) hre
        · rcases W1 x q h with h | ⟨-, -, h⟩
          · exact Nat.lt_of_lt_of_le (St.vlt x q (Or.inr h)) hre
          · exact h
      vbo := fun x q hx => by
        obtain ⟨v1, v2⟩ := St.vbo x q (Nat.le_trans hbo hx)
        refine ⟨v1, fun h => ?_⟩
        rcases W1 x q h with h | ⟨hU, -⟩
        · exact v2 h
        · exact absurd (hUb x hU) (Nat.not_lt.mpr hx)
      soft := fun o c hc => by
        obtain ⟨a1, a2, a3⟩ := St.soft o c hc
        exact ⟨Nat.lt_of_lt_of_le a1 hbo, Nat.lt_of_lt_of_le a2 hbo, Nat.lt_of_lt_of_le a3 hbo⟩
      ment := fun x b z hb h => by
        by_cases hU : U x
        · have hv : vOpsL id ((softCalls s.soft).map Prod.snd) x = [] :=
            vOpsL_nohead fun o c hc e => (hUs o c hc).2.1 (by rw [e]; exact hU)
          rw [hv] at h
          have hpb : post [] b = b := by cases b; simp [post]
          rw [hpb] at h
          exact hment x b z hU hb h
        · rw [hsame x hU] at hb
          exact Nat.lt_of_lt_of_le (St.ment x b z hb h) hre
      cond := fun r w l h => by
        dsimp only at h; rw [hcd] at h
        exact Nat.lt_of_lt_of_le (St.cond r w l h) hre
      head := fun o c hc => by
        obtain ⟨b, hb, hf⟩ := St.head o c hc
        exact ⟨b, by rw [hsame _ (hUs o c hc).2.1]; exact hb, hf⟩ }

#check @proxy_gen
#check @cond_re_none
#check @dfGS_proxy
#check @softReg_closed
#check @softReg_on
#check @SoftSese.on
#check @gEntry_on
#check @dfGS_iso
