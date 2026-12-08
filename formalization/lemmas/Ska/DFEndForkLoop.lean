import lemmas.Ska.DFEndIsland

/-! # `DFG` through the steps of `+fork`'s loop (track O51p)

`+fork`'s loop (`forkLoop` / `forkForks` / `forkBonds`) runs, per lazy entry `a` of the forked tree: six `+oo`,
two `+copy-tag`, the nested loop at the entry's sure need (its `+fork-sure` at labels reserved before it), a
`+proxy` of `rc` in `a`'s region, the `%brz` emit of the island's head, and `+insert-hop a i1 o2`
(`dfGS_island`, `Ska/DFEndIsland.lean`).  This file has the other steps at `DFG` and `DFSide`:

* `dfGS_proxy`: `+proxy` is a neutral step (`dfG_neutral` with nothing in front, the one new key fresh and
  no key before), at any stack.  The keys' pseudo-definitions (`keysTo`) grow by the fresh key only
  (`keysTo_grow`), so the order of `HoonMapKeys.keys` after `put` does not matter.
* `dfGS_iso`: blocks put in an ISOLATED zone `U` (no jump into `U` from off `U`, none out of `U` from its new
  blocks; no target, no soft label in `U`), the stack growing by fresh registers at `U`: no path from a target
  enters `U`, so liveness, paths, entries and soft regions from the targets are the old ones.  Its instances:
  `dfGS_forkSureAt` (the nested `+fork-sure` at the reserved `o0`, `o1` and its target `o`, which no block
  jumps to: the zone `o0, o1, bo, o`) and `dfGS_brz` (the `%brz` at a fresh `i1` into an isolated zone
  `k0, k1, bj, o2`: the island `PC i1 k0 k1 bj o2` is then isolated, `dfGS_island`'s `hbw`).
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
theorem dfGS_proxy [MapKeys Map] {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} {r o p : Nat}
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
    (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h) (fun _ _ h => h.elim) (candC_false _ _ _) (MarkSub.refl _) D.apart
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

/-- **`DFG` and `DFSide` through blocks put in an ISOLATED zone `U`** (track O51p): the blocks change only at
`U`; in the new blocks a jump is into `U` exactly when it is from `U` (no block off `U` jumps in, the new
blocks jump only within `U`); no target of the stack and no soft label in `U`; the new blocks read first and
define registers below the new `re`, and define tree registers of the stack or fresh ones; `cond` and the soft
map are kept.  The stack may grow by FRESH registers at labels of `U` (`W1`), keeping its trees off `U`
(`W2`) and its targets.  No path from a label off `U` enters `U`, so liveness, paths and the soft
regions from the stack's targets are the old ones.  Track DF2: the marks of `Gs'` are those of `Gs` (`hM`) and
`Gs'` is apart in the old blocks (`hap`), as in `dfG_neutral`.  Instances: the nested `+fork-sure` at labels reserved
for an island, and the island's `%brz` (`dfGS_forkSureAt`, `dfGS_brz`). -/
theorem dfGS_iso [MapKeys Map] {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s s' : GenSf Map} {U : Nat → Prop}
    (D : DFG Gs s) (St : DFSide Gs s)
    (hsf : s'.soft = s.soft) (hcd : s'.g.cond = s.g.cond) (hdr : s'.g.drop = s.g.drop)
    (hre : s.g.re ≤ s'.g.re) (hbo : s.g.bo ≤ s'.g.bo)
    (hsame : ∀ k, ¬ U k → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k)
    (hiso : ∀ k b (j : Jmp), HoonMap.get s'.g.blocks k = some b → j ∈ getJmps b.fin → (U k ↔ U j.there))
    (hlab : LabLt s'.g) (hjmp : JmpLt s'.g) (hUb : ∀ x, U x → x < s'.g.bo)
    (hUt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ¬ U t)
    (hUs : ∀ o c, HoonMap.get s.soft o = some c → ¬ U o ∧ ¬ U c.head ∧ ¬ U c.last ∧ ¬ U c.plain)
    (hment : ∀ x b z, U x → HoonMap.get s'.g.blocks x = some b → HoonMap.get s.g.blocks x ≠ some b →
      BlockRF b z ∨ z ∈ blockDefs b → z < s'.g.re)
    (hdef : ∀ x b d, U x → HoonMap.get s'.g.blocks x = some b → HoonMap.get s.g.blocks x ≠ some b → d ∈ blockDefs b →
      (∃ y, d ∈ elsV Gs y) ∨ s.g.re ≤ d)
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (W1 : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x ∨ (U x ∧ s.g.re ≤ q ∧ q < s'.g.re))
    (W2 : ∀ x q, ¬ U x → q ∈ elsV Gs x → q ∈ elsV Gs' x)
    (hM : MarkSub Gs Gs') (hap : DFApart s.g.blocks Gs') :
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
    by_cases hold : HoonMap.get s.g.blocks o = some b0
    · rw [hcd]; exact Or.inl (defd_unpM_of (defd_iff.mpr ⟨o, b0, hold, hd⟩))
    · have hU : U o := Classical.byContradiction fun hU => hold (by rw [← hsame o hU]; exact hb0)
      have hdd := hdef o b0 d hU hb0 hold hd
      have hud : unproxy g'.cond d = d := by
        rw [hcd]; exact D.unp d (hdd.elim (fun ⟨x, hx⟩ => Or.inr ⟨x, Or.inl hx⟩) Or.inl)
      rw [hud]; exact Or.inr ⟨hdd, hment o b0 d hU hb0 hold (Or.inr hd)⟩
  -- the orphan part
  have orph : DFOrph Gs' ⟨g', s.soft⟩ := by
    intro bl' hp' e he t ht hen z hl
    dsimp only at hp' hen hl ⊢
    rw [hcd] at hl ⊢
    obtain ⟨e0, he0, hen0, ht0⟩ := hM.un e he t ht hen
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
      obtain ⟨e3, he3, hn3, ht3⟩ := hM.pe e2 he2 hn2 t2 ht2
      have ht2U : ¬ U t2 := hUt e2 he2 t2 ht2
      refine ⟨hu, e3, he3, t2, ht3, hn3,
        rFrom_of_below (fun k hk => (hsame k hk).symm) (closed_of_agree hsame hjN) hr2 htU, ?_⟩
      have hl4 := liveK_of_below (fun k hk => (hAg k hk).symm) hAj' hl3 ht2U
      exact LiveK.mono_on hl4 fun x hx hk => by
        rcases W1 x _ hk with hk | ⟨hU, -⟩
        · exact hk
        · exact absurd hU (rFrom_closed hAj' hx ht2U)
  -- the held registers (track DF4): held before, so below the old `re`: no fresh register, undefined, in no tree
  have hH : DFHold Gs' (⟨g', s.soft⟩ : GenSf Map) := fun e he z hz => by
    obtain ⟨e0, he0, hz0⟩ := hM.held e he z hz
    obtain ⟨q1, q2, q3, q4⟩ := D.hold e0 he0 z hz0
    refine ⟨Nat.lt_of_lt_of_le q1 hre, ?_, fun hd => ?_, fun x => ⟨fun hm => ?_, (q4 x).2⟩⟩
    · show unproxy g'.cond z = z
      rw [hcd]; exact q2
    · rcases hdefd _ hd with hd | ⟨⟨x, hx⟩ | hx, -⟩
      · exact q3 hd
      · exact (q4 x).1 hx
      · omega
    · rcases W1 x _ hm with hm | ⟨-, hm, -⟩
      · exact (q4 x).1 hm
      · omega
  refine ⟨⟨⟨fun y hy => ?_, fun y hy => ?_, fun k b j c hb hj hc => ?_, fun e he t ht => ?_,
    fun e he t ht o c hc => ?_⟩, orph,
    hap.blocks fun e he t ht x hr => rFrom_of_below hsame hjN hr (hUt' e he t ht), hM.top D.top, hH⟩, ?_⟩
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
        by_cases hold : HoonMap.get s.g.blocks x = some b
        · exact Nat.lt_of_lt_of_le (St.ment x b z hold h) hre
        · have hU : U x := Classical.byContradiction fun hU => hold (by rw [← hsame x hU]; exact hb)
          have hv : vOpsL id ((softCalls s.soft).map Prod.snd) x = [] :=
            vOpsL_nohead fun o c hc e => (hUs o c hc).2.1 (by rw [e]; exact hU)
          rw [hv] at h
          have hpb : post [] b = b := by cases b; simp [post]
          rw [hpb] at h
          exact hment x b z hU hb hold h
      cond := fun r w l h => by
        dsimp only at h; rw [hcd] at h
        exact Nat.lt_of_lt_of_le (St.cond r w l h) hre
      head := fun o c hc => by
        obtain ⟨b, hb, hf⟩ := St.head o c hc
        exact ⟨b, by rw [hsame _ (hUs o c hc).2.1]; exact hb, hf⟩ }

/-! ## The nested `+fork-sure` and the island's `%brz` -/

/-- The blocks after `+fork-sure` with kids `o0`, `o1`: the join at `bo` (parameters `P`, a hop to `o`), the kids'
hops to it passing `A0`, `A1`. -/
def fsBlocks (bl : Map Blob) (bo o o0 o1 : Nat) (P A0 A1 : List Nat) : Map Blob :=
  HoonMap.put (HoonMap.put (HoonMap.put bl bo ⟨P, [], Termin.hop (jmp0 o)⟩) o0 ⟨[], [], Termin.hop ⟨A0.map some, bo⟩⟩) o1
    ⟨[], [], Termin.hop ⟨A1.map some, bo⟩⟩

/-- **`+fork-sure`'s whole state** (no drop) at any kids `o0`, `o1`: fresh registers for the two needs, the join at
`bo` with the sure need's registers as parameters hopping to `o`, the kids hopping to it with their registers. -/
theorem forkSure_gen {sur : Sure S} {o o0 o1 : Nat} {g g' : Comp.Gen Map} {p : Sure S × Sure S} (hd : g.drop = false)
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) :
    (∀ x, x ∈ flattenNeed p.1.ned ∨ x ∈ flattenNeed p.2.ned → g.re ≤ x ∧ x < g'.re) ∧ g.re ≤ g'.re ∧
      g'.bo = g.bo + 1 ∧ g'.cond = g.cond ∧ g'.drop = g.drop ∧
      g'.blocks = fsBlocks g.blocks g.bo o o0 o1 (flattenNeed sur.ned) (flattenNeed p.1.ned) (flattenNeed p.2.ned) := by
  unfold forkSure at e
  obtain ⟨⟨n0, n1⟩, gK, hK, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold forkNeed at hK
  obtain ⟨⟨m0, m1⟩, gN, hN, h⟩ := bind_some hK
  obtain ⟨⟨k, eN⟩, -, -, -, -, -, r01⟩ := forkNeedGo_spec _ _ _ _ _ hN
  subst eN
  simp only [bind_apply, emit_apply, Option.bind_some, pure_apply] at h
  simp only [emir, Gen.emitted, hd, Bool.false_eq_true, if_false, Option.bind_some, pure_apply,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  refine ⟨fun x hx => r01 x (hx.imp (mem_flatten _ x).mp (mem_flatten _ x).mp), by simp, rfl, rfl, by rw [hd], rfl⟩

/-- **`DFG` and `DFSide` through the nested `+fork-sure sur o o0 o1`** (track O51p) at labels `o`, `o0`, `o1`
reserved below `bo` with no block, into which no block jumps, none a target or a soft label: the zone
`o0, o1, bo, o` is isolated (`dfGS_iso`).  The join defines the sure need's registers, trees of the stack
(`hP`: in `+fork`'s loop, the entry's own tree); the stack may grow by the kids' fresh registers at `o0`,
`o1` (`W1`).  After it the zone is isolated in the new blocks (`iso`), for the island's `%brz`.  Track DF2: `hM`,
`hap` as in `dfGS_iso`. -/
theorem dfGS_forkSureAt [MapKeys Map] {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s s' : GenSf Map} {sur : Sure S}
    {o o0 o1 : Nat} {p : Sure S × Sure S}
    (e : liftS (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) s = some (p, s'))
    (D : DFG Gs s) (St : DFSide Gs s)
    (hb : ∀ x, x = o0 ∨ x = o1 ∨ x = o → HoonMap.get s.g.blocks x = Option.none ∧ x < s.g.bo)
    (hnj : ∀ k b (j : Jmp), HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin →
      j.there ≠ o0 ∧ j.there ≠ o1 ∧ j.there ≠ o)
    (hUt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t ≠ o0 ∧ t ≠ o1 ∧ t ≠ o)
    (hUs : ∀ q c, HoonMap.get s.soft q = some c → ∀ x, x = q ∨ x = c.head ∨ x = c.last ∨ x = c.plain →
      x ≠ o0 ∧ x ≠ o1 ∧ x ≠ o)
    (hP : ∀ q ∈ flattenNeed sur.ned, ∃ y, q ∈ elsV Gs y)
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (W1 : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x ∨ (x = o0 ∧ q ∈ flattenNeed p.1.ned) ∨
      (x = o1 ∧ q ∈ flattenNeed p.2.ned))
    (W2 : ∀ x q, x ≠ o0 → x ≠ o1 → x ≠ s.g.bo → x ≠ o → q ∈ elsV Gs x → q ∈ elsV Gs' x)
    (hM : MarkSub Gs Gs') (hap : DFApart s.g.blocks Gs') :
    DFG Gs' s' ∧ DFSide Gs' s' ∧
      (∀ x, x ∈ flattenNeed p.1.ned ∨ x ∈ flattenNeed p.2.ned → s.g.re ≤ x ∧ x < s'.g.re) ∧
      s.g.re ≤ s'.g.re ∧ s'.g.bo = s.g.bo + 1 ∧ s'.g.cond = s.g.cond ∧ s'.soft = s.soft ∧
      s'.g.blocks = fsBlocks s.g.blocks s.g.bo o o0 o1 (flattenNeed sur.ned) (flattenNeed p.1.ned) (flattenNeed p.2.ned) ∧
      ∀ k b (j : Jmp), HoonMap.get s'.g.blocks k = some b → j ∈ getJmps b.fin →
        ((k = o0 ∨ k = o1 ∨ k = s.g.bo ∨ k = o) ↔ (j.there = o0 ∨ j.there = o1 ∨ j.there = s.g.bo ∨ j.there = o)) := by
  obtain ⟨e', hsf⟩ := liftS_run e
  obtain ⟨hfr, hre, hgbo, hgcd, hgdr, hbl0⟩ := forkSure_gen St.drop e'
  let U : Nat → Prop := fun x => x = o0 ∨ x = o1 ∨ x = s.g.bo ∨ x = o
  have hbo := (hb o (Or.inr (Or.inr rfl))).2
  have hb0 := (hb o0 (Or.inl rfl))
  have hb1 := (hb o1 (Or.inr (Or.inl rfl)))
  have hbl := hbl0
  simp only [fsBlocks] at hbl
  -- the new blocks
  have hcase : ∀ k b, HoonMap.get s'.g.blocks k = some b →
      (¬ U k ∧ HoonMap.get s.g.blocks k = some b) ∨
      (k = o1 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed p.2.ned).map some, s.g.bo⟩⟩) ∨
      (k = o0 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed p.1.ned).map some, s.g.bo⟩⟩) ∨
      (k = s.g.bo ∧ b = ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) := fun k b hk => by
    rw [hbl] at hk
    rcases get_put_cases hk with ⟨rfl, rfl⟩ | ⟨h1, hk1⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rcases get_put_cases hk1 with ⟨rfl, rfl⟩ | ⟨h0, hk2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases get_put_cases hk2 with ⟨rfl, rfl⟩ | ⟨hB, hk3⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    refine Or.inl ⟨fun hU => ?_, hk3⟩
    rcases hU with e | e | e | e
    · exact h0 e
    · exact h1 e
    · exact hB e
    · rw [e, (hb o (Or.inr (Or.inr rfl))).1] at hk3; cases hk3
  have hsame : ∀ k, ¬ U k → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [hbl, get_put_ne (fun e => hk (Or.inr (Or.inl e))), get_put_ne (fun e => hk (Or.inl e)),
      get_put_ne (fun e => hk (Or.inr (Or.inr (Or.inl e))))]
  have hiso : ∀ k b (j : Jmp), HoonMap.get s'.g.blocks k = some b → j ∈ getJmps b.fin → (U k ↔ U j.there) :=
    fun k b j hk hj => by
      rcases hcase k b hk with ⟨hU, hk⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine iff_of_false hU fun hj' => ?_
        obtain ⟨n0, n1, n2⟩ := hnj k b j hk hj
        have := St.jmp k b j hk hj
        rcases hj' with h | h | h | h
        · exact n0 h
        · exact n1 h
        · omega
        · exact n2 h
      all_goals
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact iff_of_true (by simp [U]) (by simp [U, jmp0])
  have hreS : s.g.re ≤ s'.g.re := hre
  refine (fun h => ⟨h.1, h.2, hfr, hre, hgbo, hgcd, hsf, hbl0, hiso⟩) (dfGS_iso (U := U) D St hsf ?_ ?_ hreS ?_ hsame hiso ?_ ?_ ?_ ?_ ?_ ?_ ?_
    htg ?_ ?_ hM hap)
  · exact hgcd
  · exact hgdr
  · rw [hgbo]; exact Nat.le_succ _
  · intro k b hk
    rw [hgbo]
    rcases hcase k b hk with ⟨-, hk⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Nat.lt_succ_of_lt (St.lab k b hk)
    · exact Nat.lt_succ_of_lt hb1.2
    · exact Nat.lt_succ_of_lt hb0.2
    · exact Nat.lt_succ_self _
  · intro k b j hk hj
    show j.there < s'.g.bo
    rw [hgbo]
    rcases hcase k b hk with ⟨-, hk⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Nat.lt_succ_of_lt (St.jmp k b j hk hj)
    all_goals
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      first | exact Nat.lt_succ_self _ | exact Nat.lt_succ_of_lt hbo
  · intro x hx
    show x < s'.g.bo
    rw [hgbo]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.lt_succ_of_lt hb0.2
    · exact Nat.lt_succ_of_lt hb1.2
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt hbo
  · intro e he t ht hU
    obtain ⟨n0, n1, n2⟩ := hUt e he t ht
    rcases hU with h | h | h | h
    · exact n0 h
    · exact n1 h
    · have := St.tgt e he t ht; omega
    · exact n2 h
  · intro q c hc
    have hlt := St.soft q c hc
    have hh : c.head < s.g.bo := by
      obtain ⟨b, hb', -⟩ := St.head q c hc
      exact St.lab _ b hb'
    have nU : ∀ x, x = q ∨ x = c.head ∨ x = c.last ∨ x = c.plain → x < s.g.bo → ¬ U x := fun x hx hxl hU => by
      obtain ⟨n0, n1, n2⟩ := hUs q c hc x hx
      rcases hU with h | h | h | h
      · exact n0 h
      · exact n1 h
      · omega
      · exact n2 h
    exact ⟨nU q (Or.inl rfl) hlt.1, nU _ (Or.inr (Or.inl rfl)) hh, nU _ (Or.inr (Or.inr (Or.inl rfl))) hlt.2.1,
      nU _ (Or.inr (Or.inr (Or.inr rfl))) hlt.2.2⟩
  · intro x b z hU hb' hold h
    rcases hcase x b hb' with ⟨hU', -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hU hU'
    · rcases h with h | h
      · exact (hfr z (Or.inr (by simpa using blockRF_hopArgs h))).2
      · simp [blockDefs_quiet] at h
    · rcases h with h | h
      · exact (hfr z (Or.inl (by simpa using blockRF_hopArgs h))).2
      · simp [blockDefs_quiet] at h
    · rcases h with h | h
      · exact absurd h (by simp [BlockRF, OpsRF, defsOf, finRegs, jmpRegs, jmp0])
      · have hz : z ∈ flattenNeed sur.ned := by simpa [blockDefs, defsOf] using h
        obtain ⟨y, hy⟩ := hP z hz
        exact Nat.lt_of_lt_of_le (St.vlt y z (Or.inr hy)) hre
  · intro x b d hU hb' hold h
    rcases hcase x b hb' with ⟨hU', -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hU hU'
    · simp [blockDefs_quiet] at h
    · simp [blockDefs_quiet] at h
    · exact Or.inl (hP d (by simpa [blockDefs, defsOf] using h))
  · intro x q hq
    rcases W1 x q hq with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl rfl, hfr q (Or.inl h)⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), hfr q (Or.inr h)⟩
  · intro x q hU hq
    exact W2 x q (fun e => hU (Or.inl e)) (fun e => hU (Or.inr (Or.inl e))) (fun e => hU (Or.inr (Or.inr (Or.inl e))))
      (fun e => hU (Or.inr (Or.inr (Or.inr e)))) hq

/-- The soft labels of `DFSide` are below `bo` (the head has a block). -/
theorem DFSide.softLt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (St : DFSide Gs s) {q : Nat} {c : SoftCall}
    (hc : HoonMap.get s.soft q = some c) : ∀ x, x = q ∨ x = c.head ∨ x = c.last ∨ x = c.plain → x < s.g.bo := by
  obtain ⟨a1, a2, a3⟩ := St.soft q c hc
  obtain ⟨b, hb, -⟩ := St.head q c hc
  have a4 := St.lab _ b hb
  rintro x (rfl | rfl | rfl | rfl) <;> assumption

/-- **`DFG` and `DFSide` through the island's `%brz` emit** (track O51p): the zone `k0, k1, bj, o2` below `bo`
isolated in the old blocks (`hZ`; after `dfGS_forkSureAt` and the nested islands), none of it a target or a soft
label, `py` below `re`: the `%brz` at the fresh label `i1` jumps into the zone, so the island `PC i1 k0 k1 bj o2`
is isolated in the new blocks (`iso`, `dfGS_island`'s `hbw`). -/
theorem dfGS_brz [MapKeys Map] {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} {py k0 k1 bj o2 i1 : Nat}
    (e : liftS (emit ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩ : CM Map Nat) s = some (i1, s'))
    (D : DFG Gs s) (St : DFSide Gs s)
    (hZ : ∀ k b (j : Jmp), HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin →
      ((k = k0 ∨ k = k1 ∨ k = bj ∨ k = o2) ↔ (j.there = k0 ∨ j.there = k1 ∨ j.there = bj ∨ j.there = o2)))
    (hZb : ∀ x, x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2 → x < s.g.bo)
    (hUt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ¬ (t = k0 ∨ t = k1 ∨ t = bj ∨ t = o2))
    (hUs : ∀ q c, HoonMap.get s.soft q = some c → ∀ x, x = q ∨ x = c.head ∨ x = c.last ∨ x = c.plain →
      ¬ (x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2))
    (hpy : py < s.g.re) :
    DFG Gs s' ∧ DFSide Gs s' ∧ i1 = s.g.bo ∧ s'.g.bo = s.g.bo + 1 ∧ s'.g.re = s.g.re ∧ s'.g.cond = s.g.cond ∧
      s'.soft = s.soft ∧ s'.g.blocks = HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩ ∧
      ∀ k b (j : Jmp), HoonMap.get s'.g.blocks k = some b → j ∈ getJmps b.fin →
        (PC i1 k0 k1 bj o2 k ↔ PC i1 k0 k1 bj o2 j.there) := by
  obtain ⟨e', hsf⟩ := liftS_run e
  rw [emit_apply] at e'
  simp only [Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, hg⟩ := e'
  have hbl : s'.g.blocks = HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩ := by
    rw [← hg]; simp [Gen.emitted, St.drop]
  have hgbo : s'.g.bo = s.g.bo + 1 := by rw [← hg]; rfl
  have hgre : s'.g.re = s.g.re := by rw [← hg]; rfl
  have hgcd : s'.g.cond = s.g.cond := by rw [← hg]; rfl
  have hgdr : s'.g.drop = s.g.drop := by rw [← hg]; rfl
  let U : Nat → Prop := PC s.g.bo k0 k1 bj o2
  have hcase : ∀ k b, HoonMap.get s'.g.blocks k = some b →
      (k ≠ s.g.bo ∧ HoonMap.get s.g.blocks k = some b) ∨
      (k = s.g.bo ∧ b = ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩) := fun k b hk => by
    rw [hbl] at hk
    rcases get_put_cases hk with ⟨rfl, rfl⟩ | ⟨h1, hk1⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, hk1⟩
  have hsame : ∀ k, ¬ U k → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [hbl, get_put_ne (fun e => hk (Or.inr e))]
  have hiso : ∀ k b (j : Jmp), HoonMap.get s'.g.blocks k = some b → j ∈ getJmps b.fin → (U k ↔ U j.there) :=
    fun k b j hk hj => by
      rcases hcase k b hk with ⟨h1, hk1⟩ | ⟨rfl, rfl⟩
      · have hjl := St.jmp k b j hk1 hj
        have hkl := St.lab k b hk1
        refine ⟨fun h => Or.inl ((hZ k b j hk1 hj).mp (h.resolve_right h1)), fun h => Or.inl ((hZ k b j hk1 hj).mpr
          (h.resolve_right (Nat.ne_of_lt hjl)))⟩
      · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> exact iff_of_true (Or.inr rfl) (by simp [U, PC, jmp0])
  refine (fun h => ⟨h.1, h.2, rfl, hgbo, hgre, hgcd, hsf, hbl, hiso⟩)
    (dfGS_iso (U := U) (Gs' := Gs) D St hsf hgcd hgdr (by rw [hgre]; exact Nat.le_refl _) (by rw [hgbo]; exact Nat.le_succ _) hsame hiso
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => Iff.rfl) (fun _ _ h => Or.inl h) (fun _ _ _ h => h) (MarkSub.refl _) D.apart)
  · intro k b hk
    rw [hgbo]
    rcases hcase k b hk with ⟨-, hk1⟩ | ⟨rfl, -⟩
    · exact Nat.lt_succ_of_lt (St.lab k b hk1)
    · exact Nat.lt_succ_self _
  · intro k b j hk hj
    show j.there < s'.g.bo
    rw [hgbo]
    rcases hcase k b hk with ⟨-, hk1⟩ | ⟨rfl, rfl⟩
    · exact Nat.lt_succ_of_lt (St.jmp k b j hk1 hj)
    · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact Nat.lt_succ_of_lt (hZb _ (Or.inl rfl))
      · exact Nat.lt_succ_of_lt (hZb _ (Or.inr (Or.inl rfl)))
  · intro x hx
    show x < s'.g.bo
    rw [hgbo]
    rcases hx with hx | rfl
    · exact Nat.lt_succ_of_lt (hZb x hx)
    · exact Nat.lt_succ_self _
  · intro e he t ht hU
    rcases hU with hU | hU
    · exact hUt e he t ht hU
    · have := St.tgt e he t ht; omega
  · intro q c hc
    have nU : ∀ x, x = q ∨ x = c.head ∨ x = c.last ∨ x = c.plain → ¬ U x := fun x hx hU => by
      rcases hU with hU | hU
      · exact hUs q c hc x hx hU
      · have := St.softLt hc x hx; omega
    exact ⟨nU q (Or.inl rfl), nU _ (Or.inr (Or.inl rfl)), nU _ (Or.inr (Or.inr (Or.inl rfl))),
      nU _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  · intro x b z hU hb hold h
    rcases hcase x b hb with ⟨h1, hk1⟩ | ⟨rfl, rfl⟩
    · exact absurd hk1 hold
    · rcases h with h | h
      · rw [blockRF_brz0 h, hgre]; exact hpy
      · simp [blockDefs_quiet] at h
  · intro x b d hU hb hold h
    rcases hcase x b hb with ⟨h1, hk1⟩ | ⟨rfl, rfl⟩
    · exact absurd hk1 hold
    · simp [blockDefs_quiet] at h

/-! ## One entry's island closed: `+proxy`, `%brz`, `+insert-hop` -/

/-- **An entry's island closed at `DFG`** (track O51p): `+proxy rc a`, the `%brz` at `i1` (`dfGS_brz`) and
`+insert-hop a i1 o2` (`dfGS_island`) chained, from the state after the entry's nested loop: the zone
`k0, k1, bj, o2` isolated (`dfGS_forkSureAt`'s `iso`, kept by the nested loop) with the kids' hops and the join
in place, `o2` still empty; the zone from `B0` on, `a`, the soft labels and the targets below it, `a` no soft
head and no `last`; `rc` below `re`, undefined modulo `unproxy` and of no tree and no req need (the forked
register: an orphan); no original of `cond` a kid's register.  The stack before (`Gs`) and after (`Gs'`) as in
`dfGS_island` (track DF2: with `hM`, `hap` at the blocks before).  In `forkBonds` the three steps are consecutive; `forkForks` interleaves two entries' steps, each
of which is `dfGS_proxy`, `dfGS_brz`, `dfGS_island` alone. -/
theorem dfGS_close [MapKeys Map] {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s s1 s2 s3 : GenSf Map}
    {rc a k0 k1 bj o2 py i1 B0 : Nat} {A0 A1 P : List Nat} {u : Unit}
    (e1 : liftS (proxy rc a : CM Map Nat) s = some (py, s1))
    (e2 : liftS (emit ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩ : CM Map Nat) s1 = some (i1, s2))
    (e3 : liftS (insertHop a i1 o2 : CM Map Unit) s2 = some (u, s3))
    (D : DFG Gs s) (St : DFSide Gs s)
    (hZ : ∀ k b (j : Jmp), HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin →
      ((k = k0 ∨ k = k1 ∨ k = bj ∨ k = o2) ↔ (j.there = k0 ∨ j.there = k1 ∨ j.there = bj ∨ j.there = o2)))
    (hk0 : HoonMap.get s.g.blocks k0 = some ⟨[], [], Termin.hop ⟨A0.map some, bj⟩⟩)
    (hk1 : HoonMap.get s.g.blocks k1 = some ⟨[], [], Termin.hop ⟨A1.map some, bj⟩⟩)
    (hbj : HoonMap.get s.g.blocks bj = some ⟨P, [], Termin.hop (jmp0 o2)⟩)
    (ho2 : HoonMap.get s.g.blocks o2 = Option.none) (ho2L : o2 < s.g.bo)
    (hZB : ∀ x, x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2 → B0 ≤ x) (hB0 : B0 ≤ s.g.bo) (haB : a < B0)
    (hsB : ∀ o c, HoonMap.get s.soft o = some c → o < B0 ∧ c.head < B0 ∧ c.last < B0 ∧ c.plain < B0 ∧
      c.head ≠ a ∧ c.last ≠ a)
    (htB : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < B0)
    (htg : ∀ t, (∃ e ∈ Gs', t ∈ gTgts e.1) ↔ (∃ e ∈ Gs, t ∈ gTgts e.1))
    (hv : ∀ x q, x ≠ a → (q ∈ elsV Gs' x ↔ q ∈ elsV Gs x))
    (hva : ∀ q, q ∈ elsV Gs a ↔ q ∈ elsV Gs' a ∨ q ∈ P)
    (hA0 : ∀ q ∈ A0, q ∈ elsV Gs k0) (hA1 : ∀ q ∈ A1, q ∈ elsV Gs k1)
    (hni : ∀ q, q ∉ elsV Gs bj ∧ q ∉ elsV Gs o2)
    (hko : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w ∉ elsV Gs k0 ∧ w ∉ elsV Gs k1)
    (hrc : rc < s.g.re) (hrcD : ¬ Defd (unpM s.g) rc) (hrcV : ∀ x, rc ∉ elsV Gs x ∧ rc ∉ softV s.soft x)
    (hM : MarkSub Gs Gs') (hap : DFApart s.g.blocks Gs') :
    DFG Gs' s3 ∧ DFSide Gs' s3 := by
  obtain ⟨D1, St1, rfl, hre1, hbl1, hbo1, hsf1, ⟨tag, hpy1⟩, hcd1⟩ := dfGS_proxy e1 D St hrc
  have hZl : ∀ x, x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2 → x < s.g.bo := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact St.lab _ _ hk0
    · exact St.lab _ _ hk1
    · exact St.lab _ _ hbj
    · exact ho2L
  have hZ1 : ∀ k b (j : Jmp), HoonMap.get s1.g.blocks k = some b → j ∈ getJmps b.fin →
      ((k = k0 ∨ k = k1 ∨ k = bj ∨ k = o2) ↔ (j.there = k0 ∨ j.there = k1 ∨ j.there = bj ∨ j.there = o2)) := by
    rw [hbl1]; exact hZ
  have nZ : ∀ x, x < B0 → ¬ (x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2) := fun x hx hZx => by
    have := hZB x hZx; omega
  obtain ⟨D2, St2, rfl, hbo2, hre2, hcd2, hsf2, hbl2, hiso2⟩ := dfGS_brz e2 D1 St1 hZ1
    (fun x hx => by rw [hbo1]; exact hZl x hx) (fun e he t ht => nZ t (htB e he t ht))
    (fun q c hc x hx => by
      rw [hsf1] at hc
      obtain ⟨b1, b2, b3, b4, -⟩ := hsB q c hc
      rcases hx with rfl | rfl | rfl | rfl
      · exact nZ _ b1
      · exact nZ _ b2
      · exact nZ _ b3
      · exact nZ _ b4)
    (by rw [hre1]; exact Nat.lt_succ_self _)
  -- the state after the `%brz`
  have hne : ∀ x, x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2 → x ≠ s1.g.bo := fun x hx => by
    rw [hbo1]; exact Nat.ne_of_lt (hZl x hx)
  have g2 : ∀ x, x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2 → HoonMap.get s2.g.blocks x = HoonMap.get s.g.blocks x :=
    fun x hx => by rw [hbl2, get_put_ne (hne x hx), hbl1]
  have hD2 : ¬ Defd (unpM s2.g) rc := fun hd => by
    obtain ⟨o, b, hb1, hm⟩ := defd_iff.mp hd
    simp only [unpM, get_mapVals] at hb1
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    rw [blockDefs_renBlob] at hm
    obtain ⟨d, hd, hdu⟩ := List.mem_map.mp hm
    rw [hbl2] at hb0
    rcases get_put_cases hb0 with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
    · simp [blockDefs_quiet] at hd
    · rw [hbl1] at hb0
      have hdl : d < s.g.re := St.ment o b0 d hb0 (Or.inr (mem_blockDefs_post.mpr (Or.inl hd)))
      have hu : unproxy s2.g.cond d = unproxy s.g.cond d := by
        rw [hcd2]; exact unproxy_of_get (hcd1 d (Nat.ne_of_lt hdl))
      rw [hu] at hdu
      exact hrcD (hdu ▸ defd_unpM_of (defd_iff.mpr ⟨o, b0, hb0, hd⟩))
  have hsub : ∀ x q, q ∈ elsV Gs' x → q ∈ elsV Gs x := fun x q h => by
    by_cases hx : x = a
    · subst hx; exact (hva q).mpr (Or.inl h)
    · exact (hv x q hx).mp h
  refine dfGS_island (B0 := B0) e3 D2 St2 (by rw [hbl2]; exact get_put_self) (by rw [g2 _ (Or.inl rfl)]; exact hk0)
    (by rw [g2 _ (Or.inr (Or.inl rfl))]; exact hk1) (by rw [g2 _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hbj)
    (by rw [g2 _ (Or.inr (Or.inr (Or.inr rfl)))]; exact ho2) (by rw [hbo2, hbo1]; exact Nat.lt_succ_of_lt ho2L)
    (fun k b j hb hj hp => (hiso2 k b j hb hj).mpr hp) (fun x hx => ?_) haB
    (fun o c hc => by rw [hsf2, hsf1] at hc; exact hsB o c hc) htB htg hv hva hA0 hA1 (fun q => ?_) ?_ ?_ hM
    (hap.blocks fun e he t ht x hr => ?_)
  rotate_right
  · obtain ⟨e0, he0, ht0⟩ := (htg t).mp ⟨e, he, ht⟩
    rw [hbl2, hbl1, hbo1] at hr
    exact rFrom_of_below (P := fun k => k < s.g.bo) (fun k hk => get_put_ne (Nat.ne_of_lt hk))
      (fun k b j _ hb hj => St.jmp k b j hb hj) hr (St.tgt e0 he0 t ht0)
  · rcases hx with hx | rfl
    · exact hZB x hx
    · rw [hbo1]; exact hB0
  · refine ⟨?_, (hni q).1, (hni q).2⟩
    rw [hbo1]; exact (St.vbo _ q (Nat.le_refl _)).2
  · intro r w l h
    rw [hcd2] at h
    by_cases hr : r = s.g.re
    · subst hr; rw [hpy1] at h; cases h; exact ⟨(hrcV k0).1, (hrcV k1).1⟩
    · rw [hcd1 r hr] at h; exact hko r w l h
  · have hu : unproxy s2.g.cond s.g.re = rc := by simp only [unproxy, hcd2, hpy1]
    rw [hu, hre2, hre1, hsf2, hsf1]
    exact ⟨Nat.lt_succ_of_lt hrc, hD2, fun x => ⟨fun h => (hrcV x).1 (hsub x rc h), (hrcV x).2⟩⟩

/-! ## The label steps and the frame of an isolated zone -/

/-- **`DFG` and `DFSide` where only `bo` grows (and the tags change)**: `oo`, `+copy-tag` (`DFG.of_same`). -/
theorem dfGS_bo {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} (D : DFG Gs s) (St : DFSide Gs s)
    (hs : s'.soft = s.soft) (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hr : s'.g.re = s.g.re)
    (hd : s'.g.drop = s.g.drop) (hbo : s.g.bo ≤ s'.g.bo) : DFG Gs s' ∧ DFSide Gs s' := by
  refine ⟨D.of_same hs hb hc hr, ?_⟩
  exact {
    drop := by rw [hd]; exact St.drop
    lab := fun k b h => Nat.lt_of_lt_of_le (St.lab k b (by rw [← hb]; exact h)) hbo
    jmp := fun k b j h hj => Nat.lt_of_lt_of_le (St.jmp k b j (by rw [← hb]; exact h) hj) hbo
    tgt := fun e he t ht => Nat.lt_of_lt_of_le (St.tgt e he t ht) hbo
    vlt := fun z q h => by rw [hr]; rw [hs] at h; exact St.vlt z q h
    vbo := fun z q hz => by rw [hs]; exact St.vbo z q (Nat.le_trans hbo hz)
    soft := fun o c h => by
      rw [hs] at h
      obtain ⟨a1, a2, a3⟩ := St.soft o c h
      exact ⟨Nat.lt_of_lt_of_le a1 hbo, Nat.lt_of_lt_of_le a2 hbo, Nat.lt_of_lt_of_le a3 hbo⟩
    ment := fun x b z h hz => by rw [hr]; rw [hb] at h; rw [hs] at hz; exact St.ment x b z h hz
    cond := fun r w l h => by rw [hr]; rw [hc] at h; exact St.cond r w l h
    head := fun o c h => by rw [hb]; rw [hs] at h; exact St.head o c h }

/-- **An isolated zone stays isolated** where the blocks change only off the zone and the changed blocks jump off
it (a nested loop's frame: new blocks at fresh labels, the entries' hops to their islands, the entries' old ends at
their `o2`). -/
theorem iso_keep {Z : Nat → Prop} {bl bl' : Map Blob}
    (hZ : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → (Z k ↔ Z j.there))
    (hc : ∀ k b, HoonMap.get bl' k = some b → HoonMap.get bl k ≠ some b → ¬ Z k ∧ ∀ j ∈ getJmps b.fin, ¬ Z j.there) :
    ∀ k b (j : Jmp), HoonMap.get bl' k = some b → j ∈ getJmps b.fin → (Z k ↔ Z j.there) := fun k b j hb hj => by
  by_cases ho : HoonMap.get bl k = some b
  · exact hZ k b j ho hj
  · obtain ⟨h1, h2⟩ := hc k b hb ho
    exact iff_of_false h1 (h2 j hj)

#check @proxy_gen
#check @cond_re_none
#check @dfGS_proxy
#check @softReg_closed
#check @softReg_on
#check @SoftSese.on
#check @dfGS_iso
#check @forkSure_gen
#check @dfGS_forkSureAt
#check @DFSide.softLt
#check @dfGS_brz
#check @dfGS_close
#check @dfGS_bo
#check @iso_keep
