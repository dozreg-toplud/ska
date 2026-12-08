import lemmas.Ska.DFEndKern

/-! # `DFG` through `%mean`'s soft bond (track O51m)

`meanBondS` is `+soft-new` of the prologue's entry at the top's target `t`, then `+soft-bond` there: three fresh
hops `l → t`, `o → l`, `h → o` (`dfG_hop` twice, then `dfG_emitTop` with the goal's tree left at `o` as the bond
of a bunt root at `h` and the riders moved to `h`: `bondV`), `+set-tag` (`DFG.of_same`, `DFSide.of_same`), and the
entry put at `o` with head `h`, `last` `l`, `plain` `t` and no req (`dfGS_softPut`: no virtual op and no virtual
parameter, so `DFOrph` is kept through `liveK_post_congr`; its structural facts from the three hops,
`softSese_bond`).  The shared step is `dfGS_newBond` (any entry fields: `tailBondS`'s soft path is the same pair
after its block); `dfGS_meanBond` is its instance.  ONE premise `FreshT`: no block jumps to `t` and no lower
element targets it (KIND: run fact, the prologue's hop is emitted just before; EXECUTED, scratch
`track-o51/m/m1.lean`: 357 of 357 `%mean` soft bonds of the registered compiles and the 396 witnesses, with
`DFOrph` (mode 64) and `DFSt` (`dfB 124`) before and after, and `t` the last label). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## A label no block jumps to -/

/-- A label no block jumps to is reached from itself only. -/
theorem rFrom_eq_of_noJmp {bl : Map Blob} {t : Nat}
    (h : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there ≠ t) {a : Nat}
    (hr : RFrom bl a t) : a = t := by
  induction hr with
  | refl => rfl
  | step hb hj _ ih => exact absurd (ih h) (h _ _ _ hb hj)

/-- A label no block jumps to is an entry of any stack. -/
theorem gEntry_of_noJmp {Γ : Type} {bl : Map Blob} {Gs : List (GEl S Γ)} {t : Nat}
    (h : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there ≠ t) : GEntry bl Gs t :=
  fun _ _ _ _ b j hb hj hr => h _ b j hb hj (rFrom_eq_of_noJmp h hr)

/-- **The top's target is fresh** (track O51m; the premise of `dfGS_newBond`): no block jumps to `t` and no lower
element targets it (`%mean`'s prologue hop, emitted just before its soft bond; KIND: run fact, EXECUTED as
`track-o51/m/m1.lean`, 357 of 357). -/
def FreshT {Γ : Type} (Gs : List (GEl S Γ)) (bl : Map Blob) (t : Nat) : Prop :=
  (∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there ≠ t) ∧ ∀ e ∈ Gs, t ∉ gTgts e.1

/-! ## Liveness across other virtual ops -/

/-- **Liveness across other ops after the bodies** (track O51m): the blocks `bl0` with `V x` or `V' x` after the
body of each, augmented: where the augmented `V'` reads first what `V` does and defines only what `V` does, a
register live with `V` is live with `V'` (same kills). -/
theorem liveK_post_congr {bl0 bl bl' : Map Blob} {V V' : Nat → List Pole} {ks : Nat → List Nat}
    {K : Nat → Nat → Prop} (hp : Post V bl0 bl) (hp' : Post V' bl0 bl')
    (hr : ∀ x y, OpsRF (augOps ks (V x)) y → OpsRF (augOps ks (V' x)) y)
    (hd : ∀ x y, y ∈ defsOf (augOps ks (V' x)) → y ∈ defsOf (augOps ks (V x))) {k z : Nat}
    (h : LiveK (mapVals (augBlob ks) bl) K k z) : LiveK (mapVals (augBlob ks) bl') K k z := by
  have get' : ∀ x b, HoonMap.get (mapVals (augBlob ks) bl) x = some b → ∃ b0,
      b = post (augOps ks (V x)) (augBlob ks b0) ∧
      HoonMap.get (mapVals (augBlob ks) bl') x = some (post (augOps ks (V' x)) (augBlob ks b0)) := fun x b hb => by
    rw [get_mapVals, hp x] at hb
    obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
    refine ⟨b0, augBlob_post _ _ _, ?_⟩
    rw [get_mapVals, hp' x, hb0]
    simp only [Option.map_some, augBlob_post]
  induction h with
  | here hb hrf hk =>
    obtain ⟨b0, rfl, hb'⟩ := get' _ _ hb
    exact LiveK.here hb'
      ((blockRF_post_back (D := False) (fun h => Or.inl (hr _ _ h)) (hd _ _) hrf).resolve_right id) hk
  | next hb hj _ hnd hk ih =>
    obtain ⟨b0, rfl, hb'⟩ := get' _ _ hb
    refine LiveK.next hb' hj ih (fun hm => hnd ?_) hk
    rw [mem_blockDefs_post] at hm ⊢
    exact hm.imp_right (hd _ _)

/-- **A soft map grown by an entry with no req** (track O51m): `sf'` is `sf` with `c` at the key `o` (none
before).  The virtual ops read first and define the same registers, and the virtual parameters are the same. -/
theorem vOpsL_putNil [MapKeys Map] {sf sf' : Map SoftCall} {o : Nat} {c : SoftCall}
    (hg : ∀ k, HoonMap.get sf' k = if k = o then some c else HoonMap.get sf k) (hn : HoonMap.get sf o = Option.none)
    (hr : c.req = []) (x y : Nat) :
    (OpsRF (vOpsL id ((softCalls sf').map Prod.snd) x) y ↔ OpsRF (vOpsL id ((softCalls sf).map Prod.snd) x) y) ∧
      (y ∈ defsOf (vOpsL id ((softCalls sf').map Prod.snd) x) ↔
        y ∈ defsOf (vOpsL id ((softCalls sf).map Prod.snd) x)) ∧
      (y ∈ softV sf' x ↔ y ∈ softV sf x) := by
  have hc : ∀ c' : SoftCall, c'.req ≠ [] →
      ((∃ k, HoonMap.get sf' k = some c') ↔ ∃ k, HoonMap.get sf k = some c') := by
    intro c' hc'
    constructor
    · rintro ⟨k, hk⟩
      rw [hg k] at hk
      split at hk
      · cases hk; exact absurd hr hc'
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hg k, if_neg (fun e => by subst e; rw [hn] at hk; cases hk)]
      exact hk
  have hc2 : ∀ c' : SoftCall, c'.req ≠ [] →
      (c' ∈ (softCalls sf').map Prod.snd ↔ c' ∈ (softCalls sf).map Prod.snd) :=
    fun c' h => by rw [mem_softCalls_map, mem_softCalls_map]; exact hc c' h
  refine ⟨?_, ?_, ?_⟩
  · rw [opsRF_vOpsL, opsRF_vOpsL]
    constructor
    · rintro ⟨c', h1, h2, p, hp, h3⟩
      exact ⟨c', (hc2 c' (List.ne_nil_of_mem hp)).mp h1, h2, p, hp, h3⟩
    · rintro ⟨c', h1, h2, p, hp, h3⟩
      exact ⟨c', (hc2 c' (List.ne_nil_of_mem hp)).mpr h1, h2, p, hp, h3⟩
  · rw [mem_defsOf_vOpsL, mem_defsOf_vOpsL]
    constructor
    · rintro ⟨c', h1, h2, p, hp, h3⟩
      exact ⟨c', (hc2 c' (List.ne_nil_of_mem hp)).mp h1, h2, p, hp, h3⟩
    · rintro ⟨c', h1, h2, p, hp, h3⟩
      exact ⟨c', (hc2 c' (List.ne_nil_of_mem hp)).mpr h1, h2, p, hp, h3⟩
  · rw [softV_mem, softV_mem]
    constructor
    · rintro ⟨k, c', hk, h1, q, hq, h2⟩
      obtain ⟨k', hk'⟩ := (hc c' (List.ne_nil_of_mem hq)).mp ⟨k, hk⟩
      exact ⟨k', c', hk', h1, q, hq, h2⟩
    · rintro ⟨k, c', hk, h1, q, hq, h2⟩
      obtain ⟨k', hk'⟩ := (hc c' (List.ne_nil_of_mem hq)).mpr ⟨k, hk⟩
      exact ⟨k', c', hk', h1, q, hq, h2⟩

/-- **`DFSide` at a state with the same blocks, `cond`, `bo`, drop and soft map, `re` grown** (`+set-tag` changes
the tags only; `DFG.of_reLe` for `DFSide`; track O51v: over `re`, `+re` grows it). -/
theorem DFSide.of_same {Γ : Type} {Gs : List (GEl S Γ)} {s s' : GenSf Map} (h : DFSide Gs s)
    (hs : s'.soft = s.soft) (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hr : s.g.re ≤ s'.g.re)
    (hbo : s'.g.bo = s.g.bo) (hd : s'.g.drop = s.g.drop) : DFSide Gs s' where
  drop := hd.trans h.drop
  lab k b hk := by rw [hbo]; rw [hb] at hk; exact h.lab k b hk
  jmp k b j hk hj := by rw [hbo]; rw [hb] at hk; exact h.jmp k b j hk hj
  tgt e he t ht := by rw [hbo]; exact h.tgt e he t ht
  vlt z q hq := by rw [hs] at hq; exact Nat.lt_of_lt_of_le (h.vlt z q hq) hr
  vbo z q hz := by rw [hs]; rw [hbo] at hz; exact h.vbo z q hz
  soft o c hc' := by rw [hbo]; rw [hs] at hc'; exact h.soft o c hc'
  ment x b z hx hz := by rw [hb] at hx; rw [hs] at hz; exact Nat.lt_of_lt_of_le (h.ment x b z hx hz) hr
  cond r w l hrl := by rw [hc] at hrl; exact Nat.lt_of_lt_of_le (h.cond r w l hrl) hr
  head o c hc' := by rw [hb]; rw [hs] at hc'; exact h.head o c hc'

/-! ## A new soft entry with no req -/

/-- **`DFG` and `DFSide` after a new soft entry with no req** (track O51m; `+soft-bond`'s moved entry): the
blocks kept, the soft map grown by `c` at a key `o` that had none and that no element targets (`hnt`), with
its structural facts from every target (`hse`), entered from its head only (`hin`), its head a hop to it
(`hhd`), its key, `last` and `plain` below `bo` (`hlt`).  No virtual op and no virtual parameter is new
(`vOpsL_putNil`), so `DFOrph` is kept (`liveK_post_congr` both ways). -/
theorem dfGS_softPut [MapKeys Map] {Γ : Type} {Gs : List (GEl S Γ)} {g : Comp.Gen Map} {sf sf' : Map SoftCall} {o : Nat}
    {c : SoftCall} (D : DFG Gs ⟨g, sf⟩) (St : DFSide Gs ⟨g, sf⟩)
    (hg : ∀ k, HoonMap.get sf' k = if k = o then some c else HoonMap.get sf k) (hn : HoonMap.get sf o = Option.none)
    (hr : c.req = []) (hnt : ∀ e ∈ Gs, o ∉ gTgts e.1)
    (hse : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, SoftSese g.blocks t o c)
    (hin : ∀ k b (j : Jmp), HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → j.there = o → k = c.head)
    (hhd : ∃ b, HoonMap.get g.blocks c.head = some b ∧ b.fin = Termin.hop (jmp0 o))
    (hlt : o < g.bo ∧ c.last < g.bo ∧ c.plain < g.bo) :
    DFG Gs ⟨g, sf'⟩ ∧ DFSide Gs ⟨g, sf'⟩ := by
  have V := vOpsL_putNil hg hn hr
  have hk : ∀ p c', HoonMap.get sf' p = some c' → (p = o ∧ c' = c) ∨ (p ≠ o ∧ HoonMap.get sf p = some c') :=
    fun p c' h => by
      rw [hg p] at h
      split at h
      · rename_i e; cases h; exact Or.inl ⟨e, rfl⟩
      · rename_i e; exact Or.inr ⟨e, h⟩
  have fw : ∀ {bl bl' : Map Blob} {K : Nat → Nat → Prop} {k z : Nat},
      Post (vOpsL id ((softCalls sf).map Prod.snd)) g.blocks bl →
      Post (vOpsL id ((softCalls sf').map Prod.snd)) g.blocks bl' →
      LiveK (mapVals (augBlob (keysTo g.cond)) bl') K k z → LiveK (mapVals (augBlob (keysTo g.cond)) bl) K k z :=
    fun hp hp' h => liveK_post_congr hp' hp
      (fun x y h => opsRF_aug_vOpsL.mpr ((V x y).1.mp (opsRF_aug_vOpsL.mp h)))
      (fun x y h => by
        rw [mem_defsOf_augOps_iff] at h ⊢
        exact h.imp (V x y).2.1.mpr fun ⟨w, hw, hy⟩ => ⟨w, (V x w).2.1.mpr hw, hy⟩) h
  have bw : ∀ {bl bl' : Map Blob} {K : Nat → Nat → Prop} {k z : Nat},
      Post (vOpsL id ((softCalls sf).map Prod.snd)) g.blocks bl →
      Post (vOpsL id ((softCalls sf').map Prod.snd)) g.blocks bl' →
      LiveK (mapVals (augBlob (keysTo g.cond)) bl) K k z → LiveK (mapVals (augBlob (keysTo g.cond)) bl') K k z :=
    fun hp hp' h => liveK_post_congr hp hp'
      (fun x y h => opsRF_aug_vOpsL.mpr ((V x y).1.mpr (opsRF_aug_vOpsL.mp h)))
      (fun x y h => by
        rw [mem_defsOf_augOps_iff] at h ⊢
        exact h.imp (V x y).2.1.mp fun ⟨w, hw, hy⟩ => ⟨w, (V x w).2.1.mp hw, hy⟩) h
  refine ⟨⟨⟨D.defLt, fun y hy => D.unp y (hy.imp_right fun ⟨z, hz⟩ => ⟨z, hz.imp_right (V z y).2.2.mp⟩),
    fun k b j c' hb hj hc' => ?_, fun e he t ht => ?_, fun e he t ht p c' hc' => ?_⟩, ?_⟩, ?_⟩
  · rcases hk _ _ hc' with ⟨he, rfl⟩ | ⟨-, hc0⟩
    · simp only [unpM, get_mapVals] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      exact hin k b0 j0 hb0 hj0 he
    · exact D.into k b j c' hb hj hc0
  · show HoonMap.get sf' t = Option.none
    rw [hg t, if_neg (fun (h : t = o) => hnt e he (h ▸ ht))]
    exact D.ent e he t ht
  · rcases hk _ _ hc' with ⟨rfl, rfl⟩ | ⟨-, hc0⟩
    · exact hse e he t ht
    · exact D.sese e he t ht p c' hc0
  · intro bl' hp' e he t ht hen z hl
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls sf).map Prod.snd)) g.blocks
    rcases D.orph bl hp e he t ht hen z (fw hp hp' hl) with h1 | ⟨hu, e2, he2, t2, ht2, hn2, hr2, hl2⟩
    · exact Or.inl ⟨h1.1, h1.2.1, fun x => ⟨(h1.2.2 x).1, fun hm => (h1.2.2 x).2 ((V x _).2.2.mp hm)⟩⟩
    · exact Or.inr ⟨hu, e2, he2, t2, ht2, hn2, hr2, bw hp hp' hl2⟩
  · refine ⟨St.drop, St.lab, St.jmp, St.tgt, fun z q hq => St.vlt z q (hq.imp_left (V z q).2.2.mp),
      fun z q hz => ⟨fun h => (St.vbo z q hz).1 ((V z q).2.2.mp h), (St.vbo z q hz).2⟩, fun p c' hc' => ?_,
      fun x b z hx hz => St.ment x b z hx ?_, St.cond, fun p c' hc' => ?_⟩
    · rcases hk _ _ hc' with ⟨rfl, rfl⟩ | ⟨-, hc0⟩
      · exact hlt
      · exact St.soft p c' hc0
    · rcases hz with hz | hz
      · exact Or.inl ((blockRF_post_back (D := False) (fun h => Or.inl ((V x z).1.mp h)) (V x z).2.1.mpr hz).resolve_right
          id)
      · rw [mem_blockDefs_post] at hz ⊢
        exact Or.inr (hz.imp_right (V x z).2.1.mp)
    · rcases hk _ _ hc' with ⟨rfl, rfl⟩ | ⟨-, hc0⟩
      · exact hhd
      · exact St.head p c' hc0

/-- **The structural facts of `+soft-bond`'s entry** (track O51m): the key `o` hops to `last`, the head hops to
`o`; `o` is entered from the head only, `last` from `o` only, `plain` from `last` only.  Then the region is `o`
alone, and from any label other than `o`, `last` and `plain` the facts hold. -/
theorem softSese_bond {bl : Map Blob} {e o : Nat} {c : SoftCall}
    (hh : ∃ b, HoonMap.get bl c.head = some b ∧ b.fin = Termin.hop (jmp0 o))
    (ho : ∃ b, HoonMap.get bl o = some b ∧ b.fin = Termin.hop (jmp0 c.last))
    (hj : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin →
      (j.there = o → k = c.head) ∧ (j.there = c.last → k = o) ∧ (j.there = c.plain → k = c.last))
    (hne : c.head ≠ c.last ∧ c.head ≠ o ∧ o ≠ c.last) (he : e ≠ o ∧ e ≠ c.last ∧ e ≠ c.plain) :
    SoftSese bl e o c := by
  have reg : ∀ x, SoftReg bl o c.last x → x = o := fun x h => by
    induction h with
    | key _ => rfl
    | step _ hb hjm hn ih =>
      obtain ⟨b', hb', hf⟩ := ho
      rw [ih, hb'] at hb
      cases hb
      rw [hf] at hjm
      simp only [getJmps, List.mem_singleton] at hjm
      subst hjm
      exact (hn rfl).elim
  obtain ⟨bh, hbh, hfh⟩ := hh
  refine ⟨⟨bh, jmp0 o, hbh, hfh, rfl⟩, ⟨hne.1, fun h => hne.2.1 (reg _ h)⟩, ⟨fun h => he.1 (reg _ h), he.2.1, he.2.2⟩,
    fun k b j hb hjm hr => ?_, fun k b j hb hjm hp => (hj k b j hb hjm).2.2 hp⟩
  rcases hr with hr | hr
  · exact Or.inr ⟨(hj k b j hb hjm).1 (reg _ hr), reg _ hr⟩
  · exact Or.inl (by rw [(hj k b j hb hjm).2.1 hr]; exact SoftReg.key hne.2.2)

/-- **The trees of `+soft-bond`'s third hop** (track O51m): the goal's tree `ofSure sr` at `o` stays at `o` as the
bond of a bunt root at the fresh `h`, the riders move from `o` to `h`: `dfG_emitTop`'s `V1`-`V3`. -/
theorem bondV {Γ : Type} (sr : Sure S) (R : List (Lazy S)) (γ : Γ) (o h : Nat) :
    (∀ x q, x ≠ h → TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sr)]) (jmp0 h), R, γ) : GEl S Γ)) x q →
      TW (elEs ((CGoalL.next (ofSure sr) (jmp0 o), R, γ) : GEl S Γ)) x q) ∧
    (∀ q, TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sr)]) (jmp0 h), R, γ) : GEl S Γ)) h q →
      ∃ x, TW (elEs ((CGoalL.next (ofSure sr) (jmp0 o), R, γ) : GEl S Γ)) x q) ∧
    (∀ x q, TW (elEs ((CGoalL.next (ofSure sr) (jmp0 o), R, γ) : GEl S Γ)) x q →
      TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sr)]) (jmp0 h), R, γ) : GEl S Γ)) x q ∨
        (x ∈ gTgts (CGoalL.next (ofSure sr) (jmp0 o) : CGoalL S) ∧
          TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sr)]) (jmp0 h), R, γ) : GEl S Γ)) h q)) := by
  have A : ∀ x q, TW (elEs ((CGoalL.next (ofSure sr) (jmp0 o), R, γ) : GEl S Γ)) x q ↔
      (x = o ∧ q ∈ flattenNeed sr.ned) ∨ TW (fEs R o) x q := fun x q => by
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs, tw_treeEs, entries_ofSure]
    simp only [tw_nil, or_false]
    exact Iff.rfl
  have B : ∀ x q, TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sr)]) (jmp0 h), R, γ) : GEl S Γ)) x q ↔
      (x = o ∧ q ∈ flattenNeed sr.ned) ∨ TW (fEs R h) x q := fun x q => by
    have he : entries (mk Sure.bunt [] [(o, ofSure sr)]) = [(o, ofSure sr)] := by
      simp [entries, bondEntries, forkEntries, entries_ofSure]
    have hb0 : ∀ q, q ∉ flattenNeed (mk (Sure.bunt : Sure S) [] [(o, ofSure sr)]).sure.ned := fun q hq => by
      simp [Sure.bunt, flattenNeed] at hq
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs, tw_treeEs, he, tw_cons]
    simp only [tw_nil, or_false]
    constructor
    · rintro ((⟨-, hq⟩ | ⟨hx, hq⟩) | hq)
      · exact absurd hq (hb0 q)
      · exact Or.inl ⟨hx.symm, hq⟩
      · exact Or.inr hq
    · rintro (⟨hx, hq⟩ | hq)
      · exact Or.inl (Or.inr ⟨hx.symm, hq⟩)
      · exact Or.inr hq
  refine ⟨fun x q hx hq => ?_, fun q hq => ?_, fun x q hq => ?_⟩
  · rcases (B x q).mp hq with hq | hq
    · exact (A x q).mpr (Or.inl hq)
    · rcases tw_fEs_move (t := o) hq with hq | ⟨rfl, -⟩
      · exact (A x q).mpr (Or.inr hq)
      · exact absurd rfl hx
  · rcases (B h q).mp hq with ⟨-, hq⟩ | hq
    · exact ⟨o, (A o q).mpr (Or.inl ⟨rfl, hq⟩)⟩
    · rcases tw_fEs_move (t := o) hq with hq | ⟨-, hq⟩
      · exact ⟨h, (A h q).mpr (Or.inr hq)⟩
      · exact ⟨o, (A o q).mpr (Or.inr hq)⟩
  · rcases (A x q).mp hq with hq | hq
    · exact Or.inl ((B x q).mpr (Or.inl hq))
    · rcases tw_fEs_move (t := h) hq with hq | ⟨hxo, hq⟩
      · exact Or.inl ((B x q).mpr (Or.inr hq))
      · exact Or.inr ⟨by simp [gTgts, jmp0, hxo], (B h q).mpr (Or.inr hq)⟩

/-! ## `+soft-new` then `+soft-bond` at the top's target -/

/-- **`+soft-new` of an entry at the top's target `t`, then `+soft-bond` there, keeps `DFG` and `DFSide`** (track
O51m; the pair as one step, `DFSt` being false between them, `not_dfSt_softNew`): the three hops `l → t`,
`o → l`, `h → o` at the old soft map (`dfG_hop`, `dfG_hop`, `dfG_emitTop` with `bondV`; `l` and `o` are entries
since every jump is below them), `+set-tag`, then the entry put at `o` with head `h`, `last` `l`, `plain` `t` and
no req (`dfGS_softPut`, `softSese_bond`: `o` entered from `h` only, `l` from `o` only, `t` from `l` only).  Any
entry fields (`%mean`'s prologue: `dfGS_meanBond`; `tailBondS`'s soft path after its block).  ONE premise
`FreshT` (KIND: run fact; EXECUTED, `track-o51/m/m1.lean`, 357 of 357 `%mean` soft bonds). -/
theorem dfGS_newBond [MapKeys Map] {Γ : Type} (t kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need)
    (so : NeedOrd) (pro out : Nat) (aux : Option (Nat × Noun)) (sr : Sure S) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : (do softNew t kin b rin ned so pro out aux; Comp.softBond (⟨ofSure sr, jmp0 t⟩ : NextL S) region :
      CMS Map (NextL S)) s = some (x, s'))
    (D : DFG ((CGoalL.next (ofSure sr) (jmp0 t), R, γ) :: Gs) s)
    (St : DFSide ((CGoalL.next (ofSure sr) (jmp0 t), R, γ) :: Gs) s) (hF : FreshT Gs s.g.blocks t) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  have htL : t < s.g.bo := St.tgt _ (List.mem_cons_self ..) t (List.mem_singleton_self _)
  have hnt0 : HoonMap.get s.soft t = Option.none := D.ent _ (List.mem_cons_self ..) t (List.mem_singleton_self _)
  have hd0 : s.g.drop = false := St.drop
  obtain ⟨u0, s0, e0, e⟩ := cms_bind_some e
  simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨-, rfl⟩ := e0
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := cms_bind_some e
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨o, s2, e2, e⟩ := cms_bind_some e
  obtain ⟨g2, f2, rfl⟩ := liftS_some e2
  obtain ⟨h, s3, e3, e⟩ := cms_bind_some e
  obtain ⟨g3, f3, rfl⟩ := liftS_some e3
  obtain ⟨u, s4, e4, e⟩ := cms_bind_some e
  obtain ⟨g4, f4, rfl⟩ := liftS_some e4
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  dsimp only at f1 f2 f3 f4 hc e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hc' : c = ⟨kin, b, rin, ned, so, t, t, t, pro, out, aux, []⟩ := by
    rw [HoonMap.get_put] at hc
    split at hc
    · exact (Option.some.inj hc).symm
    · exact absurd rfl ‹_›
  subst hc'
  -- hop 1: `l → t`
  have e1' : liftS (emit ⟨[], [], Termin.hop (jmp0 t)⟩ : CM Map Nat) s = some (l, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [f1]; rfl
  have D1 := dfG_hop (laz := ofSure sr) (laz' := ofSure sr) (R := R) (R' := R) (γ := γ) rfl (fun _ h => by cases h)
    (rfl : NoA (jmp0 t)) rfl e1' D St (gEntry_of_noJmp hF.1) (fun _ _ => Iff.rfl)
  have St1 := dfSide_hop (laz := ofSure sr) (laz' := ofSure sr) (R := R) (R' := R) (γ := γ) rfl
    (fun _ h => by cases h) (rfl : NoA (jmp0 t)) rfl e1' D St (fun _ _ => Iff.rfl)
  obtain ⟨hl, hg1⟩ := emit_eq f1 hd0
  subst hl
  have hd1 : g1.drop = false := by rw [hg1]; exact hd0
  have hbo1 : g1.bo = s.g.bo + 1 := by rw [hg1]
  -- hop 2: `o → l`
  have e2' : liftS (emit ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩ : CM Map Nat) (⟨g1, s.soft⟩ : GenSf Map) =
      some (o, ⟨g2, s.soft⟩) := by
    unfold liftS; rw [f2]; rfl
  have hent2 : GEntry g1.blocks ((CGoalL.next (ofSure sr) (jmp0 s.g.bo), R, γ) :: Gs) s.g.bo :=
    gEntry_of_noJmp fun k bk j hb hj => by
      rw [hg1] at hb
      rcases get_put_cases hb with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Nat.ne_of_lt htL
      · exact Nat.ne_of_lt (St.jmp k bk j hb0 hj)
  have D2 := dfG_hop (laz := ofSure sr) (laz' := ofSure sr) (R := R) (R' := R) (γ := γ) rfl (fun _ h => by cases h)
    (rfl : NoA (jmp0 s.g.bo)) rfl e2' D1 St1 hent2 (fun _ _ => Iff.rfl)
  have St2 := dfSide_hop (laz := ofSure sr) (laz' := ofSure sr) (R := R) (R' := R) (γ := γ) rfl
    (fun _ h => by cases h) (rfl : NoA (jmp0 s.g.bo)) rfl e2' D1 St1 (fun _ _ => Iff.rfl)
  obtain ⟨ho, hg2⟩ := emit_eq f2 hd1
  subst ho
  have hd2 : g2.drop = false := by rw [hg2]; exact hd1
  have hbo2 : g2.bo = g1.bo + 1 := by rw [hg2]
  -- hop 3: `h → o`, the goal's tree left at `o` as a bond, the riders moved to `h`
  obtain ⟨hh, hg3⟩ := emit_eq f3 hd2
  subst hh
  have hent3 : ∀ t' ∈ gTgts (CGoalL.next (ofSure sr) (jmp0 g1.bo) : CGoalL S),
      GEntry g2.blocks ((CGoalL.next (ofSure sr) (jmp0 g1.bo), R, γ) :: Gs) t' := by
    intro t' ht'
    simp only [gTgts, jmp0, List.mem_singleton] at ht'
    subst ht'
    refine gEntry_of_noJmp fun k bk j hb hj => ?_
    rw [hg2] at hb
    rcases get_put_cases hb with ⟨rfl, rfl⟩ | ⟨-, hb1⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; show s.g.bo ≠ g1.bo; omega
    · rw [hg1] at hb1
      rcases get_put_cases hb1 with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; show t ≠ g1.bo; omega
      · have := St.jmp k bk j hb0 hj; omega
  have V := bondV sr R γ g1.bo g2.bo
  have hjb3 : ∀ j ∈ getJmps (Termin.hop (jmp0 g1.bo)), j.args = [] ∧
      j.there ∈ gTgts (CGoalL.next (ofSure sr) (jmp0 g1.bo) : CGoalL S) := fun j hj => by
    simp only [getJmps, List.mem_singleton] at hj; subst hj; exact ⟨rfl, List.mem_singleton_self _⟩
  have hrd3 : ∀ z ∈ finRegs (Termin.hop (jmp0 g1.bo)), g2.re ≤ z ∧
      TW (elEs ((CGoalL.next (mk Sure.bunt [] [(g1.bo, ofSure sr)]) (jmp0 g2.bo), R, γ) : GEl S Γ)) g2.bo z :=
    fun z hz => by simp [finRegs, jmpRegs, jmp0] at hz
  have hss3 : ∀ p c, HoonMap.get s.soft p = some c → ∃ t', SoftSese g2.blocks t' p c :=
    fun p c hc => ⟨_, D2.sese _ (List.mem_cons_self ..) _ (List.mem_singleton_self _) p c hc⟩
  have D3 := dfG_emitTop (b := ⟨[], [], Termin.hop (jmp0 g1.bo)⟩)
    (E := ((CGoalL.next (ofSure sr) (jmp0 g1.bo), R, γ) : GEl S Γ))
    (E' := ((CGoalL.next (mk Sure.bunt [] [(g1.bo, ofSure sr)]) (jmp0 g2.bo), R, γ) : GEl S Γ)) (Gs := Gs)
    (s := ⟨g2, s.soft⟩) (re' := g2.re) rfl (fun _ h => by cases h) hjb3
    (fun t' ht' => ⟨jmp0 g1.bo, List.mem_singleton_self _, (List.mem_singleton.mp ht').symm⟩) rfl (Nat.le_refl _)
    hrd3 D2 St2 hent3 hss3 V.1 (fun q hq => Or.inl (V.2.1 q hq)) V.2.2
  have St3 := dfSide_emitTop (b := ⟨[], [], Termin.hop (jmp0 g1.bo)⟩)
    (E := ((CGoalL.next (ofSure sr) (jmp0 g1.bo), R, γ) : GEl S Γ))
    (E' := ((CGoalL.next (mk Sure.bunt [] [(g1.bo, ofSure sr)]) (jmp0 g2.bo), R, γ) : GEl S Γ)) (Gs := Gs)
    (s := ⟨g2, s.soft⟩) (re' := g2.re) rfl (fun _ h => by cases h) hjb3 rfl (Nat.le_refl _)
    hrd3 St2 hss3 V.1 (fun q hq => Or.inl (V.2.1 q hq))
  -- `+set-tag`
  have hbl4 : g4.blocks = HoonMap.put g2.blocks g2.bo ⟨[], [], Termin.hop (jmp0 g1.bo)⟩ := by
    rw [(setTag_eq f4).1, hg3]
  have hbo4 : g4.bo = g2.bo + 1 := by rw [(setTag_eq f4).2.1, hg3]
  have D4 := D3.of_same (s' := ⟨g4, s.soft⟩) rfl hbl4 (by rw [setTag_cond f4, hg3])
    (by rw [(setTag_eq f4).2.2.1, hg3])
  have St4 := St3.of_same (s' := ⟨g4, s.soft⟩) rfl hbl4 (by rw [setTag_cond f4, hg3])
    (Nat.le_of_eq (by rw [(setTag_eq f4).2.2.1, hg3])) hbo4 (by rw [(setTag_eq f4).2.2.2, hg3])
  -- the jumps of the blocks after the three hops
  have hJ : ∀ k bk (j : Jmp), HoonMap.get g4.blocks k = some bk → j ∈ getJmps bk.fin →
      (k = g2.bo ∧ j.there = g1.bo) ∨ (k = g1.bo ∧ j.there = s.g.bo) ∨ (k = s.g.bo ∧ j.there = t) ∨
        (j.there < s.g.bo ∧ j.there ≠ t) := by
    intro k bk j hb hj
    rw [hbl4] at hb
    rcases get_put_cases hb with ⟨rfl, rfl⟩ | ⟨-, hb2⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inl ⟨rfl, rfl⟩
    · rw [hg2] at hb2
      rcases get_put_cases hb2 with ⟨rfl, rfl⟩ | ⟨-, hb1⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [hg1] at hb1
        rcases get_put_cases hb1 with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
        · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨St.jmp k bk j hb0 hj, hF.1 k bk j hb0 hj⟩))
  have hhd : ∃ bk, HoonMap.get g4.blocks g2.bo = some bk ∧ bk.fin = Termin.hop (jmp0 g1.bo) :=
    ⟨_, by rw [hbl4, HoonMap.get_put, if_pos rfl], rfl⟩
  have hob : ∃ bk, HoonMap.get g4.blocks g1.bo = some bk ∧ bk.fin = Termin.hop (jmp0 s.g.bo) := by
    refine ⟨⟨[], [], Termin.hop (jmp0 s.g.bo)⟩, ?_, rfl⟩
    rw [hbl4, HoonMap.get_put, if_neg (by omega), hg2, HoonMap.get_put, if_pos rfl]
  -- the entry put at `o`
  refine dfGS_softPut (o := g1.bo) (c := (⟨kin, b, rin, ned, so, t, g2.bo, s.g.bo, pro, out, aux, []⟩ : SoftCall))
    D4 St4 (fun k => ?_) ?_ rfl ?_ ?_ ?_ hhd ?_
  · rw [HoonMap.get_put]
    split
    · rfl
    · rw [HoonMap.get_del]
      split
      · rename_i hk; rw [hk]; exact hnt0.symm
      · rename_i hk; rw [HoonMap.get_put, if_neg (show ¬ k = t from hk)]
  · cases hq : HoonMap.get s.soft g1.bo with
    | none => rfl
    | some c => exact absurd (St.soft _ _ hq).1 (by omega)
  · intro e he ht
    rcases List.mem_cons.mp he with rfl | he
    · simp only [NextL.goal, gTgts, jmp0, List.mem_singleton] at ht; omega
    · have := St.tgt e (List.mem_cons_of_mem _ he) _ ht; omega
  · intro e he t' ht'
    have hne : t' ≠ g1.bo ∧ t' ≠ s.g.bo ∧ t' ≠ t := by
      rcases List.mem_cons.mp he with rfl | he
      · simp only [NextL.goal, gTgts, jmp0, List.mem_singleton] at ht'; omega
      · have := St.tgt e (List.mem_cons_of_mem _ he) _ ht'
        exact ⟨by omega, by omega, fun h' => hF.2 e he (h' ▸ ht')⟩
    refine softSese_bond hhd hob (fun k bk j hb hj => ?_) ⟨?_, ?_, ?_⟩ hne
    · rcases hJ k bk j hb hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨fun h3 => by dsimp only at h3 ⊢; omega, fun h3 => by dsimp only at h3 ⊢; omega,
          fun h3 => by dsimp only at h3 ⊢; omega⟩
    all_goals ((try dsimp only); omega)
  · intro k bk j hb hj hjo
    dsimp only
    rcases hJ k bk j hb hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega

/-- **`hmeanBond` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51m): `meanBondS` is `dfGS_newBond`
at the prologue's entry.  ONE premise `FreshT` at the prologue's hop `prol` (KIND: run fact; EXECUTED,
`track-o51/m/m1.lean`: 357 of 357 `%mean` soft bonds of the registered compiles and the 396 witnesses, with
`DFOrph` and `DFSt` before and after). -/
theorem dfGS_meanBond [MapKeys Map] {Γ : Type} (prol : Nat) (b : Bell) (subNed : Need) (t : Nat)
    (aux : Option (Nat × Noun)) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : meanBondS (S := S) (Map := Map) prol b subNed t aux region s = some (x, s'))
    (D : DFG ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs) s)
    (St : DFSide ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs) s)
    (hF : FreshT Gs s.g.blocks prol) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' :=
  dfGS_newBond prol 2 b Option.none subNed NeedOrd.none 0 t aux ⟨subNed, HoonSet.empty⟩ region R γ Gs s x s' e D St hF

#check @rFrom_eq_of_noJmp
#check @gEntry_of_noJmp
#check @FreshT
#check @liveK_post_congr
#check @vOpsL_putNil
#check @DFSide.of_same
#check @dfGS_softPut
#check @softSese_bond
#check @bondV
#check @dfGS_newBond
#check @dfGS_meanBond
#print axioms dfGS_meanBond

end Raw
end SkaModel
end Formalization
