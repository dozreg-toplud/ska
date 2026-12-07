import lemmas.Ska.OptKidSim
import lemmas.Ska.OptAliasSSAOnce
import lemmas.Ska.OptAliasPlain

/-!
# `+remove-hops` keeps `KidGate`, in either mode (track O36)

**`kidGate_hops`**: on a block map with `TotInv` and `TopoInv`, `+remove-hops` keeps `KidGate one`, so
it keeps O33's pass form `KidPass` (`KidGate true`).  It is `KSim.kidGate` (`OptKidSim.lean`) at the
map **`khd`**: a reachable block goes to the head of the chain it is merged into (`HkMem`,
`OptAliasSSAOnce.lean`; the head is a block reachable after, unique by `hk_disj`).

* **`kh_cover`**: every reachable block lies on the chain of a block reachable after (a jump that
  merges nothing ends its chain, `kh_mt_mem`, so the block after jumps where it jumped);
* **`kh_mt_mem`**: what a chain member gives its merge (its body, its definitions, its end if it
  stops the chain, the moves of its hop if it merges the next);
* **`kh_lift`**: a path after lifts to a path before whose blocks go to blocks of the path after (so
  domination goes over);
* a bad block after reads, at a member of its chain, a register that no block before defines
  (`hk_sites`' reads, and `DefFirst` before through `ssk_mt_first`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {bl : Map Blob} {rev : Map (List Nat)}

/-- The first merge of a chain. -/
theorem kh_front {o x : Nat} (h : HkMem bl rev o x) : x = o ∨ ∃ y, HkMerges bl rev o y ∧ HkMem bl rev y x := by
  induction h with
  | refl => exact Or.inl rfl
  | @step p x hp hm ih =>
    rcases ih with rfl | ⟨y, hy, hyp⟩
    · exact Or.inr ⟨x, hm, HkMem.refl⟩
    · exact Or.inr ⟨y, hy, HkMem.step hyp hm⟩

theorem kh_seg_acc : ∀ (as : List (Option Nat)) (ps : List Nat) (acc ops : List Pole),
    hopSeg as ps acc = some ops → ∀ x ∈ acc, x ∈ ops
  | [], [], acc, ops, h, x, hx => by simp only [hopSeg, Option.some.injEq] at h; subst h; exact hx
  | [], _ :: _, _, _, h, _, _ => by simp [hopSeg] at h
  | _ :: _, [], _, _, h, _, _ => by simp [hopSeg] at h
  | a :: as, p :: ps, acc, ops, h, x, hx => by
    simp only [hopSeg] at h
    exact kh_seg_acc as ps _ ops h x (List.mem_cons_of_mem _ hx)

/-- The moves of a merged hop copy every argument into its parameter. -/
theorem kh_seg_mov : ∀ (as : List (Option Nat)) (ps : List Nat) (acc ops : List Pole) (k u s : Nat),
    hopSeg as ps acc = some ops → (as[k]?).join = some u → ps[k]? = some s → Pole.mov u s ∈ ops
  | [], _, _, _, _, _, _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, _, _, _, h, _, _ => by simp [hopSeg] at h
  | a :: as, p :: ps, acc, ops, 0, u, s, h, ha, hp => by
    simp only [List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at ha hp
    subst ha; subst hp
    simp only [hopSeg] at h
    exact kh_seg_acc as ps _ ops h _ List.mem_cons_self
  | a :: as, p :: ps, acc, ops, k + 1, u, s, h, ha, hp => by
    simp only [List.getElem?_cons_succ] at ha hp
    simp only [hopSeg] at h
    exact kh_seg_mov as ps _ ops k u s h ha hp

/-- **What a chain member gives its merge.** -/
theorem kh_mt_mem {o : Nat} {b : Blob} {T : List Pole} {F : Termin} (hm : MTail bl rev o b T F) :
    HoonMap.get bl o = some b → ∀ x bx, HkMem bl rev o x → HoonMap.get bl x = some bx →
      (∀ op ∈ bx.body, op ∈ (merge b T F).body) ∧
      (∀ r ∈ blockDefs bx, r ∈ blockDefs (merge b T F)) ∧
      ((∀ t, bx.fin = Termin.hop t → getJa rev t.there ≠ [x]) → F = bx.fin) ∧
      (∀ t bY, bx.fin = Termin.hop t → getJa rev t.there = [x] → HoonMap.get bl t.there = some bY →
        ∃ ops, hopSeg t.args bY.par [] = some ops ∧ ∀ op ∈ ops, op ∈ (merge b T F).body) := by
  induction hm with
  | @stop o b hs =>
    intro hb x bx hx hbx
    rcases kh_front hx with rfl | ⟨y, ⟨bp, t, hbp, hf, rfl, hpre⟩, -⟩
    · rw [hb] at hbx; cases hbx
      exact ⟨fun op h => by simpa [merge] using h, fun r h => by simpa [blockDefs, merge] using h,
        fun _ => rfl, fun t bY hf hpre _ => absurd hpre (hs t hf)⟩
    · rw [hb] at hbp; cases hbp
      exact absurd hpre (hs t hf)
  | @link o b t b1 ops T F hfin hpre hb1 hseg hmt ih =>
    intro hb x bx hx hbx
    have sub_body : ∀ op, op ∈ (merge b1 T F).body → op ∈ (merge b (ops ++ b1.body ++ T) F).body := by
      intro op h
      simp only [merge, List.mem_append] at h ⊢
      rcases h with h | h <;> simp [h]
    have sub_defs : ∀ r, r ∈ blockDefs (merge b1 T F) → r ∈ blockDefs (merge b (ops ++ b1.body ++ T) F) := by
      intro r hr
      simp only [blockDefs, merge, List.filterMap_append, List.mem_append] at hr ⊢
      rcases hr with hr | hr | hr
      · exact Or.inr (Or.inr (Or.inl (Or.inl (ssk_seg_defs _ _ _ _ hseg r (Or.inl hr)))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr hr)))
      · exact Or.inr (Or.inr (Or.inr hr))
    rcases kh_front hx with rfl | ⟨y, ⟨bp, t', hbp, hf', hy, -⟩, hyx⟩
    · rw [hb] at hbx; cases hbx
      refine ⟨fun op h => by simp only [merge, List.mem_append]; exact Or.inl h, fun r hr => ?_,
        fun hs => absurd hpre (hs t hfin), fun t' bY hf' _ hbY => ?_⟩
      · simp only [blockDefs, merge, List.filterMap_append, List.mem_append] at hr ⊢
        rcases hr with hr | hr <;> simp [hr]
      · rw [hfin] at hf'; cases hf'
        rw [hb1] at hbY; cases hbY
        exact ⟨ops, hseg, fun op h => by simp [merge, h]⟩
    · rw [hb] at hbp; cases hbp
      rw [hfin] at hf'; cases hf'
      subst hy
      obtain ⟨h1, h2, h3, h4⟩ := ih hb1 x bx hyx hbx
      exact ⟨fun op h => sub_body op (h1 op h), fun r h => sub_defs r (h2 r h), h3,
        fun t bY a c d => (h4 t bY a c d).imp fun ops' ⟨e, h⟩ => ⟨e, fun op hop => sub_body op (h op hop)⟩⟩

/-- A block that nothing merges is the head of its own chain. -/
theorem kh_head_self {o Y : Nat} (h : HkMem bl rev o Y) (hno : ∀ p, HkMerges bl rev p Y → False) : o = Y := by
  cases h with
  | refl => rfl
  | step _ hm => exact (hno _ hm).elim

/-- A chain from `o` extends a path to `o` into a path to each member, through members only, whose
new edges are the chain's merges (so it keeps what they keep, track O40). -/
theorem kh_chain_path {o x : Nat} (h : HkMem bl rev o x) {Q : List Nat} (hQ : BPath bl (o :: Q)) :
    ∃ l, BPath bl (x :: (l ++ Q)) ∧ (∀ y ∈ x :: l, HkMem bl rev o y) ∧
      ∀ ex : Nat → Nat → Prop, KeptPath ex (o :: Q) →
        (∀ P Y, HkMem bl rev o P → HkMerges bl rev P Y → ¬ ex P Y) → KeptPath ex (x :: (l ++ Q)) := by
  induction h with
  | refl => exact ⟨[], hQ, fun y hy => by rw [List.mem_singleton.mp hy]; exact HkMem.refl, fun _ hk _ => hk⟩
  | @step p x hp hm ih =>
    obtain ⟨l, hl, hmem, hkept⟩ := ih
    obtain ⟨bp, t, hbp, hf, rfl, hpre⟩ := hm
    refine ⟨p :: l, ?_, fun y hy => ?_, fun ex hk hne => ?_⟩
    · have := BPath.step (j := t) hl hbp (by rw [hf]; simp [getJmps])
      simpa using this
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact HkMem.step hp ⟨bp, t, hbp, hf, rfl, hpre⟩
      · exact hmem y hy
    · show KeptPath ex (t.there :: p :: (l ++ Q))
      exact keptPath_cons.mpr ⟨hne p t.there hp ⟨bp, t, hbp, hf, rfl, hpre⟩, hkept ex hk hne⟩

end

section
variable {bl bl' : Map Blob} {rev : Map (List Nat)} {topo : List Nat}

/-- **The head of the chain a block is merged into** (a block reachable after; `x` itself if none). -/
noncomputable def khd (bl bl' : Map Blob) (rev : Map (List Nat)) (x : Nat) : Nat :=
  open Classical in
  if h : ∃ o, Reach bl' o ∧ HkMem bl rev o x then Classical.choose h else x

theorem khd_eq (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) (hA : Acyclic bl) {o x : Nat}
    (ho : Reach bl' o) (hx : HkMem bl rev o x) : khd bl bl' rev x = o := by
  have h : ∃ o, Reach bl' o ∧ HkMem bl rev o x := ⟨o, ho, hx⟩
  unfold khd
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact hk_disj hB hT hA h1 ho h2 hx

/-- A block that stops nothing: its jump merges nothing. -/
theorem kh_stops (hT : TopoInv bl topo rev) {P : Nat} {bP : Blob} {j : Jmp} (hRP : Reach bl P)
    (hbP : HoonMap.get bl P = some bP) (hj : j ∈ getJmps bP.fin) (hmg : ¬ HkMerges bl rev P j.there) :
    ∀ t, bP.fin = Termin.hop t → getJa rev t.there ≠ [P] := by
  intro t hf hpre
  rw [hf] at hj
  simp only [getJmps, List.mem_singleton] at hj
  subst hj
  exact hmg ⟨bP, j, hbP, hf, rfl, hpre⟩

/-- **Every reachable block lies on the chain of a block reachable after.** -/
theorem kh_cover (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) {x : Nat} (hx : Reach bl x) :
    ∃ o m, Reach bl' o ∧ HoonMap.get bl' o = some m ∧ HkMem bl rev o x := by
  induction hx with
  | zero =>
    obtain ⟨m, hm, -⟩ := hB.zero
    exact ⟨0, m, Reach.zero, hm, HkMem.refl⟩
  | @jump P bP j hRP hbP hj ih =>
    obtain ⟨o, m, ho, hm, hPm⟩ := ih
    by_cases hmg : HkMerges bl rev P j.there
    · exact ⟨o, m, ho, hm, HkMem.step hPm hmg⟩
    · obtain ⟨b, T, F, hb, hmt, rfl⟩ := hB.back o m hm
      have hF := (kh_mt_mem hmt hb P bP hPm hbP).2.2.1 (kh_stops hT hRP hbP hj hmg)
      have hRY : Reach bl' j.there := Reach.jump ho hm (by simp only [merge]; rw [hF]; exact hj)
      have hYt : j.there ∈ topo := hT.1.2.2.2.1 _ (Reach.jump hRP hbP hj)
      rcases hB.cover _ hYt with ⟨mY, hmY, -⟩ | ⟨p, bp, t, hpre, hbp, hf, ht⟩
      · exact ⟨j.there, mY, hRY, hmY, HkMem.refl⟩
      · have hin := hT.2 P bP j (hT.1.2.2.2.1 P hRP) hbP hj
        rw [hpre] at hin
        have e : P = p := List.mem_singleton.mp hin
        subst e
        exact absurd ⟨bp, t, hbp, hf, ht, hpre⟩ hmg

theorem khd_spec (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) (hA : Acyclic bl) {x : Nat}
    (hx : Reach bl x) : Reach bl' (khd bl bl' rev x) ∧ HkMem bl rev (khd bl bl' rev x) x ∧
      ∃ m, HoonMap.get bl' (khd bl bl' rev x) = some m := by
  obtain ⟨o, m, ho, hm, hxm⟩ := kh_cover hB hT hx
  rw [khd_eq hB hT hA ho hxm]
  exact ⟨ho, hxm, m, hm⟩

/-- **A path after lifts to a path before** whose blocks go to blocks of the path after, and whose
edges are kept where the path after keeps them (track O40): an edge before is the edge after between
the chains, or a merge inside one. -/
theorem kh_lift (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) (hA : Acyclic bl)
    (ex' : Nat → Nat → Prop) :
    ∀ L, BPath bl' L → ∀ o π', L = o :: π' → KeptPath ex' (o :: π') → ∀ x, HkMem bl rev o x →
      ∃ π, BPath bl (x :: π) ∧ (∀ y ∈ x :: π, khd bl bl' rev y ∈ o :: π') ∧
        KeptPath (fun P Y => ex' (khd bl bl' rev P) Y ∧ ¬ (khd bl bl' rev Y = khd bl bl' rev P ∧
          ∃ bP j, HoonMap.get bl P = some bP ∧ bP.fin = Termin.hop j ∧ j.there = Y)) (x :: π) := by
  intro L hL
  have hmerge : ∀ {o : Nat}, Reach bl' o → ∀ P Y, HkMem bl rev o P → HkMerges bl rev P Y →
      ¬ (ex' (khd bl bl' rev P) Y ∧ ¬ (khd bl bl' rev Y = khd bl bl' rev P ∧
        ∃ bP j, HoonMap.get bl P = some bP ∧ bP.fin = Termin.hop j ∧ j.there = Y)) := by
    intro o ho P Y hP hm h
    obtain ⟨bp, t, hbp, hf, ht, hpre⟩ := hm
    refine h.2 ⟨?_, bp, t, hbp, hf, ht⟩
    rw [khd_eq hB hT hA ho (HkMem.step hP ⟨bp, t, hbp, hf, ht, hpre⟩), khd_eq hB hT hA ho hP]
  induction hL with
  | start =>
    intro o π' e _ x hx
    cases e
    obtain ⟨l, hl, hmem, hkept⟩ := kh_chain_path hx (Q := []) BPath.start
    have hk := hkept _ trivial (hmerge Reach.zero)
    rw [List.append_nil] at hl hk
    refine ⟨l, hl, fun y hy => ?_, hk⟩
    rw [khd_eq hB hT hA Reach.zero (hmem y hy)]
    exact List.mem_singleton_self _
  | @step p0 o0 m j hp0 hm hj ih =>
    intro o π' e hk' x hx
    cases e
    obtain ⟨b, T, F, hb, hmt, rfl⟩ := hB.back o0 m hm
    obtain ⟨e, be, hme, hbe, hF, -⟩ := hk_mt_end hmt hb
    obtain ⟨π, hπ, hπm, hπk⟩ := ih o0 p0 rfl (keptPath_cons.mp hk').2 e hme
    have hRo : Reach bl' j.there := ssk_bpath_reach (BPath.step hp0 hm hj) _ List.mem_cons_self
    have hRo0 : Reach bl' o0 := ssk_bpath_reach hp0 _ List.mem_cons_self
    have hoe : BPath bl (j.there :: e :: π) := BPath.step hπ hbe (by rw [← hF]; exact hj)
    obtain ⟨l, hl, hmem, hkept⟩ := kh_chain_path hx hoe
    refine ⟨l ++ e :: π, hl, fun y hy => ?_, hkept _ (keptPath_cons.mpr ⟨fun h => (keptPath_cons.mp hk').1
      (by rw [← khd_eq hB hT hA hRo0 hme]; exact h.1), hπk⟩) (hmerge hRo)⟩
    have hy' : y ∈ x :: l ∨ y ∈ e :: π := by
      rw [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact Or.inl List.mem_cons_self
      · exact Or.inl (List.mem_cons_of_mem _ hy)
      · exact Or.inr hy
    rcases hy' with hy | hy
    · rw [khd_eq hB hT hA hRo (hmem y hy)]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hπm y hy)

theorem kh_allDefs {o : Nat} {m : Blob} (hm : HoonMap.get bl' o = some m) {r : Nat} (hr : r ∈ blockDefs m) :
    r ∈ allDefs bl' := by
  unfold allDefs
  refine List.mem_flatMap.mpr ⟨o, (MapKeys.mem_keys bl' o).mpr (by rw [hm]; rfl), ?_⟩
  rw [hm]; exact hr

/-- **`+remove-hops` is a `KSim`** at `khd`. -/
theorem kh_ksim (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) (hA : Acyclic bl) :
    KSim bl bl' (khd bl bl' rev) where
  reach := fun x hx => (khd_spec hB hT hA hx).1
  lift := by
    intro ex' o π' hπ' hk' x hx e
    obtain ⟨-, hxm, -⟩ := khd_spec hB hT hA hx
    rw [e] at hxm
    exact kh_lift hB hT hA ex' _ hπ' _ π' rfl hk' x hxm
  edge := by
    intro P bP j hRP hbP hj
    obtain ⟨ho, hPm, m, hm⟩ := khd_spec hB hT hA hRP
    obtain ⟨b, T, F, hb, hmt, rfl⟩ := hB.back _ m hm
    have hmem := kh_mt_mem hmt hb P bP hPm hbP
    by_cases hmg : HkMerges bl rev P j.there
    · obtain ⟨bp, t, hbp, hf, ht, hpre⟩ := hmg
      rw [hbP] at hbp; cases hbp
      have hjt : j = t := by rw [hf] at hj; simpa [getJmps] using hj
      subst hjt
      obtain ⟨bY, hbY⟩ := Option.isSome_iff_exists.mp
        (hT.1.2.2.1 _ (hT.1.2.2.2.1 _ (Reach.jump hRP hbP hj)))
      obtain ⟨ops, hops, hsub⟩ := hmem.2.2.2 j bY hf hpre hbY
      refine Or.inr ⟨khd_eq hB hT hA ho (HkMem.step hPm ⟨bP, j, hbP, hf, rfl, hpre⟩), hf, bY, _, hbY, hm,
        fun k u s ha hs => hsub _ (kh_seg_mov _ _ _ _ k u s hops ha hs)⟩
    · refine Or.inl ⟨?_, _, hm, FinSim.of_eq (hmem.2.2.1 (kh_stops hT hRP hbP hj hmg))⟩
      have hRY : Reach bl j.there := Reach.jump hRP hbP hj
      obtain ⟨hoY, hYm, -⟩ := khd_spec hB hT hA hRY
      refine kh_head_self hYm fun p hmp => ?_
      obtain ⟨bp, t, hbp, hf, ht, hpre⟩ := hmp
      have hin := hT.2 P bP j (hT.1.2.2.2.1 P hRP) hbP hj
      rw [hpre] at hin
      have e : P = p := List.mem_singleton.mp hin
      subst e
      exact hmg ⟨bp, t, hbp, hf, ht, hpre⟩
  back := by
    intro p' b' j' hR hb hj
    obtain ⟨b, T, F, hb0, hmt, rfl⟩ := hB.back p' b' hb
    obtain ⟨e, be, hme, hbe, hF, -⟩ := hk_mt_end hmt hb0
    exact ⟨e, be, hk_mem_reach hme (hk_reach_back hB hR), khd_eq hB hT hA hR hme, hbe,
      by rw [← hF]; exact hj⟩
  mov := by
    intro D bD u s hRD hbD hmv
    obtain ⟨-, hDm, m, hm⟩ := khd_spec hB hT hA hRD
    obtain ⟨b, T, F, hb, hmt, rfl⟩ := hB.back _ m hm
    exact ⟨_, hm, (kh_mt_mem hmt hb D bD hDm hbD).1 _ hmv⟩
  par := by
    intro J bJ hRJ hJ hbJ
    obtain ⟨-, -, m, hm⟩ := khd_spec hB hT hA hRJ
    rw [hJ] at hm
    obtain ⟨b, T, F, hb, -, rfl⟩ := hB.back _ m hm
    rw [hbJ] at hb; cases hb
    exact ⟨_, hm, rfl⟩
  zero := by
    intro P bP j hRP hbP hj e
    obtain ⟨ρ, hρ⟩ := hA
    have h1 := hρ P bP j hbP hj
    rw [e] at h1
    have := hk_reach_rank hρ hRP
    omega
  noBack := by
    intro P bP j hRP hbP hj e
    obtain ⟨ρ, hρ⟩ := hA
    have h1 := hρ P bP j hbP hj
    have h2 := hk_mem_rank hρ (khd_spec hB hT ⟨ρ, hρ⟩ hRP).2.1
    rw [e] at h2
    omega

/-- **A bad block after holds a bad block before** (the register is defined by no block before:
`DefFirst` puts a definition before on the path, which the merge keeps). -/
theorem kh_bad (hB : HopsBlocks bl rev topo bl') (hT : TopoInv bl topo rev) (hJ : TotInv bl) {n B' : Nat}
    (hR : Reach bl' B') (hbad : BadAt n bl' B') :
    ∃ m, Reach bl m ∧ khd bl bl' rev m = B' ∧ BadAt n bl m := by
  obtain ⟨hpn, -, hA, -, hDF, -, -⟩ := totInv_iff.mp hJ
  obtain ⟨b', i, r, hb', hread, hndef, hn⟩ := hbad
  obtain ⟨bo, T, F, hbo, hmt, rfl⟩ := hB.back B' b' hb'
  obtain ⟨ρ, hρ⟩ := hA
  obtain ⟨f, hf⟩ := hk_sites hρ hpn hmt hbo
  obtain ⟨y, byy, i', hyB, hby, hry, -⟩ := hf.read i r hread
  have hRB := hk_reach_back hB hR
  refine ⟨y, hk_mem_reach hyB hRB, khd_eq hB hT ⟨ρ, hρ⟩ hR hyB, byy, i', r, hby, hry, fun hr0 => ?_, hn⟩
  obtain ⟨q, hq⟩ := awi_reach_bpath hRB
  rcases ssk_mt_first hDF hmt hbo i r q hread hr0 hq with h | h | ⟨o', ho', b2, hb2, hr2⟩
  · exact hndef (kh_allDefs hb' (by simp only [blockDefs, merge, List.mem_append]; exact Or.inl h))
  · refine hndef (kh_allDefs hb' ?_)
    simp only [blockDefs, merge, List.mem_append]
    exact Or.inr (((List.take_sublist i _).filterMap aliasDst).subset h)
  · have hRo : Reach bl o' := ssk_bpath_reach hq o' (List.mem_cons_of_mem _ ho')
    obtain ⟨-, hom, m2, hm2⟩ := khd_spec hB hT ⟨ρ, hρ⟩ hRo
    obtain ⟨b3, T3, F3, hb3, hmt3, rfl⟩ := hB.back _ m2 hm2
    exact hndef (kh_allDefs hm2 ((kh_mt_mem hmt3 hb3 o' b2 hom hb2).2.1 r hr2))

/-- **`+remove-hops` keeps `KidGate`, in either mode** (so the pass form, `KidPass`). -/
theorem kidGate_hops {fuel : Nat} {ch : Bool} (hJ : TotInv bl) (hT : TopoInv bl topo rev)
    (h : removeHops fuel bl rev topo = some (ch, bl')) {one : Bool} {n : Nat} (hK : KidGate one cp n bl) :
    KidGate one cp n bl' := by
  have hB := hops_blocks hT.1.1 hT.1.2.1 h
  obtain ⟨-, -, hA, -, -, -, -⟩ := totInv_iff.mp hJ
  exact (kh_ksim hB hT hA).kidGate (fun B' hR hb => kh_bad hB hT hJ hR hb) hK

end

#check @kh_mt_mem
#check @kh_cover
#check @kh_lift
#check @kh_ksim
#check @kh_bad
#check @kidGate_hops

end Opt
end SkaModel
end Formalization
