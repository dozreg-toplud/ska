import lemmas.Ska.CondFamStep
import lemmas.Ska.TieGrow
import lemmas.Ska.DFEndFork

/-!
# Steps of `CondFam` that walk a tree with ops in front (track CU3)

The fields of `CondStepOpen` (`Ska/CondFamRun.lean`) whose step puts ops in front of the blocks of a tree's nodes
and replaces the tree: `+split`, `+into`, `+copy`, `+copy-all`.  Each is a hop to a fresh label (`condFam_hop`) and
then a walk that DF1's walk relation `WalkR` (`Ska/DFEndStep.lean`) describes; ONE lemma, `condFam_walk`, takes
`CondFam` through any such walk that asks nothing of the soft map:

* every old block keeps its parameters and end and gets the ops `P k` in front (`WalkR.prep`), so an old definition
  stays one at its label (`defAt_keep`) and no new path arises (`CondWhy.step`);
* a register of the walked tree at a label is a register of the new tree there, or one of the ops in front of the
  block at that label defines it (`WalkR.cov`; the label has a block: `CondWhy`'s second reason);
* an orphan stays one: the ops define registers of the walked tree or fresh ones (`WalkR.wr`), and the new tree
  holds registers of the walked tree or fresh ones (`WalkR.ent`);
* an entry of `cond` the walk changes gets its reason from the caller (`hk`; none at these four steps, which keep
  `cond`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

section Walk
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **`CondFam` after a walk of ops in front** (track CU3; `dfGS_merge`'s shape): the top `E1` changes into `E'`
with no new jump; its trees are `La` (the walked trees) and `Rest` before, `Lc` (the walk's
output) and `Rest` after; the walk is a `WalkR` from `La` to `Lc` that asks nothing of the soft map; `RG` holds
after (the step's `hr_` lemma); every entry of `cond` the walk changed has a reason after (`hk`). -/
theorem condFam_walk {E1 E' : GEl S (List Nat)} {Gs : List (GEl S (List Nat))} {s : GenSf Map} {g' : Comp.Gen Map}
    {La Lc Rest : List (Nat × Lazy S)} {P : Nat → List Pole} {E : Nat → Nat → Prop}
    (hc : CondFam g0 rid laz0 (E1 :: Gs) s) (M : WalkR (fun e => e ∈ La) La Lc P noAsk s.g g' E) (hrg : RG g')
    (h1 : ∀ z q, TW (elEs E1) z q ↔ TW La z q ∨ TW Rest z q)
    (h' : ∀ z q, TW (elEs E') z q ↔ TW Lc z q ∨ TW Rest z q)
    (hj : ∀ j ∈ goalJmps E'.1, j ∈ goalJmps E1.1)
    (hk : ∀ y df tag, HoonMap.get g'.cond y = some (df, tag) → HoonMap.get s.g.cond y ≠ some (df, tag) →
      tag.any (· == rid) = false → CondWhy g0 laz0 (E' :: Gs) ⟨g', s.soft⟩ df)
    (hp : ∀ t ∈ pickTs E'.1, t ∈ pickTs E1.1 := by pick_top) :
    CondFam g0 rid laz0 (E' :: Gs) ⟨g', s.soft⟩ := by
  have hbo : s.g.bo ≤ g'.bo := Nat.le_of_eq M.bo.symm
  have hget : ∀ k, HoonMap.get g'.blocks k = (HoonMap.get s.g.blocks k).map (pre (P k)) := M.prep
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks := fun k _ =>
    ⟨fun b hb => ⟨pre (P k) b, by rw [hget, hb]; rfl, rfl, rfl⟩, fun hn => by rw [hget, hn]; rfl⟩
  refine ⟨hrg, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo, Nat.le_trans hc.re M.le, hc.lz,
    hc.pkS hs (fun e he t ht => Or.inl (pickTs_top hp e he t ht)), fun _ k df tag h1' h2 h3 => ?_⟩
  · have hex : ∃ e ∈ E1 :: Gs, j ∈ goalJmps e.1 := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨E1, List.mem_cons_self .., hj j hjx⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hjx⟩
    obtain ⟨e, he, hje⟩ := hex
    exact jfit_sameAt (hc.jf e he j hje) hbo hs
  by_cases hold : HoonMap.get s.g.cond k = some (df, tag)
  case neg => exact hk k df tag h1' hold h3
  refine (hc.why hc.rg.drop k df tag hold h2 h3).step (s' := ⟨g', s.soft⟩) hc.lz hc.bo hc.rg.lab hc.rg.jb hs
    (fun o ho h => ?_) (fun o ho hb h => ?_) (fun _ ⟨a, b, c⟩ => ?_)
  · obtain ⟨i, hi⟩ := h
    obtain ⟨b, hb, -⟩ := defSite_mem hi
    exact defAt_keep hb (show HoonMap.get g'.blocks o = some (pre (P o) b) by rw [hget, hb]; rfl) rfl ⟨P o, rfl⟩
      ⟨i, hi⟩
  · rcases mem_elsV_cons.mp h with hw | h
    · rcases (h1 o df).mp hw with hw | hw
      · obtain ⟨e, he, heo, hm⟩ := hw
        rcases M.cov e he df ((mem_flatten _ _).mp hm) with hdf | hlk | ⟨p, hp, -⟩
        · obtain ⟨b', hb'⟩ := hb
          have hb2 : HoonMap.get g'.blocks o = some b' := hb'
          rw [hget] at hb2
          obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb2
          have hm' : df ∈ blockDefs (pre (P o) b0) := mem_blockDefs.mpr (Or.inr (by
            rw [show (pre (P o) b0).body = P o ++ b0.body from rfl, defsOf_append]
            exact List.mem_append_left _ (heo ▸ hdf)))
          obtain ⟨⟨o', i⟩, ho', hsite⟩ := defSite_of_mem hb' hm'
          cases ho'
          exact Or.inl ⟨i, hsite⟩
        · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inl ((h' o df).mpr (Or.inl (lk_iff_tw.mp (heo ▸ hlk)))))))
        · exact absurd hp List.not_mem_nil
      · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inl ((h' o df).mpr (Or.inr hw)))))
    · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr h)))
  · refine Or.inl ⟨Nat.lt_of_lt_of_le a M.le, fun hD => ?_, fun x => ⟨fun hm => ?_, (c x).2⟩⟩
    · obtain ⟨o, b', hb', hm⟩ := defd_iff.mp hD
      have hb2 : HoonMap.get g'.blocks o = some b' := hb'
      rw [hget] at hb2
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb2
      rcases mem_blockDefs.mp hm with hm | hm
      · exact b (defd_iff.mpr ⟨o, b0, hb0, mem_blockDefs.mpr (Or.inl hm)⟩)
      · rw [show (pre (P o) b0).body = P o ++ b0.body from rfl, defsOf_append] at hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases M.wr o df hm with ⟨e, he, heo, hn⟩ | ⟨hge, -⟩
          · exact (c o).1 (mem_elsV_cons.mpr (Or.inl ((h1 o df).mpr (Or.inl ⟨e, he, heo, (mem_flatten _ _).mpr hn⟩))))
          · exact absurd a (Nat.not_lt.mpr hge)
        · exact b (defd_iff.mpr ⟨o, b0, hb0, mem_blockDefs.mpr (Or.inr hm)⟩)
    · rcases mem_elsV_cons.mp hm with hw | hm
      · rcases (h' x df).mp hw with ⟨e, he, hex, hn⟩ | hw
        · rcases (M.ent e he).2 df ((mem_flatten _ _).mp hn) with ⟨e', he', hee, hn'⟩ | ⟨hge, -⟩
          · exact (c x).1 (mem_elsV_cons.mpr (Or.inl ((h1 x df).mpr
              (Or.inl ⟨e', he', hee.trans hex, (mem_flatten _ _).mpr hn'⟩))))
          · exact absurd a (Nat.not_lt.mpr hge)
        · exact (c x).1 (mem_elsV_cons.mpr (Or.inl ((h1 x df).mpr (Or.inr hw))))
      · exact (c x).1 (mem_elsV_cons.mpr (Or.inr hm))

/-- **A fresh hop, then a two-halves walk, keeps `CondFam`** (track CU3; the shared proof of `+split` and `+into`,
`dfGS_halves`' shape): `condFam_hop` to the fresh `o`, then the walk at `o` (`wr_walkLoop`, `condFam_walk`): one
half (`u`) is the new goal's tree, the other (`v`) a new rider.  The walk keeps `cond` (`hkc`). -/
theorem condFam_halves {node : Sure S → Nat → CM Map (Sure S × Sure S)}
    {loop : Lazy S → Nat → CM Map (Lazy S × Lazy S)} {forks : List (ForkE S) → CM Map (List (ForkE S) × List (ForkE S))}
    {bonds : List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))}
    (W : Walk2 node loop forks bonds) (hN : NodeWR node) (hkc : ∀ l o, Comp.KC (loop l o)) (nex : NextL S)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) (s : GenSf Map) {o : Nat}
    {g1 g2 : Comp.Gen Map} {a b u v : Lazy S}
    (e1 : (emit ⟨[], [], Termin.hop nex.th⟩ : CM Map Nat) s.g = some (o, g1))
    (e2 : loop nex.laz o g1 = some ((a, b), g2)) (huv : (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s) (hrg : RG g2) :
    CondFam g0 rid laz0 ((CGoalL.next u (jmp0 o), v :: R, γ) :: Gs) ⟨g2, s.soft⟩ := by
  have hc1 : CondFam g0 rid laz0 ((CGoalL.next nex.laz (jmp0 o), R, γ) :: Gs) ⟨g1, s.soft⟩ :=
    condFam_hop ⟨[], [], Termin.hop nex.th⟩ nex.laz nex.th R γ Gs rfl
      (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hn) rfl s o ⟨g1, s.soft⟩ trivial
      (by simp [liftS, e1]) hc (gxd_of_gxl (gxl_nil _))
  obtain ⟨P, M⟩ := wr_walkLoop W hN (fun e => e ∈ (o, nex.laz) :: entries nex.laz) nex.laz o g1 g2 _ e2
    hc1.rg.drop (fun e he => he)
  have hcd : g2.cond = g1.cond := (hkc nex.laz o).keep _ _ _ e2
  exact condFam_walk (s := ⟨g1, s.soft⟩) (Rest := fEs R o) hc1 M hrg
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs]
      exact Iff.rfl)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, tw_append, ← fEs]
      simp only [treeEs, or_assoc]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact or_left_comm)
    (fun j hj => hj) fun y df tag h1 h2 _ => absurd (by rw [← hcd]; exact h1) h2

/-- **`split`: `+split` keeps `CondFam`** (track CU3): the field `KUStepsG.split`; `condFam_halves` at `split-loop`
(`nodeWR_splitSure`), `RG` after by `hr_splitL`. -/
theorem condFam_split (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (splitL nex)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨hrg, -, -⟩ := (hr_splitL (T := fun _ => True) (A := fun _ => False) nex).run s.g x g' hc.rg
    ⟨hc.jf _ (List.mem_cons_self ..) nex.th (List.mem_singleton_self _), trivial⟩ e'
  have e0 := e'
  unfold splitL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨⟨hd, tl⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  exact condFam_halves walk2_split nodeWR_splitSure kc_splitLoop nex R γ Gs hn s e1 e2 (Or.inl ⟨rfl, rfl⟩) hc hrg

/-- **`into`: `+into` keeps `CondFam`** (track CU3): the field `KUStepsG.into`; `condFam_halves` at `+into`'s walk
(`nodeWR_intoSure`): the recipient half is the new goal's tree, the donor half a new rider. -/
theorem condFam_into (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (intoL nex axe)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨hrg, -, -⟩ := (hr_intoL (T := fun _ => True) (A := fun _ => False) nex axe).run s.g x g' hc.rg
    ⟨hc.jf _ (List.mem_cons_self ..) nex.th (List.mem_singleton_self _), trivial⟩ e'
  have e0 := e'
  unfold intoL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨⟨dn, rs⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  exact condFam_halves (walk2_into axe) (nodeWR_intoSure axe) (kc_intoLoopL axe) nex R γ Gs hn s e1 e2
    (Or.inr ⟨rfl, rfl⟩) hc hrg

/-- **`+copy` keeps `CondFam`, at the `Gen`** (track CU3; `dfGS_copy`'s shape): `condFam_hop` to the fresh `o`, then
the merge `+copy-lazy` at `o` (`mr_copyLazyL`, a `MergeR`, which keeps `cond`; `LabUniq second` is what its cover
rests on): the goal's tree and the first rider's become the merged tree. -/
theorem condFam_copyAt (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hn : NoA first.th) {s : GenSf Map} {x : NextL S} {g' : Comp.Gen Map}
    (hU : LabUniq second) (e' : copyL first second s.g = some (x, g'))
    (hc : CondFam g0 rid laz0 ((first.goal, second :: R, γ) :: Gs) s) :
    CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs) ⟨g', s.soft⟩ := by
  obtain ⟨hrg, -, -⟩ := (hr_copyL (T := fun _ => True) (A := fun _ => False) first second).run s.g x g' hc.rg
    ⟨hc.jf _ (List.mem_cons_self ..) first.th (List.mem_singleton_self _), trivial⟩ e'
  have e0 := e'
  unfold copyL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨laz, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have hc1 : CondFam g0 rid laz0 ((CGoalL.next first.laz (jmp0 o), second :: R, γ) :: Gs) ⟨g1, s.soft⟩ :=
    condFam_hop ⟨[], [], Termin.hop first.th⟩ first.laz first.th (second :: R) γ Gs rfl
      (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hn) rfl s o ⟨g1, s.soft⟩ trivial
      (by simp [liftS, e1]) hc (gxd_of_gxl (gxl_nil _))
  obtain ⟨P, M⟩ := mr_copyLazyL (fun e => e ∈ ((o, first.laz) :: entries first.laz) ++ ((o, second) :: entries second))
    o first.laz second g1 g2 laz e2 hc1.rg.drop (fun e he => List.mem_append_left _ he)
    (fun e he => List.mem_append_right _ he) hU
  exact condFam_walk (s := ⟨g1, s.soft⟩) (E' := (CGoalL.next laz (jmp0 o), R, γ)) (Rest := fEs R o)
    (E := fun _ _ => False) hc1 M.toWalkR hrg
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, tw_append, tw_append, tw_append, ← fEs]
      simp only [treeEs, or_assoc]
      exact Iff.rfl)
    (fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs]
      exact Iff.rfl)
    (fun j hj => hj) fun y df tag h1 h2 _ => absurd (by rw [← M.cond]; exact h1) h2

/-- **`copy`: `+copy` keeps `CondFam`** (track CU3): the field `KUBinI.copy`. -/
theorem condFam_copy (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hn : NoA first.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((first.goal, second :: R, γ) :: Gs))
      (fun s => LL first.laz s.g ∧ LL second s.g) (sarR first.laz ++ sarR second) (liftS (copyL first second)) noD
      (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' hL e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  exact condFam_copyAt first second R γ Gs hn hL.2.1 e' hc

/-- **`copyAll`: `+copy` of each rider in turn keeps `CondFam`** (track CU3): the field `KUStepsG.copyAll`, by
`condFam_copyAt` along the list (`dfGS_copyAll`'s induction). -/
theorem condFam_copyAll (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, bys ++ R, γ) :: Gs)) (fun s => LG nex.goal s.g ∧ ∀ b ∈ bys, LL b s.g)
      (sarR nex.laz ++ bys.flatMap sarR) (liftS (copyAll nex bys)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' hL e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have key : ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (g' : Comp.Gen Map), NoA nex.th →
      (∀ b ∈ bys, LabUniq b) → copyAll nex bys s.g = some (x, g') →
      CondFam g0 rid laz0 ((nex.goal, bys ++ R, γ) :: Gs) s → CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs) ⟨g', s.soft⟩ := by
    intro bys
    induction bys with
    | nil =>
      intro nex s x g' _ _ e hc
      simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hc
    | cons b rest ih =>
      intro nex s x g' hn hU e hc
      simp only [copyAll] at e
      obtain ⟨nex1, g1, e1, e2⟩ := bind_some e
      exact ih nex1 ⟨g1, s.soft⟩ x g' (noA_copyL e1) (fun b' hb' => hU b' (List.mem_cons_of_mem _ hb')) e2
        (condFam_copyAt nex b (rest ++ R) γ Gs hn (hU b (List.mem_cons_self ..)) e1 hc)
  exact key bys nex s x g' hn (fun b hb => (hL.2 b hb).1) e' hc

/-- `CondFam` at a state with the same blocks, `bo`, `re`, `cond` and soft map (track CU3; a step that only writes
`tags`): `RG` after is the step's. -/
theorem CondFam.of_same {Gs : List (GEl S (List Nat))} {s s' : GenSf Map} (h : CondFam g0 rid laz0 Gs s)
    (hrg : RG s'.g) (hb : s'.g.blocks = s.g.blocks) (hbo : s'.g.bo = s.g.bo) (hre : s'.g.re = s.g.re)
    (hcd : s'.g.cond = s.g.cond) (hsf : s'.soft = s.soft) : CondFam g0 rid laz0 Gs s' :=
  ⟨hrg, fun e he j hj => jfit_sameAt (h.jf e he j hj) (Nat.le_of_eq hbo.symm)
      (fun x _ => by rw [hb]; exact SameAt.refl x _), by rw [hbo]; exact h.bo, by rw [hre]; exact h.re, h.lz,
    (by rw [hb]; exact h.pk), fun hd k df tag h1 h2 h3 => by
    rw [hcd] at h1
    have := h.why h.rg.drop k df tag h1 h2 h3
    unfold CondWhy at this ⊢
    rw [hb, hre, hsf]
    exact this⟩

/-- **A hop block to the top's target, then `+set-tag`, keeps `CondFam`** with the top's forest replaced by one
with the same registers at every label, at the new label (track CU3; `dfGS_hopTag`'s shape): `condFam_hop`,
`CondFam.top`, `CondFam.of_same`.  The shared step of `+lazy-bound`, `+past-if` and `+past`. -/
theorem condFam_hopTag {laz laz' : Lazy S} {th : Jmp} {R R' : List (Lazy S)} {γ : List Nat}
    {Gs : List (GEl S (List Nat))} {s : GenSf Map} {region : List Nat} {o : Nat} {u : Unit} {g1 g2 : Comp.Gen Map}
    (hth : NoA th) (e1 : (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) s.g = some (o, g1))
    (e2 : (setTag o region : CM Map Unit) g1 = some (u, g2))
    (hc : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hfe : ∀ z q, TW (fEs (laz' :: R') o) z q ↔ TW (fEs (laz :: R) o) z q) :
    CondFam g0 rid laz0 ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) ⟨g2, s.soft⟩ := by
  have hc1 : CondFam g0 rid laz0 ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) ⟨g1, s.soft⟩ :=
    condFam_hop ⟨[], [], Termin.hop th⟩ laz th R γ Gs rfl
      (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hth) rfl s o ⟨g1, s.soft⟩ trivial
      (by simp [liftS, e1]) hc (gxd_of_gxl (gxl_nil _))
  have hc2 : CondFam g0 rid laz0 ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) ⟨g1, s.soft⟩ :=
    hc1.top (e' := (CGoalL.next laz' (jmp0 o), R', γ))
      (fun z r hw => by rw [elEs_nextF] at hw ⊢; exact (hfe z r).mpr hw) (fun j hj => hj)
      fun z r hw => ⟨z, by rw [elEs_nextF] at hw ⊢; exact (hfe z r).mp hw⟩
  obtain ⟨hb, hbo, hre, hdr⟩ := setTag_eq e2
  exact hc2.of_same (s' := ⟨g2, s.soft⟩) ((RGK.ofQM (QM.setTag' o region)) g1 u g2 hc1.rg e2) hb hbo hre
    (setTag_cond e2) rfl

/-- **`lazyBound`: `+lazy-bound` keeps `CondFam`** (track CU3): the field `KUStepsG.lazyBound`: the goal's tree
under a bunt root at the fresh hop (`tw_wrap_iff`), the riders moved there. -/
theorem condFam_lazyBound (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (Comp.lazyBound nex region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold Comp.lazyBound at e'
  obtain ⟨o, g1, e1, e0⟩ := bind_some e'
  obtain ⟨u, g2, e2, e0⟩ := bind_some e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact condFam_hopTag (laz := nex.laz) (th := nex.th) hn e1 e2 hc
      (tw_wrap_iff (laz := nex.laz) (Y := nex.laz) (F := []) (B := []) rfl
        (fun e => by simp [bondEntries, forkEntries]) R)
  · rename_i hne; exact absurd hn hne

/-- **`pastIf`: `+past-if` keeps `CondFam`** (track CU3): the field `KUStepsG.pastIf`: the goal kept, or its sure
need moved to the bond entry at the fresh hop (forks and bonds kept), the riders moved there. -/
theorem condFam_pastIf (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (pastIfL snd nex nom region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold pastIfL at e'
  split at e'
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact hc
  · obtain ⟨o, g1, e1, e0⟩ := bind_some e'
    obtain ⟨u, g2, e2, e0⟩ := bind_some e0
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact condFam_hopTag (laz := nex.laz) (th := nex.th) hn e1 e2 hc
      (tw_wrap_iff (laz := nex.laz) (Y := mk nex.laz.sure [] []) (F := nex.laz.fork) (B := nex.laz.bond) rfl
        (fun e => by simp [entries_parts nex.laz, entries, bondEntries, forkEntries]) R)

/-- **`past`: `+past` keeps `CondFam`** (track CU3): the field `KUBinI.past`: the goal kept, or its sure need and
forks moved to the bond entry at the fresh hop (bonds kept), the riders moved there. -/
theorem condFam_past (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (pastL cod nex nom region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold pastL at e'
  split at e'
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact hc
  · cases hh : hinted cod nom with
    | none => simp [hh] at e'
    | some b =>
    cases b with
    | false =>
      simp only [hh, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact hc
    | true =>
      simp only [hh] at e'
      obtain ⟨o, g1, e1, e0⟩ := bind_some e'
      obtain ⟨u, g2, e2, e0⟩ := bind_some e0
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact condFam_hopTag (laz := nex.laz) (th := nex.th) hn e1 e2 hc
        (tw_wrap_iff (laz := nex.laz) (Y := mk nex.laz.sure nex.laz.fork []) (F := []) (B := nex.laz.bond) rfl
          (fun e => by simp [entries_parts nex.laz, entries, bondEntries, forkEntries, or_comm]) R)

/-- A register of a `%next` element with no rider whose tree is a sure need: one of that need, at the target. -/
theorem tw_elEs_sure {p : Sure S} {o : Nat} {γ : List Nat} {z q : Nat}
    (hw : TW (elEs ((CGoalL.next (ofSure p) (jmp0 o), [], γ) : GEl S (List Nat))) z q) :
    z = o ∧ q ∈ flattenNeed p.ned := by
  obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
  rw [List.mem_singleton] at hl; subst hl
  rcases tw_treeEs.mp hw with h | h
  · exact h
  · rw [entries_ofSure] at h; exact absurd h tw_nil

/-- **`forkSure`: `+fork-sure` with its two fresh labels keeps `CondFam`** (track CU3): the field
`KUStepsG.forkSure`.  The step makes three blocks at the three labels from `bo` on and keeps every old block
(`forkSure_spec`) and `cond`; the goal's sure need becomes the PARAMETERS of the join block `bo + 2`, so a register of
the old root has a definition at a label the step made (`NewWhy`); the entries of the goal's tree hold no register
(`+none-equivalent`); the kids' needs are fresh registers; the riders stay under the pending element. -/
theorem condFam_forkSure (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hth : NoA th)
    (hne : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (flattenNeed laz.sure.ned)
      (forkSureO (fun m => liftS m) laz.sure th.there) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) ::
        (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  unfold forkSureO at e
  obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨⟨p0, p1⟩, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  have h := hc.rg
  obtain ⟨R1, F1, ho0, -, -, -⟩ := rg_oo (T := fun _ => True) h e1'
  obtain ⟨R2, F2, ho1, -, -, -⟩ := rg_oo (T := fun _ => True) R1 e2'
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e1' e2'
  obtain ⟨-, rfl⟩ := e1'
  obtain ⟨-, rfl⟩ := e2'
  have ho1' : o1 = s.g.bo + 1 := ho1
  subst ho0 ho1'
  have e3'' : (forkSure laz.sure th.there s.g.bo (s.g.bo + 1) { s.g with bo := s.g.bo + 2 } : Option _) =
      some ((p0, p1), g3) := e3'
  have jth : JFit s.g th := hc.jf _ (List.mem_cons_self ..) th (List.mem_singleton_self _)
  have j0 : JFit s.g (jmp0 th.there) := by
    obtain ⟨a, b, c, d⟩ := jth
    exact ⟨a, b, fun b' hb' => by have := c b' hb'; rw [hth] at this; exact this, fun _ => rfl⟩
  have tl : th.there < s.g.bo := jth.2.1
  have b1 : 1 ≤ s.g.bo := h.rk.1
  have P : FPre th.there s.g.bo (s.g.bo + 1) ({ s.g with bo := s.g.bo + 2 } : Comp.Gen Map) :=
    { l0 := b1, b0 := Nat.lt_add_of_pos_right (by decide), n0 := h.none (Nat.le_refl _),
      i0 := jin_fresh h (Nat.le_refl _) _,
      l1 := Nat.le_succ_of_le b1, b1 := Nat.lt_succ_self _, n1 := h.none (Nat.le_succ _),
      i1 := jin_fresh h (Nat.le_succ _) _,
      ne := Nat.ne_of_lt (Nat.lt_succ_self _), jo := (j0.fr F1).fr F2, ne0 := Nat.ne_of_lt tl,
      ne1 := Nat.ne_of_lt (Nat.lt_succ_of_lt tl) }
  obtain ⟨R3, F3, -, -, -, -⟩ := rg_forkSure R2 P e3'
  obtain ⟨-, -, -, -, -, -, -, hfr, hre, hbo', -, hcd, -, hb0, hb1, hbj, hold⟩ := forkSure_spec e3'' h.drop
  have hre' : s.g.re ≤ g3.re := hre
  have hbo3 : g3.bo = s.g.bo + 3 := hbo'
  have hcd' : g3.cond = s.g.cond := hcd
  have hold' : ∀ k, k < s.g.bo → HoonMap.get g3.blocks k = HoonMap.get s.g.blocks k := fun k hk =>
    hold k (Nat.lt_of_lt_of_le hk (Nat.le_refl _))
  have hfr' : ∀ y, y ∈ flattenNeed p0.ned ∨ y ∈ flattenNeed p1.ned → s.g.re ≤ y := fun y hy =>
    (hfr y (hy.imp (mem_flatten _ _).mp (mem_flatten _ _).mp)).1
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks g3.blocks := fun k hk =>
    ⟨fun b hb => ⟨b, (hold' k hk).trans hb, rfl, rfl⟩, fun hn => (hold' k hk).trans hn⟩
  refine ⟨R3, fun el hel j hj => ?_, by rw [hbo3]; exact Nat.le_trans hc.bo (Nat.le_add_right _ _), Nat.le_trans hc.re hre', hc.lz,
    hc.pkS hs (fun e he t ht => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · cases ht
      · cases ht
      · cases ht
      · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, ht⟩),
    fun _ k df tag h1 h2 h3 => ?_⟩
  · simp only [List.mem_cons] at hel
    rcases hel with rfl | rfl | rfl | hel
    · simp only [goalJmps, List.mem_singleton] at hj; subst hj
      exact jfit_of_get R3 hb0 rfl
    · simp only [goalJmps, List.mem_singleton] at hj; subst hj
      exact jfit_of_get R3 hb1 rfl
    · simp only [goalJmps, List.mem_singleton] at hj; subst hj
      exact ((jth.fr F1).fr F2).fr F3
    · exact (((hc.jf el (List.mem_cons_of_mem _ hel) j hj).fr F1).fr F2).fr F3
  rw [hcd'] at h1
  refine (hc.why h.drop k df tag h1 h2 h3).step (s' := ⟨g3, s.soft⟩) hc.lz hc.bo h.lab h.jb hs
    (fun o ho hd => ?_) (fun o ho _ hv => ?_) (fun _ ⟨a, b, c⟩ => ?_)
  · obtain ⟨i, hi⟩ := hd
    exact ⟨i, defSite_of_get (hold' o ho) hi⟩
  · rcases mem_elsV_cons.mp hv with hw | hv
    · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
      clear hw
      have hw := hw'
      rcases List.mem_cons.mp hl with rfl | hl
      · rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hent
        · exact Or.inr (Or.inr ⟨s.g.bo + 2, Nat.le_add_right _ _, ⟨_, hbj⟩, Or.inl ⟨Option.none, _, hbj, hq⟩⟩)
        · obtain ⟨_, he, _⟩ := (tw_entries_none hne o df).mpr hent
          simp [entries, bondEntries, forkEntries] at he
      · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inl
          (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw⟩))))))))
    · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr hv)))))))
  · refine Or.inl ⟨Nat.lt_of_lt_of_le a hre', fun hD => ?_, fun z => ⟨fun hm => ?_, (c z).2⟩⟩
    · obtain ⟨o, bk, hbk, hm⟩ := defd_iff.mp hD
      have hlt : o < s.g.bo + 3 := hbo3 ▸ R3.lab o bk hbk
      by_cases ho : o < s.g.bo
      · rw [hold' o ho] at hbk
        exact b (defd_iff.mpr ⟨o, bk, hbk, hm⟩)
      · have ho3 : o = s.g.bo ∨ o = s.g.bo + 1 ∨ o = s.g.bo + 2 := by omega
        rcases ho3 with rfl | rfl | rfl
        · rw [hb0] at hbk; cases hbk; simp [blockDefs] at hm
        · rw [hb1] at hbk; cases hbk; simp [blockDefs] at hm
        · rw [hbj] at hbk; cases hbk
          have hq : df ∈ flattenNeed laz.sure.ned := by simpa [blockDefs] using hm
          exact (c th.there).1 (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨laz, List.mem_cons_self ..,
            tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩)⟩)))
    · rcases mem_elsV_cons.mp hm with hw | hm
      · exact absurd a (Nat.not_lt.mpr (hfr' df (Or.inl (tw_elEs_sure hw).2)))
      rcases mem_elsV_cons.mp hm with hw | hm
      · exact absurd a (Nat.not_lt.mpr (hfr' df (Or.inr (tw_elEs_sure hw).2)))
      rcases mem_elsV_cons.mp hm with hw | hm
      · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
        clear hw
        rcases List.mem_cons.mp hl with rfl | hl
        · exact absurd hw' tw_bunt_nil
        · exact (c z).1 (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw'⟩)))
      · exact (c z).1 (mem_elsV_cons.mpr (Or.inr hm))

/-- **The top element `+soft-bond` leaves** (track CU3): a bunt root at the head hop `h`, the sure need at the
bond entry `o`, the riders' roots at `h`. -/
theorem tw_softTop {sur : Sure S} {o h : Nat} {R : List (Lazy S)} {γ : List Nat} {z r : Nat} :
    TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sur)]) (jmp0 h), R, γ) : GEl S (List Nat))) z r ↔
      (z = o ∧ r ∈ flattenNeed sur.ned) ∨ ∃ l ∈ R, TW (treeEs l h) z r := by
  rw [tw_elEs_next]
  have hen : entries (mk (Sure.bunt : Sure S) [] [(o, ofSure sur)]) = [(o, ofSure sur)] := by
    simp [entries, bondEntries, forkEntries, entries_ofSure]
  constructor
  · rintro ⟨l, hl, hw⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hent
      · simp [Sure.bunt, flattenNeed] at hq
      · rw [hen] at hent
        rcases tw_cons.mp hent with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨h1.symm, h2⟩
        · exact absurd h3 tw_nil
    · exact Or.inr ⟨l, hl, hw⟩
  · rintro (⟨rfl, hq⟩ | ⟨l, hl, hw⟩)
    · exact ⟨_, List.mem_cons_self .., tw_treeEs.mpr (Or.inr (by rw [hen]; exact tw_cons.mpr (Or.inl ⟨rfl, hq⟩)))⟩
    · exact ⟨l, List.mem_cons_of_mem _ hl, hw⟩

/-- **`+soft-bond` of a SURE goal keeps `CondFam`** (track CU3): three hop blocks (`condFam_hop` twice, then
`condFam_emit` at the bunt-rooted top, `tw_softTop`), `+set-tag` (`CondFam.of_same`), and the entry moved with its
`req` (`softPot_req.move`: no req register is new).  At a goal with forks or bonds the step DROPS them (only
`sure.laz` is bonded), so the statement is false there: `+soft-bond`'s call sites pass a sure goal. -/
theorem condFam_softBondAt {sur : Sure S} {th : Jmp} {region : List Nat} {R : List (Lazy S)} {γ : List Nat}
    {Gs : List (GEl S (List Nat))} {s : GenSf Map} {x : NextL S} {s' : GenSf Map} (hth : NoA th)
    (e : Comp.softBond (⟨ofSure sur, th⟩ : NextL S) region s = some (x, s'))
    (hc : CondFam g0 rid laz0 ((CGoalL.next (ofSure sur) th, R, γ) :: Gs) s) :
    CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs) s' := by
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨h, s3, e3, e⟩ := stateT_bind_some e
  obtain ⟨u, s4, e4, e⟩ := stateT_bind_some e
  obtain ⟨g4, e4', rfl⟩ := liftS_some e4
  obtain ⟨c, hcc, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hn0 : ∀ (t : Nat), ∀ j ∈ getJmps (Termin.hop (jmp0 t)), NoA j := fun t j hj => by
    simp only [getJmps, List.mem_singleton] at hj; subst hj; rfl
  have c1 : CondFam g0 rid laz0 ((CGoalL.next (ofSure sur) (jmp0 l), R, γ) :: Gs) s1 :=
    condFam_hop ⟨[], [], Termin.hop th⟩ (ofSure sur) th R γ Gs rfl
      (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hth) rfl s l s1 trivial e1 hc
      (gxd_of_gxl (gxl_nil _))
  have c2 : CondFam g0 rid laz0 ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs) s2 :=
    condFam_hop ⟨[], [], Termin.hop (jmp0 l)⟩ (ofSure sur) (jmp0 l) R γ Gs rfl (hn0 l) rfl s1 o s2 trivial e2 c1
      (gxd_of_gxl (gxl_nil _))
  have c3 : CondFam g0 rid laz0 ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sur)]) (jmp0 h), R, γ) :: Gs) s3 :=
    condFam_emit (e := (CGoalL.next (ofSure sur) (jmp0 o), R, γ))
      (e' := fun h => (CGoalL.next (mk Sure.bunt [] [(o, ofSure sur)]) (jmp0 h), R, γ))
      (b := ⟨[], [], Termin.hop (jmp0 o)⟩) (P := fun _ => True) (ri := []) (D := noD) (X := fun _ => [])
      (fun s _ hc j hj => by
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact hc.jf _ (List.mem_cons_self ..) _ (List.mem_singleton_self _))
      rfl (hn0 o) (fun h j hj => by simpa [goalJmps] using hj)
      (fun h z r hw => Or.imp_right Or.inl <| by
        obtain ⟨l', hl', hw'⟩ := tw_elEs_next.mp hw
        clear hw
        rcases List.mem_cons.mp hl' with rfl | hl'
        · rcases tw_treeEs.mp hw' with ⟨rfl, hq⟩ | hent
          · exact Or.inl (tw_softTop.mpr (Or.inl ⟨rfl, hq⟩))
          · rw [entries_ofSure] at hent; exact absurd hent tw_nil
        · exact (tw_treeEs_move (t' := h) hw').imp (fun x => tw_softTop.mpr (Or.inr ⟨l', hl', x⟩))
            fun x => tw_softTop.mpr (Or.inr ⟨l', hl', x⟩))
      (fun h z r hw => by
        rcases tw_softTop.mp hw with ⟨rfl, hq⟩ | ⟨l', hl', hw'⟩
        · exact Or.inr ⟨_, tw_elEs_next.mpr ⟨_, List.mem_cons_self .., tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩)⟩⟩
        · rcases tw_treeEs_move (t' := o) hw' with x | x
          · exact Or.inr ⟨_, tw_elEs_next.mpr ⟨l', List.mem_cons_of_mem _ hl', x⟩⟩
          · exact Or.inr ⟨_, tw_elEs_next.mpr ⟨l', List.mem_cons_of_mem _ hl', x⟩⟩)
      (fun _ => rfl) s2 h s3 trivial e3 c2 (gxd_of_gxl (gxl_nil _))
  obtain ⟨hb, hbo, hre, hdr⟩ := setTag_eq e4'
  have c4 : CondFam g0 rid laz0 ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sur)]) (jmp0 h), R, γ) :: Gs)
      ⟨g4, s3.soft⟩ :=
    c3.of_same ((RGK.ofQM (QM.setTag' o region)) s3.g u g4 c3.rg e4') hb hbo hre (setTag_cond e4') rfl
  exact c4.ofG rfl fun y hy => List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hy)
    (softPot_req.move _ _ _ _ _ c hcc y))

/-- **`meanBond`: `%mean`'s prologue keeps `CondFam`** (track CU3): the field `KUStepsGS.meanBond`: `+soft-new`
puts an entry with no `req` (`softPot_req.new`), then `+soft-bond` of the sure argument (`condFam_softBondAt`). -/
theorem condFam_meanBond (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun))
    (region : List Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs))
      (fun _ => NewOk false) (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S)))
      (meanBondS (S := S) (Map := Map) prol b subNed t aux region) noD (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  unfold meanBondS at e
  obtain ⟨u, s1, e1, e⟩ := stateT_bind_some e
  simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨-, rfl⟩ := e1
  exact condFam_softBondAt rfl e (hc.ofG rfl fun y hy => List.count_pos_iff.mp (Nat.lt_of_lt_of_le
    (List.count_pos_iff.mpr hy) (softPot_req.new _ _ _ rfl y)))

/-- **`softBond`: `+soft-bond` keeps `CondFam`** (track CU3): the field `KUStepsGS.softBond` at the switch
`Nr = true`, where it is asked only at a sure goal (`condFam_softBondAt`). -/
theorem condFam_softBond (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs))
      (fun _ => NewOk false ∧ (true = true → nex.laz = ofSure nex.laz.sure)) (sarR nex.laz)
      (Comp.softBond (Map := Map) nex region) noD (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' p e hc _
  rcases nex with ⟨laz, th⟩
  have hl := p.2 rfl
  rcases laz with ⟨sr, fk, bd⟩
  simp only [ofSure] at hl
  injection hl with _ h1 h2
  subst h1 h2
  exact condFam_softBondAt hn e hc

end Walk

#check @condFam_walk
#check @condFam_halves
#check @condFam_split
#check @condFam_into
#check @condFam_copyAt
#check @condFam_copy
#check @condFam_copyAll
#print axioms condFam_copyAll
#check @CondFam.of_same
#check @condFam_hopTag
#check @condFam_lazyBound
#check @condFam_pastIf
#check @condFam_past
#print axioms condFam_past
#check @tw_elEs_sure
#check @condFam_forkSure
#print axioms condFam_forkSure
#print axioms condFam_split
#print axioms condFam_into

#check @tw_softTop
#check @condFam_softBondAt
#check @condFam_meanBond
#check @condFam_softBond
#print axioms condFam_meanBond

end Raw
end SkaModel
end Formalization
