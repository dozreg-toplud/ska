import lemmas.Ska.DownParVRunSame
import lemmas.Ska.CollapseArms

/-!
# The soft steps of the goal-stack run at `DI` (track C9d)

`kuStepsGS_of`'s stack-level soft fields at `DI`.

* `rfrom_noInto`, `not_reached_noInto`: a label no jump targets is reached by no path but its own.
* `blocks_softBond`: the blocks after `+soft-bond`'s three hops `h → o → l → th`.
* `tw_softBondTop`: the top element after `+soft-bond` (the bunt root at `h`, the bond entry at `o` with
  the old root's sure need, the riders' roots at `h`) holds the old top's registers, at the old target
  for those at `o` and `h`.
* **`di_softBond`** (`hsoftBond`): the old top's root moves to `o`, which reaches the old target; the
  riders' roots and the moved soft entry's req needs move to `h`, which nothing reaches yet; the moved
  entry's head `h` hops to its key `o` (`DI.key`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A path into a label that no jump targets** starts there. -/
theorem rfrom_noInto {bl : Map Blob} {z : Nat}
    (h : ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → j.there ≠ z) :
    ∀ x, RFrom bl x z → x = z := by
  intro x hx
  induction hx with
  | refl => rfl
  | @step x z' b j hb hj _ ih => exact absurd (ih h) (h x b j hb hj)

theorem not_reached_noInto {bl : Map Blob} {z : Nat}
    (h : ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → j.there ≠ z) : ¬ Reached bl z := by
  rintro ⟨y, b, j, hb, hj, hr⟩
  exact h y b j hb hj (rfrom_noInto h _ hr)

/-- `+set-tag` keeps the blocks, `bo`, `re` and `drop`. -/
theorem setTag_eq {o : Nat} {region : List Nat} {g g' : Comp.Gen Map} {u : Unit}
    (e : (setTag o region : CM Map Unit) g = some (u, g')) :
    g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.drop = g.drop := by
  simp only [setTag, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The top element after `+soft-bond`**: a register of its trees at `z` is one of the old top's at
`z`, or (at the bond entry `o` or the new target `h`) one of the old top's at the old target. -/
theorem tw_softBondTop {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (o h z r : Nat)
    (hw : TW (elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure laz.sure)]) (jmp0 h), R, γ) : GEl S Γ)) z r) :
    TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) z r ∨
      ((z = o ∨ z = h) ∧ TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) th.there r) := by
  obtain ⟨p, hp, rfl, hr⟩ := hw
  simp only [elEs, gTree_next, List.mem_append, List.mem_flatMap] at hp
  rcases hp with hp | ⟨r', hr', hp⟩
  · rw [mem_treeEs_mk] at hp
    rcases hp with rfl | hp | hp
    · simp [Sure.bunt, flattenNeed] at hr
    · simp only [bondEntries, entries_ofSure, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact Or.inr ⟨Or.inl rfl, ⟨(th.there, laz), by simp [elEs, gTree_next, treeEs], rfl, by simpa [ofSure] using hr⟩⟩
    · simp [forkEntries] at hp
  · simp only [riderEs, gTgts, jmp0, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hp
    rcases hp with rfl | hp
    · exact Or.inr ⟨Or.inr rfl, ⟨(th.there, r'), by
        simp only [elEs, gTree_next, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r', hr', by simp [riderEs, gTgts]⟩, rfl, hr⟩⟩
    · exact Or.inl ⟨p, by
        simp only [elEs, gTree_next, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r', hr', by simp [riderEs, gTgts, hp]⟩, rfl, hr⟩

/-- **`+soft-bond`'s state at `DI`** (the core of `di_softBond`): the blocks are the old ones and the three
fresh hops `B + 2 → B + 1 → B → th` (`B` the old `bo`), `re` is kept, and the soft entry at the call
moved to the key `B + 1` with head `B + 2`. -/
theorem di_softBondAt {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (g' : Comp.Gen Map) (c : SoftCall)
    (hc : HoonMap.get s.soft nex.th.there = some c)
    (hbl : g'.blocks = HoonMap.put (HoonMap.put (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop nex.th⟩)
      (s.g.bo + 1) ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩) (s.g.bo + 1 + 1) ⟨[], [], Termin.hop (jmp0 (s.g.bo + 1))⟩)
    (hbo : g'.bo = s.g.bo + 1 + 1 + 1) (hre : g'.re = s.g.re) (hrg : RG g')
    (D : DI ((nex.goal, R, γ) :: Gs) s) :
    DI ((CGoalL.next (mk Sure.bunt [] [(s.g.bo + 1, ofSure nex.laz.sure)]) (jmp0 (s.g.bo + 1 + 1)), R, γ) :: Gs)
      ⟨g', HoonMap.put (HoonMap.del s.soft nex.th.there) (s.g.bo + 1) { c with head := s.g.bo + 1 + 1, last := s.g.bo }⟩ := by
  have hlab := D.rg.lab
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  have hJ : JmpLt s.g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  have hold : ∀ x, x < s.g.bo → HoonMap.get g'.blocks x = HoonMap.get s.g.blocks x := fun x hx => by
    rw [hbl, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]
  have g0 : HoonMap.get g'.blocks s.g.bo = some ⟨[], [], Termin.hop nex.th⟩ := by
    rw [hbl, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
  have g1 : HoonMap.get g'.blocks (s.g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩ := by
    rw [hbl, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
  have g2 : HoonMap.get g'.blocks (s.g.bo + 1 + 1) = some ⟨[], [], Termin.hop (jmp0 (s.g.bo + 1))⟩ := by
    rw [hbl, HoonMap.get_put, if_pos rfl]
  -- every block of `g'`: an old one below `bo`, or one of the three hops
  have hget : ∀ x b, HoonMap.get g'.blocks x = some b → (x < s.g.bo ∧ HoonMap.get s.g.blocks x = some b) ∨
      (b.par = [] ∧ ∃ t, b.fin = Termin.hop t ∧ t.args = [] ∧ t.there ≠ s.g.bo + 1 + 1) := by
    intro x b hb
    by_cases hx : x < s.g.bo
    · rw [hold x hx] at hb; exact Or.inl ⟨hx, hb⟩
    · right
      by_cases h0 : x = s.g.bo
      · subst h0; rw [g0] at hb; cases hb; exact ⟨rfl, nex.th, rfl, hn, by have := hj0.2.1; omega⟩
      by_cases h1 : x = s.g.bo + 1
      · subst h1; rw [g1] at hb; cases hb; exact ⟨rfl, jmp0 s.g.bo, rfl, rfl, by show s.g.bo ≠ s.g.bo + 1 + 1; omega⟩
      by_cases h2 : x = s.g.bo + 1 + 1
      · subst h2; rw [g2] at hb; cases hb; exact ⟨rfl, jmp0 (s.g.bo + 1), rfl, rfl, by show s.g.bo + 1 ≠ s.g.bo + 1 + 1; omega⟩
      rw [hbl, HoonMap.get_put, if_neg h2, HoonMap.get_put, if_neg h1, HoonMap.get_put, if_neg h0] at hb
      exact absurd (hlab x b hb) hx
  -- nothing reaches the new head `B + 2`
  have nr : ¬ Reached g'.blocks (s.g.bo + 1 + 1) := not_reached_noInto fun y b j hb hj => by
    rcases hget y b hb with ⟨hy, hb'⟩ | ⟨-, t, hf, -, ht⟩
    · have := hJ y b j hb' hj; omega
    · rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact ht
  have pth : RFrom g'.blocks (s.g.bo + 1) nex.th.there :=
    RFrom.step g1 (j := jmp0 s.g.bo) (by simp [getJmps]) (RFrom.step g0 (j := nex.th) (by simp [getJmps]) (RFrom.refl _))
  have lre : ∀ q, q < s.g.re → q < g'.re := fun q h => hre ▸ h
  have rp : RPres s.g.blocks g'.blocks := rpres_of fun x b hb => ⟨b, by rw [hold x (hlab x b hb)]; exact hb, rfl⟩
  -- where the new virtual parameters come from
  have hcl : ∀ z q, q ∈ softV (HoonMap.put (HoonMap.del s.soft nex.th.there) (s.g.bo + 1)
        { c with head := s.g.bo + 1 + 1, last := s.g.bo }) z ∨
        q ∈ elsV ((CGoalL.next (mk Sure.bunt [] [(s.g.bo + 1, ofSure nex.laz.sure)]) (jmp0 (s.g.bo + 1 + 1)), R, γ) :: Gs) z →
      (z = s.g.bo + 1 + 1 ∧ ∃ z', q ∈ softV s.soft z' ∨ q ∈ elsV ((nex.goal, R, γ) :: Gs) z') ∨
      (z = s.g.bo + 1 ∧ q ∈ elsV ((nex.goal, R, γ) :: Gs) nex.th.there) ∨
      (q ∈ softV s.soft z ∨ q ∈ elsV ((nex.goal, R, γ) :: Gs) z) := by
    intro z q hq
    rcases hq with hq | hq
    · obtain ⟨k, c', hk, rfl, p, hp, hqp⟩ := softV_mem.mp hq
      rw [HoonMap.get_put] at hk
      split at hk
      · cases hk
        exact Or.inl ⟨rfl, c.head, Or.inl (softV_mem.mpr ⟨_, c, hc, rfl, p, hp, hqp⟩)⟩
      · rw [HoonMap.get_del] at hk
        split at hk
        · cases hk
        · exact Or.inr (Or.inr (Or.inl (softV_mem.mpr ⟨k, c', hk, rfl, p, hp, hqp⟩)))
    · obtain ⟨el, hel, hw⟩ := mem_elsV.mp hq
      rcases List.mem_cons.mp hel with rfl | hel
      · rcases tw_softBondTop nex.laz nex.th R γ _ _ z q hw with hw1 | ⟨hz, hw2⟩
        · exact Or.inr (Or.inr (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw1⟩)))
        · rcases hz with hz | hz
          · exact Or.inr (Or.inl ⟨hz, mem_elsV.mpr ⟨_, List.mem_cons_self .., hw2⟩⟩)
          · exact Or.inl ⟨hz, _, Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw2⟩)⟩
      · exact Or.inr (Or.inr (Or.inr (mem_elsV.mpr ⟨el, List.mem_cons_of_mem _ hel, hw⟩)))
  have dv0 : DownParV g'.blocks (fun z => softV s.soft z ++ elsV ((nex.goal, R, γ) :: Gs) z) :=
    downParV_fresh D.dpv hlab hJ hold fun y b' j hb' hy hj => by
      rcases hget y b' hb' with ⟨hy', -⟩ | ⟨-, t, hf, ht, -⟩
      · omega
      · rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
        exact safeV_nil fun r hr => by rw [ht] at hr; cases hr
  exact {
    dpv := dv0.up fun z q hz hq => by
      rcases hcl z q (List.mem_append.mp hq) with ⟨rfl, -⟩ | ⟨rfl, hq'⟩ | hq'
      · exact absurd hz nr
      · exact ⟨_, pth, List.mem_append_right _ hq'⟩
      · exact ⟨z, RFrom.refl _, List.mem_append.mpr hq'⟩
    rg := hrg
    ab := ab_iff.mpr ⟨fun k b hb => by
        rcases hget k b hb with ⟨-, hb'⟩ | ⟨hp, -⟩
        · exact (ab_iff.mp D.ab).1 k b hb'
        · rw [hp]; exact List.nodup_nil,
      fun k b hb q hq => by
        rcases hget k b hb with ⟨-, hb'⟩ | ⟨hp, -⟩
        · exact lre _ ((ab_iff.mp D.ab).2 k b hb' q hq)
        · rw [hp] at hq; cases hq⟩
    arg := fun y b j r hb hj hr => by
      rcases hget y b hb with ⟨-, hb'⟩ | ⟨-, t, hf, ht, -⟩
      · exact lre _ (D.arg y b j r hb' hj hr)
      · rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; rw [ht] at hr; cases hr
    vlt := fun z q hq => by
      rcases hcl z q hq with ⟨-, z', hq'⟩ | ⟨-, hq'⟩ | hq'
      · exact lre _ (D.vlt z' q hq')
      · exact lre _ (D.vlt _ q (Or.inr hq'))
      · exact lre _ (D.vlt z q hq')
    vbo := fun z q hz0 => by
      have hz : s.g.bo + 1 + 1 + 1 ≤ z := by rw [← hbo]; exact hz0
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · rcases hcl z q (Or.inl hq) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hq'
        · omega
        · omega
        · exact absurd hq' (not_or.mpr (D.vbo z q (by omega)))
      · rcases hcl z q (Or.inr hq) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hq'
        · omega
        · omega
        · exact absurd hq' (not_or.mpr (D.vbo z q (by omega)))
    fit := fun el hel laz th hg => by
      rcases List.mem_cons.mp hel with rfl | hel
      · injection hg with hg1 hg2
        subst hg2
        exact jfit_of_get hrg g2 rfl
      · obtain ⟨j1, j2, j3, j4⟩ := D.fit el (List.mem_cons_of_mem _ hel) laz th hg
        exact ⟨j1, by show th.there < g'.bo; omega, fun b hb => j3 b (by rw [← hold _ j2]; exact hb),
          fun hb => j4 (by rw [← hold _ j2]; exact hb)⟩
    el := fun e he => by
      obtain ⟨e0, he0, k⟩ := elOK_top (e0 := (nex.goal, R, γ)) (elOK_next g' _ _ R γ) e he
      exact k ((D.el e0 he0).fit fun _ h => jfit_hold h (by rw [hbo]; omega) hold)
    key := fun k c' hk => by
      rw [HoonMap.get_put] at hk
      split at hk
      · cases hk; rename_i e; subst e
        exact RFrom.one (j := jmp0 (s.g.bo + 1)) g2 (by simp [getJmps])
      · rw [HoonMap.get_del] at hk
        split at hk
        · cases hk
        · exact rp _ _ (D.key k c' hk) }

/-- **`hsoftBond` of `kuStepsGS_of` at `DI`**: `+soft-bond`'s three fresh hops pass nothing; the old top's
root (its sure need) moves to the bond entry `o`, which reaches the old target through `l`; the riders'
roots and the moved entry's req needs move to `h`, which no jump reaches yet; the moved entry's head `h`
hops to its key `o`; old entries keep their paths (`rpres_put`). -/
theorem di_softBond {Γ : Type} (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : Comp.softBond nex region s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s) :
    DI ((x.goal, R, γ) :: Gs) s' := by
  have d0 : s.g.drop = false := D.rg.drop
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1'
  obtain ⟨rfl, rfl⟩ := e1'
  obtain ⟨o, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e2'
  obtain ⟨rfl, rfl⟩ := e2'
  obtain ⟨h, s3, e3, e⟩ := stateT_bind_some e
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e3'
  obtain ⟨rfl, rfl⟩ := e3'
  obtain ⟨u, s4, e4, e⟩ := stateT_bind_some e
  obtain ⟨g4, e4', rfl⟩ := liftS_some e4
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have R1 := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.hop nex.th⟩) D.rg
    (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; exact hj0) (fun _ _ => trivial)
    (fun h2 => by simp [Compiler.twoWay] at h2)
  have R2 := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩) R1.1
    (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj
      exact jfit_of_get R1.1 (by rw [R1.2.2.1, HoonMap.get_put]; exact if_pos rfl) rfl) (fun _ _ => trivial)
    (fun h2 => by simp [Compiler.twoWay] at h2)
  have R3 := rg_emitS (T := fun _ => True)
    (b := ⟨[], [], Termin.hop (jmp0 (s.g.emitted ⟨[], [], Termin.hop nex.th⟩).bo)⟩) R2.1
    (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj
      exact jfit_of_get R2.1 (by rw [R2.2.2.1, HoonMap.get_put]; exact if_pos rfl) rfl) (fun _ _ => trivial)
    (fun h2 => by simp [Compiler.twoWay] at h2)
  have T4 := setTag_eq e4'
  exact di_softBondAt nex R γ Gs hn s g4 c hc (by rw [T4.1, R3.2.2.1, R2.2.2.1, R1.2.2.1]; rfl)
    (by rw [T4.2.1]; rfl) (by rw [T4.2.2.1]; rfl) (rg_qm (T := fun _ => True) (QM.setTag' _ _) R3.1 e4').1 D

/-- **A retargeted top element** (`+hop`: the goal's tree and its riders' roots at a new target `t'`): a
register of its trees at `z` is one of the old element's at `z`, or (at `t'`) one at the old target. -/
theorem tw_retarget {Γ : Type} (laz : Lazy S) (t t' : Jmp) (R : List (Lazy S)) (γ : Γ) (z r : Nat)
    (hw : TW (elEs ((CGoalL.next laz t', R, γ) : GEl S Γ)) z r) :
    TW (elEs ((CGoalL.next laz t, R, γ) : GEl S Γ)) z r ∨
      (z = t'.there ∧ TW (elEs ((CGoalL.next laz t, R, γ) : GEl S Γ)) t.there r) := by
  obtain ⟨p, hp, rfl, hr⟩ := hw
  simp only [elEs, gTree_next, treeEs, List.mem_append, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with (rfl | hp) | ⟨r', hr', hp⟩
  · exact Or.inr ⟨rfl, ⟨(t.there, laz), by simp [elEs, gTree_next, treeEs], rfl, hr⟩⟩
  · exact Or.inl ⟨p, by simp [elEs, gTree_next, treeEs, hp], rfl, hr⟩
  · simp only [riderEs, gTgts, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hp
    rcases hp with rfl | hp
    · exact Or.inr ⟨rfl, ⟨(t.there, r'), by
        simp only [elEs, gTree_next, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r', hr', by simp [riderEs, gTgts]⟩, rfl, hr⟩⟩
    · exact Or.inl ⟨p, by
        simp only [elEs, gTree_next, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r', hr', by simp [riderEs, gTgts, hp]⟩, rfl, hr⟩

/-- **`hhop` of `kuStepsGS_of` at `DI`** (a tree step): a block with no parameter hopping to the top
goal's target, passing nothing, becomes the target; the top's trees move to it, one hop above. -/
theorem di_hop {Γ : Type} (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hp : b.par = []) (hn : ∀ j ∈ getJmps b.fin, NoA j) (hf : b.fin = Termin.hop th) (s : GenSf Map) (o : Nat)
    (s' : GenSf Map) (e : liftS (emit b : CM Map Nat) s = some (o, s')) (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DI ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  have hlab := D.rg.lab
  have hj0 : JFit s.g th := D.fit _ (List.mem_cons_self ..) laz th rfl
  have hJ : JmpLt s.g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  have R1 := rg_emitS (T := fun _ => True) (b := b) D.rg
    (fun j hj => by rw [hf] at hj; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact hj0)
    (fun _ _ => trivial) (fun h2 => by rw [hf] at h2; simp [Compiler.twoWay] at h2)
  have hth : th.args = [] := hn th (by rw [hf]; simp [getJmps])
  have hold : ∀ x, x < s.g.bo → HoonMap.get (s.g.emitted b).blocks x = HoonMap.get s.g.blocks x := fun x hx => by
    rw [R1.2.2.1, HoonMap.get_put, if_neg (by omega)]
  have g0 : HoonMap.get (s.g.emitted b).blocks s.g.bo = some b := by rw [R1.2.2.1, HoonMap.get_put, if_pos rfl]
  have hget : ∀ x c, HoonMap.get (s.g.emitted b).blocks x = some c → (x < s.g.bo ∧ HoonMap.get s.g.blocks x = some c) ∨
      c = b := by
    intro x c hc
    rw [R1.2.2.1, HoonMap.get_put] at hc
    split at hc
    · cases hc; exact Or.inr rfl
    · exact Or.inl ⟨hlab x c hc, hc⟩
  have pth : RFrom (s.g.emitted b).blocks s.g.bo th.there := RFrom.one (j := th) g0 (by rw [hf]; simp [getJmps])
  have lre : ∀ q, q < s.g.re → q < (s.g.emitted b).re := fun q h => h
  have rp : RPres s.g.blocks (s.g.emitted b).blocks := rpres_of fun x c hc => ⟨c, by rw [hold x (hlab x c hc)]; exact hc, rfl⟩
  have hcl : ∀ z q, q ∈ softV s.soft z ∨ q ∈ elsV ((CGoalL.next laz (jmp0 s.g.bo), R, γ) :: Gs) z →
      (z = s.g.bo ∧ q ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) th.there) ∨
      (q ∈ softV s.soft z ∨ q ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) z) := by
    intro z q hq
    rcases hq with hq | hq
    · exact Or.inr (Or.inl hq)
    · obtain ⟨el, hel, hw⟩ := mem_elsV.mp hq
      rcases List.mem_cons.mp hel with rfl | hel
      · rcases tw_retarget laz th (jmp0 s.g.bo) R γ z q hw with hw1 | ⟨hz, hw2⟩
        · exact Or.inr (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw1⟩))
        · exact Or.inl ⟨hz, mem_elsV.mpr ⟨_, List.mem_cons_self .., hw2⟩⟩
      · exact Or.inr (Or.inr (mem_elsV.mpr ⟨el, List.mem_cons_of_mem _ hel, hw⟩))
  have dv0 : DownParV (s.g.emitted b).blocks (fun z => softV s.soft z ++ elsV ((CGoalL.next laz th, R, γ) :: Gs) z) :=
    downParV_fresh D.dpv hlab hJ hold fun y c j hc hy hj => by
      rcases hget y c hc with ⟨hy', -⟩ | rfl
      · omega
      · exact safeV_nil fun r hr => by rw [hn j hj] at hr; cases hr
  exact {
    dpv := dv0.up fun z q hz hq => by
      rcases hcl z q (List.mem_append.mp hq) with ⟨rfl, hq'⟩ | hq'
      · exact ⟨_, pth, List.mem_append_right _ hq'⟩
      · exact ⟨z, RFrom.refl _, List.mem_append.mpr hq'⟩
    rg := R1.1
    ab := ab_iff.mpr ⟨fun k c hc => by
        rcases hget k c hc with ⟨-, hc'⟩ | rfl
        · exact (ab_iff.mp D.ab).1 k c hc'
        · rw [hp]; exact List.nodup_nil,
      fun k c hc q hq => by
        rcases hget k c hc with ⟨-, hc'⟩ | rfl
        · exact lre _ ((ab_iff.mp D.ab).2 k c hc' q hq)
        · rw [hp] at hq; cases hq⟩
    arg := fun y c j r hc hj hr => by
      rcases hget y c hc with ⟨-, hc'⟩ | rfl
      · exact lre _ (D.arg y c j r hc' hj hr)
      · rw [hn j hj] at hr; cases hr
    vlt := fun z q hq => by
      rcases hcl z q hq with ⟨-, hq'⟩ | hq'
      · exact lre _ (D.vlt _ q (Or.inr hq'))
      · exact lre _ (D.vlt z q hq')
    vbo := fun z q hz0 => by
      have hz : s.g.bo + 1 ≤ z := hz0
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · rcases hcl z q (Or.inl hq) with ⟨rfl, -⟩ | hq'
        · omega
        · exact absurd hq' (not_or.mpr (D.vbo z q (by omega)))
      · rcases hcl z q (Or.inr hq) with ⟨rfl, -⟩ | hq'
        · omega
        · exact absurd hq' (not_or.mpr (D.vbo z q (by omega)))
    fit := fun el hel laz' th' hg => by
      rcases List.mem_cons.mp hel with rfl | hel
      · injection hg with hg1 hg2
        subst hg2
        exact jfit_of_get R1.1 g0 (by rw [hp]; rfl)
      · obtain ⟨j1, j2, j3, j4⟩ := D.fit el (List.mem_cons_of_mem _ hel) laz' th' hg
        exact ⟨j1, by show th'.there < s.g.bo + 1; omega, fun c hc => j3 c (by rw [← hold _ j2]; exact hc),
          fun hc => j4 (by rw [← hold _ j2]; exact hc)⟩
    key := D.key.pres rp
    el := fun e he => by
      obtain ⟨e0, he0, k⟩ := elOK_top (e0 := (CGoalL.next laz th, R, γ)) (elOK_next (s.g.emitted b) laz (jmp0 s.g.bo) R γ) e he
      exact k ((D.el e0 he0).fit fun _ h => jfit_hold h (Nat.le_succ _) hold) }

/-- **The top element after `tail`** (the new goal's tree and the new riders at the fresh label `o`, the
old riders' roots moved to `o`, their entries kept): a register of its trees at `z` is one of the old
top's at `z`, or at `o` one of the new trees' (`tailRegs`) or of an old rider's root. -/
theorem tw_tailTop {Γ : Type} (sur : Sure S) (rs : List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (o z q : Nat) (hw : TW (elEs ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ) : GEl S Γ)) z q) :
    TW (elEs ((G, R, γ) : GEl S Γ)) z q ∨ (z = o ∧ (q ∈ tailRegs sur rs ∨ ∃ r ∈ R, q ∈ flattenNeed r.sure.ned)) := by
  obtain ⟨p, hp, rfl, hq⟩ := hw
  rcases List.mem_append.mp hp with hp | hp
  · rw [gTree_next] at hp
    simp only [treeEs, entries_ofSure, List.mem_singleton] at hp
    subst hp
    exact Or.inr ⟨rfl, Or.inl (List.mem_append_left _ hq)⟩
  · obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    rw [riderEs_next] at hp
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      simp only [treeEs, entries_ofSure, List.mem_singleton] at hp
      subst hp
      exact Or.inr ⟨rfl, Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hq⟩))⟩
    · simp only [treeEs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr ⟨rfl, Or.inr ⟨a, ha, hq⟩⟩
      · exact Or.inl ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_append_right _ hp⟩), rfl, hq⟩

/-- **`htail` of `kuStepsGS_of` at `DI`** (track C9e; a tree step): a block with no parameter whose jumps
pass nothing and go where `TailJ` says (so they fit: the old top's by `fit` and `ElOK`, a `LabNil` label
by `jfit_of_get`) becomes the label of a new top goal; its trees (`tailRegs`, below `re` by the premise)
and the old riders' roots (below `re` by `vlt` at the old top's target; a `%done` top has no rider,
`ElOK`) sit at the fresh label, which no jump reaches yet (`not_reached_noInto`), so `DPV` costs nothing. -/
theorem di_tail {Γ : Type} (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (hp : b.par = []) (hn : ∀ j ∈ getJmps b.fin, NoA j) (s : GenSf Map) (o : Nat)
    (s' : GenSf Map) (ht : TailJ G b s.g) (hr : ∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re)
    (e : liftS (emit b : CM Map Nat) s = some (o, s')) (D : DI ((G, R, γ) :: Gs) s) :
    DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  have hlab := D.rg.lab
  have hJ : JmpLt s.g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  have hfit : ∀ j ∈ getJmps b.fin, JFit s.g j := fun j hj => by
    rcases ht j hj with hg | hg | ⟨c, hc, hpc⟩
    · cases G with
      | next laz th =>
        simp only [goalJmps, List.mem_singleton] at hg; subst hg
        exact D.fit _ (List.mem_cons_self ..) laz _ rfl
      | pick y n =>
        have hyn := (D.el _ (List.mem_cons_self ..)).1 y n rfl
        simp only [goalJmps, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hyn.1
        · exact hyn.2
      | done => simp [goalJmps] at hg
    · rw [D.rg.drop] at hg; cases hg
    · have ha : j.args = [] := hn j hj
      rcases j with ⟨a, t⟩
      simp only at ha; subst ha
      exact jfit_of_get D.rg hc (by rw [hpc]; rfl)
  have R1 := rg_emitS (T := fun _ => True) (b := b) D.rg (fun j hj => hfit j (by rw [getJmps_eq]; exact hj))
    (fun _ _ => trivial) (fun _ j hj => hn j (by rw [getJmps_eq]; exact hj))
  have hR : ∀ r ∈ R, ∀ q ∈ flattenNeed r.sure.ned, q < s.g.re := fun r hr q hq => by
    cases G with
    | done =>
      have h0 : R = [] := (D.el _ (List.mem_cons_self ..)).2 rfl
      subst h0; cases hr
    | next laz th =>
      exact D.vlt th.there q (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., ⟨(th.there, r),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (by simp [gTgts])⟩), rfl, hq⟩⟩))
    | pick y n =>
      exact D.vlt y.there q (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., ⟨(y.there, r),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (by simp [gTgts])⟩), rfl, hq⟩⟩))
  have hold : ∀ x, x < s.g.bo → HoonMap.get (s.g.emitted b).blocks x = HoonMap.get s.g.blocks x := fun x hx => by
    rw [R1.2.2.1, HoonMap.get_put, if_neg (by omega)]
  have g0 : HoonMap.get (s.g.emitted b).blocks s.g.bo = some b := by rw [R1.2.2.1, HoonMap.get_put, if_pos rfl]
  have hget : ∀ x c, HoonMap.get (s.g.emitted b).blocks x = some c → (x < s.g.bo ∧ HoonMap.get s.g.blocks x = some c) ∨
      c = b := by
    intro x c hc
    rw [R1.2.2.1, HoonMap.get_put] at hc
    split at hc
    · cases hc; exact Or.inr rfl
    · exact Or.inl ⟨hlab x c hc, hc⟩
  have lre : ∀ q, q < s.g.re → q < (s.g.emitted b).re := fun q h => h
  have rp : RPres s.g.blocks (s.g.emitted b).blocks := rpres_of fun x c hc => ⟨c, by rw [hold x (hlab x c hc)]; exact hc, rfl⟩
  have hno : ∀ y c j, HoonMap.get (s.g.emitted b).blocks y = some c → j ∈ getJmps c.fin → j.there ≠ s.g.bo := by
    intro y c j hc hj
    rcases hget y c hc with ⟨-, hc'⟩ | rfl
    · exact Nat.ne_of_lt (hJ y c j hc' hj)
    · exact Nat.ne_of_lt (hfit j hj).2.1
  have hcl : ∀ z q, q ∈ softV s.soft z ∨
      q ∈ elsV ((CGoalL.next (ofSure (sur s.g.bo)) (jmp0 s.g.bo), (rs s.g.bo).map ofSure ++ R, γ) :: Gs) z →
      (z = s.g.bo ∧ q < s.g.re) ∨ (q ∈ softV s.soft z ∨ q ∈ elsV ((G, R, γ) :: Gs) z) := by
    intro z q hq
    rcases hq with hq | hq
    · exact Or.inr (Or.inl hq)
    · obtain ⟨el, hel, hw⟩ := mem_elsV.mp hq
      rcases List.mem_cons.mp hel with rfl | hel
      · rcases tw_tailTop (sur s.g.bo) (rs s.g.bo) G R γ s.g.bo z q hw with hw1 | ⟨hz, hq1 | ⟨r, hr', hq1⟩⟩
        · exact Or.inr (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw1⟩))
        · exact Or.inl ⟨hz, hr _ q hq1⟩
        · exact Or.inl ⟨hz, hR r hr' q hq1⟩
      · exact Or.inr (Or.inr (mem_elsV.mpr ⟨el, List.mem_cons_of_mem _ hel, hw⟩))
  have dv0 : DownParV (s.g.emitted b).blocks (fun z => softV s.soft z ++ elsV ((G, R, γ) :: Gs) z) :=
    downParV_fresh D.dpv hlab hJ hold fun y c j hc hy hj => by
      rcases hget y c hc with ⟨hy', -⟩ | rfl
      · omega
      · exact safeV_nil fun r hr => by rw [hn j hj] at hr; cases hr
  exact {
    dpv := dv0.up fun z q hz hq => by
      rcases hcl z q (List.mem_append.mp hq) with ⟨rfl, -⟩ | hq'
      · exact absurd hz (not_reached_noInto hno)
      · exact ⟨z, RFrom.refl _, List.mem_append.mpr hq'⟩
    rg := R1.1
    ab := ab_iff.mpr ⟨fun k c hc => by
        rcases hget k c hc with ⟨-, hc'⟩ | rfl
        · exact (ab_iff.mp D.ab).1 k c hc'
        · rw [hp]; exact List.nodup_nil,
      fun k c hc q hq => by
        rcases hget k c hc with ⟨-, hc'⟩ | rfl
        · exact lre _ ((ab_iff.mp D.ab).2 k c hc' q hq)
        · rw [hp] at hq; cases hq⟩
    arg := fun y c j r hc hj hr => by
      rcases hget y c hc with ⟨-, hc'⟩ | rfl
      · exact lre _ (D.arg y c j r hc' hj hr)
      · rw [hn j hj] at hr; cases hr
    vlt := fun z q hq => by
      rcases hcl z q hq with ⟨-, hq'⟩ | hq'
      · exact lre _ hq'
      · exact lre _ (D.vlt z q hq')
    vbo := fun z q hz0 => by
      have hz : s.g.bo + 1 ≤ z := hz0
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · rcases hcl z q (Or.inl hq) with ⟨rfl, -⟩ | hq'
        · omega
        · exact absurd hq' (not_or.mpr (D.vbo z q (by omega)))
      · rcases hcl z q (Or.inr hq) with ⟨rfl, -⟩ | hq'
        · omega
        · exact absurd hq' (not_or.mpr (D.vbo z q (by omega)))
    fit := fun el hel laz' th' hg => by
      rcases List.mem_cons.mp hel with rfl | hel
      · injection hg with hg1 hg2
        subst hg2
        exact jfit_of_get R1.1 g0 (by rw [hp]; rfl)
      · exact jfit_hold (D.fit el (List.mem_cons_of_mem _ hel) laz' th' hg) (Nat.le_succ _) hold
    key := D.key.pres rp
    el := fun e he => by
      obtain ⟨e0, he0, k⟩ := elOK_top (e0 := (G, R, γ))
        (elOK_next (s.g.emitted b) (ofSure (sur s.g.bo)) (jmp0 s.g.bo) ((rs s.g.bo).map ofSure ++ R) γ) e he
      exact k ((D.el e0 he0).fit fun _ h => jfit_hold h (Nat.le_succ _) hold) }

/-- **`hdrop` of `kuStepsGS_of` at `DI`** (a law): the top's tree replaced by the bunt tree (no register),
its riders kept at the same target (track C9g: at any tree, `+mede`'s end too; `hdrop`'s premise is not needed). -/
theorem di_drop {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DI ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s := by
  refine D.subEl (fun e' he' z r hw => ?_) (fun e' he' laz' th' hg => ?_) (elOK_top (elOK_next _ _ _ _ _))
  · rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      obtain ⟨x, hx, h1, h2⟩ := hw
      simp only [elEs, gTree_next, List.mem_append] at hx
      rcases hx with hx | hx
      · exact absurd ⟨x, hx, h1, h2⟩ tw_bunt_nil
      · exact ⟨x, by simp only [elEs, gTree_next, List.mem_append]; exact Or.inr hx, h1, h2⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · cases hg; exact ⟨_, List.mem_cons_self .., _, rfl⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩

#check @rfrom_noInto
#check @not_reached_noInto
#check @tw_softBondTop
#check @setTag_eq
#check @di_softBondAt
/-- **`hmeanBond` of `kuStepsGS_of` at `DI`** (track C9f): `%mean`'s prologue, `+soft-new` (`di_new`: no `req`,
its head its key) then `+soft-bond` of the argument at the prologue's hop (`di_softBond`). -/
theorem di_meanBond {Γ : Type} (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun))
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : meanBondS (S := S) (Map := Map) prol b subNed t aux region s = some (x, s'))
    (D : DI ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs) s) :
    DI ((x.goal, R, γ) :: Gs) s' := by
  unfold meanBondS at e
  obtain ⟨u, s1, e1, e⟩ := stateT_bind_some e
  simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨-, rfl⟩ := e1
  exact di_softBond _ region R γ Gs rfl _ x s' e (di_new rfl rfl D)

#check @di_softBond
#check @di_meanBond
#print axioms di_meanBond
#check @tw_retarget
#check @di_hop
#print axioms di_hop
#check @tw_tailTop
#check @di_tail
#print axioms di_tail
#check @di_drop
#print axioms di_drop
#print axioms di_softBond

/-- **The combined call step keeps `DI`** (track C9o; `htailBond` of `kuStepsGS_of` at `DI`): the block and the
goal at it (`di_tail`, the goal's registers below `re`), `+soft-new` of the entry (`di_new`: no `req`, its head
its key), then `+soft-bond` when the block is soft (`di_softBond`). -/
theorem di_tailBond {Γ : Type} (b : Blob) (c : Option SoftCall) (sur : Sure S) (region : List Nat) (G : CGoalL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hb : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j)
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (ht : TailJ G b s.g) (hr : ∀ q ∈ flattenNeed sur.ned, q < s.g.re)
    (e : tailBondS (Map := Map) b c sur region s = some (x, s')) (D : DI ((G, R, γ) :: Gs) s) :
    DI ((x.goal, R, γ) :: Gs) s' := by
  unfold tailBondS at e
  obtain ⟨o, s1, e1, e2⟩ := stateT_bind_some e
  clear e
  have D1 : DI ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs) s1 :=
    di_tail b (fun _ => sur) (fun _ => []) G R γ Gs hb hj s o s1 ht
      (fun _ q hq => hr q (by simpa [tailRegs] using hq)) e1 D
  obtain ⟨u, s2, e3, e4⟩ := stateT_bind_some e2
  clear e2
  have D2 : DI ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs) s2 := by
    rcases c with _ | c
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e3
      obtain ⟨-, rfl⟩ := e3
      exact D1
    · simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e3
      obtain ⟨-, rfl⟩ := e3
      exact di_new rfl rfl D1
  simp only [withSoft] at e4
  split at e4
  · exact di_softBond ⟨ofSure sur, jmp0 o⟩ region R γ Gs rfl s2 x s' e4 D2
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    exact D2

#check @di_tailBond
#print axioms di_tailBond

end Raw
end SkaModel
end Formalization
