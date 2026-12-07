import lemmas.Ska.DownParTree

/-!
# The join of `%6` on a goal with no tree, at `DI` (track C10b)

`kuStepsGS_of`'s `hjoin`: the second hop of `%6` on a `%pick` or `%done` goal (`kur_n6G`) puts the `%pick`
goal of the two hops `y` (branch 0's) and `n` (branch 1's, the fresh label) on top, the fork of the two
branch trees riding on it with the goal's riders `R`.  The riders move from the goal's targets to `y` and
`n`; at the fresh `n` no jump reaches them, and at `y` neither, by the RUN FACT that `y` is reached by no
jump after the join (in the run `y` is the hop emitted just before, above every jump).  As stated,
`hjoin` is FALSE without that fact (track C10, report 7.3: a jump into `y` may pass a rider's register).

* **`di_join`** (`hjoin` plus the hypothesis `¬ Reached s'.g.blocks y`).
* **`di_hopJoin`**: the first hop (`di_hop`) and the join as ONE step, with NO run fact: both hops are
  fresh and every jump is below the first (`jmpBelow_emitted`, `not_reached_below`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`hjoin` of `kuStepsGS_of` at `DI`, given that no jump reaches `y` after the join** (`hy`): the fork
tree's two kids keep their trees (`l0` at `y`, `l1` one hop above `th1`); the goal's riders sit at `y`
(not reached: `hy`) and at the fresh `n` (not reached: `not_reached_emitted`), their registers below `re`
(`DI.riderLt`; a `%done` goal has none). -/
theorem di_join {Γ : Type} (b : Blob) (l0 l1 : Lazy S) (y : Nat) (th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hp : b.par = []) (hn : ∀ j ∈ getJmps b.fin, NoA j)
    (hf : b.fin = Termin.hop th1) (s : GenSf Map) (n : Nat) (s' : GenSf Map)
    (e : liftS (emit b : CM Map Nat) s = some (n, s')) (hy : ¬ Reached s'.g.blocks y)
    (D : DI ((CGoalL.next l0 (jmp0 y), [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s) :
    DI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have m0 : ((CGoalL.next l0 (jmp0 y), [], γ0) : GEl S Γ) ∈
      [(CGoalL.next l0 (jmp0 y), [], γ0), (CGoalL.next l1 th1, [], γ1), (G, R, γ)] := List.mem_cons_self ..
  have m1 : ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) ∈
      [(CGoalL.next l0 (jmp0 y), [], γ0), (CGoalL.next l1 th1, [], γ1), (G, R, γ)] :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have m2 : ((G, R, γ) : GEl S Γ) ∈ [(CGoalL.next l0 (jmp0 y), [], γ0), (CGoalL.next l1 th1, [], γ1), (G, R, γ)] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hy0 : JFit s.g (jmp0 y) := D.fit _ (List.mem_cons_self ..) l0 _ rfl
  have hj1 : JFit s.g th1 := D.fit _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) l1 th1 rfl
  have R1 := rg_emitS (T := fun _ => True) (b := b) D.rg
    (fun j hj => by rw [hf] at hj; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact hj1)
    (fun _ _ => trivial) (fun h2 => by rw [hf] at h2; simp [Compiler.twoWay] at h2)
  have hnc : NC (emit (Map := Map) b) := NC.emit' hp hn
  have D1 := di_neutral hnc e' (Nat.le_refl _) D R1.1
  have hold : ∀ x, x < s.g.bo → HoonMap.get (s.g.emitted b).blocks x = HoonMap.get s.g.blocks x := fun x hx => by
    rw [R1.2.2.1, HoonMap.get_put, if_neg (by omega)]
  have g0 : HoonMap.get (s.g.emitted b).blocks s.g.bo = some b := by rw [R1.2.2.1, HoonMap.get_put, if_pos rfl]
  have hnr : ¬ Reached (s.g.emitted b).blocks s.g.bo := not_reached_emitted D.rg fun j hj => by
    rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hj1.2.1
  refine DI.retree (Es := [_, _, _]) (R := s.g.re) D1 (argLt_nc hnc e' D.rg.lab D.arg) (fun z q hw => ?_)
    (fun laz th h => by cases h) ⟨fun y' n' h => ?_, fun h => by cases h⟩
  · obtain ⟨p, hpm, hz, hq⟩ := hw
    simp only [elEs, gTree, List.nil_append, List.mem_flatMap] at hpm
    obtain ⟨r, hr, hpr⟩ := hpm
    simp only [riderEs, List.mem_append] at hpr
    rcases List.mem_cons.mp hr with rfl | hr
    · rcases hpr with hpt | hpe
      · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hpt
        simp [Sure.bunt, flattenNeed] at hq
      · simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_append,
          List.mem_cons] at hpe
        rcases hpe with (rfl | hpe) | (rfl | hpe)
        · exact Or.inl ⟨z, RFrom.refl _, _, m0, ⟨(y, l0), by simp [elEs, gTree, treeEs, jmp0], hz, hq⟩⟩
        · exact Or.inl ⟨z, RFrom.refl _, _, m0, ⟨p, by simp [elEs, gTree, treeEs, hpe], hz, hq⟩⟩
        · subst hz
          exact Or.inl ⟨th1.there, RFrom.one g0 (by rw [hf]; simp [getJmps]), _, m1,
            ⟨(th1.there, l1), by simp [elEs, gTree, treeEs], rfl, hq⟩⟩
        · exact Or.inl ⟨z, RFrom.refl _, _, m1, ⟨p, by simp [elEs, gTree, treeEs, hpe], hz, hq⟩⟩
    · rcases hpr with hpt | hpe
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpt
        have hqlt : q < s.g.re := D.riderLt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          hr hq
        simp only at hz
        subst hz
        simp only [gTgts, jmp0, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inr ⟨Or.inr hy, hqlt, Nat.lt_succ_of_lt hy0.2.1⟩
        · exact Or.inr ⟨Or.inr hnr, hqlt, Nat.lt_succ_self _⟩
      · exact Or.inl ⟨z, RFrom.refl _, _, m2, tw_riderEntries hr ⟨p, hpe, hz, hq⟩⟩
  · injection h with h1 h2
    subst h1; subst h2
    exact ⟨jfit_hold hy0 (Nat.le_succ _) hold, jfit_of_get R1.1 g0 (by rw [hp]; rfl)⟩

/-- **The first hop and the join as one step** (what `kur_n6G` runs: `+emit` of the hop of branch 0, then
of branch 1, nothing between): `DI` with NO run fact.  `y` is the first fresh label and every jump of the
state after both emits is below it (the old ones by `RG`, the two hops by `JFit` of the kids' targets), so
no jump reaches it. -/
theorem di_hopJoin {Γ : Type} (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hp0 : b0.par = []) (hn0 : ∀ j ∈ getJmps b0.fin, NoA j)
    (hf0 : b0.fin = Termin.hop th0) (hp : b.par = []) (hn : ∀ j ∈ getJmps b.fin, NoA j)
    (hf : b.fin = Termin.hop th1) (s : GenSf Map) (y : Nat) (s1 : GenSf Map) (n : Nat) (s' : GenSf Map)
    (e0 : liftS (emit b0 : CM Map Nat) s = some (y, s1)) (e : liftS (emit b : CM Map Nat) s1 = some (n, s'))
    (D : DI ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s) :
    DI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  have D1 := di_hop b0 l0 th0 [] γ0 _ hp0 hn0 hf0 s y s1 e0 D
  have hj0 : JFit s.g th0 := D.fit _ (List.mem_cons_self ..) l0 th0 rfl
  have hj1 : JFit s.g th1 := D.fit _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) l1 th1 rfl
  have hy : ¬ Reached s'.g.blocks y := by
    obtain ⟨g1, e0', rfl⟩ := liftS_some e0
    obtain ⟨g', e', rfl⟩ := liftS_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e0' e'
    obtain ⟨rfl, rfl⟩ := e0'
    obtain ⟨rfl, rfl⟩ := e'
    refine not_reached_below (jmpBelow_emitted (jmpBelow_emitted (jmpBelow_rg D.rg) fun j hj => ?_) fun j hj => ?_)
    · rw [hf0] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hj0.2.1
    · rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hj1.2.1
  exact di_join b l0 l1 y th1 G γ0 γ1 R γ Gs hp hn hf s1 n s' e hy D1

#check @di_join
#check @di_hopJoin

end Raw
end SkaModel
end Formalization
