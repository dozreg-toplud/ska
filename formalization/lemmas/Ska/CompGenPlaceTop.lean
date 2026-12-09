import lemmas.Ska.CompGenPlaceSteps

/-!
# The places at run level: every run of `runLC` on `shapeDeep` with cold tests (tracks B18, B19)

**`runPL_runLC`** (track B19; `+fork` and `+leap` by `placeSteps`, `CompGenPlaceSteps.lean`): every run of `runLC env sup nm`
with `shapeDeep nm` and `sixCold env nm` meets `RunPL`; **`nodup_done`**: the run under `%done` has its
labels apart (`DirFragLabs`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A tree of the goal's labels, placed by the goal's ghost. -/
theorem postPL_of_goal {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} {l : Lazy S}
    (hP : PlacedL P [] l) (hn : (labsOf l).Nodup) (hl : ∀ x ∈ labsOf l, x ∈ goalLabs goal)
    (hf : l.fork ≠ [] → goalRF goal = true) : PostPL P b goal nm l :=
  ⟨hn, fun z hz _ => hP z hz, fun x hx _ => hl x hx, fun h => Or.inl (hf h)⟩

theorem simpleNextL_goal {P : Nat → Place} {b : Nat} {goal : CGoalL S} {g g1 : Gen Map} {nx : NextL S}
    (e : (simpleNextL goal : CM Map (NextL S)) g = some (nx, g1)) (hG : GoalPL P b goal) :
    PlacedL P [] nx.laz ∧ (labsOf nx.laz).Nodup ∧ (∀ x ∈ labsOf nx.laz, x ∈ goalLabs goal) ∧
      (nx.laz.fork ≠ [] → goalRF goal = true) := by
  have sure : ∀ (s : Sure S), PlacedL P [] (ofSure s) ∧ (labsOf (ofSure s)).Nodup ∧
      (∀ x ∈ labsOf (ofSure s), x ∈ goalLabs goal) ∧ ((ofSure s).fork ≠ [] → goalRF goal = true) := fun s =>
    ⟨placed_ofSure _ _, by rw [labsOf_ofSure]; exact List.nodup_nil, by simp [labsOf_ofSure],
      fun h => absurd (fork_ofSure s) h⟩
  unfold simpleNextL at e
  cases goal with
  | next laz th =>
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hG.2.2, hG.1, fun x hx => hx, fun h => goalRF_next.mpr h⟩
  | done =>
    obtain ⟨r, g2, e2, f2⟩ := bind_some e
    obtain ⟨o, g3, e3, f3⟩ := bind_some f2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f3
    obtain ⟨rfl, rfl⟩ := f3
    exact sure _
  | pick z o =>
    obtain ⟨r, g2, e2, f2⟩ := bind_some e
    obtain ⟨o', g3, e3, f3⟩ := bind_some f2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f3
    obtain ⟨rfl, rfl⟩ := f3
    exact sure _

theorem postPL_of_sure {rp : CGoalL S → List Nat → CM Map (NextL S)} {p nm : Nomm} (hp : RunPL p rp)
    {s : Sure S} {th : Jmp} {region : List Nat} {g1 g' : Gen Map} {nex : NextL S} {P : Nat → Place} {b : Nat}
    {goal : CGoalL S} (hb : b ≤ g1.bo) (hsix : sixCount p ≠ 0 → sixCount nm ≠ 0)
    (e : rp (CGoalL.next (ofSure s) th) region g1 = some (nex, g')) : PostPL P b goal nm nex.laz :=
  let ⟨n, f, r⟩ := hp.sure e
  postPL_fresh n (fun x hx => Nat.le_trans hb (f x hx)) (fun h => Or.inr (hsix (r h)))

theorem bombL_post {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} {miss : Option Nat} {g g' : Gen Map}
    {nex : NextL S} (e : (bombL miss : CM Map (NextL S)) g = some (nex, g')) : PostPL P b goal nm nex.laz := by
  unfold bombL at e
  obtain ⟨o, g1, e1, f1⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f1
  obtain ⟨rfl, rfl⟩ := f1
  exact postPL_ofSure _

theorem sureOrRun_hm {rq : CGoalL S → List Nat → CM Map (NextL S)} {q nm : Nomm} (hq : RunPL q rq) (jq : RunJO rq)
    (hsix : sixCount q ≠ 0 → sixCount nm ≠ 0) {c : Bool} {th th' : Jmp} {region : List Nat} {g0 : Gen Map} :
    ∀ nex2 g1, (if c = true then pure ⟨ofSure Sure.bunt, th⟩ else rq (CGoalL.next (ofSure Sure.bunt) th') region :
      CM Map (NextL S)) g0 = some (nex2, g1) → g0.bo ≤ g1.bo ∧ FreshIn nex2.laz g0.bo g1.bo ∧
      (nex2.laz.fork ≠ [] → sixCount nm ≠ 0) := fun nex2 g1 e => by
  split at e
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨Nat.le_refl _, freshIn_ofSure _ _ _, fun h => absurd (fork_ofSure _) h⟩
  · exact sureRun_hm hq jq hsix _ _ e

theorem goalLabs_lt {P : Nat → Place} {b : Nat} {goal : CGoalL S} (hG : GoalPL P b goal) :
    ∀ x ∈ goalLabs goal, x < b := by
  cases goal with
  | next laz th => exact labsLt_iff.mp hG.2.1
  | done => intro x hx; exact absurd hx List.not_mem_nil
  | pick _ _ => intro x hx; exact absurd hx List.not_mem_nil

theorem goalLabsLt_of {P : Nat → Place} {b : Nat} {goal : CGoalL S} (hG : GoalPL P b goal) : GoalLabsLt goal b := by
  cases goal with
  | next laz th => exact hG.2.1
  | done => trivial
  | pick _ _ => trivial

/-- **The places at every run of `runLC`** on `shapeDeep` with cold `%6` tests (`+fork`, `+leap` by `placeSteps`). -/
theorem runPL_runLC (env : CallEnv) : ∀ (nm : Nomm) (sup : Option Nomm),
    shapeDeep nm = true → sixCold env nm = true → RunPL (S := S) (Map := Map) nm (runLC env sup nm)
  | Nomm.cons p q, sup, hs, hc => by
    simp only [shapeDeep, sixCold, Bool.and_eq_true] at hs hc
    have ihp := runPL_runLC env p sup hs.1 hc.1
    have ihq := runPL_runLC env q sup hs.2 hc.2
    have jp := runJO_runLC (S := S) (Map := Map) env p sup
    have jq := runJO_runLC (S := S) (Map := Map) env q sup
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    obtain ⟨goal', g1, e1, f1⟩ := bind_some e
    have nxt : ∀ (laz : Lazy S) (th : Jmp) (Q : Nat → Place) (b : Nat) (ga : Gen Map), b ≤ ga.bo →
        (labsOf laz).Nodup → LabsLt laz b → PlacedL Q [] laz → (laz.fork ≠ [] → consShape (Nomm.cons p q) = true) →
        (do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← runLC env sup q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← runLC env sup p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz : CM Map (NextL S)) ga = some (nex, g') →
        PostPL Q b (CGoalL.next laz th) (Nomm.cons p q) nex.laz := by
      intro laz th Q b ga hb hnd hlt hP hrf f
      obtain ⟨⟨hed, tel, o⟩, g2, e2, f2⟩ := bind_some f
      obtain ⟨Ph, Pt, nh, nt, lh, lt', fk⟩ := splitL_place e2 hP hnd
      have k2 := ((boT_splitL (⟨laz, th⟩ : NextL S)).app (hlt.mono hb) e2).1
      have rfh : hed.fork ≠ [] → laz.fork ≠ [] := fun h h' => h (fk h').1
      have rft : tel.fork ≠ [] → laz.fork ≠ [] := fun h h' => h (fk h').2
      have cs : laz.fork ≠ [] → consShape p = true ∧ consShape q = true := fun h => by
        have := hrf h; simp only [consShape, Bool.and_eq_true] at this; exact this
      obtain ⟨nd, pl, prov, rf⟩ := halvesPL env.cod ihp jp ihq jq (h1 := hed) (h2 := tel) (Nat.le_trans hb k2) nh nt
        (labsLt_iff.mpr fun x hx => labsLt_iff.mp hlt x (lh x hx))
        (labsLt_iff.mpr fun x hx => labsLt_iff.mp hlt x (lt' x hx)) Ph Pt (fun h => (cs (rfh h)).1)
        (fun h => (cs (rft h)).2)
        (fun hh => Classical.byContradiction fun h => by rw [hinted_consShape env.cod (cs (rfh h)).2] at hh; cases hh)
        (fun hh => Classical.byContradiction fun h => by rw [hinted_consShape env.cod (cs (rft h)).1] at hh; cases hh) f2
      refine ⟨nd, pl, fun x hx h => ?_, fun hf => ?_⟩
      · rcases prov x hx h with h' | h'
        · exact lh x h'
        · exact lt' x h'
      · rcases rf hf with h | h | h | h
        · exact Or.inl (goalRF_next.mpr (rfh h))
        · exact Or.inl (goalRF_next.mpr (rft h))
        · exact Or.inr (by simp only [sixCount]; omega)
        · exact Or.inr (by simp only [sixCount]; omega)
    cases goal with
    | next laz th =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact nxt laz th P g.bo g (Nat.le_refl _) hG.1 hG.2.1 hG.2.2 (fun h => hcls (goalRF_next.mpr h)) f1
    | done =>
      obtain ⟨r, ga, ea, fa⟩ := bind_some e1
      obtain ⟨o, gb, eb, fb⟩ := bind_some fa
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at fb
      obtain ⟨rfl, rfl⟩ := fb
      have ka := bo_of FB.re' ea
      have kb := bo_of (fbT_emit _) eb
      have R := nxt _ _ P gb.bo _ (Nat.le_refl _) (by rw [labsOf_ofSure]; exact List.nodup_nil) (labsLt_ofSure _ _)
        (placed_ofSure _ _) (fun h => absurd (fork_ofSure _) h) f1
      refine postPL_fresh R.nd (fun x hx => Nat.le_trans (Nat.le_trans ka kb)
        (R.fresh (by simp [goalLabs, labsOf_ofSure]) x hx)) (fun hf => ?_)
      rcases R.rf hf with h | h
      · simp [goalRF, fork_ofSure] at h
      · exact Or.inr h
    | pick z o =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨o', ga, ea, fa⟩ := bind_some f1
      exact binSurePL env.cod ihp jp (bo_of (fbT_emit _) ea) (fun h => by simp only [sixCount]; omega)
        (sureRun_hm ihq jq (fun h => by simp only [sixCount]; omega)) fa
  | Nomm.n0 ax, sup, hs, hc => by
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    split at e
    · exact bombL_post e
    · obtain ⟨nx, g1, e1, f1⟩ := bind_some e
      obtain ⟨hP, hn, hl, hf⟩ := simpleNextL_goal e1 hG
      split at f1
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f1
        obtain ⟨rfl, rfl⟩ := f1
        exact postPL_of_goal hP hn hl hf
      · rcases hL : Lazy.fromL ax nx.laz with _ | L
        · rw [hL] at f1; cases f1
        · rw [hL] at f1; dsimp only at f1
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f1
          obtain ⟨rfl, rfl⟩ := f1
          have PL := placed_fromL P ax _ _ [] hL hP
          refine postPL_of_goal PL (entries_nodup_of_placed PL (Raw.lu_fromL ax _ _ hL (labUniq_of_nodup _ hn)))
            (fun x hx => ?_) (fun h => hf (fun h' => h (fromL_fork_nil hL h')))
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
          exact Raw.fromL_lab (Q := fun n => n ∈ goalLabs goal) hL (fun e he => hl _ (List.mem_map_of_mem he)) e' he'
  | Nomm.n1 k, sup, hs, hc => by
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    cases goal with
    | done =>
      obtain ⟨r, ga, ea, fa⟩ := bind_some e
      obtain ⟨o, gb, eb, fb⟩ := bind_some fa
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at fb
      obtain ⟨rfl, rfl⟩ := fb
      exact postPL_ofSure _
    | pick z o =>
      dsimp only at e
      split at e
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact postPL_ofSure _
      · split at e
        · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact postPL_ofSure _
        · exact bombL_post e
    | next laz th =>
      obtain ⟨o, ga, ea, fa⟩ := bind_some e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at fa
      obtain ⟨rfl, rfl⟩ := fa
      exact postPL_ofSure _
  | Nomm.n3 p, sup, hs, hc => by
    simp only [shapeDeep, sixCold] at hs hc
    have ihp := runPL_runLC env p sup hs hc
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    have s3 : sixCount p ≠ 0 → sixCount (Nomm.n3 p) ≠ 0 := id
    cases goal with
    | next laz th =>
      dsimp only at e
      split at e
      · have R := ihp _ region P g g' nex (fun h => by have := hcls h; simp [consShape] at this) hG e
        exact ⟨R.nd, R.pl, R.prov, R.rf⟩
      · obtain ⟨a, ga, ea, fa⟩ := bind_some e
        have ka := bo_of (fbT_collapseLazyAtomL _) ea
        rcases a with _ | ⟨r0, o0⟩
        · dsimp only at fa; cases fa
        · dsimp only at fa
          obtain ⟨⟨z, o'⟩, gb, eb, fb⟩ := bind_some fa
          obtain ⟨r', gc, ec, fc⟩ := bind_some fb
          obtain ⟨oc, gd, ed, fd⟩ := bind_some fc
          have := bo_of (fb_forl _ _) eb; have := bo_of FB.re' ec; have := bo_of (fbT_emit _) ed
          exact postPL_of_sure ihp (by omega) s3 fd
    | pick z o =>
      obtain ⟨r, ga, ea, fa⟩ := bind_some e
      obtain ⟨oc, gb, eb, fb⟩ := bind_some fa
      have := bo_of FB.re' ea; have := bo_of (fbT_emit _) eb
      exact postPL_of_sure ihp (by omega) s3 fb
    | done =>
      obtain ⟨⟨o0, o1⟩, ga, ea, fa⟩ := bind_some e
      obtain ⟨r, gb, eb, fb⟩ := bind_some fa
      obtain ⟨oc, gc, ec, fc⟩ := bind_some fb
      have := bo_of fb_doneBlocks ea; have := bo_of FB.re' eb; have := bo_of (fbT_emit _) ec
      exact postPL_of_sure ihp (by omega) s3 fc
  | Nomm.n4 p, sup, hs, hc => by
    simp only [shapeDeep, sixCold] at hs hc
    have ihp := runPL_runLC env p sup hs hc
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    have s4 : sixCount p ≠ 0 → sixCount (Nomm.n4 p) ≠ 0 := id
    cases goal with
    | done =>
      obtain ⟨pro, ga, ea, fa⟩ := bind_some e
      obtain ⟨arg, gb, eb, fb⟩ := bind_some fa
      obtain ⟨o, gc, ec, fc⟩ := bind_some fb
      have := bo_of FB.re' ea; have := bo_of FB.re' eb; have := bo_of (fbT_emit _) ec
      exact postPL_of_sure ihp (by omega) s4 fc
    | pick z o =>
      obtain ⟨pro, ga, ea, fa⟩ := bind_some e
      obtain ⟨arg, gb, eb, fb⟩ := bind_some fa
      obtain ⟨o', gc, ec, fc⟩ := bind_some fb
      have := bo_of FB.re' ea; have := bo_of FB.re' eb; have := bo_of (fbT_emit _) ec
      exact postPL_of_sure ihp (by omega) s4 fc
    | next laz th =>
      obtain ⟨a, ga, ea, fa⟩ := bind_some e
      obtain ⟨⟨pro, th'⟩, gb, eb, fb⟩ := bind_some fa
      obtain ⟨arg, gc, ec, fc⟩ := bind_some fb
      obtain ⟨o, gd, ed, fd⟩ := bind_some fc
      have ka := bo_of (fbT_collapseLazyAtomL _) ea
      have kb : ga.bo ≤ gb.bo := by
        cases a with
        | some x =>
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at eb
          rw [eb.2]; exact Nat.le_refl _
        | none =>
          obtain ⟨r, gx, ex, fx⟩ := bind_some eb
          have := bo_of FB.re' ex
          split at fx
          · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at fx
            rw [← fx.2]; exact this
          · cases fx
      have := bo_of FB.re' ec; have := bo_of (fbT_emit _) ed
      exact postPL_of_sure ihp (by omega) s4 fd
  | Nomm.n5 p q, sup, hs, hc => by
    simp only [shapeDeep, sixCold, Bool.and_eq_true] at hs hc
    have ihp := runPL_runLC env p sup hs.1 hc.1
    have ihq := runPL_runLC env q sup hs.2 hc.2
    have jp := runJO_runLC (S := S) (Map := Map) env p sup
    have jq := runJO_runLC (S := S) (Map := Map) env q sup
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    obtain ⟨rp', ga, ea, fa⟩ := bind_some e
    obtain ⟨rq', gb, eb, fb⟩ := bind_some fa
    obtain ⟨o, gc, ec, fc⟩ := bind_some fb
    have ka := bo_of FB.re' ea
    have kb := bo_of FB.re' eb
    have kc : gb.bo ≤ gc.bo := by
      cases goal with
      | pick z o' => exact bo_of (fbT_emit _) ec
      | done =>
        obtain ⟨⟨o0, o1⟩, gx, ex, fx⟩ := bind_some ec
        have := bo_of fb_doneBlocks ex; have := bo_of (fbT_emit _) fx; omega
      | next laz th =>
        obtain ⟨a, gx, ex, fx⟩ := bind_some ec
        have := bo_of (fbT_collapseLazyAtomL _) ex
        cases a with
        | none =>
          dsimp only at fx
          split at fx
          · have := bo_of (fbT_emit _) fx; omega
          · cases fx
        | some x =>
          obtain ⟨⟨z, o'⟩, gy, ey, fy⟩ := bind_some fx
          have := bo_of (fb_forl _ _) ey; have := bo_of (fbT_emit _) fy; omega
    exact binSurePL env.cod ihp jp (by omega) (fun h => by simp only [sixCount]; omega)
      (sureRun_hm ihq jq (fun h => by simp only [sixCount]; omega)) fc
  | Nomm.n6 p q r, sup, hs, hc => by
    simp only [shapeDeep, sixCold, Bool.and_eq_true, decide_eq_true_eq] at hs hc
    have ihp := runPL_runLC env p sup hs.1.1 hc.1.1.2
    have ihq := runPL_runLC env q sup hs.1.2 hc.1.2
    have ihr := runPL_runLC env r sup hs.2 hc.2
    have jp := runJO_runLC (S := S) (Map := Map) env p sup
    have jq := runJO_runLC (S := S) (Map := Map) env q sup
    have jr := runJO_runLC (S := S) (Map := Map) env r sup
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    have hnm : sixCount (Nomm.n6 p q r) ≠ 0 := by simp [sixCount]
    cases goal with
    | next laz th =>
      have hf : laz.fork = [] := Classical.byContradiction fun h => by
        have := hcls (goalRF_next.mpr h); simp [consShape] at this
      exact sixNextLC_PL placeSteps env.cod ihp jp ihq jq ihr jr hc.1.1.1 hnm 3 laz th region P g g' nex hf hG e
    | done =>
      have F := sixOther_fresh env.cod ihp jp ihq jq ihr jr hc.1.1.1 (goal := CGoalL.done) (fun _ _ h => by cases h) e
      exact postPL_fresh F.1 (fun x hx => (F.2 x hx).1) (fun _ => Or.inr hnm)
    | pick z o =>
      have F := sixOther_fresh env.cod ihp jp ihq jq ihr jr hc.1.1.1 (goal := CGoalL.pick z o) (fun _ _ h => by cases h) e
      exact postPL_fresh F.1 (fun x hx => (F.2 x hx).1) (fun _ => Or.inr hnm)
  | Nomm.n7 p q, sup, hs, hc => by
    simp only [shapeDeep, sixCold, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs hc
    have ihp := runPL_runLC env p sup hs.1.1 hc.1
    have ihq := runPL_runLC env q (some p) hs.1.2 hc.2
    have jq := runJO_runLC (S := S) (Map := Map) env q (some p)
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    obtain ⟨nx, g1, e1, f1⟩ := bind_some e
    have cq : goalRF goal = true → consShape q = true := fun h => by
      have := hcls h; simp only [consShape, Bool.and_eq_true] at this; exact this.2
    have R := ihq goal region P g g1 nx cq hG e1
    obtain ⟨k1, lt1, -⟩ := (jq goal region).app (goalLabsLt_of hG) e1
    obtain ⟨P', hP', hP'e⟩ := placed_extend P (· < g.bo) R.nd R.pl
    have cp : goalRF nx.goal = true → consShape p = true := fun h => by
      rcases R.rf (goalRF_next.mp h) with h' | h'
      · have := hcls h'; simp only [consShape, Bool.and_eq_true] at this; exact this.1
      · rcases hs.2 with h'' | h''
        · exact h''
        · exact absurd h'' h'
    have R2 := ihp nx.goal region P' g1 g' nex cp ⟨R.nd, lt1, hP'⟩ f1
    refine ⟨R2.nd, fun z hz h => ?_, fun x hx h => R.prov x (R2.prov x hx (Nat.lt_of_lt_of_le h k1)) h, fun hf => ?_⟩
    · rw [← hP'e _ h]; exact R2.pl z hz (Nat.lt_of_lt_of_le h k1)
    · rcases R2.rf hf with h | h
      · rcases R.rf (goalRF_next.mp h) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by simp only [sixCount]; omega)
      · exact Or.inr (by simp only [sixCount]; omega)
  | Nomm.n10 a v q, sup, hs, hc => by
    simp only [shapeDeep, sixCold, Bool.and_eq_true] at hs hc
    have ihv := runPL_runLC env v sup hs.1 hc.1
    have ihq := runPL_runLC env q sup hs.2 hc.2
    have jv := runJO_runLC (S := S) (Map := Map) env v sup
    have jq := runJO_runLC (S := S) (Map := Map) env q sup
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    have hnr : goalRF goal = false := by
      cases h : goalRF goal
      · rfl
      · have := hcls h; simp [consShape] at this
    obtain ⟨nx, g1, e1, f1⟩ := bind_some e
    obtain ⟨hP, hn, hl, hf⟩ := simpleNextL_goal e1 hG
    have nf : nx.laz.fork = [] := Classical.byContradiction fun h => by rw [hf h] at hnr; cases hnr
    have k1 := bo_of (fb_simpleNextL _) e1
    have lt : LabsLt nx.laz g.bo := labsLt_iff.mpr fun x hx => goalLabs_lt hG x (hl x hx)
    obtain ⟨⟨don, rec, o⟩, g2, e2, f2⟩ := bind_some f1
    obtain ⟨Pd, Pr, nd', nr, ld, lr, fk⟩ := intoL_place e2 hP hn
    have k2 := ((boT_intoL nx a).app (lt.mono k1) e2).1
    obtain ⟨nd, pl, prov, rf⟩ := halvesPL env.cod ihq jq ihv jv (h1 := rec) (h2 := don) (Nat.le_trans k1 k2) nr nd'
      (labsLt_iff.mpr fun x hx => labsLt_iff.mp lt x (lr x hx)) (labsLt_iff.mpr fun x hx => labsLt_iff.mp lt x (ld x hx))
      Pr Pd (fun h => absurd (fk nf).2 h) (fun h => absurd (fk nf).1 h) (fun _ => (fk nf).2) (fun _ => (fk nf).1) f2
    refine ⟨nd, pl, fun x hx h => ?_, fun hf' => ?_⟩
    · rcases prov x hx h with h' | h'
      · exact hl x (lr x h')
      · exact hl x (ld x h')
    · rcases rf hf' with h | h | h | h
      · exact absurd (fk nf).2 h
      · exact absurd (fk nf).1 h
      · exact Or.inr (by simp only [sixCount]; omega)
      · exact Or.inr (by simp only [sixCount]; omega)
  | Nomm.n2 p q info, sup, hs, hc => by
    simp only [shapeDeep, sixCold, Bool.and_eq_true] at hs hc
    have ihp := runPL_runLC env p sup hs.1 hc.1
    have ihq := runPL_runLC env q sup hs.2 hc.2
    have jp := runJO_runLC (S := S) (Map := Map) env p sup
    have jq := runJO_runLC (S := S) (Map := Map) env q sup
    have sp : sixCount p ≠ 0 → sixCount (Nomm.n2 p q info) ≠ 0 := fun h => by simp only [sixCount]; omega
    have sq : sixCount q ≠ 0 → sixCount (Nomm.n2 p q info) ≠ 0 := fun h => by simp only [sixCount]; omega
    intro goal region P g g' nex hcls hG e
    unfold runLC runLCG runLCX at e
    have path : ∀ (b : Bell) (key : Option Noun) (bNed : NeedOrd) (g0 : Gen Map), g.bo ≤ g0.bo →
        callPathL env (runLC env sup p) (runLC env sup q) p q b key bNed goal region g0 = some (nex, g') →
        PostPL P g.bo goal (Nomm.n2 p q info) nex.laz := by
      intro b key bNed g0 k0 f
      unfold callPathL at f
      obtain ⟨subNed, ga, ea, fa⟩ := bind_some f
      obtain ⟨cb, gb, eb, fb⟩ := bind_some fa
      have := bo_of (fb_needOrdAllocRegs _) ea; have := bo_of (fbT_callBlockL _ _ _ _) eb
      exact binSurePL env.cod ihp jp (by omega) sp (sureOrRun_hm ihq jq sq) fb
    rcases info with _ | ⟨b, key⟩
    · unfold callL at e
      obtain ⟨nx, g1, e1, f1⟩ := bind_some e
      obtain ⟨⟨out, pro⟩, g2, e2, f2⟩ := bind_some f1
      obtain ⟨rSub, g3, e3, f3⟩ := bind_some f2
      obtain ⟨rFol, g4, e4, f4⟩ := bind_some f3
      obtain ⟨o, g5, e5, f5⟩ := bind_some f4
      have := bo_of (fb_simpleNextL _) e1; have := bo_of (fb_kerf fun _ _ => trivial) e2
      have := bo_of FB.re' e3; have := bo_of FB.re' e4; have := bo_of (fbT_emit _) e5
      exact binSurePL env.cod ihp jp (by omega) sp (sureRun_hm ihq jq sq) f5
    · by_cases hdrop : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
      · obtain ⟨laz, th, rfl, hpb⟩ := hdrop
        simp only [callL, hpb, if_true] at e
        exact binSurePL env.cod ihp jp (Nat.le_refl _) sp (sureOrRun_hm ihq jq sq) e
      · obtain ⟨bNed, -, f⟩ := callL_direct (fun laz th h => by
          cases hx : (env.pure b && noneEquivalentL laz)
          · rfl
          · exact absurd ⟨laz, th, h, hx⟩ hdrop) e
        exact path _ _ _ g (Nat.le_refl _) f
  | Nomm.n11s _ _ _, sup, hs, hc => by intro goal region P g g' nex _ _ e; unfold runLC runLCG runLCX at e; cases e
  | Nomm.n11d _ _ _ _, sup, hs, hc => by intro goal region P g g' nex _ _ e; unfold runLC runLCG runLCX at e; cases e
  | Nomm.n12 _ _, sup, hs, hc => by intro goal region P g g' nex _ _ e; unfold runLC runLCG runLCX at e; cases e
  | Nomm.mean _ _ _ _ _, sup, hs, hc => by intro goal region P g g' nex _ _ e; unfold runLC runLCG runLCX at e; cases e

/-- **The run under `%done` has its labels apart** (`DirFragLabs`). -/
theorem nodup_done {env : CallEnv} {nm : Nomm} (hs : shapeDeep nm = true)
    (hc : sixCold env nm = true) {sup : Option Nomm} {region : List Nat} {g g' : Gen Map} {nex : NextL S}
    (h : runLC env sup nm (CGoalL.done : CGoalL S) region g = some (nex, g')) : (labsOf nex.laz).Nodup :=
  (runPL_runLC env nm sup hs hc CGoalL.done region (fun _ => ([], 0, 0)) g g' nex (fun h => by cases h) trivial h).nd

#check @runPL_runLC
#check @nodup_done
#check @postPL_of_goal
#check @simpleNextL_goal
#check @sureOrRun_hm

end Comp
end SkaModel
end Formalization
