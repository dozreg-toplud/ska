import lemmas.Ska.CompGenClassS
import lemmas.Ska.CompGenClassB
import lemmas.Ska.CompConsLSRun

/-!
# Flat results (track B24, 2026-12-09)

A run whose goal is flat (`Flat`: no fork, every bond a sure need; `%done` and `%pick` count as flat)
returns a flat need for `[0 a]` (`a ≥ 1`, `+from` of a flat need), `[1 k]` (the bunt), the cons (the
halves of `+split` are flat, `+past` parks a flat need as one more flat bond, `+copy` of flat needs is
flat), and `[7 p q]` of such parts (`FlatAt`, `flatAt_n0`, `flatAt_n1`, `flatAt_cons`, `flatAt_n7`).
What a call chain `p` of `[7 p q]` asks of `q`'s results (`nextG7_tailAnn` at flat goals): the
flat-results clause of `Glue.FlatK` (`Glue/DirFrag.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The goals a flat result is asked at**: `%next` at a flat need, `%done`, `%pick`. -/
def FlatGoal : CGoalL S → Prop
  | CGoalL.next L _ => Flat L
  | _ => True

variable (S Map) in
/-- **A nomm whose runs return a flat need at every flat goal** (track B24). -/
def FlatAt (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {goal : CGoalL S} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    FlatGoal goal → runLC env sup nm goal region g0 = some (nex, g1) → Flat nex.laz

theorem flatGoal_toL (goal : CGoal S) : FlatGoal goal.toL := by
  cases goal with
  | next s th => exact flat_ofSure s
  | done => trivial
  | pick z o => trivial

/-- `+past` parks a flat need as a flat need: `[bunt ~ [[o sure] bond]]`. -/
theorem flat_park {laz : Lazy S} (o : Nat) (h : Flat laz) :
    Flat (mk Sure.bunt [] ((o, mk laz.sure laz.fork []) :: laz.bond)) := by
  refine flat_mk fun e he => ?_
  rcases List.mem_cons.mp he with rfl | he
  · simp only [h.1]; rfl
  · exact h.2 e he

/-- **`+past` of a flat need is flat.** -/
theorem flat_pastL {cod : Bell → Option Bool} {nex nex' : NextL S} {nom : Nomm} {region : List Nat}
    {g g' : Gen Map} (hf : Flat nex.laz) (h : pastL cod nex nom region g = some (nex', g')) : Flat nex'.laz := by
  unfold pastL at h
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hf
  · cases eh : hinted cod nom with
    | none => simp [eh] at h
    | some b =>
      cases b with
      | false =>
        simp only [eh, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hf
      | true =>
        simp only [eh] at h
        obtain ⟨o, g1, -, h⟩ := bind_some h
        obtain ⟨u, g2, -, h⟩ := bind_some h
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact flat_park o hf

/-- The merge keeps flat bonds flat. -/
theorem MergeBs.flat {idx : Map (Nat × Lazy S)} {b r : List (Nat × Lazy S)} {g g' : Gen Map}
    (h : MergeBs idx b r g g') (hb : FlatB b) : FlatB r := by
  induction h with
  | nil => exact flatB_nil
  | keep _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hb _ List.mem_cons_self
    · exact ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he')) e he
  | merge _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he')) e he

/-- **`+copy` of two flat needs is flat.** -/
theorem flat_copyL {first : NextL S} {second : Lazy S} (hf1 : Flat first.laz) (hf2 : Flat second)
    {g g' : Gen Map} {nex : NextL S} (h : copyL first second g = some (nex, g')) : Flat nex.laz := by
  obtain ⟨n, g3, r, -, hM, rfl⟩ := copyL_flat' hf1 hf2 h
  refine flat_mk fun e he => ?_
  rcases List.mem_append.mp he with he | he
  · exact hM.flat hf1.2 e he
  · exact hf2.2 e (List.mem_filter.mp he).1

/-- The halves of the bonds' split are flat. -/
theorem SplitBs.flat {b bh bt : List (Nat × Lazy S)} {g g' : Gen Map} (h : SplitBs b bh bt g g') :
    FlatB bh ∧ FlatB bt := by
  induction h with
  | nil => exact ⟨flatB_nil, flatB_nil⟩
  | cons _ _ ih =>
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact ih.1 e he
    · rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact ih.2 e he

/-- **The halves of `+split` of a flat need are flat.** -/
theorem flat_splitL {L : Lazy S} (hL : Flat L) {th : Jmp} {g0 g' : Gen Map} {hed tel : Lazy S} {o : Nat}
    (h : splitL ⟨L, th⟩ g0 = some ((hed, tel, o), g')) : Flat hed ∧ Flat tel := by
  obtain ⟨sh, st, gS, bh, bt, -, hb, rfl, rfl⟩ := splitL_flat hL h
  have F := hb.flat
  exact ⟨flat_mk fun e he => F.1 e (List.mem_filter.mp he).1, flat_mk fun e he => F.2 e (List.mem_filter.mp he).1⟩

/-- `+simple-next` at a flat goal gives a flat need. -/
theorem flat_simpleNextL {goal : CGoalL S} (hg : FlatGoal goal) {g g' : Gen Map} {nex : NextL S}
    (h : simpleNextL goal g = some (nex, g')) : Flat nex.laz := by
  cases goal with
  | next L th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hg
  | done =>
    simp only [simpleNextL] at h
    obtain ⟨r, g1, -, h⟩ := bind_some h
    obtain ⟨o, g2, -, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact flat_ofSure _
  | pick z o =>
    simp only [simpleNextL] at h
    obtain ⟨r, g1, -, h⟩ := bind_some h
    obtain ⟨o', g2, -, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact flat_ofSure _

/-- **`[0 a]`, `a ≥ 1`, returns a flat need at a flat goal** (`+from` of a flat need). -/
theorem flatAt_n0 (env : CallEnv) {a : Nat} (ha : 1 ≤ a) : FlatAt S Map env (Nomm.n0 a) := by
  intro sup goal region g0 g1 nex hg h
  have e : a ≠ 0 := by omega
  simp only [runLC, runLCG, runLCX, e, if_false] at h
  obtain ⟨nx, g2, h1, h⟩ := bind_some h
  have F := flat_simpleNextL hg h1
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact F
  · cases hl : fromL a nx.laz with
    | none => simp only [hl] at h; cases h
    | some laz =>
      simp only [hl, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact (fromL_flat F hl).1

/-- **`[1 k]` returns the bunt.** -/
theorem flatAt_n1 (env : CallEnv) (k : Noun) : FlatAt S Map env (Nomm.n1 k) := by
  intro sup goal region g0 g1 nex hg h
  cases goal with
  | done =>
    simp only [runLC, runLCG, runLCX] at h
    obtain ⟨r, g2, -, h⟩ := bind_some h
    obtain ⟨o, g3, -, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact flat_ofSure _
  | next L th =>
    simp only [runLC, runLCG, runLCX] at h
    obtain ⟨o, g2, -, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact flat_ofSure _
  | pick z o =>
    simp only [runLC, runLCG, runLCX] at h
    split at h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact flat_ofSure _
    · split at h
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact flat_ofSure _
      · simp only [bombL] at h
        obtain ⟨o', g2, -, h⟩ := bind_some h
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact flat_ofSure _

/-- **`[7 p q]` of parts with flat results.** -/
theorem flatAt_n7 {env : CallEnv} {p q : Nomm} (hp : FlatAt S Map env p) (hq : FlatAt S Map env q) :
    FlatAt S Map env (Nomm.n7 p q) := by
  intro sup goal region g0 g2 nex hg h
  rw [runLC_n7] at h
  obtain ⟨nx, g1, h1, h2⟩ := bind_some h
  exact hp (goal := nx.goal) (hq hg h1) h2

/-- **The cons of parts with flat results, at a flat `%next` goal**: the halves flat (`flat_splitL`),
`+past` keeps them flat, `+copy` of flat needs. -/
theorem flatAt_cons_next {env : CallEnv} {p q : Nomm} (hp : FlatAt S Map env p) (hq : FlatAt S Map env q)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hL : Flat L) (h : runLC env sup (Nomm.cons p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    Flat nex.laz := by
  obtain ⟨hed, tel, o, gS, gH, g2, g3, nh, nq, np, hs, hph, h3, h4, hcp⟩ := runLC_consG_apart env sup h
  obtain ⟨fh, ft⟩ := flat_splitL hL hs
  have fnh : Flat nh.laz := flat_pastL (nex := ⟨hed, jmp0 o⟩) fh hph
  unfold runPast at h3
  obtain ⟨nq0, g2', h3a, h3b⟩ := bind_some h3
  exact flat_copyL (hp (goal := CGoalL.next nh.laz nq.th) fnh h4)
    (flat_pastL (hq (goal := CGoalL.next tel nh.th) ft h3a) h3b) hcp

/-- **The cons of parts with flat results** (`%done` through `runLC_cons_done`, `%pick` at the bunt). -/
theorem flatAt_cons {env : CallEnv} {p q : Nomm} (hp : FlatAt S Map env p) (hq : FlatAt S Map env q) :
    FlatAt S Map env (Nomm.cons p q) := by
  intro sup goal region g0 g1 nex hg h
  cases goal with
  | next L th => exact flatAt_cons_next hp hq hg h
  | done =>
    rw [runLC_done_next env sup (Or.inl ⟨p, q, rfl⟩) region g0] at h
    exact flatAt_cons_next hp hq (flat_ofSure _) h
  | pick z o =>
    have e : (runLC env sup (Nomm.cons p q) (CGoalL.pick z o) region : CM Map (NextL S)) = (do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        let nex2 ← runLC env sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
        let nex2 ← pastL env.cod nex2 p region
        let nex1 ← runLC env sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
        copyL nex1 nex2.laz) := rfl
    rw [e] at h
    obtain ⟨o', g2, -, h⟩ := bind_some h
    obtain ⟨nq0, g3, h3, h⟩ := bind_some h
    obtain ⟨nq, g4, h4, h⟩ := bind_some h
    obtain ⟨np, g5, h5, hcp⟩ := bind_some h
    exact flat_copyL (hp (goal := CGoalL.next (ofSure Sure.bunt) nq.th) (flat_ofSure _) h5)
      (flat_pastL (hq (goal := CGoalL.next (ofSure Sure.bunt) (jmp0 o')) (flat_ofSure _) h3) h4) hcp

#check @FlatAt
#check @flatGoal_toL
#check @flat_park
#check @flat_pastL
#check @MergeBs.flat
#check @flat_copyL
#check @SplitBs.flat
#check @flat_splitL
#check @flat_simpleNextL
#check @flatAt_n0
#check @flatAt_n1
#check @flatAt_n7
#check @flatAt_cons_next
#check @flatAt_cons

end Comp
end SkaModel
end Formalization
