import lemmas.Ska.DFEnd
import lemmas.Ska.RunFamProd

/-! # `DFBare`: the stack facts of `%done` goals (track DF3)

Two clauses of the family `DFGS` (`Ska/DFEndRun.lean`) that the run facts `SimpleRun`, `TailRun.soft0` and
`JoinKid.done` were premises for:

* `bare`: an element whose goal is `%done` has no rider (riders are put on `%next` and `%pick` goals only);
* `soft0`: a stack with no target has no soft entry (a soft entry is made by `tailBondS`, whose result is a `%next`
  goal; the run's goal then has a target until the run ends, a sub-run keeps the caller's targets, and a `%6` at a
  goal with no register keeps the goal's).

Both are kept by every step whose new top elements have a target (`DFBare.tops`: every block-emitting field), by a
step that keeps the goals and the soft map (`DFBare.same`), and meet the seven laws (`gFam_DFBare`, `gBlind_DFBare`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The stack facts of `%done` goals** (track DF3): a `%done` element has no rider; a stack with no target has no
soft entry. -/
structure DFBare {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  bare : ∀ e ∈ Gs, e.1 = CGoalL.done → e.2.1 = []
  soft0 : (∀ e ∈ Gs, gTgts e.1 = []) → ∀ p c, HoonMap.get s.soft p = some c → False

theorem gTgts_goal (x : NextL S) : gTgts x.goal = [x.th.there] := rfl

/-- **New top elements with a target** (in place of the old top, at any state): none of them is `%done`, and the
stack has a target. -/
theorem DFBare.tops {Γ : Type} {E : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : DFBare (E :: Gs) s)
    (e0 : GEl S Γ) (New : List (GEl S Γ)) (hn : ∀ e ∈ e0 :: New, gTgts e.1 ≠ []) (s' : GenSf Map) :
    DFBare (e0 :: New ++ Gs) s' where
  bare e he hd := by
    rcases List.mem_append.mp (show e ∈ (e0 :: New) ++ Gs from he) with he | he
    · exact absurd (by rw [hd]; rfl) (hn e he)
    · exact h.bare e (List.mem_cons_of_mem _ he) hd
  soft0 ht := absurd (ht e0 (List.mem_cons_self ..)) (hn e0 (List.mem_cons_self ..))

/-- **One new top with a target.** -/
theorem DFBare.top1 {Γ : Type} {E : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : DFBare (E :: Gs) s)
    (e0 : GEl S Γ) (hn : gTgts e0.1 ≠ []) (s' : GenSf Map) : DFBare (e0 :: Gs) s' :=
  h.tops e0 [] (fun e he => by rw [List.mem_singleton.mp he]; exact hn) s'

/-- **The goals kept or bared, the soft map within the old one**: every `%done` element of the new stack has no
rider, a new stack with no target comes from one with no target, and every soft entry is an old one. -/
theorem DFBare.same {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s s' : GenSf Map} (h : DFBare Gs s)
    (hb : ∀ e ∈ Gs', e.1 = CGoalL.done → e.2.1 = [])
    (ht : (∀ e ∈ Gs', gTgts e.1 = []) → ∀ e ∈ Gs, gTgts e.1 = [])
    (hs : ∀ p c, HoonMap.get s'.soft p = some c → ∃ c0, HoonMap.get s.soft p = some c0) : DFBare Gs' s' where
  bare := hb
  soft0 ht' p c hc := by
    obtain ⟨c0, hc0⟩ := hs p c hc
    exact h.soft0 (ht ht') p c0 hc0

/-- **The top's riders and ghost replaced at the same goal**, the soft map within the old one: at `%done` the old top
has no rider, so `hR` is asked only at the other goals. -/
theorem DFBare.riders {Γ : Type} {G : CGoalL S} {R R' : List (Lazy S)} {γ γ' : Γ} {Gs : List (GEl S Γ)}
    {s s' : GenSf Map} (h : DFBare ((G, R, γ) :: Gs) s) (hR : G = CGoalL.done → R' = [])
    (hs : ∀ p c, HoonMap.get s'.soft p = some c → ∃ c0, HoonMap.get s.soft p = some c0) :
    DFBare ((G, R', γ') :: Gs) s' :=
  h.same (fun e he hd => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hR hd
      · exact h.bare e (List.mem_cons_of_mem _ he) hd)
    (fun ht e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ht (G, R', γ') (List.mem_cons_self ..)
      · exact ht e (List.mem_cons_of_mem _ he)) hs

/-- **`DFBare` does not read the top's ghost.** -/
theorem gBlind_DFBare {Γ : Type} : GBlind (S := S) (Γ := Γ) (DFBare (Map := Map)) :=
  fun {g R γ γ' Gs} s h => h.riders (h.bare _ (List.mem_cons_self ..)) fun p c hc => ⟨c, hc⟩

/-- **`DFBare` meets the seven laws** (`GFam`): `perm` keeps the members; `swap` and `shelve` are at a `%next` top;
`dup0` and `enter` push an element with no rider and the top's targets (or none), `leave` drops one. -/
theorem gFam_DFBare {Γ : Type} : GFam (S := S) (Γ := Γ) (DFBare (Map := Map)) where
  perm {Gs Gs'} s hp i := i.same (fun e he hd => i.bare e (hp.mem_iff.mpr he) hd)
    (fun ht e he => ht e (hp.mem_iff.mp he)) fun p c hc => ⟨c, hc⟩
  swap {a b th R γ Gs} s i := i.top1 _ (by simp [gTgts]) s
  shelve {a th R γ Gs} s i := i.top1 _ (by simp [gTgts]) s
  dup0 {G R γ Gs} s hG i := i.same (fun e he hd => by
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact i.bare e he hd)
    (fun ht e he => ht e (List.mem_cons_of_mem _ he)) fun p c hc => ⟨c, hc⟩
  enter {g R γ0 Gs} s i := ⟨γ0, i.same (fun e he hd => by
      rcases List.mem_cons.mp he with rfl | he
      · exact i.bare _ (List.mem_cons_self ..) hd
      · rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact i.bare e (List.mem_cons_of_mem _ he) hd)
    (fun ht e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ht _ (List.mem_cons_self ..)
      · exact ht e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) fun p c hc => ⟨c, hc⟩⟩
  leave {x R γ γ0 Gs} s i := i.same (fun e he hd => by
      rcases List.mem_cons.mp he with rfl | he
      · exact i.bare (x, R, γ) (List.mem_cons_self ..) hd
      · exact i.bare e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) hd)
    (fun ht e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ht (x, R, γ0) (List.mem_cons_self ..)
      · rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact ht e (List.mem_cons_of_mem _ he)) fun p c hc => ⟨c, hc⟩
  reset {g R γ Gs} s i := ⟨γ, i⟩

/-- **`DFBare` at the start of the top run**: no soft entry, the goal `%done` with no rider. -/
theorem dfBare_gen0 {Γ : Type} (γ : Γ) :
    DFBare (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  bare e he _ := by rw [List.mem_singleton.mp he]
  soft0 _ p c hc := by simp [GenSf.ofGen, HoonMap.get_empty] at hc

/-- **The soft entries' structural facts at some label, at a stack with `DFBare`** (track DF3): at a target of the
stack (`DFSt.sese`), and a stack with no target has no soft entry. -/
theorem softSese_of_bare {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DFSt Gs s) (B : DFBare Gs s) :
    ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c := fun p c hc => by
  by_cases hne : ∃ e ∈ Gs, ∃ t, t ∈ gTgts e.1
  · obtain ⟨e, he, t, ht⟩ := hne
    exact ⟨t, D.sese e he t ht p c hc⟩
  · exact (B.soft0 (fun e he => List.eq_nil_iff_forall_not_mem.mpr fun t ht => hne ⟨e, he, t, ht⟩) p c hc).elim

#check @DFBare
#check @gTgts_goal
#check @DFBare.tops
#check @DFBare.top1
#check @DFBare.same
#check @DFBare.riders
#check @gBlind_DFBare
#check @gFam_DFBare
#check @dfBare_gen0
#check @softSese_of_bare
#print axioms gFam_DFBare

end Raw
end SkaModel
end Formalization
