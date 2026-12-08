import lemmas.Ska.BodyKeepStep
import lemmas.Ska.DownParVSoftStep
import lemmas.Ska.TieKeepFork
import lemmas.Ska.UnaryRun
import lemmas.Ska.CompGenJump

/-!
# The body frame over a whole run (track U8)

`BodyKeepAt` (`Ska/DownParVRunAt.lean`) asks, of every run, `BodyKeep` off its goal's entries.  Its step frame is
U7's (`Ska/BodyKeepStep.lean`): every step keeps every old body up to ops in front but `+fork`, which does so off
the entries of the tree it forks.  Here the frame is closed under the run by the calculus (`kurs_run`) at a family
`BodyFam g0 E` with the run's start `g0` as a parameter: the labels below `bo` (`LabLt`), `bo` above `g0`'s,
`BodyKeep E g0`, and every entry of every tree of the stack is in `E` or a label made since `g0` (`BFOk`).  So at a
fork, whose tree's entries are `BFOk`, an old label off `E` is no entry of the forked tree and keeps its body.

The family is NOT a product beside `DI`: `BodyKeepAt`'s start has `RG` and `RunPre`, not `DI`, and `DI`'s `+sect`
half asks `BodyKeepAt` itself (`diSectCond_at`).  It is self-contained: `LabLt` is kept by every step (`FreshNJ`
of the neutral class `NC`, `TKS` / `forkL_tie` / `forkSureO_tie` of the others), so the bundle is at `Hr = False`
(no history) and `+sect`'s field is `bk_sect`.

* `BodyFam`, `BodyFam.step` (a step that keeps the old bodies off labels the family allows), `BodyFam.sub`,
  `gFam_bodyFam` (its laws, from `sub` alone: `gFam_ofSub`).
* The fields: the neutral steps by `bodyKeep_ofSim NC.fnj NC.sim` (`BodyFam.nc`, `bodyFam_keepNC`) and the label
  lemmas of the trees at `Q := BFOk g0 E` (`lab_splitL`, `lab_intoL`, `lab_copyL`, `copyAll_lab`, `pastL_lab`,
  `pastIfL_lab`, `lazyBound_lab`, `simpleNextL_ent`, `runLC_leafEnt`, `leap_lab`, `pastFork_lab`); `+forl`
  (`forl_apply`); `+fork-sure` (`forkSureO_keep`, `forkSureO_tie`); `+sect` (`bk_sect`, `TKS.sect'`, `sect_out`);
  the join of two hops.  The rest was U8's ONE premise `BodyStepOpen`; track U9 proved its fields and removed it:
  `+fork`'s branch trees' entries fresh (`forkL_fresh`), the bonds' trees (`softBond_ent`, `meanBondS_ent`), the soft
  steps' frame (`BKOn`, the class over a `Gen` part, with `bks_*` for `+kern`, `+lazy-shut`, `+kerf`, `+mede`,
  `+collapse-lazy-atom`, `+soft-bond`, `%mean`'s prologue bond), the call blocks of `mono` `&` (`bks_monoBlocks`).
* **`kuStepsGS_bodyFam`**, **`bodyKeep_runLCS2`**, **`bodyKeep_runKH`**: every `runLCS2` / `runKH` run from a state
  whose labels are below `bo`, at a tree with `LabUniq` and its registers distinct and below `re` (the calculus' pre:
  `LG`, `GXD`), keeps every old body off the tree's entries.  Track U9: `bodyKeepAt_runLCS2`, `bodyKeepAt_runKH`
  (`BodyKeepAt`), from no premise.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The family -/

/-- **A label a run from `g0` may fork at**: an entry of its goal (`E`) or a label it made. -/
def BFOk (g0 : Comp.Gen Map) (E : Nat → Prop) (y : Nat) : Prop := E y ∨ g0.bo ≤ y

/-- **The body frame since the run's start `g0`, over a goal stack** (track U8): the labels below `bo`, `bo` above
`g0`'s, every block of `g0` at a label off `E` kept up to ops in front, and every entry of every tree of the stack
`BFOk`. -/
structure BodyFam (g0 : Comp.Gen Map) (E : Nat → Prop) {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  lab : LabLt s.g
  bo : g0.bo ≤ s.g.bo
  keep : BodyKeep E g0 s.g
  ent : ∀ e ∈ Gs, ∀ p ∈ elEnt e, BFOk g0 E p.1

section Fam
variable {g0 : Comp.Gen Map} {E : Nat → Prop} {Γ : Type}

/-- **`BodyFam` after a step** that keeps the labels below `bo`, takes `bo` up and keeps every old body off labels
`E'` the family allows (`BFOk`), at a stack whose entries are `BFOk` or made by the step. -/
theorem BodyFam.step {Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s s' : GenSf Map}
    (h : BodyFam g0 E Gs s) {E' : Nat → Prop} (hl : LabLt s'.g) (hbo : s.g.bo ≤ s'.g.bo) (hk : BodyKeep E' s.g s'.g)
    (hE : ∀ y, E' y → BFOk g0 E y) (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', BFOk g0 E p.1 ∨ s.g.bo ≤ p.1) :
    BodyFam g0 E Gs' s' where
  lab := hl
  bo := Nat.le_trans h.bo hbo
  keep o b ho hEo hb := by
    obtain ⟨b1, p1, e1, q1⟩ := h.keep o b ho hEo hb
    obtain ⟨b2, p2, e2, q2⟩ := hk o b1 (Nat.lt_of_lt_of_le ho h.bo)
      (fun h' => (hE o h').elim hEo fun c => absurd ho (Nat.not_lt.mpr c)) e1
    exact ⟨b2, p2 ++ p1, e2, by rw [q2, q1, List.append_assoc]⟩
  ent e' he' p hp := (hs e' he' p hp).elim id fun c => Or.inr (Nat.le_trans h.bo c)

/-- `BodyFam` at a stack whose entries are entries of `Gs`. -/
theorem BodyFam.sub {Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : BodyFam g0 E Gs s)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', ∃ e ∈ Gs, p ∈ elEnt e) : BodyFam g0 E Gs' s :=
  ⟨h.lab, h.bo, h.keep, fun e' he' p hp => let ⟨e, he, hp'⟩ := hs e' he' p hp; h.ent e he p hp'⟩

/-- `BodyFam` reads only the state's `Gen`. -/
theorem BodyFam.ofG {Gs : List (GEl S Γ)} {s s' : GenSf Map} (h : BodyFam g0 E Gs s) (hg : s'.g = s.g) :
    BodyFam g0 E Gs s' := ⟨hg ▸ h.lab, hg ▸ h.bo, hg ▸ h.keep, h.ent⟩

/-- The top element's entries are `BFOk`. -/
theorem BodyFam.top {e : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : BodyFam g0 E (e :: Gs) s) :
    ∀ p ∈ elEnt e, BFOk g0 E p.1 := h.ent e (List.mem_cons_self ..)

/-- The label fact for a step that replaces the top element. -/
theorem BodyFam.topEnt {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {lo : Nat}
    (h : BodyFam g0 E (e :: Gs) s) (ht : ∀ p ∈ elEnt e', BFOk g0 E p.1 ∨ lo ≤ p.1) :
    ∀ e2 ∈ e' :: Gs, ∀ p ∈ elEnt e2, BFOk g0 E p.1 ∨ lo ≤ p.1 := fun e2 he2 p hp => by
  rcases List.mem_cons.mp he2 with rfl | he2
  · exact ht p hp
  · exact Or.inl (h.ent e2 (List.mem_cons_of_mem _ he2) p hp)

end Fam

/-- **The laws of a family that reads the stack's entries as a set** (track U8): from `sub` alone (`SoftSt`'s
`gFam_softSt` and `BodyFam`'s are instances). -/
theorem gFam_ofSub {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop}
    (hs : ∀ {Gs Gs' : List (GEl S Γ)} {s : GenSf Map}, I Gs s → (∀ e' ∈ Gs', ∀ p ∈ elEnt e', ∃ e ∈ Gs, p ∈ elEnt e) →
      I Gs' s) : GFam (S := S) I where
  perm s hp h := hs h fun e' he' p hpe => ⟨e', hp.symm.subset he', hpe⟩
  swap s h := hs h (elEnt_top fun p hp => by
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hp ⊢
    rcases hp with hp | hp | hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hp))
  shelve s h := hs h (elEnt_top fun p hp => by
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append, ofSure, entries, bondEntries, forkEntries,
      List.append_nil, List.not_mem_nil, false_or] at hp ⊢
    exact hp)
  dup0 {G R γ Gs} s hG h := hs h fun e' he' p hp => by
    rcases List.mem_cons.mp he' with rfl | he'
    · cases G with
      | next laz th => exact absurd rfl (hG laz th)
      | pick _ _ => simp [elEnt, gEnt] at hp
      | done => simp [elEnt, gEnt] at hp
    · exact ⟨e', he', hp⟩
  enter {g R γ0 Gs} s h := ⟨γ0, hs h fun e' he' p hp => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · simp [elEnt, gEnt] at hp
    · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩⟩
  leave {x R γ γ0 Gs} s h := hs h fun e' he' p hp => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hp⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

theorem gFam_bodyFam {Γ : Type} (g0 : Comp.Gen Map) (E : Nat → Prop) : GFam (S := S) (Γ := Γ) (BodyFam g0 E) :=
  gFam_ofSub fun h hs => h.sub hs

/-! ## The neutral steps -/

section Steps
variable {g0 : Comp.Gen Map} {E : Nat → Prop} {Γ : Type}

/-- **`BodyFam` after a lifted step of the neutral class** (`NC`: `FreshNJ` and `SimM`, `bodyKeep_ofSim`). -/
theorem BodyFam.nc {α : Type} {m : CM Map α} (hm : NC m) {Gs Gs' : List (GEl S Γ)} {s s' : GenSf Map} {x : α}
    (e : liftS m s = some (x, s')) (h : BodyFam g0 E Gs s)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', BFOk g0 E p.1 ∨ s.g.bo ≤ p.1) : BodyFam g0 E Gs' s' := by
  obtain ⟨e1, -⟩ := liftS_run e
  obtain ⟨hbo, hk⟩ := bodyKeep_ofSim hm.fnj hm.sim (fun _ => False) s.g x s'.g h.lab e1
  exact h.step (hm.fnj s.g x s'.g h.lab e1).2.1 hbo hk (fun _ c => c.elim) hs

/-- **The half of a field at a lifted neutral step**, in `KeepI` form: the label fact of the step (`hl`). -/
theorem bodyFam_keepNC {α : Type} {m : CM Map α} (hm : NC m) {Gs : List (GEl S Γ)} {F : α → List (GEl S Γ)}
    {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    (hl : ∀ s x s', P s → liftS m s = some (x, s') → BodyFam g0 E Gs s →
      ∀ e' ∈ F x, ∀ p ∈ elEnt e', BFOk g0 E p.1 ∨ s.g.bo ≤ p.1) :
    KeepI GenSf.g (BodyFam g0 E Gs) P ri (liftS m) D X (fun x => BodyFam g0 E (F x)) :=
  fun s x s' p e i _ => i.nc hm e (hl s x s' p e i)

/-- The top tree of a goal's result: its entries `BFOk` or new. -/
theorem nexEnt_bf {x : NextL S} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} {lo : Nat} (h : BodyFam g0 E ((G, R, γ) :: Gs) s)
    (hx : ∀ q ∈ entries x.laz, BFOk g0 E q.1 ∨ lo ≤ q.1) :
    ∀ p ∈ elEnt ((x.goal, R, γ) : GEl S Γ), BFOk g0 E p.1 ∨ lo ≤ p.1 := fun p hp => by
  simp only [elEnt, gEnt, NextL.goal, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hx p hp
  · exact Or.inl (h.top p (List.mem_append_right _ hp))

/-- **`copyAll`'s tree**: the entries of the goal's tree and of the riders copied in (`lab_copyL` in turn). -/
theorem copyAll_lab {Q : Nat → Prop} : ∀ (bys : List (Lazy S)) (nex : NextL S) (g : Comp.Gen Map) (x : NextL S)
    (g' : Comp.Gen Map), (copyAll nex bys : CM Map (NextL S)) g = some (x, g') → LabUniq nex.laz →
    (∀ b ∈ bys, LabUniq b) → (∀ e ∈ entries nex.laz, Q e.1) → (∀ b ∈ bys, ∀ e ∈ entries b, Q e.1) →
    ∀ e ∈ entries x.laz, Q e.1
  | [], nex, g, x, g', e, hu, hb, hq, hr => by
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hq
  | b :: rest, nex, g, x, g', e, hu, hb, hq, hr => by
    simp only [copyAll] at e
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e
    have L := lab_copyL (Q := Q) e1 hu (hb b (List.mem_cons_self ..)) hq (hr b (List.mem_cons_self ..))
    exact copyAll_lab rest nex1 g1 x g' e2 L.1 (fun b' h => hb b' (List.mem_cons_of_mem _ h)) L.2
      fun b' h => hr b' (List.mem_cons_of_mem _ h)

/-- **`+sect`'s tree**: the two hops it emits (at `bo` and `bo + 1`) and the two branch trees. -/
theorem sect_out [HoonMapKeys Map] {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {g g' : Comp.Gen Map} {x : Lazy S × Nat × Nat}
    (e : (sect nex0 nex1 o0 o1 rb cb cw : CM Map (Lazy S × Nat × Nat)) g = some (x, g')) :
    x = (mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [], g.bo, g.bo + 1) := by
  unfold sect at e
  split at e
  · cases e
  obtain ⟨a0, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := emit_lab e1
  obtain ⟨a1, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := emit_lab e2
  obtain ⟨u, g3, -, e⟩ := bind_some e
  obtain ⟨u, g4, -, e⟩ := bind_some e
  obtain ⟨gg, g5, -, e⟩ := bind_some e
  have fin : ∀ g6 : Comp.Gen Map, ((if nex0.th.args ≠ [] then fun _ => Option.none else
      if nex1.th.args ≠ [] then fun _ => Option.none else
      pure (mk Sure.bunt [((g.bo, nex0.laz), ((g.emitted ⟨[], [], Termin.hop nex0.th⟩).bo, nex1.laz))] [], g.bo,
        (g.emitted ⟨[], [], Termin.hop nex0.th⟩).bo)) : CM Map (Lazy S × Nat × Nat)) g6 = some (x, g') →
      x = (mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [], g.bo, g.bo + 1) := fun g6 e => by
    split at e
    · cases e
    split at e
    · cases e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rfl
  dsimp only at e
  split at e
  · exact fin _ e
  · obtain ⟨u, g6, -, e⟩ := bind_some e
    exact fin _ e

/-- **`+forl` puts three blocks at fresh labels**: the labels below `bo`, every old block kept. -/
theorem forl_bf {r o : Nat} {g g' : Comp.Gen Map} {x : Nat × Nat} (L : LabLt g)
    (e : (Comp.forl r o : CM Map (Nat × Nat)) g = some (x, g')) : LabLt g' ∧ g.bo ≤ g'.bo ∧ BodyKeep E g g' := by
  rw [forl_apply] at e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hk : ∀ k, k < g.bo → HoonMap.get (if g.drop then g.blocks else
      HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo ⟨[r], [], Termin.hop (jmp0 o)⟩) (g.bo + 1)
        ⟨[], [Pole.imm (A 0) g.re], Termin.hop ⟨[some g.re], g.bo⟩⟩) (g.bo + 2)
        ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.hop ⟨[some (g.re + 1)], g.bo⟩⟩) k = HoonMap.get g.blocks k :=
    fun k hk => by
      split
      · rfl
      · simp [HoonMap.get_put, show k ≠ g.bo by omega, show k ≠ g.bo + 1 by omega, show k ≠ g.bo + 2 by omega]
  refine ⟨fun k b hb => ?_, by dsimp only; omega, fun k b hk' _ hb => ⟨b, [], by dsimp only; rw [hk k hk']; exact hb, rfl⟩⟩
  dsimp only at hb ⊢
  split at hb
  · have := L k b hb; omega
  · simp only [HoonMap.get_put] at hb
    split at hb
    · omega
    split at hb
    · omega
    split at hb
    · omega
    have := L k b hb; omega

end Steps

/-! ## The steps left open -/

/-- **A step's body frame** over a state with a `Gen` part `π` (track U9, as `QuietOn`; U8's `BKS` is it at the soft
run's state): from a state whose labels are below `bo`, they stay below it, `bo` goes up, and every old body is kept
up to ops in front. -/
def BKOn {σ α : Type} (π : σ → Comp.Gen Map) (m : StateT σ Option α) : Prop :=
  ∀ s x s', LabLt (π s) → m s = some (x, s') → LabLt (π s') ∧ (π s).bo ≤ (π s').bo ∧
    BodyKeep (fun _ => False) (π s) (π s')

/-- **A soft step's body frame** (track U8; track U9: `BKOn` at the soft run's state). -/
abbrev BKS {α : Type} (m : CMS Map α) : Prop := BKOn (fun s : GenSf Map => s.g) m

namespace BKOn
variable {σ : Type} {π : σ → Comp.Gen Map}

theorem pure' {α : Type} (a : α) : BKOn π (pure a : StateT σ Option α) := fun s x s' L e => by
  cases e; exact ⟨L, Nat.le_refl _, BodyKeep.refl _ _⟩

theorem bind' {α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} (hm : BKOn π m)
    (hf : ∀ a, BKOn π (f a)) : BKOn π (m >>= f) := fun s x s' L e => by
  obtain ⟨a, s1, e1, e2⟩ := sbind_some e
  obtain ⟨L1, b1, k1⟩ := hm s a s1 L e1
  obtain ⟨L2, b2, k2⟩ := hf a s1 x s' L1 e2
  exact ⟨L2, Nat.le_trans b1 b2, k1.trans k2 b1⟩

theorem fail {α : Type} : BKOn π (fun _ => Option.none : StateT σ Option α) := fun _ _ _ _ e => by cases e

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : BKOn π a) (hb : BKOn π b) :
    BKOn π (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A step that leaves the `Gen` part as it is. -/
theorem same {α : Type} {m : StateT σ Option α} (h : ∀ s x s', m s = some (x, s') → π s' = π s) : BKOn π m :=
  fun s x s' L e => by rw [h s x s' e]; exact ⟨L, Nat.le_refl _, BodyKeep.refl _ _⟩

theorem get' : BKOn π (get : StateT σ Option σ) :=
  same fun s x s' e => by
    have h : (get : StateT σ Option σ) s = some (s, s) := rfl
    rw [h] at e; cases e; rfl

end BKOn

/-- **A step that reads no body** at the `Gen` (`FreshNJ` keeps the labels below `bo`, `bodyKeep_ofSim` every old
body). -/
theorem bkon_ofSim {α : Type} {m : CM Map α} (hf : FreshNJ m) (hs : SimM m) : BKOn (fun g : Comp.Gen Map => g) m :=
  fun g x g' L e => ⟨(hf g x g' L e).2.1, (hf g x g' L e).1, (bodyKeep_ofSim hf hs _ g x g' L e).2⟩

/-- A neutral step (`NC`) at the `Gen`. -/
theorem bkon_ofNC {α : Type} {m : CM Map α} (h : NC m) : BKOn (fun g : Comp.Gen Map => g) m := bkon_ofSim h.fnj h.sim

/-- **An emit** (any block): the new block at `bo`. -/
theorem bkon_emit (b : Blob) : BKOn (fun g : Comp.Gen Map => g) (emit (Map := Map) b) := fun g x g' L e => by
  have k := BK.emit' (E := fun _ => False) b g x g' e
  obtain ⟨-, rfl⟩ := emit_lab e
  exact ⟨labLt_emitted b L, k.1, k.2⟩

/-- A lifted step: its frame at the `Gen`. -/
theorem BKOn.liftS {α : Type} {m : CM Map α} (h : BKOn (fun g : Comp.Gen Map => g) m) : BKS (liftS (Map := Map) m) :=
  fun s x s' L e => h s.g x s'.g L (liftS_run e).1

/-- **A lifted neutral step** (`NC`). -/
theorem bks_liftS {α : Type} {m : CM Map α} (h : NC m) : BKS (liftS (Map := Map) m) := BKOn.liftS (bkon_ofNC h)

theorem bks_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} (h : ∀ f, BKS (k f)) : BKS (withSoft k) :=
  fun s x s' L e => h s.isSoft s x s' L e

theorem bks_softAsk (o src : Nat) (ned : Need) : BKS (softAsk (Map := Map) o src ned) :=
  BKOn.same fun s x s' e => by
    unfold softAsk at e
    split at e
    · cases e; rfl
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
      cases e; rfl

theorem bks_softHead (o : Nat) : BKS (softHead (Map := Map) o) :=
  BKOn.same fun s x s' e => by
    unfold softHead at e
    obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl

mutual
theorem bks_walkLazyS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, BKS (f o s)) :
    ∀ (o : Nat) (l : Lazy S), BKS (walkLazyS f o l)
  | o, mk s fk bd => by
    rw [walkLazyS]
    exact BKOn.bind' (hf o s) fun _ => BKOn.ite' _ (BKOn.pure' _)
      (BKOn.bind' (bks_walkForksS hf fk) fun _ => bks_walkBondsS hf bd)

theorem bks_walkForksS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, BKS (f o s)) :
    ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), BKS (walkForksS f l)
  | [] => by rw [walkForksS]; exact BKOn.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [walkForksS]
    exact BKOn.bind' (bks_walkLazyS hf oy y) fun _ => BKOn.bind' (bks_walkLazyS hf on n) fun _ =>
      bks_walkForksS hf rest

theorem bks_walkBondsS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, BKS (f o s)) :
    ∀ (l : List (Nat × Lazy S)), BKS (walkBondsS f l)
  | [] => by rw [walkBondsS]; exact BKOn.pure' _
  | (o, l) :: rest => by
    rw [walkBondsS]
    exact BKOn.bind' (bks_walkLazyS hf o l) fun _ => bks_walkBondsS hf rest
end

/-- **`+kern` with `+soft-ask`** keeps every old body up to ops in front (its `CM` parts are neutral). -/
theorem bks_kernS (o : Nat) (laz : Lazy S) : BKS (kernS (Map := Map) o laz) := by
  unfold kernS
  refine BKOn.bind' (bks_liftS NC.re') fun r => BKOn.bind' BKOn.get' fun s => ?_
  refine BKOn.ite' _ (BKOn.pure' _) (BKOn.bind' (bks_walkLazyS (fun oLaz sur => ?_) o laz) fun _ => BKOn.pure' _)
  refine BKOn.bind' (bks_liftS (nc_sureRequireLook _)) fun ned => BKOn.ite' _ (BKOn.pure' _) ?_
  refine BKOn.bind' (BKOn.ite' _ (BKOn.pure' _) (bks_liftS (NC.proxy' _ _))) fun src =>
    bks_withSoft fun sf => BKOn.ite' _ (bks_softAsk _ _ _) ?_
  exact BKOn.bind' (bks_liftS (nc_kernLoop _ _ _)) fun ops => bks_liftS (NC.addOps' _ _)

theorem bks_lazyShutS (o : Nat) (laz : Lazy S) : BKS (lazyShutS (Map := Map) o laz) := by
  unfold lazyShutS
  exact bks_withSoft fun sf => BKOn.ite' _ (BKOn.pure' _) (BKOn.bind' (bks_kernS o laz) fun _ => BKOn.pure' _)

theorem bks_kerfS (nex : NextL S) (hj : NoA nex.th) : BKS (kerfS (Map := Map) nex) := by
  unfold kerfS
  exact BKOn.bind' (bks_liftS (NC.emit' rfl (by nc_jmps))) fun o =>
    BKOn.bind' (bks_kernS o nex.laz) fun _ => BKOn.pure' _

theorem nc_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : NC (crashNeed (Map := Map) o atom ned) := by
  cases atom with
  | inr p => exact NC.addOps' _ _
  | inl n => exact NC.bind' NC.re' fun r => NC.addOps' _ _

theorem bks_crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) : BKS (crashNeedS (Map := Map) o atom ned) := by
  cases atom with
  | inr p =>
    rw [crashNeedS]
    exact bks_withSoft fun sf => BKOn.ite' _ (bks_softAsk _ _ _) (bks_liftS (nc_crashNeed _ _ _))
  | inl n =>
    rw [crashNeedS]
    exact BKOn.bind' (bks_liftS NC.re') fun r => bks_withSoft fun sf =>
      BKOn.ite' _ (BKOn.bind' (bks_softHead _) fun _ =>
          BKOn.bind' (bks_liftS (NC.addOps' _ _)) fun _ => bks_softAsk _ _ _)
        (bks_liftS (NC.addOps' _ _))

theorem bks_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), BKS (medeLoopS (Map := Map) o som ned)
  | _, Need.none => by rw [medeLoopS]; exact BKOn.pure' _
  | _, Need.this _ => by rw [medeLoopS]; exact bks_liftS (NC.addOps' _ _)
  | Noun.atom _, Need.pair _ _ => by rw [medeLoopS]; exact bks_crashNeedS _ _ _
  | Noun.cell a b, Need.pair p q => by
    rw [medeLoopS]; exact BKOn.bind' (bks_medeLoopS o a p) fun _ => bks_medeLoopS o b q
  | Noun.atom _, Need.both _ _ _ => by rw [medeLoopS]; exact bks_crashNeedS _ _ _
  | Noun.cell a b, Need.both _ h t => by
    rw [medeLoopS]
    exact BKOn.bind' (bks_liftS (NC.addOps' _ _)) fun _ => BKOn.bind' (bks_medeLoopS o a h) fun _ =>
      bks_medeLoopS o b t

theorem bks_medeLS (th : Jmp) (som : Noun) (laz : Lazy S) (hj : NoA th) : BKS (medeLS (Map := Map) th som laz) := by
  unfold medeLS
  refine BKOn.bind' (bks_liftS (NC.emit' rfl (by nc_jmps))) fun o => BKOn.bind' BKOn.get' fun s => ?_
  refine BKOn.ite' _ (BKOn.pure' _) ?_
  exact BKOn.bind' (bks_walkLazyS (fun o s => BKOn.bind' (bks_liftS (nc_sureRequireLook _)) fun _ =>
    bks_medeLoopS _ _ _) _ _) fun _ => BKOn.pure' _

theorem bks_collapseGateS (r o oLaz : Nat) (sur : Sure S) : BKS (collapseGateS (Map := Map) r o oLaz sur) := by
  unfold collapseGateS
  refine BKOn.bind' (bks_liftS (nc_sureRequireLook _)) fun ned => ?_
  split
  · exact BKOn.pure' _
  · exact BKOn.ite' _ (BKOn.pure' _)
      (bks_liftS (NC.bind' (NC.ite' _ (NC.pure' _) (NC.proxy' _ _)) fun _ => NC.addOps' _ _))
  · exact BKOn.bind' (bks_liftS (NC.ite' _ (NC.pure' _) (NC.proxy' _ _))) fun _ => bks_crashNeedS _ _ _

theorem bks_collapseLazyAtomLS (nex : NextL S) : BKS (collapseLazyAtomLS (Map := Map) nex) := by
  unfold collapseLazyAtomLS
  refine BKOn.ite' _ BKOn.fail (BKOn.ite' _ (BKOn.pure' _) ?_)
  refine BKOn.bind' (bks_liftS (nc_sureRequireLook _)) fun nedSure => ?_
  refine BKOn.bind' (bks_liftS (nc_collapseHead _ _)) fun x => ?_
  rcases x with ⟨r, there⟩
  refine BKOn.bind' BKOn.get' fun s => BKOn.ite' _ (BKOn.pure' _) ?_
  exact BKOn.bind' (bks_walkLazyS (fun o s => bks_collapseGateS _ _ _ _) _ _) fun _ => BKOn.pure' _

/-- **`+soft-bond`**: three hops (neutral emits: the goal's jump passes nothing), a tag, the entry moved. -/
theorem bks_softBond (nex : NextL S) (region : List Nat) (hj : NoA nex.th) :
    BKS (softBond (Map := Map) nex region) := by
  unfold softBond
  refine BKOn.bind' (bks_liftS (NC.emit' rfl (by nc_jmps))) fun l => ?_
  refine BKOn.bind' (bks_liftS (NC.emit' rfl (by nc_jmps))) fun o => ?_
  refine BKOn.bind' (bks_liftS (NC.emit' rfl (by nc_jmps))) fun h => ?_
  refine BKOn.bind' (bks_liftS (NC.setTag' _ _)) fun _ => ?_
  exact BKOn.same fun s x s' e => by
    obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl

/-- **`%mean`'s prologue bond**: `+soft-new` keeps the `Gen`, then `+soft-bond` to a jump that passes nothing. -/
theorem bks_meanBondS (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun))
    (region : List Nat) : BKS (meanBondS (S := S) (Map := Map) prol b subNed t aux region) := by
  unfold meanBondS
  exact BKOn.bind' (BKOn.same fun s x s' e => by unfold softNew at e; cases e; rfl) fun _ => bks_softBond _ _ rfl


/-- **`+soft-bond`'s tree has one entry, fresh** (track U9): the middle hop, the second of its three emits. -/
theorem softBond_ent {nex : NextL S} {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : softBond (Map := Map) nex region s = some (x, s')) : ∀ p ∈ entries x.laz, s.g.bo ≤ p.1 := by
  unfold softBond at e
  obtain ⟨l, s1, e1, e⟩ := sbind_some e
  obtain ⟨o, s2, e2, e⟩ := sbind_some e
  obtain ⟨h, s3, e3, e⟩ := sbind_some e
  obtain ⟨u, s4, e4, e⟩ := sbind_some e
  obtain ⟨c, -, he⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨rfl, -⟩ := Prod.mk.inj he
  have b1 := emit_bo'' (liftS_run e1).1
  have o2 := (emit_lab (liftS_run e2).1).1
  intro p hp
  simp only [entries, bondEntries, forkEntries, entries_ofSure, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  subst hp
  show s.g.bo ≤ o
  omega

/-- **`%mean`'s prologue bond has one entry, fresh** (track U9): `+soft-new` keeps the `Gen`, then `softBond_ent`. -/
theorem meanBondS_ent {prol : Nat} {b : Bell} {subNed : Need} {t : Nat} {aux : Option (Nat × Noun)}
    {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : meanBondS (S := S) (Map := Map) prol b subNed t aux region s = some (x, s')) :
    ∀ p ∈ entries x.laz, s.g.bo ≤ p.1 := by
  unfold meanBondS at e
  obtain ⟨u, s1, e1, e⟩ := sbind_some e
  simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨-, rfl⟩ := e1
  have H := softBond_ent e
  exact H

/-- `+mono-try-call`'s loop: emits, registers. -/
theorem bkon_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    BKOn (fun g : Comp.Gen Map => g) (monoTryLoop (Map := Map) fail ned r o)
  | Need.none, _, o => by rw [monoTryLoop]; exact BKOn.pure' _
  | Need.this rn, r, o => by rw [monoTryLoop]; exact BKOn.ite' _ BKOn.fail (bkon_emit _)
  | Need.pair h t, r, o => by
    rw [monoTryLoop]
    exact BKOn.bind' (bkon_ofNC NC.re') fun rt => BKOn.bind' (bkon_ofNC NC.re') fun rh =>
      BKOn.bind' (bkon_monoTryLoop fail t rt o) fun ot => BKOn.bind' (bkon_monoTryLoop fail h rh ot) fun oh =>
        BKOn.bind' (bkon_emit _) fun os => bkon_emit _
  | Need.both rn h t, r, o => by
    rw [monoTryLoop]
    exact BKOn.bind' (bkon_ofNC NC.re') fun rt => BKOn.bind' (bkon_ofNC NC.re') fun rh =>
      BKOn.bind' (bkon_monoTryLoop fail t rt o) fun ot => BKOn.bind' (bkon_monoTryLoop fail h rh ot) fun oh =>
        BKOn.ite' _ BKOn.fail (BKOn.bind' (bkon_emit _) fun os => bkon_emit _)

/-- **The call blocks of `mono` `&`** (the unary run's `MonoKeep`; track U8's open `BodyStepOpen.mono`, track U9): `+kerf` (an
emit, then `+kern`, which reads no body), registers, emits, `+mono-try-call`. -/
theorem bks_monoBlocks (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) (hg : GoalJ NoA goal) :
    BKS (liftS (Map := Map) (monoBlocks b key subNed goal)) := by
  refine BKOn.liftS ?_
  unfold monoBlocks
  split
  · exact BKOn.bind' (bkon_ofNC NC.re') fun subPes => BKOn.bind' (bkon_emit _) fun opt =>
      BKOn.bind' (bkon_emit _) fun pes => BKOn.bind' (bkon_monoTryLoop _ _ _ _) fun o => BKOn.pure' _
  · refine BKOn.bind' (bkon_ofNC (nc_simpleNextL _ hg)) fun nex => BKOn.bind' ?_ fun x => ?_
    · unfold kerf
      exact BKOn.bind' (bkon_emit _) fun o =>
        BKOn.bind' (bkon_ofSim (FreshNJ.ofQM (qm_kern _ _)) (simM_kern _ _)) fun r => BKOn.pure' _
    · rcases x with ⟨out, pro⟩
      exact BKOn.bind' (bkon_ofNC NC.re') fun merged => BKOn.bind' (bkon_ofNC NC.re') fun subPes =>
        BKOn.bind' (bkon_emit _) fun merge => BKOn.bind' (bkon_ofNC NC.re') fun proOpt =>
        BKOn.bind' (bkon_ofNC NC.re') fun proPes => BKOn.bind' (bkon_emit _) fun opt =>
        BKOn.bind' (bkon_emit _) fun pes => BKOn.bind' (bkon_monoTryLoop _ _ _ _) fun o => BKOn.pure' _

section Bundle
variable {g0 : Comp.Gen Map} {E : Nat → Prop} {Γ : Type}

/-- `BodyFam` after a soft step with its body frame. -/
theorem BodyFam.bks {α : Type} {m : CMS Map α} (hm : BKS m) {Gs Gs' : List (GEl S Γ)} {s s' : GenSf Map} {x : α}
    (e : m s = some (x, s')) (h : BodyFam g0 E Gs s)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', BFOk g0 E p.1 ∨ s.g.bo ≤ p.1) : BodyFam g0 E Gs' s' :=
  let ⟨l, b, k⟩ := hm s x s' h.lab e
  h.step l b k (fun _ c => c.elim) hs

/-- The stack kept: every entry `BFOk`. -/
theorem BodyFam.same {Gs : List (GEl S Γ)} {s : GenSf Map} {lo : Nat} (h : BodyFam g0 E Gs s) :
    ∀ e' ∈ Gs, ∀ p ∈ elEnt e', BFOk g0 E p.1 ∨ lo ≤ p.1 := fun e' he' p hp => Or.inl (h.ent e' he' p hp)

/-- **The neutral steps keep `BodyFam`** (any stack, `NCR`), the soft writes too (they keep the `Gen`). -/
theorem kuStepsIS_bodyFam (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (BodyFam g0 E Gs) (fun _ => []) (fun _ m => NCR m) False false where
  neutral := fun hb _ => fun s x s' _ e i _ => i.nc hb.1 e i.same
  forl := fun h => h.elim
  ask := fun h => h.elim
  new := fun s o c _ _ i => i.ofG rfl
  move := fun h => h.elim
  pot := softPot_nil

/-- The old top's entries, as the new top's riders or goal tree. -/
theorem BodyFam.topR {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (h : BodyFam g0 E ((G, R, γ) :: Gs) s) : ∀ b ∈ R, ∀ p ∈ entries b, BFOk g0 E p.1 := fun b hb p hp =>
  h.top p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, hp⟩))

/-- **A block on top of the goal keeps `BodyFam`** (the field `tail`; the test's block of `forlTestO` too, track CU1):
the new goal's tree is sure, so it has no entry. -/
theorem bodyFam_tail (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hb : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) {P : GenSf Map → Prop} {ri : List Nat}
    {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat} :
    KeepI GenSf.g (BodyFam g0 E ((G, R, γ) :: Gs)) P ri (liftS (emit b : CM Map Nat)) D X
      (fun o => BodyFam g0 E ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)) :=
  bodyFam_keepNC (NC.emit' hb hj) fun s o s' _ _ h =>
    h.topEnt (e' := (CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ)) fun p hp => by
      simp only [elEnt, gEnt, entries_ofSure, List.nil_append, List.flatMap_append, List.mem_append] at hp
      rcases hp with hp | hp
      · simp [List.flatMap_map, entries_ofSure] at hp
      · exact Or.inl (h.top p (List.mem_append_right _ hp))

/-- **`BodyFam`'s bundle** (track U8): every field from the step facts (the neutral class by
`bodyKeep_ofSim`, `+fork` by `bk_forkL` off its tree's entries, `+fork-sure`, `+forl`, `+sect` by `bk_sect`, the
join of two hops), the label lemmas of the trees at `BFOk`, and (U8: `BodyStepOpen`) `+fork`'s branch entries and
the soft steps.  At `Hr = False` (no history), `Nw = false`, the ghost free (`Ck = True`).  Track U9: from no
premise (the soft steps' `bks_*`, `+fork`'s `forkL_fresh`, the bonds' `softBond_ent`, `meanBondS_ent`). -/
theorem kuStepsGS_bodyFam :
    KUStepsGS (Γ := Γ) S Map (BodyFam g0 E) (fun _ => []) (fun _ _ _ => True) False runLCS2 false where
  past cod nex nom region R γ Gs hj := bodyFam_keepNC (nc_pastL cod nex nom region hj) fun s x s' p e h =>
    h.topEnt (nexEnt_bf h (pastL_lab (Q := fun y => BFOk g0 E y ∨ s.g.bo ≤ y) (liftS_run e).1
      (fun q hq => Or.inl (h.top q (List.mem_append_left _ hq))) fun _ => Or.inr (Nat.le_refl _)))
  copy first second R γ Gs hj := bodyFam_keepNC (nc_copyL first second hj) fun s x s' p e h => by
    have L := lab_copyL (Q := BFOk g0 E) (liftS_run e).1 p.1.1 p.2.1
      (fun q hq => h.top q (List.mem_append_left _ hq))
      (fun q hq => h.top q (List.mem_append_right _ (List.mem_append_left _ hq)))
    refine h.topEnt (e' := (x.goal, R, γ)) fun q hq => ?_
    simp only [elEnt, gEnt, NextL.goal, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Or.inl (L.2 q hq)
    · exact Or.inl (h.top q (List.mem_append_right _ (List.mem_append_right _ hq)))
  tail b sur rs G R γ Gs ri hb hj _ := bodyFam_tail b sur rs G R γ Gs hb hj
  same Gs := (kuStepsIS_bodyFam Gs).toKUStepsI
  sameS := kuStepsIS_bodyFam
  forl r o reg tst rs laz th R γ Gs ri hn ht := keepI_forlTest_tail (kuLift_liftS (Rq := fun _ => [])) r o reg tst rs
    laz th R γ γ Gs ri (fun q y n => (ht q y n).2)
    (fun s x s' _ e i _ => by
      obtain ⟨e1, -⟩ := liftS_run e
      obtain ⟨l, b, k⟩ := forl_bf (E := fun _ => False) i.lab e1
      exact i.step l b k (fun _ c => c.elim) i.same)
    ((kuStepsIS_bodyFam _).neutral (P := fun _ => True) ncr_re fun g x g' _ e => rb_re g x g' e)
    (fun x r' ri' => bodyFam_tail _ (fun _ => lazyReg r') (fun _ => rs) _ R γ Gs rfl fun j hj => by
      rw [show getJmps (Blob.fin ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩) = _ from (ht _ _ _).2] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl)
  collapse nex R γ Gs := fun s x s' _ e i _ => i.bks (bks_collapseLazyAtomLS nex) e i.same
  split nex R γ Gs hj := bodyFam_keepNC (nc_splitL nex hj) fun s x s' p e h => by
    obtain ⟨hed, tel, o⟩ := x
    have L := lab_splitL (Q := BFOk g0 E) (liftS_run e).1 p.1 fun q hq => h.top q (List.mem_append_left _ hq)
    refine h.topEnt (e' := (CGoalL.next hed (jmp0 o), tel :: R, γ)) fun q hq => ?_
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · exact Or.inl (L.2.2.1 q hq)
    · exact Or.inl (L.2.2.2 q hq)
    · exact Or.inl (h.top q (List.mem_append_right _ hq))
  into nex axe R γ Gs hj := bodyFam_keepNC (nc_intoL nex axe hj) fun s x s' p e h => by
    obtain ⟨d, r, o⟩ := x
    have L := lab_intoL (Q := BFOk g0 E) (liftS_run e).1 p.1 fun q hq => h.top q (List.mem_append_left _ hq)
    refine h.topEnt (e' := (CGoalL.next r (jmp0 o), d :: R, γ)) fun q hq => ?_
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · exact Or.inl (L.2.2.2 q hq)
    · exact Or.inl (L.2.2.1 q hq)
    · exact Or.inl (h.top q (List.mem_append_right _ hq))
  simpleNext goal R γ Gs hg := bodyFam_keepNC (nc_simpleNextL goal hg) fun s x s' p e h =>
    h.topEnt (nexEnt_bf h fun q hq => Or.inl (h.top q (List.mem_append_left _ (simpleNextL_ent (liftS_run e).1 q hq))))
  pastIf snd nex nom region R γ Gs hj := bodyFam_keepNC (nc_pastIfL snd nex nom region hj) fun s x s' p e h =>
    h.topEnt (nexEnt_bf h (pastIfL_lab (Q := fun y => BFOk g0 E y ∨ s.g.bo ≤ y) (liftS_run e).1
      (fun q hq => Or.inl (h.top q (List.mem_append_left _ hq))) fun _ => Or.inr (Nat.le_refl _)))
  lazyBound nex region R γ Gs hj := bodyFam_keepNC (nc_lazyBound nex region hj) fun s x s' p e h =>
    h.topEnt (nexEnt_bf h (lazyBound_lab (Q := fun y => BFOk g0 E y ∨ s.g.bo ≤ y) (liftS_run e).1
      (fun q hq => Or.inl (h.top q (List.mem_append_left _ hq))) fun _ => Or.inr (Nat.le_refl _)))
  copyAll nex bys R γ Gs hj := bodyFam_keepNC (nc_copyAll bys nex hj) fun s x s' p e h => by
    have L := copyAll_lab (Q := BFOk g0 E) bys nex s.g x s'.g (liftS_run e).1 p.1.1 (fun b hb => (p.2 b hb).1)
      (fun q hq => h.top q (List.mem_append_left _ hq))
      (fun b hb q hq => h.topR b (List.mem_append_left _ hb) q hq)
    refine h.topEnt (e' := (x.goal, R, γ)) fun q hq => ?_
    simp only [elEnt, gEnt, NextL.goal, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Or.inl (L q hq)
    · obtain ⟨b, hb, hq⟩ := List.mem_flatMap.mp hq
      exact Or.inl (h.topR b (List.mem_append_right _ hb) q hq)
  leaf env sup nm goal region R γ Gs hn hg := by
    have hc : NC (Map := Map) (runLC env sup nm goal region) := by
      rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
      · exact nc_runLC_n0 env sup ax goal region hg
      · exact nc_runLC_n1 env sup k goal region hk
    exact bodyFam_keepNC hc fun s x s' p e h => h.topEnt (nexEnt_bf h fun q hq => by
      obtain ⟨q', hq', he⟩ := runLC_leafEnt env sup nm goal region hn (liftS_run e).1 q hq
      rw [← he]; exact Or.inl (h.top q' (List.mem_append_left _ hq')))
  hop b laz th R γ Gs hb hj hf := bodyFam_keepNC (NC.emit' hb hj) fun s o s' _ _ h =>
    h.topEnt (e' := (CGoalL.next laz (jmp0 o), R, γ)) fun p hp => Or.inl (h.top p hp)
  fork nex rc R γ Gs := fun s x s' p e i _ => by
    obtain ⟨e1, -⟩ := liftS_run e
    obtain ⟨hbo, hk⟩ := bk_forkL (E := BFOk g0 E) (fun q hq => i.top q (List.mem_append_left _ hq)) s.g x s'.g e1
    have hN : ∀ y, y ∈ Labs (entries x.1.laz) ∨ y ∈ Labs (entries x.2.laz) → s.g.bo ≤ y := fun y hy =>
      (forkL_fresh e1).2.1 y (hy.elim (List.mem_append_left _) (List.mem_append_right _))
    refine i.step (forkL_tie i.lab p e).2.1 hbo hk (fun _ c => c) fun e2 he2 q hq => ?_
    simp only [List.mem_cons] at he2
    rcases he2 with rfl | rfl | rfl | he2
    · simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil] at hq
      exact Or.inr (hN _ (Or.inl (List.mem_map_of_mem hq)))
    · simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil] at hq
      exact Or.inr (hN _ (Or.inr (List.mem_map_of_mem hq)))
    · exact Or.inl (i.top q (elEnt_ofSure q hq))
    · exact Or.inl (i.ent _ (List.mem_cons_of_mem _ he2) q hq)
  forkSure laz th R γ Gs hth hn := fun s x s' _ e i _ => by
    obtain ⟨-, hbo, hk⟩ := forkSureO_keep e
    refine i.step (E' := fun _ => False) (forkSureO_tie i.lab e).2.1 hbo
      (fun o b ho _ hb => ⟨b, [], by rw [hk o ho]; exact hb, rfl⟩) (fun _ c => c.elim) fun e2 he2 q hq => ?_
    simp only [List.mem_cons] at he2
    rcases he2 with rfl | rfl | rfl | he2
    · simp [elEnt, gEnt, entries_ofSure] at hq
    · simp [elEnt, gEnt, entries_ofSure] at hq
    · exact Or.inl (i.top q (elEnt_ofSure q hq))
    · exact Or.inl (i.ent _ (List.mem_cons_of_mem _ he2) q hq)
  sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 d0 := fun s x s' _ e i _ => by
    obtain ⟨e1, -⟩ := liftS_run e
    obtain ⟨hbo, hk⟩ := bk_sect (E := fun _ => False) s.g x s'.g e1
    have hx := sect_out e1
    subst hx
    refine i.step (TKS.sect' nex0 nex1 _ _ rb cb cw s.g _ s'.g i.lab e1).2.1 hbo hk (fun _ c => c.elim)
      fun e2 he2 q hq => ?_
    rcases List.mem_cons.mp he2 with rfl | he2
    · simp only [elEnt, gEnt, List.flatMap_cons, entries, bondEntries, forkEntries, List.nil_append, List.append_nil,
        List.mem_append, List.mem_cons] at hq
      rcases hq with ((rfl | hq) | (rfl | hq)) | hq
      · exact Or.inr (Nat.le_refl _)
      · exact Or.inl (i.top q (by simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil]; exact hq))
      · exact Or.inr (Nat.le_succ _)
      · exact Or.inl (i.ent _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) q
          (by simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil]; exact hq))
      · exact Or.inl (i.ent _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) q
          (List.mem_append_right _ hq))
    · exact Or.inl (i.ent e2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he2))) q hq)
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf _ _ _ _ s y s1 n s' e0 e _ i := by
    have i1 : BodyFam g0 E ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s1 :=
      i.nc (NC.emit' hb0 hj0) e0 i.same
    obtain ⟨rfl, -⟩ := emit_lab (liftS_run e0).1
    obtain ⟨rfl, -⟩ := emit_lab (liftS_run e).1
    refine i1.nc (NC.emit' hb hj) e fun e2 he2 q hq => ?_
    rcases List.mem_cons.mp he2 with rfl | he2
    · simp only [elEnt, gEnt, List.flatMap_cons, entries, bondEntries, forkEntries, List.nil_append, List.append_nil,
        List.mem_append, List.mem_cons] at hq
      rcases hq with ((rfl | hq) | (rfl | hq)) | hq
      · exact Or.inl (Or.inr i.bo)
      · exact Or.inl (i.top q (by simp only [elEnt, gEnt, List.flatMap_nil, List.append_nil]; exact hq))
      · exact Or.inr (Nat.le_refl _)
      · exact Or.inl (i.ent _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) q
          (by simp only [elEnt, gEnt, List.flatMap_nil, List.append_nil]; exact hq))
      · exact Or.inl (i.ent _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) q
          (List.mem_append_right _ hq))
    · exact Or.inl (i.ent e2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he2))) q hq)
  pastFork cod laz nom G R γ Gs := fun s x s' _ e i _ => by
    obtain ⟨e1, -⟩ := liftS_run e
    obtain ⟨hx, hg⟩ := liftO_eq e1
    have L := pastFork_lab (Q := BFOk g0 E) hx fun q hq => i.topR laz (List.mem_cons_self ..) q hq
    refine ⟨hg ▸ i.lab, hg ▸ i.bo, hg ▸ i.keep, fun e2 he2 q hq => ?_⟩
    rcases List.mem_cons.mp he2 with rfl | he2
    · simp only [elEnt, List.flatMap_cons, List.mem_append] at hq
      rcases hq with hq | hq | hq
      · exact i.top q (by simp only [elEnt, List.flatMap_cons, List.mem_append]; exact Or.inl hq)
      · exact L q hq
      · exact i.top q (by simp only [elEnt, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr hq))
    · exact i.ent e2 (List.mem_cons_of_mem _ he2) q hq
  lazyShut o laz l0 R γ Gs := fun s x s' _ e i _ => i.bks (bks_lazyShutS o laz) e
    (i.topEnt (e' := (CGoalL.next l0 (jmp0 o), x :: R, γ)) fun q hq => by
      simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hq
      have hm : ∀ q, q ∈ entries l0 ∨ q ∈ entries laz ∨ q ∈ R.flatMap entries →
          q ∈ elEnt ((CGoalL.next l0 (jmp0 o), laz :: R, γ) : GEl S Γ) := fun q h => by
        simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append]; exact h
      rcases hq with hq | hq | hq
      · exact Or.inl (i.top q (hm q (Or.inl hq)))
      · exact Or.inl (i.top q (hm q (Or.inr (Or.inl (lazyShutS_ent e q hq)))))
      · exact Or.inl (i.top q (hm q (Or.inr (Or.inr hq)))))
  kerf nex R γ Gs hj := fun s x s' _ e i _ => i.bks (bks_kerfS nex hj) e
    (i.topEnt (e' := (CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ)) fun q hq =>
      Or.inl (i.top q (elEnt_ofSure q hq)))
  softBond nex region R γ Gs hj := fun s x s' _ e i _ => i.bks (bks_softBond nex region hj) e
    (i.topEnt (nexEnt_bf i fun q hq => Or.inr (softBond_ent e q hq)))
  meanBond prol b subNed t aux region R γ Gs := fun s x s' _ e i _ => i.bks (bks_meanBondS prol b subNed t aux region) e
    (i.topEnt (nexEnt_bf i fun q hq => Or.inr (meanBondS_ent e q hq)))
  mede th som laz R γ Gs hj := fun s x s' _ e i _ => i.bks (bks_medeLS th som laz hj) e
    (i.topEnt (e' := (CGoalL.next (ofSure Sure.bunt) (jmp0 x), R, γ)) fun q hq => Or.inl (i.top q (elEnt_ofSure q hq)))
  leap laz rest q r bys th R γ Gs s hl i := by
    have L := leap_lab (Q := BFOk g0 E) hl fun p hp => i.top p (List.mem_append_left _ hp)
    exact ⟨i.lab, i.bo, i.keep, fun e2 he2 p hp => by
      rcases List.mem_cons.mp he2 with rfl | he2
      · simp only [elEnt, gEnt, List.flatMap_append, List.mem_append] at hp
        rcases hp with hp | hp | hp
        · exact L.1 p hp
        · obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
          exact L.2 b hb p hp
        · exact i.top p (List.mem_append_right _ hp)
      · exact i.ent e2 (List.mem_cons_of_mem _ he2) p hp⟩
  drop laz th R γ Gs s hn i := i.sub (elEnt_top fun p hp => elEnt_ofSure p hp)
  rst s i := ⟨_, i, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩

end Bundle

/-! ## The whole run -/

/-- **The body frame of a run** (track U8): every `runLCS2` run for a `%next` goal whose jump passes nothing, from a
state whose labels are below `bo`, at the calculus' pre (the tree `LL`: `LabUniq`, its entries below `bo`; its
registers distinct and below `re`, `GXl`), keeps every old body off the tree's entries up to ops in front:
`kurs_run` at `BodyFam s.g (Labs (entries laz))` from the stack of the goal alone.  Track U9: from no step premise. -/
theorem bodyKeep_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp) (rb : List Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hL : LabLt s.g)
    (hl : LL laz s.g) (hx : GXl s.g.re (sarR laz)) :
    BodyKeep (fun x => x ∈ Labs (entries laz)) s.g s'.g :=
  ((kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD)
    (gFam_bodyFam (Γ := Unit) s.g _) (kuStepsGS_bodyFam (g0 := s.g) (E := fun x => x ∈ Labs (entries laz)))
    env snd (fun _ => false) q sup [] () [] (CGoalL.next laz th) rb (goalJ_next hth) s nex s' hl e).2.2.2.2
    ⟨hL, Nat.le_refl _, BodyKeep.refl _ _, fun e he p hp => by
      rw [List.mem_singleton] at he; subst he
      simp only [elEnt, gEnt, List.flatMap_nil, List.append_nil] at hp
      exact Or.inl (List.mem_map_of_mem hp)⟩ (gxd_of_gxl hx)).keep

/-- **`MonoKeep` at `BodyFam`** (the unary run's call blocks of `mono` `&`), from `bks_monoBlocks` (track U9; U8:
`BodyStepOpen.mono`): the new top's tree is a sure one. -/
theorem monoKeep_bodyFam {g0 : Comp.Gen Map} {E : Nat → Prop} {Γ : Type} :
    MonoKeep (S := S) (Map := Map) (Γ := Γ) (fun Gs g => BodyFam g0 E Gs (GenSf.ofGen g)) :=
  fun b key subNed goal R γ Gs hg g x g' _ e i _ =>
    have e' : liftS (Map := Map) (monoBlocks b key subNed goal) (GenSf.ofGen g) = some (x, GenSf.ofGen g') := by
      simp [liftS, GenSf.ofGen, e]
    i.bks (bks_monoBlocks b key subNed goal hg) e'
      (i.topEnt (e' := (CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ)) fun q hq =>
        Or.inl (i.top q (elEnt_ofSure q hq)))

/-- **The body frame of a unary run** (track U8): `bodyKeep_runLCS2`'s statement at `runKH` (the whole-subject run,
`kur_runH`).  Track U9: at every environment (`runKH` reads it with no ring, `noRing`, which is `kur_runH`'s ask),
from no step premise. -/
theorem bodyKeep_runKH (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp) (rb : List Nat)
    (s s' : GenSf Map) (nex : NextL S) (e : runKH env snd sup q (CGoalL.next laz th) rb s = some (nex, s'))
    (hth : NoA th) (hL : LabLt s.g) (hl : LL laz s.g) (hx : GXl s.g.re (sarR laz)) :
    BodyKeep (fun x => x ∈ Labs (entries laz)) s.g s'.g := by
  obtain ⟨e1, -⟩ := liftS_run e
  exact ((kur_runH (gFam_bodyFam (Γ := Unit) s.g (fun x => x ∈ Labs (entries laz)))
    (kuStepsGS_bodyFam (g0 := s.g) (E := fun x => x ∈ Labs (entries laz))).toHr monoKeep_bodyFam
    (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD) (noRing env)
    (fun _ => rfl) snd
    (fun _ => false) q sup [] () [] (CGoalL.next laz th) rb (goalJ_next hth) s.g nex s'.g hl e1).2.2.2.2
    ⟨hL, Nat.le_refl _, BodyKeep.refl _ _, fun e he p hp => by
      rw [List.mem_singleton] at he; subst he
      simp only [elEnt, gEnt, List.flatMap_nil, List.append_nil] at hp
      exact Or.inl (List.mem_map_of_mem hp)⟩ (gxd_of_gxl hx)).keep

/-- **`BodyKeepAt` on the n-ary side** (track U9): `bodyKeep_runLCS2` at the pre `BodyKeepAt` gives (`RG.lab` the
labels, `RunPre.args` the jump, the calculus' start pre).  A theorem from no premise. -/
theorem bodyKeepAt_runLCS2 : BodyKeepAt (S := S) (Map := Map) runLCS2 :=
  fun env snd sup q laz th rb s s' nex e hg pre hl hx =>
    bodyKeep_runLCS2 env snd sup q laz th rb s s' nex e (pre.args laz th rfl) hg.lab hl hx

/-- **`BodyKeepAt` on the unary side** (track U9): `bodyKeep_runKH` likewise, from no premise. -/
theorem bodyKeepAt_runKH : BodyKeepAt (S := S) (Map := Map) runKH :=
  fun env snd sup q laz th rb s s' nex e hg pre hl hx =>
    bodyKeep_runKH env snd sup q laz th rb s s' nex e (pre.args laz th rfl) hg.lab hl hx

#check @monoKeep_bodyFam
#check @bodyKeep_runKH
#check @bodyKeepAt_runLCS2
#check @bodyKeepAt_runKH
#print axioms bodyKeepAt_runLCS2
#print axioms bodyKeepAt_runKH
#print axioms bodyKeep_runKH
#check @BFOk
#check @BodyFam
#check @BodyFam.step
#check @gFam_ofSub
#check @gFam_bodyFam
#check @BodyFam.nc
#check @bodyFam_keepNC
#check @copyAll_lab
#check @sect_out
#check @forl_bf
#check @BKS
#check @bkon_ofSim
#check @bkon_emit
#check @bkon_monoTryLoop
#check @bks_monoBlocks
#print axioms bks_monoBlocks
#check @BKOn
#check @bks_liftS
#check @bks_walkLazyS
#check @bks_kernS
#check @bks_lazyShutS
#check @bks_kerfS
#check @nc_crashNeed
#check @bks_crashNeedS
#check @bks_medeLoopS
#check @bks_medeLS
#check @bks_collapseGateS
#check @bks_collapseLazyAtomLS
#check @bks_softBond
#check @bks_meanBondS
#print axioms bks_collapseLazyAtomLS
#print axioms bks_meanBondS
#check @softBond_ent
#check @meanBondS_ent
#check @kuStepsIS_bodyFam
#check @kuStepsGS_bodyFam
#check @bodyKeep_runLCS2
#check @bodyFam_tail
#print axioms kuStepsGS_bodyFam
#print axioms bodyKeep_runLCS2

end Raw
end SkaModel
end Formalization
