import lemmas.Ska.BodyKeepRun
import lemmas.Ska.SectRunCond
import lemmas.Ska.DFEndStep

/-!
# The writers' clause of a run family over the calculus' stack (track U12)

`RunCondAt` (`Ska/DownParVRunAt.lean`) asks, of every branch run in a region `rid :: _`, `RunCondV`: every `cond`
entry the run put whose tag lacks `rid` (a lazy block past the join reads its definition `df` through a proxy, and
`+sect` threads `df` into the join) has `df` at a label the run made that no entry of the goal's tree reaches,
defined there or a register of the result's tree there.  Here that clause is a family over the calculus' stack,
`CondFam g0 rid laz0`, with the run's start `g0` and goal tree `laz0` as parameters, on `BodyFam`'s pattern
(`Ska/BodyKeepRun.lean`):
* the ghost of an element (the list of registers the calculus' marks `Pd` / `Ac` put, `condPd`) is NOT READ by the
  family since track CU4 (it was the PENDING reason of tracks U12 to CU3: the test register of `+fork` before its
  `brn` tail, the atom register of `+collapse-lazy-atom` before `+forl`): the calculus loses the marks of the two
  branch elements at `hopJoin` and `sect` (each branch runs from a ghost of the law `reset`), so a family that reads
  them does not pass these two steps as quantified.  EXECUTED (track CU4, `checks/Ska/SectCondOrph.lean`): with no
  pending reason the clause holds after every step where `+collapse-lazy-atom` and the step that defines its atom
  (`+forl`, `%4`'s block) count as ONE step, and `re` and `+fork` as one (the switch `Fk`);
* the reason of an entry (`CondWhy`): at a label `o` made since `g0` that no entry of `laz0` reaches, defined there
  (`DefSite`) or a register of a node of the stack's trees there (`elsV`); or an orphan the run made;
* the laws (`gFam_condFam`): perm, swap, shelve keep the stack's trees (`elsV`); dup0 copies; a sub-run enters and
  leaves in a frame (`condFr`, track C9x); reset keeps the ghost; the stack laws `leap` and `drop` too
  (`condFam_leap`, `condFam_drop`);
* the end (`CondFam.runCondV`): at the stack `[(x.goal, [], [])]` the stack's trees are the result's, so the family's
  clause IS `RunCondV`.

The design behind the reach part (the author's comment above `+$  cond` in `desk/lib/nock-compilation.hoon`): an
entry past the join has its definition DOMINATING the branch's jump into the join.  EXECUTED (track U12,
`checks/Ska/SectCondFamCheck.lean`): at every `+sect` of the registered corpus and of `MeanForkCheck`'s witnesses,
such a definition is defined in a block on every path from the branch's start to that jump, or is a register of the
root of the branch's result tree (needed at the branch's start, the 24 witnesses where `RunCond` fails); and the
family's clause holds at the start and the end of every sub-run against every enclosing run.

The step facts are ONE premise, `CondStepOpen` (EXECUTED at every sub-run's start and end): the fields of
`KUStepsGS` at `CondFam` but the stack laws.  From it, `runCondAt_runLCS2` and `runCondAt_runKH` give `RunCondAt` at
both run kinds.  Track U13 (`checks/Ska/SectCondFamStep.lean`): EXECUTED after EVERY step, the clause holds at the
region head everywhere, but at a region head no tag holds (as `CondStepOpen` is quantified) it FAILS after
`+collapse-lazy-atom`, whose proxies read its atom register before the next block defines it; with that register
pending until then (a ghost mark, as `condPd`) it holds at every step at every head.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## The family -/

/-- **The mark of `+fork`'s pending element** (track U12, C9w 7.1): its test register in front of the ghost. -/
def condPd : List Nat → Nat → List Nat := fun γ rc => rc :: γ

/-- **`CondFam`'s frame** (track U12, C9x 7.1): a sub-run enters, and leaves, with no mark on its top. -/
def condFr : FrP (List Nat) := ⟨(· = []), [], rfl⟩

/-- **The reason of a `cond` entry** with the definition `df`, since the run's start `g0` with the goal tree `laz0`,
at the stack `Gs` and the state `s`: `df` sits at a label `o` made since `g0` that no entry of `laz0` reaches, defined
there or a register of a node of the stack's trees there (track CU4: the pending reason, a mark of an element, is
gone; see the header).  Track CU2 (the coordinator's decision on CU1's finding): or `df`
is an ORPHAN the run made (`Orph`, DF1's notion, here at the plain blocks and the req potential): a register from
`g0.re` on, below `re`, defined in no block, a register of no tree of the stack and of no req need of the soft map
(`+collapse-lazy-atom` dropped it at a sure crash).  EXECUTED after every step against every enclosing run at the
adversarial `snd` (`checks/Ska/SectCondOrph.lean`).  Track CU3: the label `o` HAS A BLOCK (was: is below `bo`; every
label a reason is made at is one of a block just emitted): a walk that defines a tree register at `o` puts the op in
front of that block (`+add-ops` crashes on a label with no block, which the walk relation `WalkR` does not record).
Track CU8 (aim 1, EXECUTED: a dropped tree register an entry names is never below the run's `g0.re`): a register of
the stack's trees that is a reason is one the run made (`g0.re ≤ df`: a tree reason is born at a fresh register or
from a tree reason or an orphan), so that a tree the run drops whole (`%0 0`) leaves ORPHANS (`CondFam.dropTree`). -/
def CondWhy (g0 : Comp.Gen Map) (laz0 : Lazy S) (Gs : List (GEl S (List Nat))) (s : GenSf Map) (df : Nat) : Prop :=
  (∃ o, g0.bo ≤ o ∧ (∃ b, HoonMap.get s.g.blocks o = some b) ∧ (∀ e ∈ Labs (entries laz0), ¬ RFrom s.g.blocks e o) ∧
    ((∃ i, DefSite s.g.blocks df (o, i)) ∨ (g0.re ≤ df ∧ df ∈ elsV Gs o))) ∨
  (g0.re ≤ df ∧ Orph Gs s.g.blocks s.g.re (fun _ => reqPot s.soft) df)

/-- **The targets of a `%pick` goal** (track CU9; none at `%next` and `%done`). -/
def pickTs : CGoalL S → List Nat
  | CGoalL.pick y n => [y.there, n.there]
  | _ => []

/-- **A label the run made that the run's goal tree does not reach** (track CU9; the label part of `CondWhy`'s first
reason): a label from the start's `bo` on, with a block, that no entry of `laz0` reaches. -/
def RunLab (g0 : Comp.Gen Map) (laz0 : Lazy S) (bl : Map Blob) (t : Nat) : Prop :=
  g0.bo ≤ t ∧ (∃ b, HoonMap.get bl t = some b) ∧ ∀ e ∈ Labs (entries laz0), ¬ RFrom bl e t

/-- The pick clause of `CondFam.top` where the new top's goal is the old one or a `%next` goal. -/
macro "pick_top" : tactic => `(tactic| (intro _ h; first | exact h | cases h))

/-- **The writers' clause of a run from `g0` in the region `rid :: _` for the goal tree `laz0`, over a goal stack**
(track U12, U11 7.2): where the state does not drop, every `cond` entry changed since `g0` whose tag lacks `rid` has
a reason (`CondWhy`).  EXECUTED at the start and the end of every sub-run against every enclosing run
(`checks/Ska/SectCondFamCheck.lean`, `famB`).  Track U14: two side clauses the writers' fields read, `bo` (the state
is past the start: a label a writer makes is one made since `g0`) and `lz` (the goal tree's entries are old labels,
a parameter fact the run's start gives: `LL`); both hold at every state of a run (`bo` grows), so `famB` does not
check them.  Track CU8 (CF1's `condFam_fork` reads it): `re`, the state's `re` is past the start's (every step keeps
it: `re` grows), so a register `re` hands out is one the run made.  Track U15: the jump part of `DI` as two more side clauses, `rg` (`RG`: no drop, the labels below `bo`,
the jump bound `JB` by `RG.jb`) and `jf` (every jump of every goal of the stack fits, `DI.fit` and `DI.el`'s first
half), read before EACH step by the step lemmas (`Ska/CondFamStep.lean`).  The product `AndI (CondFam ..) DI` that
U14 7.4 proposed cannot be the run's family: `RunCondAt`'s start gives `RG` and `RunPre`, not `DI` (its `DPV`), and
`DI`'s bundle asks `DISectF`, which is built from `RunCondAt` itself (`diSectF_of`, `diSectCond_of`).  Track CU9 (CU8's
clause, EXECUTED by it, `scratch-2026-12-09/track-cu8/T3.lean`): `pk`, both targets of every `%pick` goal of the stack
are labels the run made, with a block, that no entry of the run's goal tree reaches (`RunLab`; a `%pick` goal is born
at `+sect`'s two fresh blocks or at the two hops of `hopJoin`).  A rider of a `%pick` goal has its root at both
targets; the pure answers of `%1 0` / `%1 1` keep one, and a tree reason at the other moves there. -/
structure CondFam (g0 : Comp.Gen Map) (rid : Nat) (laz0 : Lazy S) (Gs : List (GEl S (List Nat))) (s : GenSf Map) :
    Prop where
  rg : RG s.g
  jf : ∀ e ∈ Gs, ∀ j ∈ goalJmps e.1, JFit s.g j
  bo : g0.bo ≤ s.g.bo
  re : g0.re ≤ s.g.re
  lz : LabsLt laz0 g0.bo
  pk : ∀ e ∈ Gs, ∀ t ∈ pickTs e.1, RunLab g0 laz0 s.g.blocks t
  why : s.g.drop = false → ∀ k df tag, HoonMap.get s.g.cond k = some (df, tag) → HoonMap.get g0.cond k ≠ some (df, tag) →
    tag.any (· == rid) = false → CondWhy g0 laz0 Gs s df

section Fam
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- `CondFam` at a stack with more trees per label and more marks, whose goals' jumps are jumps of the old stack's
goals (track U15: `hj`) and whose trees' registers are registers of the old stack's trees (track CU2: `hv'`, an
orphan stays in no tree).  Track CU8 (`subO`): a register may leave the stack's trees where it is an orphan after
(a tree reason carries `g0.re ≤ df`, so it becomes the orphan reason). -/
theorem CondFam.subO {Gs Gs' : List (GEl S (List Nat))} {s : GenSf Map} (h : CondFam g0 rid laz0 Gs s)
    (hv : ∀ z r, r ∈ elsV Gs z → r ∈ elsV Gs' z ∨ Orph Gs' s.g.blocks s.g.re (fun _ => reqPot s.soft) r)
    (hj : ∀ e' ∈ Gs', ∀ j ∈ goalJmps e'.1, ∃ e ∈ Gs, j ∈ goalJmps e.1)
    (hv' : ∀ z r, r ∈ elsV Gs' z → ∃ z', r ∈ elsV Gs z')
    (hp : ∀ e' ∈ Gs', ∀ t ∈ pickTs e'.1, ∃ e ∈ Gs, t ∈ pickTs e.1) :
    CondFam g0 rid laz0 Gs' s := ⟨h.rg, fun e' he' j hj' => by
      obtain ⟨e, he, hje⟩ := hj e' he' j hj'; exact h.jf e he j hje, h.bo, h.re, h.lz, fun e' he' t ht => by
      obtain ⟨e, he, hte⟩ := hp e' he' t ht; exact h.pk e he t hte, fun hd k df tag h1 h2 h3 =>
  match h.why hd k df tag h1 h2 h3 with
  | Or.inl ⟨o, a, b, c, Or.inl d⟩ => Or.inl ⟨o, a, b, c, Or.inl d⟩
  | Or.inl ⟨o, a, b, c, Or.inr ⟨r, d⟩⟩ =>
    match hv o df d with
    | Or.inl d' => Or.inl ⟨o, a, b, c, Or.inr ⟨r, d'⟩⟩
    | Or.inr x => Or.inr ⟨r, x⟩
  | Or.inr ⟨a, b, c, d⟩ => Or.inr ⟨a, b, c, fun x =>
      ⟨fun hm => let ⟨z', h'⟩ := hv' x df hm; (d z').1 h', (d x).2⟩⟩⟩

/-- `CondFam.subO` where no register leaves the stack's trees. -/
theorem CondFam.sub {Gs Gs' : List (GEl S (List Nat))} {s : GenSf Map} (h : CondFam g0 rid laz0 Gs s)
    (hv : ∀ z r, r ∈ elsV Gs z → r ∈ elsV Gs' z)
    (hj : ∀ e' ∈ Gs', ∀ j ∈ goalJmps e'.1, ∃ e ∈ Gs, j ∈ goalJmps e.1)
    (hv' : ∀ z r, r ∈ elsV Gs' z → ∃ z', r ∈ elsV Gs z')
    (hp : ∀ e' ∈ Gs', ∀ t ∈ pickTs e'.1, ∃ e ∈ Gs, t ∈ pickTs e.1) :
    CondFam g0 rid laz0 Gs' s := h.subO (fun z r hr => Or.inl (hv z r hr)) hj hv' hp

/-- `CondFam` when only the top element changes, to one with more trees per label, no new jump and
no new register (track CU2: `hv'`). -/
theorem CondFam.top {e e' : GEl S (List Nat)} {Gs : List (GEl S (List Nat))} {s : GenSf Map}
    (h : CondFam g0 rid laz0 (e :: Gs) s) (hv : ∀ z r, TW (elEs e) z r → TW (elEs e') z r)
    (hj : ∀ j ∈ goalJmps e'.1, j ∈ goalJmps e.1) (hv' : ∀ z r, TW (elEs e') z r → ∃ z', TW (elEs e) z' r)
    (hp : ∀ t ∈ pickTs e'.1, t ∈ pickTs e.1 := by pick_top) :
    CondFam g0 rid laz0 (e' :: Gs) s :=
  h.sub (fun z r hr => mem_elsV_cons.mpr ((mem_elsV_cons.mp hr).imp (hv z r) id)) (fun x hx j hjx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨e, List.mem_cons_self .., hj j hjx⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, hjx⟩) (fun z r hr => by
    rcases mem_elsV_cons.mp hr with hw | hr
    · obtain ⟨z', hw'⟩ := hv' z r hw
      exact ⟨z', mem_elsV_cons.mpr (Or.inl hw')⟩
    · exact ⟨z, mem_elsV_cons.mpr (Or.inr hr)⟩) fun x hx t ht => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨e, List.mem_cons_self .., hp t ht⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, ht⟩

/-- `CondFam` reads the state's `Gen` and, for the orphans, the req registers of its soft map (track CU2: `hq`, no
req register added). -/
theorem CondFam.ofG {Gs : List (GEl S (List Nat))} {s s' : GenSf Map} (h : CondFam g0 rid laz0 Gs s)
    (hg : s'.g = s.g) (hq : ∀ y, y ∈ reqPot s'.soft → y ∈ reqPot s.soft) : CondFam g0 rid laz0 Gs s' := by
  rcases s with ⟨g, sf⟩
  rcases s' with ⟨g', sf'⟩
  simp only at hg
  subst hg
  exact ⟨h.rg, h.jf, h.bo, h.re, h.lz, h.pk, fun hd k df tag h1 h2 h3 =>
    match h.why hd k df tag h1 h2 h3 with
    | Or.inl x => Or.inl x
    | Or.inr ⟨a, b, c, d⟩ => Or.inr ⟨a, b, c, fun x => ⟨(d x).1, fun hm => (d x).2 (hq df hm)⟩⟩⟩

/-- A register of a `%next` element's trees is one of the goal's tree or of a rider's (track CU2). -/
theorem tw_elEs_regs {γ : List Nat} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {r : Nat} :
    (∃ z, TW (elEs ((CGoalL.next laz th, R, γ) : GEl S (List Nat))) z r) ↔ ∃ l ∈ laz :: R, r ∈ sarR l := by
  constructor
  · rintro ⟨z, hw⟩
    rw [elEs_nextF, tw_fEs] at hw
    obtain ⟨l, hl, hw⟩ := hw
    exact ⟨l, hl, tw_sarR.mp ⟨z, hw⟩⟩
  · rintro ⟨l, hl, hr⟩
    obtain ⟨z, hw⟩ := (tw_sarR (t := th.there)).mpr hr
    exact ⟨z, by rw [elEs_nextF, tw_fEs]; exact ⟨l, hl, hw⟩⟩

/-- A register of a stack element's trees is one of its goal's tree or of a rider's (track CU8). -/
theorem tw_elEs_sar {Γ : Type} {e : GEl S Γ} {z r : Nat} (h : TW (elEs e) z r) :
    r ∈ sarG e.1 ++ e.2.1.flatMap sarR := by
  obtain ⟨p, hp, -, hr⟩ := h
  have hp : p ∈ gTree e.1 ++ e.2.1.flatMap (riderEs e.1) := hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨G, R, γ⟩ := e
    cases G with
    | next laz th => exact List.mem_append_left _ (tw_sarR.mp ⟨p.1, p, hp, rfl, hr⟩)
    | pick y n => exact absurd hp List.not_mem_nil
    | done => exact absurd hp List.not_mem_nil
  · obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)
    unfold sarR
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
      exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (mem_regsL.mpr ⟨p, hp, (mem_flatten _ _).mp hr⟩)

/-- **The registers of the trees of a stack are the top goal's tree's and the calculus' `stackRegs`** (track CU8):
what the stack tie (`TieD` at `Sm = true`) counts in the run's measure. -/
theorem elsV_stackRegs {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {z r : Nat}
    (h : r ∈ elsV ((G, R, γ) :: Gs) z) : r ∈ sarG G ++ stackRegs R Gs := by
  obtain ⟨e, he, hw⟩ := mem_elsV.mp h
  have hm := tw_elEs_sar hw
  unfold stackRegs
  rcases List.mem_cons.mp he with rfl | he
  · rcases List.mem_append.mp hm with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_append_left _ h1)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hm⟩))

/-- **At the run's start**: nothing changed since `g0`; the goal tree's entries are old labels (track U14); `RG` and
the stack's jumps fit (track U15). -/
theorem condFam_start {Gs : List (GEl S (List Nat))} {s : GenSf Map} (hs : s.g = g0) (hz : LabsLt laz0 g0.bo)
    (hr : RG s.g) (hj : ∀ e ∈ Gs, ∀ j ∈ goalJmps e.1, JFit s.g j) (hp : ∀ e ∈ Gs, pickTs e.1 = []) :
    CondFam g0 rid laz0 Gs s :=
  ⟨hr, hj, hs ▸ Nat.le_refl _, hs ▸ Nat.le_refl _, hz,
    fun e he t ht => absurd ht (by rw [hp e he]; exact List.not_mem_nil), fun _ k df tag h1 h2 => absurd (hs ▸ h1) h2⟩

/-- A `%next` element's trees at its target, as a list of the goal's and the riders' trees. -/
theorem tw_elEs_next {γ : List Nat} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {z r : Nat} :
    TW (elEs ((CGoalL.next laz th, R, γ) : GEl S (List Nat))) z r ↔ ∃ l ∈ laz :: R, TW (treeEs l th.there) z r := by
  rw [elEs_nextF, tw_fEs]

/-- **The law `leap`** (track U12): `+leap`'s rest and its `bys` hold every node of the tree it split
(`tw_leap_back`). -/
theorem condFam_leap {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} {th : Jmp} {R : List (Lazy S)}
    {γ : List Nat} {Gs : List (GEl S (List Nat))} {s : GenSf Map} (hl : leap laz q r = some (some (rest, bys)))
    (h : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s) :
    CondFam g0 rid laz0 ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s :=
  h.top (fun z y hw0 => by
    obtain ⟨l, hl', hw⟩ := tw_elEs_next.mp hw0; clear hw0
    refine tw_elEs_next.mpr ?_
    rcases List.mem_cons.mp hl' with rfl | hl'
    · obtain ⟨l2, hl2, hw2⟩ := tw_fEs.mp (tw_leap_back hl th.there z y hw)
      refine ⟨l2, ?_, hw2⟩
      rcases List.mem_cons.mp hl2 with rfl | hl2
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hl2)
    · exact ⟨l, List.mem_cons_of_mem _ (List.mem_append_right _ hl'), hw⟩) (fun j hj => hj) fun z y hw0 => by
    -- track CU2: the rest and the `bys` hold no register but the tree's (`+leap`'s count)
    obtain ⟨l, hl', hy⟩ := tw_elEs_regs.mp ⟨z, hw0⟩
    have hc := ((kuStepsS (S := S) (Map := Map) dAx_noD).leap laz rest q r bys hl).1 y
    have hin : l ∈ rest :: bys → y ∈ sarR laz := fun hlb => by
      have hm : y ∈ sarR rest ++ bys.flatMap sarR := by
        rcases List.mem_cons.mp hlb with rfl | hlb
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hlb, hy⟩)
      exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) hc)
    rcases List.mem_cons.mp hl' with hr | hl'
    · exact tw_elEs_regs.mpr ⟨laz, List.mem_cons_self .., hin (hr ▸ List.mem_cons_self ..)⟩
    · rcases List.mem_append.mp hl' with hb | hR
      · exact tw_elEs_regs.mpr ⟨laz, List.mem_cons_self .., hin (List.mem_cons_of_mem _ hb)⟩
      · exact tw_elEs_regs.mpr ⟨l, List.mem_cons_of_mem _ hR, hy⟩

/-- **The law `drop`** (track U12): a tree `+none-equivalent` accepts has no register (`allE_noneL`). -/
theorem condFam_drop {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {s : GenSf Map} (hn : noneEquivalentL laz = true) (h : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  h.top (fun z y hw0 => by
    obtain ⟨l, hl', hw⟩ := tw_elEs_next.mp hw0; clear hw0
    refine tw_elEs_next.mpr ?_
    rcases List.mem_cons.mp hl' with rfl | hl'
    · obtain ⟨x, hx, -, hr⟩ := hw
      rw [allE_noneL l th.there hn x hx] at hr
      cases hr
    · exact ⟨l, List.mem_cons_of_mem _ hl', hw⟩) (fun j hj => hj) fun z y hw0 => by
    obtain ⟨l, hl', hw⟩ := tw_elEs_next.mp hw0
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact absurd hw tw_bunt_nil
    · exact ⟨z, tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl', hw⟩⟩

end Fam

/-- **`CondFam` meets the laws of a goal-indexed invariant at its frame** (track U12): perm, swap and shelve keep
the stack's trees per label (`elsV`); dup0 adds a copy; a sub-run enters with no mark (`condFr`), the caller's marks
kept in the frame element; it leaves with no mark, the frame's marks back on the top; reset keeps the ghost. -/
theorem gFam_condFam (g0 : Comp.Gen Map) (rid : Nat) (laz0 : Lazy S) :
    GFam (S := S) (CondFam g0 rid laz0) (some condFr) where
  perm s hp h := h.sub (hp := fun e he t ht => ⟨e, hp.symm.subset he, ht⟩) (fun z r hr => by
      obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      exact mem_elsV.mpr ⟨e, hp.subset he, hw⟩)
      (fun e he j hj => ⟨e, hp.symm.subset he, hj⟩) fun z r hr => by
      obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      exact ⟨z, mem_elsV.mpr ⟨e, hp.symm.subset he, hw⟩⟩
  swap s h := h.top (fun z r hw => by
      obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
      refine tw_elEs_next.mpr ⟨l, ?_, hw⟩
      simp only [List.mem_cons] at hl ⊢
      rcases hl with hl | hl | hl
      · exact Or.inr (Or.inl hl)
      · exact Or.inl hl
      · exact Or.inr (Or.inr hl)) (fun j hj => hj) fun z r hw => by
      obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
      refine ⟨z, tw_elEs_next.mpr ⟨l, ?_, hw⟩⟩
      simp only [List.mem_cons] at hl ⊢
      rcases hl with hl | hl | hl
      · exact Or.inr (Or.inl hl)
      · exact Or.inl hl
      · exact Or.inr (Or.inr hl)
  shelve s h := h.top (fun z r hw => by
      obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
      exact tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw⟩) (fun j hj => hj) fun z r hw => by
      obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · exact absurd hw tw_bunt_nil
      · exact ⟨z, tw_elEs_next.mpr ⟨l, hl, hw⟩⟩
  dup0 {G R γ Gs} s _ h := h.sub (hp := fun e he t ht => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(G, R, γ), List.mem_cons_self .., ht⟩
      · exact ⟨e, he, ht⟩) (fun z r hr => by
      obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      exact mem_elsV.mpr ⟨e, List.mem_cons_of_mem _ he, hw⟩)
      (fun e he j hj => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(G, R, γ), List.mem_cons_self .., hj⟩
      · exact ⟨e, he, hj⟩) fun z r hr => by
      rcases mem_elsV_cons.mp hr with hw | hr
      · exact ⟨z, mem_elsV_cons.mpr (Or.inl (TW.mono (fun e he => by
          simp only [elEs, List.flatMap_nil, List.append_nil] at he
          exact List.mem_append_left _ he) hw))⟩
      · exact ⟨z, hr⟩
  enter {g R γ0 Gs} s h := ⟨[], rfl, h.sub (hp := fun e he t ht => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨(g, R, γ0), List.mem_cons_self .., ht⟩
      · exact absurd ht List.not_mem_nil
      · exact ⟨e, List.mem_cons_of_mem _ he, ht⟩) (fun z r hr => by
      obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      rcases List.mem_cons.mp he with rfl | he
      · exact mem_elsV.mpr ⟨(g, R, []), List.mem_cons_self .., hw⟩
      · exact mem_elsV.mpr ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), hw⟩) (fun e he j hj => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨(g, R, γ0), List.mem_cons_self .., hj⟩
      · exact absurd hj List.not_mem_nil
      · exact ⟨e, List.mem_cons_of_mem _ he, hj⟩) fun z r hr => by
      obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨z, mem_elsV.mpr ⟨(g, R, γ0), List.mem_cons_self .., hw⟩⟩
      · exact absurd hw (by rw [elEs_done]; exact tw_nil)
      · exact ⟨z, mem_elsV.mpr ⟨e, List.mem_cons_of_mem _ he, hw⟩⟩⟩
  leave {x R γ γ0 Gs} s h := by
    obtain ⟨hγ, h⟩ := h
    change γ = [] at hγ
    subst hγ
    refine h.sub (hp := fun e he t ht => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(x, R, []), List.mem_cons_self .., ht⟩
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), ht⟩)
      (fun z r hr => ?_) (fun e he j hj => ?_) fun z r hr => ?_
    · obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact mem_elsV.mpr ⟨(x, R, γ0), List.mem_cons_self .., hw⟩
      · exact absurd hw (by rw [elEs_done]; exact tw_nil)
      · exact mem_elsV.mpr ⟨e, List.mem_cons_of_mem _ he, hw⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(x, R, []), List.mem_cons_self .., hj⟩
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), hj⟩
    · obtain ⟨e, he, hw⟩ := mem_elsV.mp hr
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨z, mem_elsV.mpr ⟨(x, R, []), List.mem_cons_self .., hw⟩⟩
      · exact ⟨z, mem_elsV.mpr ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), hw⟩⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- **The family's end is `RunCondV`** (track U12): at the stack of the result alone with no mark, nothing is
the stack's trees are the result's tree.  Track CU2: at the req potential of the end's soft map, an
orphan of the family is `RunCondV`'s orphan alternative. -/
theorem CondFam.runCondV {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S} {nex : NextL S} {s' : GenSf Map}
    (h : CondFam g0 rid laz0 [(nex.goal, [], ([] : List Nat))] s') :
    RunCondV g0 s'.g laz0 rid nex (some (reqPot s'.soft)) :=
  fun hd k df tag h1 h2 h3 =>
  match h.why hd k df tag h1 h2 h3 with
  | Or.inl ⟨o, a, ⟨b, hb⟩, c, d⟩ => Or.inl ⟨o, a, h.rg.lab o b hb, c, d.imp id fun ⟨_, hv⟩ => by
    obtain ⟨e, he, hw⟩ := mem_elsV.mp hv
    rw [List.mem_singleton] at he; subst he
    obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
    rw [List.mem_singleton] at hl; subst hl
    exact hw⟩
  | Or.inr ⟨a, b, c, d⟩ => Or.inr ⟨_, rfl, a, b, c, fun hm => by
    obtain ⟨z, hw⟩ := (tw_elEs_regs (γ := []) (th := nex.th) (R := [])).mpr ⟨nex.laz, List.mem_cons_self .., hm⟩
    exact (d z).1 (mem_elsV.mpr ⟨_, List.mem_singleton_self _, hw⟩), (d 0).2⟩

#check @condPd
#check @pickTs
#check @RunLab
#check @tw_elEs_sar
#check @elsV_stackRegs
#check @condFr
#check @CondWhy
#check @CondFam
#check @CondFam.subO
#check @CondFam.sub
#check @CondFam.top
#check @CondFam.ofG
#check @tw_elEs_regs
#check @condFam_start
#check @tw_elEs_next
#check @condFam_leap
#check @condFam_drop
#check @gFam_condFam
#check @CondFam.runCondV

end Raw
end SkaModel
end Formalization
