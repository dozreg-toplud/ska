import lemmas.Ska.RawStRun
import lemmas.Ska.CompForkNeed

/-!
# `TotInv` along the generator: the per-block clauses (track O12)

`Compiler.optTotal_of_inv` asks `Opt.TotInv` of the raw straight: `ParNodup`, `PassOK`, `Acyclic`,
`DownPar`, `DefFirst`, `NoLti`, `DefOnceR`.  `NoLti` is a fact of the finish (`finishLFCS2_noLti`,
`finishLUCH_noLti`, track O3), `Acyclic` is in `StInv` (`StInv.acyclic`, from `RawSt`: tracks O5,
O6, O11).  Executed (`checks/Ska/TotInvGenCheck.lean`): at the 483 registered compiles the clauses
that name no entry hold on every block of the generator states, and of the seven from the entry only
`DefFirst` fails, on the compiler's own straight at 3 compiles of the soft corpus (`w2`, `w3`, `m6`: a
read of a register before its only definition).  Of the five left, ONE is a clause of a single
block's parameters and end: `ParNodup`.  Here the per-block clauses as a state invariant of the
generator, through the triple `Trip` (`RawInvCAT.lean`) of the emitters of `RawStRun.lean`:

* **`AllB PB g`**: every block of the state meets `PB` (a clause of its parameters and end);
  `allB_parNodup`: at `PB par _ := par.Nodup` it is `ParNodup` of the blocks;
* **`BTrip π PB m`**: `Trip` at the invariant `AllB PB` (no frame, no pre / post): a run of `m`
  keeps it.  `BTrip.bind'`, `pure'`, `fail`, `ite'`, `quiet` (every step that makes no label:
  `Quiet` keeps every block's parameters and end), `emit'`, `emir'` (a block with `PB`), `lift`;
* the emitters of `RawStRun.lean` (`bt_splitL` .. `bt_forl`) and `+fork-need` (`bt_forkNeed`): every
  block they make has no parameter, or one (`+forl`), or the registers of the need (`+fork-need`:
  `PB` of them is asked).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **Every block of the state meets `PB`**, a clause of a block's parameters and end. -/
def AllB (PB : List Nat → Termin → Prop) (g : Comp.Gen Map) : Prop :=
  ∀ k b, HoonMap.get g.blocks k = some b → PB b.par b.fin

theorem allB_parNodup {g : Comp.Gen Map} : AllB (fun par _ => par.Nodup) g ↔ ParNodup g.blocks :=
  ⟨fun h o b hb => h o b hb, fun h o b hb => h o b hb⟩

/-- A step that makes no label keeps every block's parameters and end. -/
theorem allB_quiet {PB : List Nat → Termin → Prop} {g g' : Comp.Gen Map} (h : AllB PB g) (q : Quiet g g') :
    AllB PB g' := fun k b' hb' => by
  rcases q.1.new k b' hb' with ⟨b, hb, hp, hf⟩ | ⟨l, u, -⟩
  · rw [hp, hf]; exact h k b hb
  · rw [q.2] at u; omega

/-- **The triple of a per-block clause**: from `AllB PB`, a run of `m` ends in `AllB PB`. -/
abbrev BTrip {σ α : Type} (π : σ → Comp.Gen Map) (PB : List Nat → Termin → Prop) (m : StateT σ Option α) : Prop :=
  Trip π (AllB PB) (fun _ _ => True) (fun _ => True) m (fun _ _ => True)

namespace BTrip

variable {σ : Type} {π : σ → Comp.Gen Map} {PB : List Nat → Termin → Prop}

theorem pure' {α : Type} {a : α} : BTrip π PB (pure a : StateT σ Option α) :=
  Trip.pure' (fun _ => trivial) fun _ _ => trivial

theorem bind' {α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} (hm : BTrip π PB m)
    (hf : ∀ a, BTrip π PB (f a)) : BTrip π PB (m >>= f) :=
  Trip.bind' (fun _ _ _ _ _ => trivial) hm hf

theorem fail {α : Type} : BTrip π PB (fun _ => Option.none : StateT σ Option α) := Trip.fail

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : BTrip π PB a)
    (hb : BTrip π PB b) : BTrip π PB (if c then a else b) := Trip.ite' c ha hb

/-- **A quiet step** keeps every per-block clause. -/
theorem quiet {α : Type} {m : StateT σ Option α} (hm : QuietOn π m) : BTrip π PB m :=
  ⟨fun s x s' A _ e => ⟨allB_quiet A (hm.q s x s' e), trivial, trivial⟩⟩

/-- **`+emir`** of a block with `PB`. -/
theorem emir' {o : Nat} {b : Blob} (hb : PB b.par b.fin) : BTrip id PB (emir o b : CM Map Unit) :=
  ⟨fun g x g' A _ e => by
    simp only [emir, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨fun k b' hb' => ?_, trivial, trivial⟩
    by_cases hd : g.drop = true
    · simp only [id, hd, if_true] at hb'; exact A k b' hb'
    · simp only [id, hd, Bool.false_eq_true, if_false, HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; exact hb
      · exact A k b' hb'⟩

/-- **`+emit`** of a block with `PB`. -/
theorem emit' {b : Blob} (hb : PB b.par b.fin) : BTrip id PB (emit b : CM Map Nat) :=
  ⟨fun g x g' A _ e => by
    rw [emit_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨fun k b' hb' => ?_, trivial, trivial⟩
    by_cases hd : g.drop = true
    · simp only [id, Gen.emitted, hd, if_true] at hb'; exact A k b' hb'
    · simp only [id, Gen.emitted, hd, Bool.false_eq_true, if_false, HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; exact hb
      · exact A k b' hb'⟩

end BTrip

variable [HoonMapKeys Map]

/-- **A step of `CM` lifted to `CMS`** keeps its per-block clauses. -/
theorem BTrip.lift {α : Type} {PB : List Nat → Termin → Prop} {m : CM Map α} (h : BTrip id PB m) :
    BTrip (fun s : GenSf Map => s.g) PB (Comp.liftS m) :=
  ⟨fun s x s' A _ e => by
    unfold Comp.liftS at e
    obtain ⟨⟨a, g'⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact h.run s.g a g' A trivial e1⟩

/-! ## The emitters of `RawStRun.lean`, at any clause that every block with no parameter meets -/

section Emitters
variable {S : Type} [HoonSet S] {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f)
include h0

theorem bt_splitL (nex : NextL S) : BTrip id PB (splitL nex : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold splitL
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_splitLoop _ _))) fun ⟨_, _⟩ => BTrip.pure'

theorem bt_intoL (nex : NextL S) (axe : Nat) : BTrip id PB (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold intoL
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_intoLoopL _ _ _))) fun ⟨_, _⟩ => BTrip.pure'

theorem bt_copyL (first : NextL S) (second : Lazy S) : BTrip id PB (copyL first second : CM Map (NextL S)) := by
  unfold copyL
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_copyLazyL _ _ _))) fun _ => BTrip.pure'

theorem bt_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    BTrip id PB (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL
  refine BTrip.ite' _ BTrip.pure' ?_
  split
  · exact BTrip.fail
  · exact BTrip.pure'
  · exact BTrip.bind' (BTrip.emit' (h0 _)) fun o =>
      BTrip.bind' (BTrip.quiet (QuietOn.ofQM (QM.setTag' _ _))) fun _ => BTrip.pure'

theorem bt_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    BTrip id PB (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  refine BTrip.ite' _ BTrip.pure' ?_
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (QM.setTag' _ _))) fun _ => BTrip.pure'

theorem bt_lazyBound (nex : NextL S) (region : List Nat) : BTrip id PB (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (QM.setTag' _ _))) fun _ => BTrip.ite' _ BTrip.pure' BTrip.fail

theorem bt_bombL (miss : Option Nat) : BTrip id PB (bombL miss : CM Map (NextL S)) := by
  unfold bombL
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o => BTrip.pure'

theorem bt_simpleNextL (goal : CGoalL S) : BTrip id PB (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact BTrip.pure'
  | done => exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r =>
      BTrip.bind' (BTrip.emit' (h0 _)) fun o => BTrip.pure'
  | pick z o => exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r =>
      BTrip.bind' (BTrip.emit' (h0 _)) fun o' => BTrip.pure'

theorem bt_doneBlocks : BTrip id PB (doneBlocks : CM Map (Nat × Nat)) := by
  unfold doneBlocks
  exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r0 => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r1 =>
    BTrip.bind' (BTrip.emit' (h0 _)) fun o0 => BTrip.bind' (BTrip.emit' (h0 _)) fun o1 => BTrip.pure'

theorem bt_kerf (nex : NextL S) : BTrip id PB (kerf nex : CM Map (Nat × Nat)) := by
  unfold kerf
  exact BTrip.bind' (BTrip.emit' (h0 _)) fun o => BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_kern _ _))) fun _ =>
    BTrip.pure'

theorem bt_lazyShut (o : Nat) (laz : Lazy S) : BTrip id PB (lazyShut o laz : CM Map (Lazy S)) :=
  BTrip.quiet (QuietOn.ofQM (qm_lazyShut _ _))

theorem bt_medeL (th : Jmp) (som : Noun) (laz : Lazy S) : BTrip id PB (medeL th som laz : CM Map Nat) := by
  unfold medeL
  refine BTrip.bind' (BTrip.emit' (h0 _)) fun o => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.get')) fun g => ?_
  refine BTrip.ite' _ BTrip.pure' ?_
  exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_walkLazy (fun o s => QM.bind' (qm_sureRequireLook _) fun _ =>
    qm_medeLoop _ _ _) _ _))) fun _ => BTrip.pure'

/-- **`+forl`**: the join has ONE parameter. -/
theorem bt_forl (h1 : ∀ r f, PB [r] f) (r o : Nat) : BTrip id PB (forl r o : CM Map (Nat × Nat)) := by
  unfold forl
  exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r0 => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r1 =>
    BTrip.bind' (BTrip.emit' (h1 _ _)) fun barg => BTrip.bind' (BTrip.emit' (h0 _)) fun if0 =>
      BTrip.bind' (BTrip.emit' (h0 _)) fun if1 => BTrip.pure'

end Emitters

/-- **`+fork-need`**: the join's parameters are the registers of the need (`PB` of them is asked:
for `ParNodup`, `Distinct ned`, `distinct_iff_nodup`); the two sides it puts have none. -/
theorem bt_forkNeed {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) {ned : Need} {o o0 o1 : Nat}
    (hn : PB (flattenNeed ned) (Termin.hop (jmp0 o))) : BTrip id PB (forkNeed ned o o0 o1 : CM Map (Need × Need)) := by
  have hg : BTrip id PB (forkNeedGo ned : CM Map (Need × Need)) := ⟨fun g x g' A _ e => by
    obtain ⟨⟨k, rfl⟩, -⟩ := forkNeedGo_spec ned g g' x.1 x.2 e
    exact ⟨A, trivial, trivial⟩⟩
  unfold forkNeed
  exact BTrip.bind' hg fun ⟨n0, n1⟩ =>
    BTrip.bind' (BTrip.emit' hn) fun barg => BTrip.bind' (BTrip.emir' (h0 _)) fun _ =>
      BTrip.bind' (BTrip.emir' (h0 _)) fun _ => BTrip.pure'

end Raw
end SkaModel
end Formalization
