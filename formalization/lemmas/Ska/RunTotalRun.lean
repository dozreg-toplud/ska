import lemmas.Ska.PastForkSpec
import lemmas.Ska.RunTotalTree
import lemmas.Ska.ShapeColAlgN
import lemmas.Ska.RawInvCQ
import lemmas.Ska.RunTotalBody

/-!
# The run returns: the invariant of `(goal, gen)` and the cases of `+run` (track T, README Gaps 34)

Steps 1 to 4 of `MonoRunTotal` put together: ONE invariant of the goal and the state, kept by
every case of `runLCHR env snd mono sup` (the hint-free run and the n-ary run are its instances),
under which the case returns.

* `Lab g o`: block `o` is there, has a tag, is below the label counter, has no parameter and
  ends in a `%hop` (what `+insert-hop` asks).  `LOK π g l`: the
  lazy need `l` is `LWf` with sure needs that look at no axis `0` and have their registers below
  the counter, labels with `Lab`, and fork pairs by `π`.
* `UpW g π g' π'`: the state grew and `π` is kept below the old label counter (a later run may
  give a pair to a NEW yes label only).  `LOK.upw`: a need that was good stays good, so the need a
  case keeps aside across a sub-run (the tail's, a parked one) is still good after it.
* `NOK π g nex`, `GOK π g goal`: the jump passes no argument (step 1), its block is there, the
  need is `LOK`.  `Post`: what a run returns.  **`RunT R`**: from a state in `%run` mode with
  `Below` and a goal with `GOK`, every run of `R` returns a `Post`.
* The arms at the invariant: `copyN_ret`, `splitN_ret`, `intoN_ret`, `pastL_ret`, `pastIfL_ret`,
  `lazyBound_ret`, `simpleNextL_ret`, `bombL_ret`, `kerfN_ret`, `medeN_ret`, `collapseN_ret`,
  `lazyShut_ret`, `pastFork_wf`, and **`tailT`** (the shape most cases end in: the run of the
  second part, `+past`, the run of the first part into it, `+copy`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The invariant -/

/-- **A label of a lazy need**: its block is there, has a tag, is below the label counter, has no
parameter and ends in a `%hop`. -/
def Lab (g : Gen Map) (o : Nat) : Prop := HasB g o ∧ HasT g o ∧ o < g.bo ∧ HopB g o

theorem Lab.up {P : Gen Map → Prop} {g g' : Gen Map} {o : Nat} (h : Lab g o) (u : Up g g' P) : Lab g' o :=
  ⟨u.blocks _ h.1, u.tags _ h.2.1, Nat.lt_of_lt_of_le h.2.2.1 u.bo, u.hop _ h.2.2.1 h.2.1 h.2.2.2⟩

/-- **A good lazy need at a state**, with the fork pairs `π`. -/
def LOK (π : Nat → Nat) (g : Gen Map) (l : Lazy S) : Prop := LWf (SOK g.re) (Lab g) π l

/-- **The state grew, and the pairs below the old label counter are kept** (`P` as in `Up`). -/
def UpW (g : Gen Map) (π : Nat → Nat) (g' : Gen Map) (π' : Nat → Nat) (P : Gen Map → Prop := GX) : Prop :=
  Up g g' P ∧ ∀ o, o < g.bo → π' o = π o

section UpWGen
variable {P : Gen Map → Prop}

theorem UpW.refl (g : Gen Map) (π : Nat → Nat) : UpW g π g π P := ⟨Up.refl g, fun _ _ => rfl⟩

theorem UpW.of_up {g g' : Gen Map} (u : Up g g' P) (π : Nat → Nat) : UpW g π g' π P := ⟨u, fun _ _ => rfl⟩

theorem UpW.trans {a b c : Gen Map} {π1 π2 π3 : Nat → Nat} (h1 : UpW a π1 b π2 P) (h2 : UpW b π2 c π3 P) :
    UpW a π1 c π3 P :=
  ⟨h1.1.trans h2.1, fun o ho => (h2.2 o (Nat.lt_of_lt_of_le ho h1.1.bo)).trans (h1.2 o ho)⟩

theorem LOK.upw {π π' : Nat → Nat} {g g' : Gen Map} {l : Lazy S} (h : LOK π g l) (w : UpW g π g' π' P) :
    LOK π' g' l :=
  LWf.mono (fun s hs => hs.mono w.1.re) (fun o ho => ho.up w.1) (fun o ho => w.2 o ho.2.2.1) l h

theorem LOK.up {π : Nat → Nat} {g g' : Gen Map} {l : Lazy S} (h : LOK π g l) (u : Up g g' P) : LOK π g' l :=
  h.upw (UpW.of_up u π)

end UpWGen

theorem lok_ofSure {π : Nat → Nat} {g : Gen Map} {s : Sure S} (h : SOK g.re s) : LOK π g (ofSure s) :=
  lwf_ofSure h

/-- What the walks read of a good need. -/
theorem lok_nodes {π : Nat → Nat} {g : Gen Map} {l : Lazy S} (h : LOK π g l) :
    Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < g.re) 0 l ∧ ∀ e ∈ entries l, HasB g e.1 ∧ HasT g e.1 := by
  obtain ⟨h1, h2⟩ := lwf_nodes l h
  exact ⟨⟨h1, fun e he => (h2 e he).2⟩, fun e he => ⟨(h2 e he).1.1, (h2 e he).1.2.1⟩⟩

/-- **(a-w)** (track W25): an entry of the lazy need `l` at the label `x` only under a root
`[%none ~]`.  `+past` and `+lazy-bound` park a need at their own target under `*sure`
(`[%next [*sure ~ [[o ..] ..]] ~ o]`); no other `next` of a run has an entry at its target. -/
def NTat (l : Lazy S) (x : Nat) : Prop := (∃ e ∈ entries l, e.1 = x) → l.sure.ned = Need.none

/-- **The entries of `l` are below `b`** (track W25). -/
def EB (b : Nat) (l : Lazy S) : Prop := ∀ e ∈ entries l, e.1 < b

theorem ntat_ofSure (s : Sure S) (x : Nat) : NTat (ofSure s) x := fun ⟨e, he, _⟩ => by
  rw [entries_ofSure] at he; cases he

theorem ntat_none {l : Lazy S} (h : l.sure.ned = Need.none) (x : Nat) : NTat l x := fun _ => h

/-- No entry at a label not made yet. -/
theorem ntat_eb {b x : Nat} {l : Lazy S} (h : EB b l) (hx : b ≤ x) : NTat l x :=
  fun ⟨e, he, ex⟩ => absurd (ex ▸ h e he) (Nat.not_lt.mpr hx)

/-- The labels of a well-formed need with `Lab` are below the label counter. -/
theorem eb_lwf {Ps : Sure S → Prop} {π : Nat → Nat} {g : Gen Map} {l : Lazy S} (h : LWf Ps (Lab g) π l) : EB g.bo l :=
  fun e he => ((lwf_nodes l h).2 e he).1.2.2.1

/-- No entry of a well-formed need with `Lab` at an untagged block (track W25: the branch blocks of
`+fork`, whose kid labels are made after them). -/
theorem ntat_untag {Ps : Sure S → Prop} {π : Nat → Nat} {g : Gen Map} {l : Lazy S} (h : LWf Ps (Lab g) π l) {x : Nat}
    (hx : ¬ HasT g x) : NTat l x :=
  fun ⟨e, he, ex⟩ => absurd (ex ▸ ((lwf_nodes l h).2 e he).1.2.1) hx

theorem EB.mono {b b' : Nat} {l : Lazy S} (h : EB b l) (hb : b ≤ b') : EB b' l :=
  fun e he => Nat.lt_of_lt_of_le (h e he) hb

/-- (a-w) at a new target: the old one, or a label not made yet. -/
theorem NTat.retarget {b x y : Nat} {l : Lazy S} (h : NTat l x) (hl : EB b l) (hy : y = x ∨ b ≤ y) : NTat l y := by
  rcases hy with rfl | hy
  · exact h
  · exact ntat_eb hl hy

section NTatFrom
variable {Ps : Sure S → Prop} {Pl : Nat → Prop} {π : Nat → Nat} {Q : Nat → Prop}

mutual
/-- A well-formed need whose entries' labels all meet `Q` is well-formed with `Pl ∧ Q` (track W25). -/
theorem LWf.entries_and : ∀ l : Lazy S, LWf Ps Pl π l → (∀ e ∈ entries l, Q e.1) →
    LWf Ps (fun x => Pl x ∧ Q x) π l
  | mk s f b, h, hq => by
    rw [LWf] at h ⊢
    exact ⟨h.1, FWf.entries_and f h.2.1 fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inr he),
      BWf.entries_and b h.2.2 fun e he => hq e (by simp only [entries, List.mem_append]; exact Or.inl he)⟩

theorem FWf.entries_and : ∀ f : List (ForkE S), FWf Ps Pl π f → (∀ e ∈ forkEntries f, Q e.1) →
    FWf Ps (fun x => Pl x ∧ Q x) π f
  | [], _, _ => by rw [FWf]; trivial
  | ((oy, y), (on, n)) :: rest, h, hq => by
    rw [FWf] at h ⊢
    have m : ∀ e, e ∈ ((oy, y) :: entries y) ++ ((on, n) :: entries n) ++ forkEntries rest → Q e.1 := hq
    exact ⟨⟨⟨h.1.1, m (oy, y) (by simp)⟩, ⟨h.1.2.1, m (on, n) (by simp)⟩, h.1.2.2⟩,
      LWf.entries_and y h.2.1 fun e he => m e (by simp [he]),
      LWf.entries_and n h.2.2.1 fun e he => m e (by simp [he]),
      FWf.entries_and rest h.2.2.2 fun e he => m e (by simp [he])⟩

theorem BWf.entries_and : ∀ b : List (Nat × Lazy S), BWf Ps Pl π b → (∀ e ∈ bondEntries b, Q e.1) →
    BWf Ps (fun x => Pl x ∧ Q x) π b
  | [], _, _ => by rw [BWf]; trivial
  | (o, l) :: rest, h, hq => by
    rw [BWf] at h ⊢
    have m : ∀ e, e ∈ ((o, l) :: entries l) ++ bondEntries rest → Q e.1 := hq
    exact ⟨⟨h.1, m (o, l) (by simp)⟩, LWf.entries_and l h.2.1 fun e he => m e (by simp [he]),
      BWf.entries_and rest h.2.2 fun e he => m e (by simp [he])⟩
end

theorem fromSure_ned_none {axe : Nat} {s s' : Sure S} (e : fromSure axe s = some s') (h : s.ned = Need.none) :
    s'.ned = Need.none := by
  unfold fromSure at e
  repeat' split at e
  all_goals first | (cases e <;> rfl) | exact absurd h ‹_›

/-- **`+from` keeps (a-w)** (track W25): a root `[%none ~]` stays one, and no entry comes to a
label where none was. -/
theorem fromL_ntat {axe k : Nat} (h : 2 ≤ axe) {l l' : Lazy S} (hw : LWf (SOK k) Pl π l) (e : fromL axe l = some l')
    {x : Nat} (hn : NTat l x) : NTat l' x := by
  by_cases hx : ∃ e ∈ entries l, e.1 = x
  · exact ntat_none (fromSure_ned_none (fromL_sure e) (hn hx)) x
  · obtain ⟨l'', e', w⟩ := fromL_wf (axe := axe) h l (LWf.entries_and (Q := (· ≠ x)) l hw fun e he h => hx ⟨e, he, h⟩)
    rw [e] at e'
    cases e'
    exact fun ⟨e, he, h⟩ => absurd h ((lwf_nodes l' w).2 e he).1.2

end NTatFrom

/-- **A good `next`**: the jump passes no argument, its block is there, the need is good, and
(track W25) an entry at its target comes only under a root `[%none ~]` (`NTat`). -/
structure NOK (π : Nat → Nat) (g : Gen Map) (nex : NextL S) : Prop where
  args : nex.th.args = []
  th : HasB g nex.th.there
  laz : LOK π g nex.laz
  nt : NTat nex.laz nex.th.there

theorem NOK.upw {P : Gen Map → Prop} {π π' : Nat → Nat} {g g' : Gen Map} {nex : NextL S} (h : NOK π g nex)
    (w : UpW g π g' π' P) : NOK π' g' nex := ⟨h.args, w.1.blocks _ h.th, h.laz.upw w, h.nt⟩

theorem NOK.up {P : Gen Map → Prop} {π : Nat → Nat} {g g' : Gen Map} {nex : NextL S} (h : NOK π g nex)
    (u : Up g g' P) : NOK π g' nex :=
  h.upw (UpW.of_up u π)

/-- **A good goal.** -/
def GOK (π : Nat → Nat) (g : Gen Map) : CGoalL S → Prop
  | CGoalL.next laz th => NOK π g ⟨laz, th⟩
  | CGoalL.pick z o => (z.args = [] ∧ HasB g z.there) ∧ (o.args = [] ∧ HasB g o.there)
  | CGoalL.done => True

theorem GOK.upw {P : Gen Map → Prop} {π π' : Nat → Nat} {g g' : Gen Map} {goal : CGoalL S} (h : GOK π g goal)
    (w : UpW g π g' π' P) : GOK π' g' goal := by
  cases goal with
  | next laz th => exact NOK.upw (nex := ⟨laz, th⟩) h w
  | pick z o => exact ⟨⟨h.1.1, w.1.blocks _ h.1.2⟩, ⟨h.2.1, w.1.blocks _ h.2.2⟩⟩
  | done => trivial

/-! ## The run's entry (track W21)

A run returns a label `x` (`nex.th.there`).  Either `x` is new, or `x` is an old label, one of the
goal's targets (`GoalT`); under `BG` at the start, no block leads to a new `x` at the end, and the
run leads into an old one nowhere new (track W24: the first half is not under `BG`).  `EntNI T g x g'` says both at once (`T`: the old labels the run
may return); `NewE g x g'`: `x` is new and nothing leads to it.  From the empty state with the
goal `%done` (no target) this is `NoInto` of the run's entry. -/

/-- **The old labels a run may return**: its goal's targets (track W21). -/
def GoalT : CGoalL S → Nat → Prop
  | CGoalL.next _ th, x => x = th.there
  | CGoalL.pick z o, x => x = z.there ∨ x = o.there
  | CGoalL.done, _ => False

/-- **A run's entry `x` from `g` to `g'`** (track W21): an old `x` is in `T` (track W24: not under
`BG`), and under `BG g` no block leads to `x` at the end if none did at the start (none does to a
new label: `noInto_ge`). -/
def EntNI (T : Nat → Prop) (g : Gen Map) (x : Nat) (g' : Gen Map) : Prop :=
  (x < g.bo → T x) ∧ (BG g → NoInto g x → NoInto g' x)

/-- **`x` is new, and under `BG` at the start no block leads to it at the end** (track W21). -/
def NewE (g : Gen Map) (x : Nat) (g' : Gen Map) : Prop := g.bo ≤ x ∧ (BG g → NoInto g' x)

/-- Under `BG`, no block leads to a label not made yet. -/
theorem noInto_ge {g : Gen Map} (h : BG g) {x : Nat} (hx : g.bo ≤ x) : NoInto g x := fun k b hk j hj =>
  Nat.ne_of_lt (Nat.lt_of_lt_of_le ((h.blk k b hk).2.2.2 j hj).2.1 hx)

/-- A quiet step (`+coerce-lazy`: no new block, every end kept) keeps `NoInto`. -/
theorem noInto_quiet {g g' : Gen Map} (h : Quiet g g') {x : Nat} (hn : NoInto g x) : NoInto g' x :=
  fun k b hk j hj => by
    rcases h.1.new k b hk with ⟨b0, e0, -, hf⟩ | ⟨h1, h2, -⟩
    · rw [hf] at hj
      exact hn k b0 e0 j hj
    · rw [h.2] at h2
      omega

theorem NewE.ent {T : Nat → Prop} {g g' : Gen Map} {x : Nat} (h : NewE g x g') : EntNI T g x g' :=
  ⟨fun hx => absurd h.1 (Nat.not_le.mpr hx), fun hb _ => h.2 hb⟩

/-- A fresh label after a step that grew the state is fresh from before it. -/
theorem NewE.pre {P : Gen Map → Prop} {g g1 g' : Gen Map} {x : Nat} (u : Up g g1 P) (h : NewE g1 x g') :
    NewE g x g' := ⟨Nat.le_trans u.bo h.1, fun hb => h.2 (u.gr hb)⟩

theorem NewE.quiet {g g1 g' : Gen Map} {x : Nat} (h : NewE g x g1) (q : Quiet g1 g') : NewE g x g' :=
  ⟨h.1, fun hb => noInto_quiet q (h.2 hb)⟩

/-- **The block `+emit` made is fresh.** -/
theorem newE_emitted {g g' : Gen Map} {b : Blob} (hb : BlkN g b) (e1 : HoonMap.get g'.blocks g.bo = some b)
    (e2 : ∀ o', o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o') : NewE g g.bo g' :=
  ⟨Nat.le_refl _, fun hbg => noInto_emitted hbg hb e1 e2⟩

/-- **The entry across a step and a run from its end**: an old label the run returns is one of
`T1`, and at each of them the step has `EntNI T`. -/
theorem EntNI.pre {P : Gen Map → Prop} {T T1 : Nat → Prop} {g g1 g' : Gen Map} {x : Nat} (u : Up g g1 P)
    (hT : ∀ y, T1 y → EntNI T g y g1) (h : EntNI T1 g1 x g') : EntNI T g x g' := by
  refine ⟨fun hx0 => ?_, fun hb n => ?_⟩
  · by_cases hx : x < g1.bo
    · exact (hT x (h.1 hx)).1 hx0
    · exact absurd (Nat.lt_of_lt_of_le hx0 u.bo) hx
  · have hb1 := u.gr hb
    by_cases hx : x < g1.bo
    · exact h.2 hb1 ((hT x (h.1 hx)).2 hb n)
    · exact h.2 hb1 (noInto_ge hb1 (Nat.not_lt.mp hx))

/-- A step that returns an old label of `T` or a new one, and leaves the blocks. -/
theorem EntNI.same {T : Nat → Prop} {g g' : Gen Map} {x : Nat} (hb : g'.blocks = g.blocks) (hT : x < g.bo → T x) :
    EntNI T g x g' := ⟨hT, fun _ n k b' hk => n k b' (by rw [← hb]; exact hk)⟩

/-- **What a run returns**: a later world, in `%run` mode, a good `next`, and an `ok` state
(track L1: `HasGen.ok`, `True` at `Gen`).  Track W21: its entry, `EntNI` off the old labels `T`
it may return. -/
def Post {σ : Type} [HasGen σ Map] (Δ : Nat → Prop) (π : Nat → Nat) (T : Nat → Prop) (g : σ) (nex : NextL S)
    (g' : σ) : Prop :=
  ∃ π', UpW (HasGen.gen g) π (HasGen.gen g') π' ∧ (HasGen.gen g').drop = false ∧ NOK π' (HasGen.gen g') nex ∧
    HasGen.ok Δ g' ∧ EntNI T (HasGen.gen g) nex.th.there (HasGen.gen g')

theorem Post.of_up {σ : Type} [HasGen σ Map] {π : Nat → Nat} {T : Nat → Prop} {g g' : σ} {nex : NextL S}
    (h : Up (HasGen.gen g) (HasGen.gen g') ∧ (HasGen.gen g').drop = false ∧ NOK π (HasGen.gen g') nex ∧
      HasGen.ok Δ g' ∧ EntNI T (HasGen.gen g) nex.th.there (HasGen.gen g')) :
    Post Δ π T g nex g' := ⟨π, UpW.of_up h.1 π, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A step, then a run from its end that returns an old label of `T1` only where the step has
`EntNI T` (track W21). -/
theorem Post.trans {σ : Type} [HasGen σ Map] {π π1 : Nat → Nat} {T T1 : Nat → Prop} {g g1 g' : σ}
    {nex : NextL S} (w : UpW (HasGen.gen g) π (HasGen.gen g1) π1)
    (hT : ∀ y, T1 y → EntNI T (HasGen.gen g) y (HasGen.gen g1)) (h : Post Δ π1 T1 g1 nex g') :
    Post Δ π T g nex g' := by
  obtain ⟨π', w', d, n, k, e⟩ := h
  exact ⟨π', w.trans w', d, n, k, e.pre w.1 hT⟩

/-- A step, then a run from its end that returns a new label. -/
theorem Post.trans0 {σ : Type} [HasGen σ Map] {π π1 : Nat → Nat} {T : Nat → Prop} {g g1 g' : σ}
    {nex : NextL S} (w : UpW (HasGen.gen g) π (HasGen.gen g1) π1) (h : Post Δ π1 (fun _ => False) g1 nex g') :
    Post Δ π T g nex g' :=
  Post.trans w (fun _ h => h.elim) h

/-- **Every run of `R` returns**, from a state in `%run` mode with no tag at a label not made yet,
a good goal and an `ok` state (track L1), with a `Post` (track W10: over any state with a `Gen`
part, `HasGen`).  Track W20: `ok` off a set `Δ` (below the label counter), and so at the end.
Track W21: an old label it returns is one of the goal's targets (`GoalT`).  Track W28g: from the
complete block graph (`BGX`; the `%mean` epilogue's apartness reads it at the hint's sub-run). -/
def RunT {σ : Type} [HasGen σ Map] (R : CGoalL S → List Nat → StateT σ Option (NextL S)) : Prop :=
  ∀ {Δ : Nat → Prop} (π : Nat → Nat) (goal : CGoalL S) (region : List Nat) (g : σ), (HasGen.gen g).drop = false →
    Below (HasGen.gen g) → BGX (HasGen.gen g) → GOK π (HasGen.gen g) goal → HasGen.ok Δ g →
      Ret (R goal region) g (Post Δ π (GoalT goal) g)

/-! ## The arms at the invariant -/

section Arms
variable {π : Nat → Nat} {g : Gen Map}

/-- **`+set-tag` has the frame off any set that holds its label** (track W20). -/
theorem setTag_frOff {o : Nat} {region : List Nat} {g g' : Gen Map} {u : Unit}
    (e : (setTag o region : CM Map Unit) g = some (u, g')) {E : Nat → Prop} (hE : E o) : FrOff E g g' := by
  simp only [setTag, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  split
  · exact FrOff.of_eq rfl
  · refine ⟨Nat.le_refl _, fun _ h => h, fun x b hx _ ht eb => ⟨fun h' => ht ?_, b, [], eb, rfl, rfl, rfl⟩,
      Nat.le_refl _, fun _ h => h, ReachK.of_below (Nat.le_refl _) fun _ _ => rfl,
      fun _ => OldF.of_below (Nat.le_refl _) fun _ _ => rfl, fun h => ⟨h.1, h.2⟩⟩
    unfold HasT at h' ⊢
    simp only [HoonMap.get_put] at h'
    split at h'
    · rename_i hxo; exact absurd (hxo ▸ hE) hx
    · exact h'

/-- `+set-tag` returns; in `%run` mode the block has its tag.  It extends any growth from a state
whose label counter is at most `o` (the tag is put on a block made since). -/
theorem setTag_ret (o : Nat) (region : List Nat) (g : Gen Map) :
    Ret (setTag o region : CM Map Unit) g fun _ g' =>
      (∀ g0, Up g0 g → g0.bo ≤ o → o < g.bo → Up g0 g') ∧ g'.re = g.re ∧ g'.bo = g.bo ∧
        (g.drop = false → HasT g' o) ∧ g'.blocks = g.blocks ∧ ∀ o', HasT g o' → HasT g' o' := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [setTag, hd], fun _ u _ _ => u, rfl, rfl, fun h => (by rw [hd] at h; cases h), rfl, fun _ h => h⟩
  · have ht : ∀ o', HasT g o' → HasT { g with tags := HoonMap.put g.tags o region } o' := fun o' h => by
      unfold HasT at h ⊢
      simp only [HoonMap.get_put]
      split
      · rfl
      · exact h
    refine ⟨(), { g with tags := HoonMap.put g.tags o region }, by simp [setTag, hd],
      fun g0 u h0 h1 => Up.step u (k := o) h0 rfl (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h) (fun _ _ => rfl)
        (fun _ h => Or.inl h) (ht) (fun o' h => ?_) (fun _ _ h => h)
        (fun h => h.body (Nat.le_refl _) (fun _ b e => ⟨b, e, rfl, rfl⟩) (fun _ h => h))
        (fun _ h => gx_sub rfl (fun _ _ h => h) (fun _ h => h) h) (fun _ h => h)
        (fun a0 => (u.arg a0).step (Nat.le_refl _) (fun _ b e => Or.inl ⟨b, e, rfl⟩) (CondUp.of_eq rfl))
        (ReachK.of_below (Nat.le_refl _) fun _ _ => rfl) (fun _ _ => OldF.of_below (Nat.le_refl _) fun _ _ => rfl),
        rfl, rfl, fun _ => ?_, rfl, ht⟩
    · unfold HasT at h ⊢
      simp only [HoonMap.get_put] at h
      split at h
      · rename_i e; exact Or.inr ⟨Nat.le_of_eq e.symm, by rw [e]; exact h1⟩
      · exact Or.inl h
    · unfold HasT
      simp only [HoonMap.get_put, if_true, Option.isSome_some]

/-- The block `+emit` made, then tagged, is a label. -/
theorem lab_new {g g1 g2 : Gen Map} {body : List Pole} {th : Jmp}
    (e1 : HoonMap.get g1.blocks g.bo = some ⟨[], body, Termin.hop th⟩) (bo1 : g1.bo = g.bo + 1)
    (e2 : g2.blocks = g1.blocks) (bo2 : g2.bo = g1.bo) (t2 : HasT g2 g.bo) : Lab g2 g.bo :=
  ⟨by unfold HasB; rw [e2, e1]; rfl, t2, by omega, ⟨_, by rw [e2]; exact e1, rfl, _, rfl⟩⟩

/-- **`+copy` returns a fresh label** (track W21): the block it emits, then only ops in front of
bodies (`qm_copyLazyL`). -/
theorem copyL_newE {first : NextL S} {second : Lazy S} {g g' : Gen Map} {nex : NextL S} (hd : g.drop = false)
    (hb : BlkN g ⟨[], [], Termin.hop first.th⟩) (e : (copyL first second : CM Map (NextL S)) g = some (nex, g')) :
    NewE g nex.th.there g' := by
  unfold copyL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨laz, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨rfl, -, -, -, -, -, b1, n1⟩ := (emit_ret _ hd hb).at e1
  exact (newE_emitted hb b1 n1).quiet ((qm_copyLazyL _ _ _).q _ _ _ e2)

/-- **`+copy` at the invariant**; its label is fresh (track W21). -/
theorem copyN_ret {a : NextL S} {b : Lazy S} (hd : g.drop = false) (ha : NOK π g a) (hb : LOK π g b) :
    Ret (copyL a b : CM Map (NextL S)) g fun nex g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex ∧
      NewE g nex.th.there g' := by
  refine ((copyL_ret (Pl := Lab g) hd (fun _ h => h.1) ha.laz hb ha.args ha.th).spec fun _ _ e =>
    copyL_newE hd (blkN_hop ha.args ha.th) e).mono fun nex g' h => ?_
  obtain ⟨⟨u, w, e, b'⟩, fr⟩ := h
  exact ⟨u, u.drop.trans hd, ⟨by rw [e]; rfl, by rw [e]; exact b',
    LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w, ntat_eb (eb_lwf w) fr.1⟩, fr⟩

/-- **`+split` at the invariant.** -/
theorem splitN_ret {nex : NextL S} (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (splitL nex : CM Map (Lazy S × Lazy S × Nat)) g fun p g' =>
      Up g g' ∧ g'.drop = false ∧ LOK π g' p.1 ∧ LOK π g' p.2.1 ∧ HasB g' p.2.2 ∧
        EB g.bo p.1 ∧ EB g.bo p.2.1 ∧ p.2.2 = g.bo := by
  refine (splitL_ret (Pl := Lab g) hd (fun _ h => h.1) hn.laz hn.args hn.th).mono fun p g' h => ?_
  obtain ⟨u, w1, w2, e, b'⟩ := h
  exact ⟨u, u.drop.trans hd, LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w1,
    LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w2, by rw [e]; exact b', eb_lwf w1, eb_lwf w2, e⟩

/-- **`+into` at the invariant**, at an axis that is not `0`. -/
theorem intoN_ret {axe : Nat} (ha : axe ≠ 0) {nex : NextL S} (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) g fun p g' =>
      Up g g' ∧ g'.drop = false ∧ LOK π g' p.1 ∧ LOK π g' p.2.1 ∧ HasB g' p.2.2 ∧
        EB g.bo p.1 ∧ EB g.bo p.2.1 ∧ p.2.2 = g.bo := by
  refine (intoL_ret (Pl := Lab g) ha hd (fun _ h => h.1) hn.laz hn.args hn.th).mono fun p g' h => ?_
  obtain ⟨u, w1, w2, e, b'⟩ := h
  exact ⟨u, u.drop.trans hd, LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w1,
    LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w2, by rw [e]; exact b', eb_lwf w1, eb_lwf w2, e⟩

/-- **`+past` at the invariant**, where `+hinted` returns on the formula: the `next` itself, or
its need parked in a bond behind a new tagged block (track W25: then its target is that block). -/
theorem pastL_ret {cod : Bell → Option Bool} {nex : NextL S} {nom : Nomm} {region : List Nat} (hd : g.drop = false)
    (hn : NOK π g nex) (hh : (hinted cod nom).isSome = true) :
    Ret (pastL cod nex nom region : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' ∧
      (nex'.th.there = nex.th.there ∨ g.bo ≤ nex'.th.there) := by
  unfold pastL
  split
  · exact Ret.pure ⟨Up.refl g, hd, hn, Or.inl rfl⟩
  · split
    · rename_i h; rw [h] at hh; cases hh
    · exact Ret.pure ⟨Up.refl g, hd, hn, Or.inl rfl⟩
    · refine Ret.bind (emit_ret _ hd (blkN_hop hn.args hn.th)) fun o g1 h1 => ?_
      obtain ⟨rfl, u1, b1, r1, bo1, -, e1, -⟩ := h1
      refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
      obtain ⟨u2, r2, bo2, t2, e2, -⟩ := h2
      have u : Up g g2 := u2 g u1 (Nat.le_refl _) (by omega)
      have lab : Lab g2 g.bo := lab_new e1 bo1 e2 bo2 (t2 (u1.drop.trans hd))
      have hl := (lwf_iff _).mp (hn.laz.up u)
      refine Ret.pure ⟨u, u.drop.trans hd, ⟨rfl, lab.1, ?_, ntat_none rfl _⟩, Or.inr (Nat.le_refl _)⟩
      show LWf _ _ _ _
      rw [lwf_mk, BWf, lwf_mk]
      exact ⟨sok_bunt _, by rw [FWf]; trivial, lab, ⟨hl.1, hl.2.1, by rw [BWf]; trivial⟩, hl.2.2⟩

/-- **`+past-if` at the invariant.** -/
theorem pastIfL_ret {snd : Nomm → NeedOrd → Bool} {nex : NextL S} {nom : Nomm} {region : List Nat}
    (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (pastIfL snd nex nom region : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' := by
  unfold pastIfL
  split
  · exact Ret.pure ⟨Up.refl g, hd, hn⟩
  · refine Ret.bind (emit_ret _ hd (blkN_hop hn.args hn.th)) fun o g1 h1 => ?_
    obtain ⟨rfl, u1, b1, r1, bo1, -, e1, -⟩ := h1
    refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
    obtain ⟨u2, r2, bo2, t2, e2, -⟩ := h2
    have u : Up g g2 := u2 g u1 (Nat.le_refl _) (by omega)
    have lab : Lab g2 g.bo := lab_new e1 bo1 e2 bo2 (t2 (u1.drop.trans hd))
    have hl := (lwf_iff _).mp (hn.laz.up u)
    refine Ret.pure ⟨u, u.drop.trans hd, rfl, lab.1, ?_, ntat_none rfl _⟩
    show LWf _ _ _ _
    rw [lwf_mk, BWf, lwf_mk]
    exact ⟨sok_bunt _, hl.2.1, lab, ⟨hl.1, by rw [FWf]; trivial, by rw [BWf]; trivial⟩, hl.2.2⟩

/-- **`+lazy-bound` at the invariant** (its assert is step 1); its root is `*sure` (track W25). -/
theorem lazyBound_ret {nex : NextL S} {region : List Nat} (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (lazyBound nex region : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' ∧
      nex'.laz.sure.ned = Need.none := by
  unfold lazyBound
  refine Ret.bind (emit_ret _ hd (blkN_hop hn.args hn.th)) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, bo1, -, e1, -⟩ := h1
  refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
  obtain ⟨u2, r2, bo2, t2, e2, -⟩ := h2
  have u : Up g g2 := u2 g u1 (Nat.le_refl _) (by omega)
  have lab : Lab g2 g.bo := lab_new e1 bo1 e2 bo2 (t2 (u1.drop.trans hd))
  rw [if_pos hn.args]
  refine Ret.pure ⟨u, u.drop.trans hd, ⟨rfl, lab.1, ?_, ntat_none rfl _⟩, rfl⟩
  show LWf _ _ _ _
  rw [lwf_mk, BWf, BWf]
  exact ⟨sok_bunt _, by rw [FWf]; trivial, lab, hn.laz.up u, trivial⟩

/-- **`+simple-next` at the invariant**; its label is the goal's target or fresh (track W21). -/
theorem simpleNextL_ret {goal : CGoalL S} (hd : g.drop = false) (hg : GOK π g goal) :
    Ret (simpleNextL goal : CM Map (NextL S)) g fun nex g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex ∧
      EntNI (GoalT goal) g nex.th.there g' := by
  cases goal with
  | next laz th => exact Ret.pure ⟨Up.refl g, hd, hg, EntNI.same rfl fun _ => rfl⟩
  | done =>
    unfold simpleNextL
    refine Ret.bind (ret_re g) fun r g1 e => ?_
    obtain ⟨rfl, hg1⟩ := e
    have u0 : Up g g1 := by rw [hg1]; exact (OnlyRe.succ g).up
    have r1 : g1.re = g.re + 1 := by rw [hg1]
    refine Ret.bind (emit_ret _ (u0.drop.trans hd) (blkN_nil rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨rfl, u2, b2, r2, -, -, e2, n2⟩ := h2
    exact Ret.pure ⟨u0.trans u2, u2.drop.trans (u0.drop.trans hd), ⟨rfl, b2, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩,
      ((newE_emitted (blkN_nil rfl rfl) e2 n2).pre u0).ent⟩
  | pick z o =>
    unfold simpleNextL
    refine Ret.bind (ret_re g) fun r g1 e => ?_
    obtain ⟨rfl, hg1⟩ := e
    have u0 : Up g g1 := by rw [hg1]; exact (OnlyRe.succ g).up
    have r1 : g1.re = g.re + 1 := by rw [hg1]
    have hb : BlkN g1 ⟨[], [], Termin.brn g.re z o⟩ :=
      blkN_two rfl rfl hg.1.1 (u0.blocks _ hg.1.2) hg.2.1 (u0.blocks _ hg.2.2)
    refine Ret.bind (emit_ret _ (u0.drop.trans hd) hb) fun o g2 h2 => ?_
    obtain ⟨rfl, u2, b2, r2, -, -, e2, n2⟩ := h2
    exact Ret.pure ⟨u0.trans u2, u2.drop.trans (u0.drop.trans hd), ⟨rfl, b2, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩,
      ((newE_emitted hb e2 n2).pre u0).ent⟩

/-- **`+bomb` at the invariant**; its label is fresh (track W21). -/
theorem bombL_ret (miss : Option Nat) (hd : g.drop = false) (hm : ∀ x, miss = some x → HasB g x) :
    Ret (bombL miss : CM Map (NextL S)) g fun nex g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex ∧
      NewE g nex.th.there g' := by
  unfold bombL
  refine Ret.bind (emit_ret _ hd (blkN_bom hm)) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, -, -, -, e1, n1⟩ := h1
  exact Ret.pure ⟨u1, u1.drop.trans hd, ⟨rfl, b1, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩, newE_emitted (blkN_bom hm) e1 n1⟩

/-- **`+kerf` at the invariant**: a block that is there and a register below the counter. -/
theorem kerfN_ret {nex : NextL S} (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (kerf nex : CM Map (Nat × Nat)) g fun p g' => Up g g' ∧ g'.drop = false ∧ HasB g' p.1 ∧ p.2 < g'.re := by
  refine (kerf_ret hd (lok_nodes hn.laz).1 (lok_nodes hn.laz).2 hn.args hn.th).mono fun p g' h => ?_
  obtain ⟨rfl, d, u, b, lt, -⟩ := h
  exact ⟨u, d, b, lt⟩

/-- **`+mede` at the invariant**, over a lift, a walk and a crash step (track W11: `CM` and `CMS`). -/
theorem medeN_ret {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {walk : (Nat → Sure S → StateT σ Option Unit) → Nat → Lazy S → StateT σ Option Unit}
    {cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit} (hl : LiftRet lf) (hw : WalkRet walk) (hc : CrashRet cr)
    (som : Noun) {nex : NextL S} {g : σ} (hd : (HasGen.gen g).drop = false) (hn : NOK π (HasGen.gen g) nex)
    (hk : HasGen.ok Δ g) :
    Ret (medeLT lf walk cr nex.th som nex.laz) g fun o g' =>
      Up (HasGen.gen g) (HasGen.gen g') ∧ (HasGen.gen g').drop = false ∧ HasB (HasGen.gen g') o ∧ HasGen.ok Δ g' := by
  refine (medeL_ret hl hw hc nex.th som hd (lok_nodes hn.laz).1
    (lok_nodes hn.laz).2 hn.args hn.th hk).mono fun o g' h => ?_
  obtain ⟨rfl, d, u, b, k⟩ := h
  exact ⟨u, d, b, k⟩

/-- **`+collapse-lazy-atom` at the invariant**, over a lift, a walk and a crash step (track W11):
`ColRet` of `collapseLT` (`colRet_M`, `colRet_S`). -/
theorem collapseN_ret {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {walk : (Nat → Sure S → StateT σ Option Unit) → Nat → Lazy S → StateT σ Option Unit}
    {cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit} (hl : LiftRet lf) (hw : WalkRet walk) (hc : CrashRet cr)
    {nex : NextL S} {g : σ} (hd : (HasGen.gen g).drop = false) (hn : NOK π (HasGen.gen g) nex)
    (hk : HasGen.ok Δ g) :
    Ret (collapseLT lf walk cr nex) g fun a g' =>
      Up (HasGen.gen g) (HasGen.gen g') ∧ (HasGen.gen g').drop = false ∧
        (∀ r o, a = some (r, o) → HasB (HasGen.gen g') o) ∧ (noneEquivalentL nex.laz = false → a ≠ Option.none) ∧
        HasGen.ok Δ g' := by
  refine (collapse_ret hl hw hc hd hn.args (lok_nodes hn.laz).1 hn.th
    (lok_nodes hn.laz).2 hn.nt hk).mono fun _ g' h => ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **`+lazy-shut` at the invariant**: the need itself, or one register after `+kern`. -/
theorem lazyShut_ret {o : Nat} {laz : Lazy S} (hd : g.drop = false) (hb : HasB g o) (hn : LOK π g laz) :
    Ret (lazyShut o laz : CM Map (Lazy S)) g fun l g' => Up g g' ∧ g'.drop = false ∧ LOK π g' l := by
  unfold lazyShut
  split
  · exact Ret.pure ⟨Up.refl g, hd, hn⟩
  · obtain ⟨n1, n2⟩ := lok_nodes hn
    refine Ret.bind (kern_ret (o := o) hd ⟨⟨n1.1.1, n1.1.2, hb, fun h => absurd rfl h⟩,
      fun e he => ⟨(n1.2 e he).1, (n1.2 e he).2, (n2 e he).1, fun _ => (n2 e he).2⟩⟩) fun r g' h => ?_
    obtain ⟨rfl, d, lt, u, -⟩ := h
    exact Ret.pure ⟨u, d, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt⟩⟩

/-- **`+past-fork` keeps a good need** (each branch's need bound at the branch's own label). -/
theorem pastFork_wf {cod : Bell → Option Bool} {laz l' : Lazy S} {nom : Nomm} (hn : LOK π g laz)
    (h : pastFork cod laz nom = some l') : LOK π g l' := by
  rcases pastFork_inv h with rfl | rfl
  · exact hn
  · have hl := (lwf_iff _).mp hn
    show LWf _ _ _ _
    rw [pastWrapL, lwf_mk, fwf_iff]
    refine ⟨hl.1, fun e he => ?_, hl.2.2⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    have f0 := (fwf_iff _).mp hl.2.1 e0 he0
    refine ⟨f0.1, ?_, ?_⟩
    · rw [lwf_mk, BWf, BWf]; exact ⟨sok_bunt _, by rw [FWf]; trivial, f0.1.1, f0.2.1, trivial⟩
    · rw [lwf_mk, BWf, BWf]; exact ⟨sok_bunt _, by rw [FWf]; trivial, f0.1.2.1, f0.2.2, trivial⟩

end Arms

/-! ## The tail of a case with two parts -/

/-- **The shape most cases end in**: a first step `mq` (the run of the second part), `+past` over
the first part, the run of the first part under `%next Lp` into it, `+copy`. -/
def tailM {σ : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (cod : Bell → Option Bool)
    (rp : CGoalL S → List Nat → StateT σ Option (NextL S)) (p : Nomm)
    (region : List Nat) (mq : StateT σ Option (NextL S)) (Lp : Lazy S) : StateT σ Option (NextL S) := do
  let nexB ← mq
  let nexB ← lf (pastL cod nexB p region)
  let nexA ← rp (CGoalL.next Lp nexB.th) region
  lf (copyL nexA nexB.laz)

section Frames
variable {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}

/-- A run into a good `next`, then `+copy` of a good need kept aside (track W10: over any lift
`lf` of `CM` that returns, `LiftRet`; `CM` itself is `liftRet_id`). -/
theorem runCopyT (hl : LiftRet lf) {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp)
    {π : Nat → Nat} {g : σ} {region : List Nat} {Lp Lb : Lazy S} {th : Jmp} (hd : (HasGen.gen g).drop = false)
    (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) (np : NOK π (HasGen.gen g) ⟨Lp, th⟩)
    (nb : LOK π (HasGen.gen g) Lb) (hk : HasGen.ok Δ g) {T : Nat → Prop} :
    Ret (rp (CGoalL.next Lp th) region >>= fun nexA => lf (copyL nexA Lb)) g (Post Δ π T g) := by
  refine Ret.bind (hp π (CGoalL.next Lp th) region g hd hf hx np hk) fun nexA g3 h3 => ?_
  obtain ⟨π2, w3, d3, n3, k3, -⟩ := h3
  refine (hl.ok (copyN_ret d3 n3 (nb.upw w3)) k3 (fun _ _ h => h.1.frOff)
    (fb_copyL fun e he => Or.inr ((lok_nodes n3.laz).2 e he).2)).mono fun nex g4 h4 => ?_
  exact ⟨π2, w3.trans (UpW.of_up h4.1.1 π2), h4.1.2.1, h4.1.2.2.1, h4.2, (h4.1.2.2.2.pre w3.1).ent⟩

/-- **The tail returns**, from the totality of its first step and of the run of the first part:
the need of the first part, kept aside across the first step, is still good (`LOK.upw`), and so
is the second's across the first's run. -/
theorem tailT (hl : LiftRet lf) {cod : Bell → Option Bool} {rp : CGoalL S → List Nat → StateT σ Option (NextL S)}
    {p : Nomm} (hp : RunT rp) (hh : (hinted cod p).isSome = true) {π : Nat → Nat} {g : σ}
    {region : List Nat} {mq : StateT σ Option (NextL S)} {Lp : Lazy S} (hd : (HasGen.gen g).drop = false)
    (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) {T' : Nat → Prop} (hq : Ret mq g (Post Δ π T' g))
    (np : LOK π (HasGen.gen g) Lp)
    (nt : ∀ x, T' x → NTat Lp x) {T : Nat → Prop} : Ret (tailM lf cod rp p region mq Lp) g (Post Δ π T g) := by
  unfold tailM
  refine Ret.bind hq fun nexB g1 h1 => ?_
  obtain ⟨π1, w1, d1, n1, k1, e1⟩ := h1
  refine Ret.bind (hl.ok (pastL_ret d1 n1 hh) k1 (fun _ _ h => h.1.frOff) (fb_pastL _ _ _ _)) fun nexB' g2 h2 => ?_
  obtain ⟨⟨u2, d2, n2, t2⟩, k2⟩ := h2
  have w2 : UpW (HasGen.gen g) π (HasGen.gen g2) π1 := w1.trans (UpW.of_up u2 π1)
  -- (a-w): the first part's need meets the second's target, an old one of `T'` or a new label
  have eb := eb_lwf np
  have nt2 : NTat Lp nexB'.th.there := by
    by_cases hx : nexB.th.there < (HasGen.gen g).bo
    · exact (nt _ (e1.1 hx)).retarget eb (t2.imp id fun h => Nat.le_trans w1.1.bo h)
    · exact ntat_eb eb (t2.elim (fun h => by rw [h]; exact Nat.not_lt.mp hx) fun h => Nat.le_trans w1.1.bo h)
  exact (runCopyT hl (Lp := Lp) (th := nexB'.th) hp d2 (w2.1.below hf) (w2.1.bgx hx) ⟨n2.args, n2.th, np.upw w2, nt2⟩
    n2.laz k2).mono
    fun nex g' h => Post.trans0 w2 h

end Frames

/-- A fresh register. -/
theorem ret_re' (g : Gen Map) :
    Ret (re : CM Map Nat) g fun r g' => r = g.re ∧ Up g g' ∧ g'.re = g.re + 1 ∧ g'.drop = g.drop :=
  ⟨_, _, rfl, rfl, (OnlyRe.succ g).up, rfl, rfl⟩

/-- A block, then a run into it for one register. -/
theorem emitRunT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl : LiftRet lf)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) {π : Nat → Nat} {g : σ}
    {region : List Nat} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) {r : Nat}
    (hr : r < (HasGen.gen g).re) (b : Blob) (hb : BlkN (HasGen.gen g) b) (hk : HasGen.ok Δ g) {T : Nat → Prop} :
    Ret (lf (emit b) >>= fun o => rp (CGoalL.next (ofSure (lazyReg r)) (jmp0 o)) region) g (Post Δ π T g) := by
  refine Ret.bind (hl.ok (emit_ret b hd hb) hk (fun _ _ h => h.2.1.frOff) (FB.emit' _)) fun o g1 h1 => ?_
  obtain ⟨⟨rfl, u1, b1, r1, -, -, e1, n1⟩, k1⟩ := h1
  exact (hp π (CGoalL.next (ofSure (lazyReg r)) (jmp0 (HasGen.gen g).bo)) region g1 (u1.drop.trans hd) (u1.below hf)
    (u1.bgx hx) (show NOK π (HasGen.gen g1) ⟨_, _⟩ from ⟨rfl, b1, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩) k1).mono
    fun nex g' h => Post.trans (UpW.of_up u1 π) (fun y hy => by
      subst hy; exact (newE_emitted hb e1 n1).ent) h

/-- `+forl` returns. -/
theorem forl_ret (r o : Nat) {g : Gen Map} (hd : g.drop = false) (ho : HasB g o) :
    Ret (forl r o : CM Map (Nat × Nat)) g fun x g' => Up g g' ∧ g'.drop = false ∧ HasB g' x.1 ∧ HasB g' x.2 := by
  unfold forl
  refine Ret.bind (ret_re' g) fun r0 g1 h1 => ?_
  obtain ⟨rfl, u1, q1, d1⟩ := h1
  refine Ret.bind (ret_re' g1) fun r1 g2 h2 => ?_
  obtain ⟨rfl, u2, q2, d2⟩ := h2
  have dd2 : g2.drop = false := d2.trans (d1.trans hd)
  refine Ret.bind (emit_ret _ dd2 (blkN_hop rfl ((u1.trans u2).blocks _ ho))) fun barg g3 h3 => ?_
  obtain ⟨rfl, u3, -, q3, bo3, -, e3, -⟩ := h3
  have d3 := u3.drop.trans dd2
  refine Ret.bind (emit_ret _ d3 (blkN_hopP e3 (List.cons_ne_nil _ _) fun x hx => by
    simp only [List.mem_singleton, Option.some.injEq] at hx; omega)) fun if0 g4 h4 => ?_
  obtain ⟨rfl, u4, b4, q4, -, -, -, ne4⟩ := h4
  have e4 : HoonMap.get g4.blocks g2.bo = some ⟨[r], [], Termin.hop (jmp0 o)⟩ := by
    rw [ne4 _ (by omega)]; exact e3
  refine Ret.bind (emit_ret _ (u4.drop.trans d3) (blkN_hopP e4 (List.cons_ne_nil _ _) fun x hx => by
    simp only [List.mem_singleton, Option.some.injEq] at hx; omega)) fun if1 g5 h5 => ?_
  exact Ret.pure ⟨(((u1.trans u2).trans u3).trans u4).trans h5.2.1, h5.2.1.drop.trans (u4.drop.trans d3),
    h5.2.1.blocks _ b4, h5.2.2.1⟩

/-- The two `%done` blocks of a loobean. -/
theorem doneBlocks_ret {g : Gen Map} (hd : g.drop = false) :
    Ret (doneBlocks : CM Map (Nat × Nat)) g fun x g' => Up g g' ∧ g'.drop = false ∧ HasB g' x.1 ∧ HasB g' x.2 := by
  unfold doneBlocks
  refine Ret.bind (ret_re' g) fun r0 g1 h1 => ?_
  obtain ⟨-, u1, -, d1⟩ := h1
  refine Ret.bind (ret_re' g1) fun r1 g2 h2 => ?_
  obtain ⟨-, u2, -, d2⟩ := h2
  have dd2 : g2.drop = false := d2.trans (d1.trans hd)
  refine Ret.bind (emit_ret _ dd2 (blkN_nil rfl rfl)) fun o0 g3 h3 => ?_
  refine Ret.bind (emit_ret _ (h3.2.1.drop.trans dd2) (blkN_nil rfl rfl)) fun o1 g4 h4 => ?_
  exact Ret.pure ⟨((u1.trans u2).trans h3.2.1).trans h4.2.1, h4.2.1.drop.trans (h3.2.1.drop.trans dd2),
    h4.2.1.blocks _ h3.2.2.1, h4.2.2.1⟩

/-- **The frame of a kept hint**: the epilogue block, the run of the hinted formula into it,
`+lazy-bound`, the prologue block, then what the case does with the two (`K`). -/
theorem hintFrameT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl : LiftRet lf)
    {rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hq : RunT rq) {π : Nat → Nat} {g : σ}
    {region : List Nat} {nex : NextL S} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g))
    (hx : BGX (HasGen.gen g)) (hn : NOK π (HasGen.gen g) nex) (eops pops : List Pole) {K : NextL S → Nat → StateT σ Option (NextL S)}
    (hK : ∀ (π' : Nat → Nat) (g' : σ) (nexFol : NextL S) (prol : Nat), UpW (HasGen.gen g) π (HasGen.gen g') π' →
      (HasGen.gen g').drop = false → NOK π' (HasGen.gen g') nexFol → nexFol.laz.sure.ned = Need.none →
      HasB (HasGen.gen g') prol → HasGen.ok (fun x => Δ x ∨ x = (HasGen.gen g).bo) g' →
      Ret (K nexFol prol) g' (Post Δ π' (· = prol) g')) (hk : HasGen.ok Δ g) {T : Nat → Prop} :
    Ret (lf (emit ⟨[], eops, Termin.hop nex.th⟩) >>= fun epil =>
      rq (CGoalL.next nex.laz (jmp0 epil)) region >>= fun nexFol1 =>
      lf (lazyBound nexFol1 region) >>= fun nexFol2 =>
      lf (emit ⟨[], pops, Termin.hop nexFol2.th⟩) >>= fun prol => K nexFol2 prol) g (Post Δ π T g) := by
  -- the run into the epilogue is off it too: no label its soft entries read is the epilogue (track W20)
  refine Ret.bind (hl (emit_ret _ hd (blkN_hop hn.args hn.th))) fun epil g1 h1 => ?_
  obtain ⟨⟨rfl, u1, b1, r1, -⟩, t1⟩ := h1
  have k1 : HasGen.ok (fun x => Δ x ∨ x = (HasGen.gen g).bo) g1 := HasGen.ok_mono (t1.grow hk u1.frOff (FB.emit' _))
    fun x h => h.elim Or.inl fun e => Or.inr ⟨Nat.le_of_eq e.symm, by have := (u1.below hf) _ (Or.inl b1); omega⟩
  have d1 := u1.drop.trans hd
  refine Ret.bind (hq π (CGoalL.next nex.laz (jmp0 (HasGen.gen g).bo)) region g1 d1 (u1.below hf) (u1.bgx hx)
    (show NOK π (HasGen.gen g1) ⟨_, _⟩ from ⟨rfl, b1, hn.laz.up u1, ntat_eb (eb_lwf hn.laz) (Nat.le_refl _)⟩) k1)
    fun nexFol1 g2 h2 => ?_
  obtain ⟨π1, w2, d2, n2, k2, -⟩ := h2
  refine Ret.bind (hl.ok (lazyBound_ret d2 n2) k2 (fun _ _ h => h.1.frOff) (fb_lazyBound _ _)) fun nexFol2 g3 h3 => ?_
  obtain ⟨⟨u3, d3, n3, rt3⟩, k3⟩ := h3
  refine Ret.bind (hl.ok (emit_ret _ d3 (blkN_hop n3.args n3.th)) k3 (fun _ _ h => h.2.1.frOff) (FB.emit' _))
    fun prol g4 h4 => ?_
  obtain ⟨⟨rfl, u4, b4, r4, -, -, e4, ne4⟩, k4⟩ := h4
  have W : UpW (HasGen.gen g) π (HasGen.gen g4) π1 :=
    ((UpW.of_up u1 π).trans w2).trans (UpW.of_up (u3.trans u4) π1)
  -- the prologue is fresh from the start (track W21)
  have F : NewE (HasGen.gen g) (HasGen.gen g3).bo (HasGen.gen g4) :=
    (newE_emitted (blkN_hop n3.args n3.th) e4 ne4).pre ((u1.trans w2.1).trans u3)
  exact (hK π1 g4 nexFol2 (HasGen.gen g3).bo W (u4.drop.trans d3) (n3.up u4) rt3 b4 k4).mono fun nex' g' h =>
    Post.trans W (fun y hy => by subst hy; exact F.ent) h

/-! ## The case `%2` -/

/-- **`+need-ord-alloc-regs` returns** on such a need, with registers below the new counter. -/
theorem needOrdAllocRegs_ret : ∀ (ord : NeedOrd) (g : Gen Map), OrdAlloc ord →
    Ret (needOrdAllocRegs ord : CM Map Need) g fun ned g' =>
      OnlyRe g g' ∧ NB g'.re ned ∧ (ned = Need.none ↔ ord = NeedOrd.none) := by
  intro ord
  induction ord with
  | none => intro g _; exact Ret.pure ⟨OnlyRe.refl g, nb_none _, by simp⟩
  | this => intro g _; exact ⟨_, _, rfl, OnlyRe.succ g, nb_this (Nat.lt_succ_self _), by simp⟩
  | pair p q ihp ihq =>
    intro g ha
    unfold needOrdAllocRegs
    refine Ret.bind (ihp g ha.1) fun h g1 h1 => ?_
    refine Ret.bind (ihq g1 ha.2.1) fun t g2 h2 => ?_
    rw [if_neg (fun hc => ha.2.2 ⟨h1.2.2.mp hc.1, h2.2.2.mp hc.2⟩)]
    refine Ret.pure ⟨h1.1.trans h2.1, fun x hx => ?_, by simp⟩
    rcases hx with hx | hx
    · exact Nat.lt_of_lt_of_le (h1.2.1 x hx) h2.1.le
    · exact h2.2.1 x hx
  | both p q ihp ihq =>
    intro g ha
    unfold needOrdAllocRegs
    refine Ret.bind (ret_re g) fun r g0 e => ?_
    obtain ⟨rfl, hg0⟩ := e
    have o0 : OnlyRe g g0 := by rw [hg0]; exact OnlyRe.succ g
    have r0 : g0.re = g.re + 1 := by rw [hg0]
    clear hg0
    refine Ret.bind (ihp g0 ha.1) fun h g1 h1 => ?_
    refine Ret.bind (ihq g1 ha.2.1) fun t g2 h2 => ?_
    rw [if_neg (fun hc => ha.2.2 ⟨h1.2.2.mp hc.1, h2.2.2.mp hc.2⟩)]
    refine Ret.pure ⟨(o0.trans h1.1).trans h2.1, fun x hx => ?_, by simp⟩
    have l1 := h1.1.le
    have l2 := h2.1.le
    rcases hx with hx | hx | hx
    · omega
    · exact Nat.lt_of_lt_of_le (h1.2.1 x hx) l2
    · exact h2.2.1 x hx

/-! ## The frame: fresh blocks, and writes only at `W` -/

/-- **`g'` adds only fresh blocks and writes only at labels in `W`**: the counters do not fall, the
mode stays, a block that is there stays there, and a block below the old label counter off `W` is
the same. -/
structure ExtW (W : Nat → Prop) (g g' : Gen Map) : Prop where
  re : g.re ≤ g'.re
  bo : g.bo ≤ g'.bo
  drop : g'.drop = g.drop
  has : ∀ x, HasB g x → HasB g' x
  old : ∀ x, x < g.bo → ¬ W x → HoonMap.get g'.blocks x = HoonMap.get g.blocks x

namespace ExtW
variable {W W' : Nat → Prop}

theorem refl (g : Gen Map) : ExtW W g g :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun _ h => h, fun _ _ _ => rfl⟩

theorem trans {a b c : Gen Map} (h1 : ExtW W a b) (h2 : ExtW W b c) : ExtW W a c :=
  ⟨Nat.le_trans h1.re h2.re, Nat.le_trans h1.bo h2.bo, h2.drop.trans h1.drop, fun x h => h2.has x (h1.has x h),
   fun x hx hw => (h2.old x (Nat.lt_of_lt_of_le hx h1.bo) hw).trans (h1.old x hx hw)⟩

theorem mono {g g' : Gen Map} (h : ExtW W g g') (hW : ∀ x, W x → W' x) : ExtW W' g g' :=
  ⟨h.re, h.bo, h.drop, h.has, fun x hx hw => h.old x hx (fun w => hw (hW x w))⟩

theorem onlyRe {g g' : Gen Map} (h : OnlyRe g g') : ExtW W g g' := by
  obtain ⟨k, rfl, l⟩ := h
  exact ⟨l, Nat.le_refl _, rfl, fun _ h => h, fun _ _ _ => rfl⟩

theorem emitted (g : Gen Map) (b : Blob) : ExtW W g (g.emitted b) := by
  refine ⟨Nat.le_refl _, Nat.le_succ _, rfl, fun x h => ?_, fun x hx _ => ?_⟩
  · unfold HasB at h ⊢
    simp only [Gen.emitted]
    split
    · exact h
    · rw [HoonMap.get_put]; split
      · rfl
      · exact h
  · simp only [Gen.emitted]
    split
    · rfl
    · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hx)]

end ExtW

/-- The state after `+emir a b`. -/
theorem emir_apply (a : Nat) (b : Blob) (g : Gen Map) :
    (emir a b : CM Map Unit) g = some ((), if g.drop then g else { g with blocks := HoonMap.put g.blocks a b }) := rfl

theorem extW_emir (a : Nat) (b : Blob) (g : Gen Map) :
    ExtW (· = a) g (if g.drop then g else { g with blocks := HoonMap.put g.blocks a b }) := by
  split
  · exact ExtW.refl g
  · refine ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun x h => ?_, fun x _ hw => ?_⟩
    · unfold HasB at h ⊢
      simp only [HoonMap.get_put]; split
      · rfl
      · exact h
    · simp only [HoonMap.get_put, if_neg hw]

theorem ret_emit (b : Blob) (g : Gen Map) {W : Nat → Prop} :
    Ret (emit b : CM Map Nat) g fun o g' => o = g.bo ∧ g' = g.emitted b ∧ ExtW W g g' :=
  ⟨_, _, emit_apply b g, rfl, rfl, ExtW.emitted g b⟩

theorem ret_reW (g : Gen Map) {W : Nat → Prop} :
    Ret (re : CM Map Nat) g fun r g' => r = g.re ∧ g'.re = g.re + 1 ∧ ExtW W g g' :=
  ⟨_, _, rfl, rfl, rfl, ExtW.onlyRe (OnlyRe.succ g)⟩

/-- The register `r` is not the register at the top of `ned` (what `+mono-try-call` asserts). -/
def TopNe (r : Nat) : Need → Prop
  | Need.this rn => r ≠ rn
  | Need.both rn _ _ => r ≠ rn
  | _ => True

theorem topNe_of_le {r n : Nat} {ned : Need} (hb : NB n ned) (hr : n ≤ r) : TopNe r ned := by
  cases ned with
  | this rn => exact fun e => by have := hb rn rfl; omega
  | both rn h t => exact fun e => by have := hb rn (Or.inl rfl); omega
  | none => trivial
  | pair h t => trivial

theorem topNe_of_ge {r n : Nat} {ned : Need} (hb : ∀ x, NMem ned x → n ≤ x) (hr : r < n) : TopNe r ned := by
  cases ned with
  | this rn => exact fun e => by have := hb rn rfl; omega
  | both rn h t => exact fun e => by have := hb rn (Or.inl rfl); omega
  | none => trivial
  | pair h t => trivial

theorem topNe_of_not_mem {r : Nat} {ned : Need} (h : ¬ NMem ned r) : TopNe r ned := by
  cases ned with
  | this rn => exact fun e => h (by simp [NMem, e])
  | both rn hh t => exact fun e => h (by simp [NMem, e])
  | none => trivial
  | pair hh t => trivial

/-- **`+mono-try-call`'s loop returns** where the registers of the need are made and the noun's
register is not at its top (its asserts `?< =(r rn)`; below, the registers are fresh): it adds only
fresh blocks (`ExtW`, any `W`); where its block `o` and `fail` are there, it grows the state (`Up`),
and its answer is `o` with the state kept, or a block no block leads to (the last block it emits;
track W15's `monoTryLoop_into`, folded in; track W19: W17's `monoTryLoop_ext` folded in, the
premise `¬ NMem ned r` weakened to `TopNe r ned`). -/
theorem monoTryLoop_ret (fail : Nat) {W : Nat → Prop} : ∀ (ned : Need) (r o : Nat) (g : Gen Map), NB g.re ned →
    TopNe r ned → Ret (monoTryLoop fail ned r o : CM Map Nat) g fun o' g' => ExtW W g g' ∧
      (g.drop = false → HasB g o → HasB g fail →
        Up g g' ∧ g'.drop = false ∧ HasB g' o' ∧ ((o' = o ∧ g' = g) ∨ (BG g → NoInto g' o')))
  | Need.none, r, o, g, _, _ => by
    unfold monoTryLoop
    exact Ret.pure ⟨ExtW.refl g, fun hd hb _ => ⟨Up.refl g, hd, hb, Or.inl ⟨rfl, rfl⟩⟩⟩
  | Need.this rn, r, o, g, _, ht => by
    unfold monoTryLoop
    rw [if_neg ht]
    refine ((ret_emit _ g (W := W)).spec fun _ _ e => e).mono fun o' g' h => ⟨h.1.2.2, fun hd hb _ => ?_⟩
    obtain ⟨rfl, u, b, -, -, -, e1, e2⟩ := (emit_ret _ hd (blkN_hop rfl hb)).at h.2
    exact ⟨u, u.drop.trans hd, b, Or.inr fun hbg => noInto_emitted hbg (blkN_hop rfl hb) e1 e2⟩
  | Need.pair h t, r, o, g, hnb, _ => by
    unfold monoTryLoop
    refine Ret.bind (ret_re g) fun rt g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (ret_re _) fun rh g2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    have o2 := (OnlyRe.succ g).trans (OnlyRe.succ _)
    refine Ret.bind (monoTryLoop_ret fail (W := W) t _ o _ (NB.mono (fun y hy => hnb y (Or.inr hy)) o2.le)
      (topNe_of_le (fun y hy => hnb y (Or.inr hy)) (Nat.le_refl _))) fun ot g3 h3 => ?_
    refine Ret.bind (monoTryLoop_ret fail (W := W) h _ ot g3
      (NB.mono (fun y hy => hnb y (Or.inl hy)) (Nat.le_trans o2.le h3.1.re))
      (topNe_of_le (fun y hy => hnb y (Or.inl hy)) (Nat.le_succ _))) fun oh g4 h4 => ?_
    refine Ret.bind ((ret_emit _ g4 (W := W)).spec fun _ _ e => e) fun os g5 h5 => ?_
    refine ((ret_emit _ g5 (W := W)).spec fun _ _ e => e).mono fun o' g' h6 =>
      ⟨((((ExtW.onlyRe o2).trans h3.1).trans h4.1).trans h5.1.2.2).trans h6.1.2.2, fun hd hb hfl => ?_⟩
    have u2 := o2.up
    obtain ⟨u3, d3, b3, -⟩ := h3.2 (u2.drop.trans hd) (u2.blocks _ hb) (u2.blocks _ hfl)
    obtain ⟨u4, d4, b4, -⟩ := h4.2 d3 b3 ((u2.trans u3).blocks _ hfl)
    obtain ⟨rfl, u5, b5, -⟩ := (emit_ret _ d4 (blkN_hop rfl b4)).at h5.2
    have U5 := ((u2.trans u3).trans u4).trans u5
    have hN : BlkN g5 ⟨[], [], Termin.clq r (jmp0 g4.bo) (jmp0 fail)⟩ :=
      blkN_two rfl rfl rfl b5 rfl (U5.blocks _ hfl)
    obtain ⟨rfl, u6, b6, -, -, -, e1, e2⟩ := (emit_ret _ (u5.drop.trans d4) hN).at h6.2
    exact ⟨U5.trans u6, u6.drop.trans (u5.drop.trans d4), b6, Or.inr fun hbg => noInto_emitted (U5.gr hbg) hN e1 e2⟩
  | Need.both rn h t, r, o, g, hnb, ht => by
    unfold monoTryLoop
    refine Ret.bind (ret_re g) fun rt g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (ret_re _) fun rh g2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    have o2 := (OnlyRe.succ g).trans (OnlyRe.succ _)
    refine Ret.bind (monoTryLoop_ret fail (W := W) t _ o _
      (NB.mono (fun y hy => hnb y (Or.inr (Or.inr hy))) o2.le)
      (topNe_of_le (fun y hy => hnb y (Or.inr (Or.inr hy))) (Nat.le_refl _))) fun ot g3 h3 => ?_
    refine Ret.bind (monoTryLoop_ret fail (W := W) h _ ot g3
      (NB.mono (fun y hy => hnb y (Or.inr (Or.inl hy))) (Nat.le_trans o2.le h3.1.re))
      (topNe_of_le (fun y hy => hnb y (Or.inr (Or.inl hy))) (Nat.le_succ _))) fun oh g4 h4 => ?_
    rw [if_neg ht]
    refine Ret.bind ((ret_emit _ g4 (W := W)).spec fun _ _ e => e) fun os g5 h5 => ?_
    refine ((ret_emit _ g5 (W := W)).spec fun _ _ e => e).mono fun o' g' h6 =>
      ⟨((((ExtW.onlyRe o2).trans h3.1).trans h4.1).trans h5.1.2.2).trans h6.1.2.2, fun hd hb hfl => ?_⟩
    have u2 := o2.up
    obtain ⟨u3, d3, b3, -⟩ := h3.2 (u2.drop.trans hd) (u2.blocks _ hb) (u2.blocks _ hfl)
    obtain ⟨u4, d4, b4, -⟩ := h4.2 d3 b3 ((u2.trans u3).blocks _ hfl)
    obtain ⟨rfl, u5, b5, -⟩ := (emit_ret _ d4 (blkN_hop rfl b4)).at h5.2
    have U5 := ((u2.trans u3).trans u4).trans u5
    have hN : BlkN g5 ⟨[], [], Termin.clq r (jmp0 g4.bo) (jmp0 fail)⟩ :=
      blkN_two rfl rfl rfl b5 rfl (U5.blocks _ hfl)
    obtain ⟨rfl, u6, b6, -, -, -, e1, e2⟩ := (emit_ret _ (u5.drop.trans d4) hN).at h6.2
    exact ⟨U5.trans u6, u6.drop.trans (u5.drop.trans d4), b6, Or.inr fun hbg => noInto_emitted (U5.gr hbg) hN e1 e2⟩

end Comp
end SkaModel
end Formalization
