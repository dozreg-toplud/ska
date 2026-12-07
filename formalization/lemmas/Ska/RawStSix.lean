import lemmas.Ska.RawStFork
import lemmas.Ska.CompSixNxTag

/-!
# The run's pre and post; `%6` for a goal `%next` up to `+sect` (track O9)

The run induction over `runLCS2` / `runLCH` (`RunLFSt`, `RunLUSt` of `StInvStraight.lean`) has
this shape, EXECUTED at every sub-run on the registered corpus (`checks/Ska/RawStRunCheck.lean`,
modes `4`, `8`, `16`, `32`):

* **`RunPre goal g`**: the goal's jumps are `JFit` (a `%pick` goal's and a `%next` goal's pass
  nothing), the labels of its lazy entries are in `[1, bo)`.
* **`RunPost goal g g' nex`**: `RG`; the frame `Fr (GTg g goal)` (`GTg`: the goal's targets and
  the old targets of its entries, which `+fork` re-points); **`Keep (GEnt goal)`**: every block
  below the start's `bo` off the goal's entries keeps its parameters and end, and no block stays
  no block; the result's jump is `JFit`, passes nothing, and goes to a new label or into `GTg`;
  the labels of the result's lazy entries are in `[1, bo)` and new or goal entries.
* **`RunOK π r`**: a run function meets the post from every state with `RG` and the pre (the
  hypothesis of the run induction, over `CM` (`π = id`) and `CMS` (`π = (·.g)`)).

`rg_sixBranches`: the two branch runs (their posts as hypotheses, in the shape of the run
induction's hypothesis) and `+sect`, from the state after the fork step: `SixPost` (`RG`, the frame
and `Keep` from the arm's start, the yes and no blocks new with `JFit` jumps, the joined lazy's
entries new).  `rg_sixSimple` (`+oo`, `+oo`, `+fork-sure`, `+id`, the branches, `+sect`: the prefix
of `sixNextSimple`, `sixNextSimpleC`, `sixNextSimpleCS`) and `rg_sixFork` (`+re`, `+fork`, `+id`,
the branches, `+sect`: the prefix of `sixNextFork`, `sixNextForkC`, `sixNextForkCS`) are its two
instances; both take the states one by one, so one lemma serves `CM` and `CMS`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-! ## The run's pre and post -/

/-- **The labels of the goal's lazy entries** (the blocks a run may re-point). -/
def GEnt : CGoalL S → Nat → Prop
  | CGoalL.next laz _, x => x ∈ Labs (entries laz)
  | _, _ => False

/-- **The old labels a run may newly jump into**: the goal's targets and the old targets (at `g`)
of its entries. -/
def GTg (g : Comp.Gen Map) : CGoalL S → Nat → Prop
  | CGoalL.next laz th, t => t = th.there ∨ TE g (entries laz) t
  | CGoalL.pick z o, t => t = z.there ∨ t = o.there
  | CGoalL.done, _ => False

/-! ## The soft clause (moved from `RawStSoftEmit.lean`; `PL`, `SoftI`: track O16) -/

/-- The labels of a soft entry that `+soft-emit` may re-point: `head`, `last`, `plain`, the
epilogue. -/
def SoftLab (s : SoftCall) (x : Nat) : Prop :=
  x = s.head ∨ x = s.last ∨ x = s.plain ∨ ∃ body, s.aux = some (x, body)

/-- **What `+soft-emit` needs of an entry** at the state where it starts (O14 3 (b), S2 to S4): the
call block `plain` (kin 0: no parameter, a hop to `out` passing nothing; kin 2: a hop to `out`), the
block `last` a hop to `plain` (kin 0, 2), the epilogue (kin 2) an old label. -/
structure SoftEnt (g : Comp.Gen Map) (s : SoftCall) : Prop where
  plain0 : s.kin = 0 → ∃ b, HoonMap.get g.blocks s.plain = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 s.out)
  plain2 : s.kin = 2 → ∃ b t, HoonMap.get g.blocks s.plain = some b ∧ b.fin = Termin.hop t ∧ t.there = s.out
  last : s.kin = 0 ∨ s.kin = 2 → ∃ b t, HoonMap.get g.blocks s.last = some b ∧ b.fin = Termin.hop t ∧
    t.there = s.plain
  epil : s.kin = 2 → ∀ a body, s.aux = some (a, body) → a < g.bo

/-- **An entry's needs are kept** by a step that keeps its `plain` and `last` and does not lower
`bo`. -/
theorem SoftEnt.keep {g g' : Comp.Gen Map} {s : SoftCall} (E : SoftEnt g s) (h : RG g)
    (hk : ∀ x, x < g.bo → (x = s.plain ∨ x = s.last) → SameAt x g.blocks g'.blocks) (hbo : g.bo ≤ g'.bo) :
    SoftEnt g' s where
  plain0 := fun k => by
    obtain ⟨b, hb, p, f⟩ := E.plain0 k
    obtain ⟨b', hb', p', f'⟩ := (hk _ (h.lab _ _ hb) (Or.inl rfl)).1 b hb
    exact ⟨b', hb', p'.trans p, f'.trans f⟩
  plain2 := fun k => by
    obtain ⟨b, t, hb, f, ht⟩ := E.plain2 k
    obtain ⟨b', hb', -, f'⟩ := (hk _ (h.lab _ _ hb) (Or.inl rfl)).1 b hb
    exact ⟨b', t, hb', f'.trans f, ht⟩
  last := fun k => by
    obtain ⟨b, t, hb, f, ht⟩ := E.last k
    obtain ⟨b', hb', -, f'⟩ := (hk _ (h.lab _ _ hb) (Or.inr rfl)).1 b hb
    exact ⟨b', t, hb', f'.trans f, ht⟩
  epil := fun k a body ha => Nat.lt_of_lt_of_le (E.epil k a body ha) hbo

/-- No label `+soft-emit` re-points for `p` is the `plain` or `last` of `q` (S5 for one ordered pair). -/
def SoftApart (p q : Nat × SoftCall) : Prop := ∀ x, SoftLab p.2 x → x ≠ q.2.plain ∧ x ≠ q.2.last


/-- **The soft clause on a map** at `g`: every entry has its needs (`SoftEnt`), and entries at
different keys are apart (S5). -/
def SoftMapOK (g : Comp.Gen Map) (sm : Map SoftCall) : Prop :=
  (∀ k e, HoonMap.get sm k = some e → SoftEnt g e) ∧
    ∀ k e k' e', HoonMap.get sm k = some e → HoonMap.get sm k' = some e' → k ≠ k' → SoftApart (k, e) (k', e')

/-- **The labels `plain` and `last` of the entries of a soft map**: no run re-points them before
`+soft-done` (track O16). -/
def PL (sm : Map SoftCall) (x : Nat) : Prop := ∃ k e, HoonMap.get sm k = some e ∧ (x = e.plain ∨ x = e.last)

/-- **The soft clause at `g`** (track O16): `SoftMapOK`, every key and every label of an entry below
`bo`. -/
structure SoftI (g : Comp.Gen Map) (sm : Map SoftCall) : Prop where
  ok : SoftMapOK g sm
  lab : ∀ k e, HoonMap.get sm k = some e → k < g.bo ∧ ∀ x, SoftLab e x → x < g.bo

theorem SoftI.pl {g : Comp.Gen Map} {sm : Map SoftCall} (H : SoftI g sm) {x : Nat} (hx : PL sm x) : x < g.bo := by
  obtain ⟨k, e, he, rfl | rfl⟩ := hx
  · exact (H.lab k e he).2 _ (Or.inr (Or.inr (Or.inl rfl)))
  · exact (H.lab k e he).2 _ (Or.inr (Or.inl rfl))

/-- **A step that keeps every block off `A`**, which no `plain` / `last` is, keeps the soft clause. -/
theorem SoftI.keep {A : Nat → Prop} {g g' : Comp.Gen Map} {sm : Map SoftCall} (H : SoftI g sm) (h : RG g)
    (K : Keep A g g') (hbo : g.bo ≤ g'.bo) (hA : ∀ x, PL sm x → ¬ A x) : SoftI g' sm :=
  ⟨⟨fun k e he => (H.ok.1 k e he).keep h (fun x hx hpl => K x hx (hA x ⟨k, e, he, hpl⟩)) hbo, H.ok.2⟩,
   fun k e he => ⟨Nat.lt_of_lt_of_le (H.lab k e he).1 hbo, fun x hx => Nat.lt_of_lt_of_le ((H.lab k e he).2 x hx) hbo⟩⟩

/-- The soft clause reads only the blocks and `bo`. -/
theorem SoftI.congr {g g' : Comp.Gen Map} {sm : Map SoftCall} (H : SoftI g sm) (hb : g'.blocks = g.blocks)
    (hbo : g'.bo = g.bo) : SoftI g' sm :=
  ⟨⟨fun k e he => have E := H.ok.1 k e he
      ⟨by rw [hb]; exact E.plain0, by rw [hb]; exact E.plain2, by rw [hb]; exact E.last, by rw [hbo]; exact E.epil⟩,
    H.ok.2⟩, by rw [hbo]; exact H.lab⟩

/-- The soft map of a run with no soft calls (`CM`), and the one the `CMS` steps that change
`soft.gen` are stated at until their soft lemmas exist. -/
abbrev softNil : Map SoftCall := HoonMap.empty

theorem pl_empty (x : Nat) : ¬ PL (HoonMap.empty : Map SoftCall) x := by
  rintro ⟨k, e, he, -⟩; simp [HoonMap.get_empty] at he

theorem softI_empty (g : Comp.Gen Map) : SoftI g (HoonMap.empty : Map SoftCall) :=
  ⟨⟨fun k e he => by simp [HoonMap.get_empty] at he, fun k e _ _ he => by simp [HoonMap.get_empty] at he⟩,
   fun k e he => by simp [HoonMap.get_empty] at he⟩

/-! ### Entry operations on the soft clause (track O16): `+soft-new`, `+soft-bond`, `+soft-ask` -/

theorem pl_put {sm : Map SoftCall} {o : Nat} {e : SoftCall} {x : Nat} (hx : PL (HoonMap.put sm o e) x) :
    PL sm x ∨ x = e.plain ∨ x = e.last := by
  obtain ⟨k, e', he, hp⟩ := hx
  rw [HoonMap.get_put] at he
  split at he
  · cases he; exact Or.inr hp
  · exact Or.inl ⟨k, e', he, hp⟩

theorem pl_del {sm : Map SoftCall} {o x : Nat} (hx : PL (HoonMap.del sm o) x) : PL sm x := by
  obtain ⟨k, e', he, hp⟩ := hx
  rw [HoonMap.get_del] at he
  split at he
  · cases he
  · exact ⟨k, e', he, hp⟩

/-- **Dropping an entry** keeps the soft clause. -/
theorem SoftI.del {g : Comp.Gen Map} {sm : Map SoftCall} (H : SoftI g sm) (o : Nat) :
    SoftI g (HoonMap.del sm o) :=
  have hg : ∀ k e, HoonMap.get (HoonMap.del sm o) k = some e → HoonMap.get sm k = some e := fun k e he => by
    rw [HoonMap.get_del] at he
    split at he
    · cases he
    · exact he
  ⟨⟨fun k e he => H.ok.1 k e (hg k e he), fun k e k' e' he he' => H.ok.2 k e k' e' (hg k e he) (hg k' e' he')⟩,
   fun k e he => H.lab k e (hg k e he)⟩

/-- **A new entry** `e` at `o` keeps the soft clause when it has its needs, its key and labels are
below `bo`, and it is apart from every other entry both ways (S5). -/
theorem SoftI.put {g : Comp.Gen Map} {sm : Map SoftCall} {o : Nat} {e : SoftCall} (H : SoftI g sm)
    (E : SoftEnt g e) (hl : o < g.bo ∧ ∀ x, SoftLab e x → x < g.bo)
    (ha : ∀ k e', HoonMap.get sm k = some e' → k ≠ o → SoftApart (o, e) (k, e') ∧ SoftApart (k, e') (o, e)) :
    SoftI g (HoonMap.put sm o e) := by
  refine ⟨⟨fun k e' he => ?_, fun k e1 k' e2 h1 h2 hne => ?_⟩, fun k e' he => ?_⟩
  · rw [HoonMap.get_put] at he
    split at he
    · cases he; exact E
    · exact H.ok.1 k e' he
  · rw [HoonMap.get_put] at h1 h2
    by_cases hk : k = o <;> by_cases hk' : k' = o
    · exact absurd (hk.trans hk'.symm) hne
    · rw [if_pos hk] at h1; rw [if_neg hk'] at h2
      cases h1; subst hk; exact (ha k' e2 h2 hk').1
    · rw [if_neg hk] at h1; rw [if_pos hk'] at h2
      cases h2; subst hk'; exact (ha k e1 h1 hk).2
    · rw [if_neg hk] at h1; rw [if_neg hk'] at h2
      exact H.ok.2 k e1 k' e2 h1 h2 hne
  · rw [HoonMap.get_put] at he
    split at he
    · cases he; subst ‹k = o›; exact hl
    · exact H.lab k e' he

/-- **A change of `req` only** (`+soft-ask`) keeps the soft clause and the labels `plain` / `last`. -/
theorem SoftI.ask {g : Comp.Gen Map} {sm : Map SoftCall} {o : Nat} {c : SoftCall} (H : SoftI g sm)
    (hc : HoonMap.get sm o = some c) (r : List (Nat × Need)) :
    SoftI g (HoonMap.put sm o { c with req := r }) ∧
      ∀ x, PL (HoonMap.put sm o { c with req := r }) x → PL sm x :=
  ⟨H.put (have E := H.ok.1 o c hc; ⟨E.plain0, E.plain2, E.last, E.epil⟩) (H.lab o c hc)
      (fun k e' he hk => ⟨H.ok.2 o c k e' hc he (Ne.symm hk), H.ok.2 k e' o c he hc hk⟩),
   fun x hx => (pl_put hx).elim id fun h => ⟨o, c, hc, h⟩⟩

/-- **The pre of a run** with the soft map `sm` (the soft clause, and no `plain` / `last` is an
entry of the goal: track O16). -/
structure RunPre (goal : CGoalL S) (g : Comp.Gen Map) (sm : Map SoftCall) : Prop where
  fit : GoalFit (GTg g goal) goal g
  args : ∀ laz th, goal = CGoalL.next laz th → th.args = []
  ent : ∀ x, GEnt goal x → 1 ≤ x ∧ x < g.bo
  soft : SoftI g sm
  sep : ∀ x, PL sm x → ¬ GEnt goal x

/-- **The post of a run** from `g` to `g'` with the result `nex`, the soft map from `sm` to `sm'`
(the soft clause; the new `plain` / `last` are new labels and no entry of the result). -/
structure RunPost (goal : CGoalL S) (g g' : Comp.Gen Map) (nex : NextL S) (sm sm' : Map SoftCall) : Prop where
  rg : RG g'
  fr : Fr (GTg g goal) g g'
  keep : Keep (GEnt goal) g g'
  jf : JFit g' nex.th
  args : nex.th.args = []
  th : nex.th.there < g.bo → GTg g goal nex.th.there
  ent : ∀ x ∈ Labs (entries nex.laz), 1 ≤ x ∧ x < g'.bo ∧ (g.bo ≤ x ∨ GEnt goal x)
  soft : SoftI g' sm'
  grow : ∀ x, PL sm' x → PL sm x ∨ g.bo ≤ x
  sep : ∀ x ∈ Labs (entries nex.laz), ¬ PL sm' x

/-- **A run function meets the post** from every state with `RG` and the pre; `sf` is the soft map
of the state (`(·.soft)` over `CMS`, the empty map over `CM`). -/
def RunOK {σ : Type} (π : σ → Comp.Gen Map) (sf : σ → Map SoftCall)
    (r : CGoalL S → List Nat → StateT σ Option (NextL S)) : Prop :=
  ∀ goal region s nex s', r goal region s = some (nex, s') → RG (π s) → RunPre goal (π s) (sf s) →
    RunPost goal (π s) (π s') nex (sf s) (sf s')

/-- **`RunOK` at a state whose soft map is `sm`** (track O18). -/
theorem RunOK.at {σ : Type} {π : σ → Comp.Gen Map} {sf : σ → Map SoftCall}
    {r : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf r) {goal : CGoalL S} {region : List Nat}
    {s s' : σ} {nex : NextL S} (e : r goal region s = some (nex, s')) {sm : Map SoftCall} (hs : sf s = sm) :
    RG (π s) → RunPre goal (π s) sm → RunPost goal (π s) (π s') nex sm (sf s') := by
  subst hs; exact hp goal region s nex s' e
/-- The labels of entries as the pairs `copyLazyL_lab` speaks of. -/
theorem labs_iff {es : List (Nat × Lazy S)} {Q : Nat → Prop} : (∀ y ∈ Labs es, Q y) ↔ ∀ e ∈ es, Q e.1 :=
  ⟨fun h e he => h e.1 (List.mem_map_of_mem he), fun h y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact h e he⟩

/-! ## The outer frame of a composite (track O11)

A case of the run from `g0` toward `goal` is a composite of steps and sub-runs.  `OSt goal g0 g`:
the state `g` reached so far keeps `RG`, the frame of the goal widened by the new labels and
`Keep` off the goal's entries.  `OJ` / `OLz`: a jump / a lazy the composite may hand on (into the
goal's frame or new; entries new or goal entries).  `OPost`: all three at the end; `OPost.post`
is the run post.  `OSt.sub`: a sub-run whose goal fits the outer frame (`OGoal`) meets `OPost` (and its frame
is in the outer one).
`post_copyL`: a `+copy` of such a result and such a lazy meets `OPost`. -/

/-- The labels a composite run from `g0` toward `goal` may newly jump into: the goal's frame and
every new label. -/
abbrev OT (g0 : Comp.Gen Map) (goal : CGoalL S) (t : Nat) : Prop := GTg g0 goal t ∨ g0.bo ≤ t

/-- **The state of a composite run** from `g0` toward `goal`, at `g`. -/
structure OSt (goal : CGoalL S) (g0 g : Comp.Gen Map) (sm0 sm : Map SoftCall) : Prop where
  rg : RG g
  fr : Fr (OT g0 goal) g0 g
  keep : Keep (GEnt goal) g0 g
  soft : SoftI g sm
  sep : ∀ x, GEnt goal x → x < g0.bo ∧ ¬ PL sm x
  grow : ∀ x, PL sm x → PL sm0 x ∨ g0.bo ≤ x

/-- **A jump a composite may hand on**: `JFit`, passing nothing, into the goal's frame or new. -/
def OJ (goal : CGoalL S) (g0 g : Comp.Gen Map) (th : Jmp) : Prop :=
  JFit g th ∧ th.args = [] ∧ OT g0 goal th.there

/-- **A lazy a composite may hand on**: its entries' labels in `[1, bo)`, new or goal entries, no
`plain` / `last` of `sm`. -/
def OLz (goal : CGoalL S) (g0 g : Comp.Gen Map) (laz : Lazy S) (sm : Map SoftCall) : Prop :=
  ∀ y ∈ Labs (entries laz), 1 ≤ y ∧ y < g.bo ∧ (g0.bo ≤ y ∨ GEnt goal y) ∧ ¬ PL sm y

/-- **The post of a composite** from `g0` at `g` with the result `nex`. -/
structure OPost (goal : CGoalL S) (g0 g : Comp.Gen Map) (nex : NextL S) (sm0 sm : Map SoftCall) : Prop where
  st : OSt goal g0 g sm0 sm
  j : OJ goal g0 g nex.th
  lz : OLz goal g0 g nex.laz sm

theorem OPost.post {goal : CGoalL S} {g0 g : Comp.Gen Map} {nex : NextL S} {sm0 sm : Map SoftCall}
    (P : OPost goal g0 g nex sm0 sm) : RunPost goal g0 g nex sm0 sm :=
  ⟨P.st.rg, P.st.fr.cut, P.st.keep, P.j.1, P.j.2.1, fun hl => P.j.2.2.resolve_right (Nat.not_le.mpr hl),
    fun x hx => ⟨(P.lz x hx).1, (P.lz x hx).2.1, (P.lz x hx).2.2.1⟩, P.st.soft, P.st.grow, fun x hx => (P.lz x hx).2.2.2⟩

theorem OSt.start {goal : CGoalL S} {g0 : Comp.Gen Map} {sm0 : Map SoftCall} (h : RG g0) (pre : RunPre goal g0 sm0) :
    OSt goal g0 g0 sm0 sm0 :=
  ⟨h, Fr.refl _ _, Keep.refl _ _, pre.soft, fun x hx => ⟨(pre.ent x hx).2, fun hp => pre.sep x hp hx⟩, fun _ hx => Or.inl hx⟩

/-- `OSt` at the soft map of the start: the soft clause of the start keeps the `plain` / `last` below `bo`. -/
theorem OSt.plb {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm0 sm : Map SoftCall} (O : OSt goal g0 g sm0 sm) {x : Nat}
    (hx : PL sm x) : x < g.bo := O.soft.pl hx

theorem OJ.fr {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {th : Jmp} {T : Nat → Prop} (J : OJ goal g0 g th)
    (F : Fr T g g') : OJ goal g0 g' th := ⟨J.1.fr F, J.2.1, J.2.2⟩

theorem OLz.le {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {laz : Lazy S} {sm : Map SoftCall} (L : OLz goal g0 g laz sm)
    (hb : g.bo ≤ g'.bo) : OLz goal g0 g' laz sm :=
  fun y hy => ⟨(L y hy).1, Nat.lt_of_lt_of_le (L y hy).2.1 hb, (L y hy).2.2⟩

/-- **`OLz` across a sub-run** whose new `plain` / `last` are new labels. -/
theorem OLz.grow {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {laz : Lazy S} {sm sm' : Map SoftCall}
    (L : OLz goal g0 g laz sm) (gr : ∀ x, PL sm' x → PL sm x ∨ g.bo ≤ x) (hb : g.bo ≤ g'.bo) : OLz goal g0 g' laz sm' :=
  fun y hy => ⟨(L y hy).1, Nat.lt_of_lt_of_le (L y hy).2.1 hb, (L y hy).2.2.1, fun hp =>
    (gr y hp).elim (L y hy).2.2.2 fun c => absurd (L y hy).2.1 (Nat.not_lt.mpr c)⟩

/-- A lazy whose entries are among another's. -/
theorem OLz.sub {goal : CGoalL S} {g0 g : Comp.Gen Map} {laz laz' : Lazy S} {sm : Map SoftCall} (L : OLz goal g0 g laz sm)
    (h : ∀ y ∈ Labs (entries laz'), y ∈ Labs (entries laz)) : OLz goal g0 g laz' sm := fun y hy => L y (h y hy)

theorem oLz_ofSure {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm : Map SoftCall} (s : Sure S) : OLz goal g0 g (ofSure s) sm :=
  fun y hy => by simp [ofSure, entries, bondEntries, forkEntries, Labs] at hy

/-- A jump to a new label with no parameter. -/
theorem oJ_new {goal : CGoalL S} {g0 g : Comp.Gen Map} {o : Nat} (j : JFit g (jmp0 o)) (ho : g0.bo ≤ o) :
    OJ goal g0 g (jmp0 o) := ⟨j, rfl, Or.inr ho⟩

/-- **A step inside a composite**: its triple at the outer frame moves `OSt`. -/
theorem OSt.trip {σ α : Type} {π : σ → Comp.Gen Map} {goal : CGoalL S} {g0 : Comp.Gen Map} {P : σ → Prop}
    {Q : α → σ → Prop} {m : StateT σ Option α} {s s' : σ} {x : α}
    {sm0 sm : Map SoftCall} (H : GTrip π (OT g0 goal) (GEnt goal) P m Q) (O : OSt goal g0 (π s) sm0 sm) (p : P s)
    (e : m s = some (x, s')) : OSt goal g0 (π s') sm0 sm ∧ Fr (OT g0 goal) (π s) (π s') ∧ Q x s' := by
  obtain ⟨R, ⟨F, K⟩, q⟩ := H.run s x s' O.rg p e
  exact ⟨⟨R, O.fr.trans F, O.keep.trans K O.fr.bo, O.soft.keep O.rg K F.bo fun x hx hg => (O.sep x hg).2 hx,
    O.sep, O.grow⟩, F, q⟩

/-- `OSt` at an equal soft map (track O18). -/
theorem OSt.eqm {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm0 sm sm' : Map SoftCall} (O : OSt goal g0 g sm0 sm)
    (h : sm' = sm) : OSt goal g0 g sm0 sm' := by subst h; exact O

/-- **The soft map switched** for one whose `plain` / `last` are old ones or new labels (`+soft-ask`, `+soft-bond`). -/
theorem OSt.bare {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm0 sm sm' : Map SoftCall} (O : OSt goal g0 g sm0 sm)
    (S' : SoftI g sm') (hp : ∀ x, PL sm' x → PL sm x ∨ g0.bo ≤ x) : OSt goal g0 g sm0 sm' :=
  ⟨O.rg, O.fr, O.keep, S', fun x hx => ⟨(O.sep x hx).1, fun c => (hp x c).elim (O.sep x hx).2
    fun d => absurd (O.sep x hx).1 (Nat.not_lt.mpr d)⟩, fun x hx => (hp x hx).elim (O.grow x) Or.inr⟩

/-- A quiet step keeps `OSt`. -/
theorem OSt.quiet {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {sm0 sm : Map SoftCall} (O : OSt goal g0 g sm0 sm)
    (q : Quiet g g') : OSt goal g0 g' sm0 sm ∧ Fr (OT g0 goal) g g' := by
  obtain ⟨R, F⟩ := rg_quiet (T := OT g0 goal) O.rg q
  have K : Keep (GEnt goal) g g' := Keep.ofSame fun y _ => quiet_sameAt O.rg q y
  exact ⟨⟨R, O.fr.trans F, O.keep.trans K O.fr.bo, O.soft.keep O.rg K F.bo fun x hx hg => (O.sep x hg).2 hx,
    O.sep, O.grow⟩, F⟩

/-- The entries of a goal (the lazy of a `%next` goal). -/
def GLz : CGoalL S → List (Nat × Lazy S)
  | CGoalL.next laz _ => entries laz
  | _ => []

/-- The targets of a goal. -/
def GTo : CGoalL S → Nat → Prop
  | CGoalL.next _ th, t => t = th.there
  | CGoalL.pick z o, t => t = z.there ∨ t = o.there
  | CGoalL.done, _ => False

theorem gEnt_iff (goal : CGoalL S) (x : Nat) : GEnt goal x ↔ x ∈ Labs (GLz goal) := by
  cases goal <;> simp [GEnt, GLz, Labs]

theorem gTg_iff (g : Comp.Gen Map) (goal : CGoalL S) (t : Nat) : GTg g goal t ↔ GTo goal t ∨ TE g (GLz goal) t := by
  cases goal <;> simp [GTg, GTo, GLz, TE, Labs]

/-- **A sub-run's goal fits the outer frame**: its jumps are `OJ`, its lazy `OLz`. -/
def OGoal (goal : CGoalL S) (g0 g : Comp.Gen Map) (sm : Map SoftCall) : CGoalL S → Prop
  | CGoalL.next laz th => OJ goal g0 g th ∧ OLz goal g0 g laz sm
  | CGoalL.pick z o => OJ goal g0 g z ∧ OJ goal g0 g o
  | CGoalL.done => True

/-- The goal itself fits its own frame at any later state. -/
theorem oGoal_self {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm0 sm : Map SoftCall} (h0 : RG g0) (hp : RunPre goal g0 sm0)
    (O : OSt goal g0 g sm0 sm) : OGoal goal g0 g sm goal := by
  have F := O.fr
  cases goal with
  | next laz th =>
    exact ⟨⟨hp.fit.1.fr F, hp.args laz th rfl, Or.inl (Or.inl rfl)⟩, fun y hy =>
      ⟨(hp.ent y hy).1, Nat.lt_of_lt_of_le (hp.ent y hy).2 F.bo, Or.inr hy, (O.sep y hy).2⟩⟩
  | pick z o => exact ⟨⟨hp.fit.1.1.fr F, hp.fit.2.2.1, Or.inl (Or.inl rfl)⟩, ⟨hp.fit.2.1.1.fr F, hp.fit.2.2.2, Or.inl (Or.inr rfl)⟩⟩
  | done => trivial

/-- **A sub-run inside a composite**: from `OSt` and a goal that fits the outer frame, the run's
post (the hypothesis of the run induction) gives `OPost` in the outer frame. -/
theorem OSt.sub {goal goal' : CGoalL S} {g0 gs gs' : Comp.Gen Map} {nex : NextL S} {sm0 sm sm' : Map SoftCall}
    (h0 : RG g0) (O : OSt goal g0 gs sm0 sm) (H : RG gs → RunPre goal' gs sm → RunPost goal' gs gs' nex sm sm')
    (G : OGoal goal g0 gs sm goal') :
    OPost goal g0 gs' nex sm0 sm' ∧ Fr (OT g0 goal) gs gs' ∧ (∀ x, PL sm' x → PL sm x ∨ gs.bo ≤ x) := by
  have hX : (∀ t, GTo goal' t → OT g0 goal t) ∧ (∀ x, GEnt goal' x → 1 ≤ x ∧ x < gs.bo ∧ (g0.bo ≤ x ∨ GEnt goal x)) ∧
      RunPre goal' gs sm := by
    cases goal' with
    | next laz th =>
      exact ⟨fun t e => by rw [show t = th.there from e]; exact G.1.2.2,
        fun x hx => ⟨(G.2 x hx).1, (G.2 x hx).2.1, (G.2 x hx).2.2.1⟩,
        ⟨⟨G.1.1, Or.inl rfl⟩, fun _ _ e => by cases e; exact G.1.2.1, fun x hx => ⟨(G.2 x hx).1, (G.2 x hx).2.1⟩,
          O.soft, fun x hp hx => (G.2 x hx).2.2.2 hp⟩⟩
    | pick z o =>
      exact ⟨fun t e => Or.elim e (fun e => by rw [e]; exact G.1.2.2) (fun e => by rw [e]; exact G.2.2.2),
        fun x hx => False.elim hx,
        ⟨⟨⟨G.1.1, Or.inl rfl⟩, ⟨G.2.1, Or.inr rfl⟩, G.1.2.1, G.2.2.1⟩, (fun _ _ e => by cases e), fun x hx => False.elim hx,
          O.soft, fun _ _ hx => hx⟩⟩
    | done => exact ⟨fun t e => False.elim e, fun x hx => False.elim hx,
        ⟨trivial, (fun _ _ e => by cases e), fun x hx => False.elim hx, O.soft, fun _ _ hx => hx⟩⟩
  obtain ⟨hT, hE, pre⟩ := hX
  have P := H O.rg pre
  have te : ∀ t, TE gs (GLz goal') t → OT g0 goal t := fun t ht => by
    by_cases hl : t < g0.bo
    · obtain ⟨e, he, b, hb, j, hj, rfl⟩ := ht
      rcases O.fr.pred e b hb j hj hl with x | ⟨b0, hb0, hj0⟩
      · exact x
      · rcases (hE e ((gEnt_iff _ _).mpr he)).2.2 with hn | hg
        · rw [h0.none hn] at hb0; cases hb0
        · exact Or.inl ((gTg_iff _ _ _).mpr (Or.inr ⟨e, (gEnt_iff _ _).mp hg, b0, hb0, j, hj0, rfl⟩))
    · exact Or.inr (Nat.not_lt.mp hl)
  have hZ : ∀ t, GTg gs goal' t → OT g0 goal t := fun t ht => ((gTg_iff _ _ _).mp ht).elim (hT t) (te t)
  refine ⟨⟨⟨P.rg, O.fr.trans (P.fr.mono hZ), fun x hx hA => (O.keep x hx hA).trans
    (P.keep x (Nat.lt_of_lt_of_le hx O.fr.bo) fun h' => ?_), P.soft, fun x hx => ⟨(O.sep x hx).1, fun hp =>
      (P.grow x hp).elim (O.sep x hx).2 fun c => absurd (Nat.lt_of_lt_of_le (O.sep x hx).1 O.fr.bo) (Nat.not_lt.mpr c)⟩,
    fun x hp => (P.grow x hp).elim (O.grow x) fun c => Or.inr (Nat.le_trans O.fr.bo c)⟩,
    ⟨P.jf, P.args, ?_⟩, fun y hy => ?_⟩, P.fr.mono hZ, P.grow⟩
  · rcases (hE x h').2.2 with c | c
    · exact absurd hx (Nat.not_lt.mpr c)
    · exact hA c
  · by_cases hl : nex.th.there < gs.bo
    · exact hZ _ (P.th hl)
    · exact Or.inr (Nat.le_trans O.fr.bo (Nat.not_lt.mp hl))
  · obtain ⟨y1, y2, y3⟩ := P.ent y hy
    exact ⟨y1, y2, y3.elim (fun c => Or.inl (Nat.le_trans O.fr.bo c)) fun c => (hE y c).2.2, P.sep y hy⟩

/-- **A `+copy` ends a composite** (`%cons`, `%5`, `%6`, `%10`, `%2`, `%12`, ...): from `OSt`, a
first result whose jump is `OJ` and two lazies with `OLz`, the `+copy` meets `OPost` (its jump is a
new hop). -/
theorem post_copyL {goal : CGoalL S} {g gm g' : Comp.Gen Map} {first : NextL S} {second : Lazy S} {nex : NextL S}
    {sm0 sm : Map SoftCall} (O : OSt goal g gm sm0 sm) (J : OJ goal g gm first.th) (L1 : OLz goal g gm first.laz sm)
    (L2 : OLz goal g gm second sm)
    (e : (copyL first second : CM Map (NextL S)) gm = some (nex, g')) : OPost goal g g' nex sm0 sm := by
  obtain ⟨O', F', J'⟩ := O.trip (π := id) (hr_copyL (T := OT g goal) (A := GEnt goal) first second) ⟨J.1, J.2.2⟩ e
  have fbo := O.fr.bo
  have fbo' : gm.bo ≤ g'.bo := F'.bo
  unfold copyL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  rw [emit_apply] at e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  obtain ⟨l, g2, e2, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have bo1 : (gm.emitted ⟨[], [], Termin.hop first.th⟩).bo = gm.bo + 1 := rfl
  have Q := copyLazyL_lab (Q := fun y => 1 ≤ y ∧ y < g2.bo ∧ (g.bo ≤ y ∨ GEnt goal y) ∧ ¬ PL sm y) _ first.laz second
    _ _ l e2
    ((labs_iff (Q := fun y => 1 ≤ y ∧ y < g2.bo ∧ (g.bo ≤ y ∨ GEnt goal y) ∧ ¬ PL sm y)).mp fun y hy => by
      have := L1 y hy; exact ⟨this.1, by omega, this.2.2⟩)
    ((labs_iff (Q := fun y => 1 ≤ y ∧ y < g2.bo ∧ (g.bo ≤ y ∨ GEnt goal y) ∧ ¬ PL sm y)).mp fun y hy => by
      have := L2 y hy; exact ⟨this.1, by omega, this.2.2⟩)
  exact ⟨O', ⟨J', rfl, Or.inr fbo⟩, labs_iff.mpr Q⟩

/-! ## `%6` for a goal `%next`: the branches and `+sect` -/

/-- **What the fork step, the branch runs and `+sect` leave**, from the arm's start `g`: `RG`, the
frame of the goal, `Keep` off the goal's entries, the yes and no blocks new (from `g.bo` on) with
`JFit` jumps, the entries of the joined lazy new. -/
structure SixPost (goal : CGoalL S) (g g' : Comp.Gen Map) (x : Lazy S × Nat × Nat) (sm sm' : Map SoftCall) : Prop where
  rg : RG g'
  fr : Fr (GTg g goal) g g'
  keep : Keep (GEnt goal) g g'
  yes : JFit g' (jmp0 x.2.1)
  nuh : JFit g' (jmp0 x.2.2)
  yl : g.bo ≤ x.2.1
  nl : g.bo ≤ x.2.2
  ent : ∀ y ∈ Labs (entries x.1), 1 ≤ y ∧ y < g'.bo ∧ g.bo ≤ y
  soft : SoftI g' sm'
  grow : ∀ y, PL sm' y → PL sm y ∨ g.bo ≤ y
  sep : ∀ y ∈ Labs (entries x.1), ¬ PL sm' y

theorem jfit_endAt {g : Comp.Gen Map} (h : RG g) {x : Nat} {f : Termin} (e : EndAt g.blocks x [] f) :
    JFit g (jmp0 x) := by
  obtain ⟨b, hb, hp, -⟩ := e
  exact jfit_of_get h hb (by rw [hp]; rfl)

/-- A label of a run's goal entries, all new, is no old target's source. -/
theorem notGT_fresh {goal : CGoalL S} {l : Lazy S} {th : Jmp} {g : Comp.Gen Map} {a lo : Nat}
    (hg : goal = CGoalL.next l th) (ha : a ≠ th.there) (hE : ∀ y ∈ Labs (entries l), lo ≤ y)
    (hJ : JIn a (fun k _ => k < lo) g.blocks) : ¬ GTg g goal a := by
  subst hg
  rintro (e | te)
  · exact ha e
  · obtain ⟨e, he, j, hj⟩ := TE.jin te hJ
    exact absurd (hE e he) (Nat.not_le.mpr hj)

/-- **What the fork step and the two branch runs leave for `+sect`** (track C9j), at the state `g6` it
starts from: the two ends `g.bo`, `g.bo + 1` are old; the end `g.bo` hops to a label below the start `g4`
of branch 1's run; wherever it hops (the join), that label is new from `g.bo + 2` on, neither branch
result's target, and only the two ends jump to it; the branch runs from `g4` and `g5` meet their posts. -/
structure SixJoin (g g4 g5 g6 : Comp.Gen Map) (l0 l1 : Lazy S) (nex0 nex1 : NextL S) (sm sm1 sm2 : Map SoftCall) :
    Prop where
  lt : g.bo + 1 < g6.bo
  hop : ∃ b0 t0, HoonMap.get g6.blocks g.bo = some b0 ∧ b0.fin = Termin.hop t0 ∧ t0.there < g4.bo
  join : ∀ b0 t0, HoonMap.get g6.blocks g.bo = some b0 → b0.fin = Termin.hop t0 →
    g.bo + 2 ≤ t0.there ∧ t0.there ≠ nex0.th.there ∧ t0.there ≠ nex1.th.there ∧
    JIn t0.there (fun k _ => k = g.bo ∨ k = g.bo + 1) g6.blocks
  rg4 : RG g4
  post1 : RunPost (CGoalL.next l1 (jmp0 (g.bo + 1))) g4 g5 nex1 sm sm1
  post0 : RunPost (CGoalL.next l0 (jmp0 g.bo)) g5 g6 nex0 sm1 sm2
  /-- Track C9k: the branch pres (for the run facts of the branch runs, `RunCondAt`). -/
  pre1 : RunPre (CGoalL.next l1 (jmp0 (g.bo + 1))) g4 sm
  pre0 : RunPre (CGoalL.next l0 (jmp0 g.bo)) g5 sm1
  ent0 : ∀ y ∈ Labs (entries l0), y < g4.bo

/-- **The two branch runs and `+sect`** (the run induction's hypothesis for each branch), from
the state `g3` after the fork step: the branch goals hop from `g.bo` (yes) and `g.bo + 1` (no),
which hop to the join `barg` and are the only labels that do; their entries are new labels from
`g.bo + 2` on.  Track C9j: also what the branches leave for `+sect` (`SixJoin`). -/
theorem rg_sixBranches {goal : CGoalL S} {l0 l1 : Lazy S} {o barg rid : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} {g gm g3 g4 g5 g6 g7 : Comp.Gen Map} {nex0 nex1 : NextL S}
    {x : Lazy S × Nat × Nat}
    (h : RG g) (R3 : RG g3) (F3 : Fr (fun t => GTg g goal t ∨ g.bo ≤ t) g g3) (K3 : Keep (GEnt goal) g g3)
    (J3 : FJ o g.bo (g.bo + 1) barg gm g3) (hb : g.bo + 2 ≤ barg)
    (E0 : ∀ y ∈ Labs (entries l0), 1 ≤ y ∧ y < g3.bo ∧ g.bo + 2 ≤ y)
    (E1 : ∀ y ∈ Labs (entries l1), 1 ≤ y ∧ y < g3.bo ∧ g.bo + 2 ≤ y)
    (e4 : (idM : CM Map Nat) g3 = some (rid, g4))
    {sm sm1 sm2 : Map SoftCall} (So : SoftI g sm) (Sep : ∀ y, PL sm y → ¬ GEnt goal y)
    (H1 : RG g4 → RunPre (CGoalL.next l1 (jmp0 (g.bo + 1))) g4 sm →
      RunPost (CGoalL.next l1 (jmp0 (g.bo + 1))) g4 g5 nex1 sm sm1)
    (H0 : RG g5 → RunPre (CGoalL.next l0 (jmp0 g.bo)) g5 sm1 → RunPost (CGoalL.next l0 (jmp0 g.bo)) g5 g6 nex0 sm1 sm2)
    (e7 : (sect nex0 nex1 g.bo (g.bo + 1) rb cB cW : CM Map (Lazy S × Nat × Nat)) g6 = some (x, g7)) :
    SixPost goal g g7 x sm sm2 ∧ SixJoin g g4 g5 g6 l0 l1 nex0 nex1 sm sm1 sm2 := by
  have hl3 : barg < g3.bo := J3.hi
  have b1 := h.rk.1
  -- `+id`
  obtain ⟨R4, F4, bo4, S4⟩ := rg_qm (T := fun t => GTg g goal t ∨ g.bo ≤ t) QM.idM' R3 e4
  have F04 := F3.trans F4
  have So4 : SoftI g4 sm := (So.keep h K3 F3.bo Sep).keep R3 (Keep.ofSame (A := fun _ => False) fun y _ => S4 y) F4.bo
    fun _ _ c => c
  have b34 := F4.bo
  obtain ⟨a0, B0⟩ := J3.b0
  obtain ⟨a1, B1⟩ := J3.b1
  have B0₄ := B0.same (S4 _)
  have B1₄ := B1.same (S4 _)
  have PJ4 := J3.pj.same S4
  -- the run of the no branch
  have pre1 : RunPre (CGoalL.next l1 (jmp0 (g.bo + 1))) g4 sm :=
    ⟨show JFit g4 _ ∧ _ from ⟨jfit_endAt R4 B1₄, Or.inl rfl⟩, fun _ _ e => by cases e; rfl, fun y hy => ⟨(E1 y hy).1, by have := (E1 y hy).2.1; omega⟩,
      So4, fun y hp hy => by have := So.pl hp; have := (E1 y hy).2.2; omega⟩
  have P1 := H1 R4 pre1
  have bo5 := P1.fr.bo
  have S45 : ∀ y, y < g.bo + 2 → SameAt y g4.blocks g5.blocks := fun y hy =>
    P1.keep y (by omega) fun hy' => by have := (E1 y hy').2.2; omega
  have nT1 : ¬ GTg g4 (CGoalL.next l1 (jmp0 (g.bo + 1))) barg :=
    notGT_fresh rfl (by show barg ≠ g.bo + 1; omega) (fun y hy => (E1 y hy).2.2) (J3.pj.same S4 |>.mono fun k _ e => by omega)
  have PJ5 := PJ4.fr P1.fr (by omega) nT1
  have B0₅ := B0₄.same (S45 _ (by omega))
  have B1₅ := B1₄.same (S45 _ (by omega))
  have F05 : Fr (fun t => GTg g goal t ∨ g.bo ≤ t) g g5 := F04.trans (Fr.te (es := []) F04
    (fun t ⟨e, he, _⟩ => by simp at he) (fun e he => Or.inr (h.none (by have := (E1 e he).2.2; omega)))
    (fun t ht => Or.inr ht) P1.fr (fun t ht => ht.elim (fun e => Or.inl (Or.inr (by rw [e]; show g.bo ≤ g.bo + 1; omega))) Or.inr))
  -- the run of the yes branch
  have pre0 : RunPre (CGoalL.next l0 (jmp0 g.bo)) g5 sm1 :=
    ⟨show JFit g5 _ ∧ _ from ⟨jfit_endAt P1.rg B0₅, Or.inl rfl⟩, fun _ _ e => by cases e; rfl, fun y hy => ⟨(E0 y hy).1, by have := (E0 y hy).2.1; omega⟩,
      P1.soft, fun y hp hy => (P1.grow y hp).elim (fun c => by have := So.pl c; have := (E0 y hy).2.2; omega)
        fun c => by have := (E0 y hy).2.1; omega⟩
  have P0 := H0 P1.rg pre0
  have bo6 := P0.fr.bo
  have S56 : ∀ y, y < g.bo + 2 → SameAt y g5.blocks g6.blocks := fun y hy =>
    P0.keep y (by omega) fun hy' => by have := (E0 y hy').2.2; omega
  have nT0 : ¬ GTg g5 (CGoalL.next l0 (jmp0 g.bo)) barg :=
    notGT_fresh rfl (by show barg ≠ g.bo; omega) (fun y hy => (E0 y hy).2.2) (PJ5.mono fun k _ e => by omega)
  have PJ6 := PJ5.fr P0.fr (by omega) nT0
  have B0₆ := B0₅.same (S56 _ (by omega))
  have F06 : Fr (fun t => GTg g goal t ∨ g.bo ≤ t) g g6 := F05.trans (Fr.te (es := []) F05
    (fun t ⟨e, he, _⟩ => by simp at he) (fun e he => Or.inr (h.none (by have := (E0 e he).2.2; omega)))
    (fun t ht => Or.inr ht) P0.fr (fun t ht => ht.elim (fun e => Or.inl (Or.inr (by rw [e]; exact Nat.le_refl _))) Or.inr))
  -- the branch results: in the frame, not the join
  have nx : ∀ (gs gt : Comp.Gen Map) (l : Lazy S) (o' : Nat) (nex : NextL S) (ma mb : Map SoftCall),
      Fr (fun t => GTg g goal t ∨ g.bo ≤ t) g gs →
      RunPost (CGoalL.next l (jmp0 o')) gs gt nex ma mb → g.bo ≤ o' → o' < g.bo + 2 → barg < gs.bo →
      (∀ y ∈ Labs (entries l), g.bo + 2 ≤ y) → JIn barg (fun k _ => k = g.bo ∨ k = g.bo + 1) gs.blocks →
      (GTg g goal nex.th.there ∨ g.bo ≤ nex.th.there) ∧ nex.th.there ≠ barg := by
    intro gs gt l o' nex ma mb Fs P ho1 ho2 hbs hE PJ
    by_cases hl : nex.th.there < gs.bo
    · rcases P.th hl with e | ⟨e, he, c, hc, j, hj, ex⟩
      · rw [e]; exact ⟨Or.inr ho1, by show o' ≠ barg; omega⟩
      · refine ⟨?_, fun eb => ?_⟩
        · by_cases hg : nex.th.there < g.bo
          · rcases Fs.pred e c hc j hj (by rw [ex]; exact hg) with t | ⟨c0, hc0, -⟩
            · rw [← ex]; exact t
            · rw [h.none (by have := hE e he; omega)] at hc0; cases hc0
          · exact Or.inr (Nat.not_lt.mp hg)
        · have := PJ e c hc j hj (ex.trans eb)
          have := hE e he
          omega
    · exact ⟨Or.inr (by omega), by omega⟩
  obtain ⟨x0, n0⟩ := nx g5 g6 l0 g.bo nex0 _ _ F05 P0 (Nat.le_refl _) (by omega) (by omega) (fun y hy => (E0 y hy).2.2) PJ5
  obtain ⟨x1, n1⟩ := nx g4 g5 l1 (g.bo + 1) nex1 _ _ F04 P1 (by omega) (by omega) (by omega) (fun y hy => (E1 y hy).2.2) PJ4
  -- `+sect`
  have hJ2 : ∀ b0 t0, HoonMap.get g6.blocks g.bo = some b0 → b0.fin = Termin.hop t0 →
      g.bo + 2 ≤ t0.there ∧ t0.there ≠ nex0.th.there ∧ t0.there ≠ nex1.th.there ∧
      JIn t0.there (fun k _ => k = g.bo ∨ k = g.bo + 1) g6.blocks := by
    intro b0 t0 hb0 hf0
    obtain ⟨c, hc, -, hfc⟩ := B0₆
    rw [hb0] at hc; cases hc
    rw [hfc] at hf0; cases hf0
    exact ⟨by show g.bo + 2 ≤ barg; omega, fun e => n0 e.symm, fun e => n1 e.symm, PJ6⟩
  have hJ := fun b0 t0 hb0 hf0 => (hJ2 b0 t0 hb0 hf0).imp_left fun h2 => Nat.le_trans (Nat.le_add_right g.bo 2) h2
  have SJ : SixJoin g g4 g5 g6 l0 l1 nex0 nex1 sm sm1 sm2 :=
    ⟨by omega, by obtain ⟨c, hc, -, hfc⟩ := B0₆; exact ⟨c, _, hc, hfc, by show barg < g4.bo; omega⟩, hJ2, R4, P1, P0, pre1, pre0,
      fun y hy => Nat.lt_of_lt_of_le (E0 y hy).2.1 b34⟩
  refine (fun (H : SixPost goal g g7 x sm sm2) => ⟨H, SJ⟩) ?_
  obtain ⟨R7, F7, bo7, hx, -, -, E0₇, E1₇, S7, S7'⟩ := rg_sect (gs := g) P0.rg F06 (by omega) P0.jf (P1.jf.fr P0.fr)
    x0 x1 (Nat.le_refl _) (by omega) (by omega) (by omega) h.lab hJ e7
  subst hx
  -- the soft clause: the branches' runs, then `+sect` (it changes the two ends and the join only)
  have gr2 : ∀ y, PL sm2 y → PL sm y ∨ g4.bo ≤ y := fun y hp =>
    (P0.grow y hp).elim (fun c => (P1.grow y c).elim Or.inl fun c => Or.inr c) fun c => Or.inr (by omega)
  have So7 : SoftI g7 sm2 := P0.soft.keep (A := fun y => y = g.bo ∨ y = g.bo + 1 ∨ y = barg) P0.rg
    (fun y hy hA => S7' y hy (fun e => hA (Or.inl e)) (fun e => hA (Or.inr (Or.inl e))) fun b0 t0 hb0 hf0 => by
      obtain ⟨c, hc, -, hfc⟩ := B0₆
      rw [hb0] at hc; cases hc
      rw [hfc] at hf0; cases hf0
      exact fun e => hA (Or.inr (Or.inr e))) (by omega)
    fun y hp hA => (gr2 y hp).elim (fun c => by have := So.pl c; omega) fun c => by omega
  refine ⟨R7, F7.cut, fun y hy hA => ?_, jfit_endAt R7 E0₇, jfit_endAt R7 E1₇, by show g.bo ≤ g6.bo; omega,
    by show g.bo ≤ g6.bo + 1; omega, fun y hy => ?_, So7,
    fun y hp => (gr2 y hp).elim Or.inl fun c => Or.inr (by omega), fun y hy => ?_⟩
  · exact (K3 y hy hA).trans ((S4 y).trans ((S45 y (by omega)).trans ((S56 y (by omega)).trans (S7 y hy))))
  · rw [labs_entries, labs_forkCons] at hy
    simp only [Labs, bondEntries, forkEntries, List.map_nil, List.not_mem_nil, false_or, or_false] at hy
    rcases hy with rfl | hy | rfl | hy
    · exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨y1, y2, y3⟩ := P0.ent y hy
      exact ⟨y1, by omega, y3.elim (fun e => by omega) fun e => by have := (E0 y e).2.2; omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨y1, y2, y3⟩ := P1.ent y hy
      exact ⟨y1, by omega, y3.elim (fun e => by omega) fun e => by have := (E1 y e).2.2; omega⟩
  · rw [labs_entries, labs_forkCons] at hy
    simp only [Labs, bondEntries, forkEntries, List.map_nil, List.not_mem_nil, false_or, or_false] at hy
    have pl6 : ∀ y, PL sm2 y → y < g6.bo := fun y hp => P0.soft.pl hp
    rcases hy with rfl | hy | rfl | hy
    · exact fun hp => by have := pl6 _ hp; omega
    · exact P0.sep y hy
    · exact fun hp => by have := pl6 _ hp; omega
    · exact fun hp => (P0.grow y hp).elim (P1.sep y hy) fun c => by have := (P1.ent y hy).2.1; omega

#check @rg_sixBranches

theorem labs_ofSure (s : Sure S) (y : Nat) : y ∉ Labs (entries (ofSure s)) := by
  simp [ofSure, entries, bondEntries, forkEntries, Labs]

/-- **`%6`, the simple branch, up to `+sect`** (`sixNextSimple`, `sixNextSimpleC`,
`sixNextSimpleCS`): `+oo` twice, `+fork-sure`, `+id`, the no and yes runs, `+sect`. -/
theorem rg_sixSimple {laz : Lazy S} {th : Jmp} {rid : Nat} {rb : List Nat} {cB cW : Map (Nat × List Nat)}
    {g g1 g2 g3 g4 g5 g6 g7 : Comp.Gen Map} {o0 o1 : Nat} {s01 : Sure S × Sure S} {nex0 nex1 : NextL S}
    {x : Lazy S × Nat × Nat}
    {sm sm1 sm2 : Map SoftCall} (h : RG g) (hp : RunPre (CGoalL.next laz th) g sm)
    (e1 : (oo : CM Map Nat) g = some (o0, g1)) (e2 : (oo : CM Map Nat) g1 = some (o1, g2))
    (e3 : (forkSure laz.sure th.there o0 o1 : CM Map (Sure S × Sure S)) g2 = some (s01, g3))
    (e4 : (idM : CM Map Nat) g3 = some (rid, g4))
    (H1 : RG g4 → RunPre (CGoalL.next (ofSure s01.2) (jmp0 o1)) g4 sm →
      RunPost (CGoalL.next (ofSure s01.2) (jmp0 o1)) g4 g5 nex1 sm sm1)
    (H0 : RG g5 → RunPre (CGoalL.next (ofSure s01.1) (jmp0 o0)) g5 sm1 →
      RunPost (CGoalL.next (ofSure s01.1) (jmp0 o0)) g5 g6 nex0 sm1 sm2)
    (e7 : (sect nex0 nex1 o0 o1 rb cB cW : CM Map (Lazy S × Nat × Nat)) g6 = some (x, g7)) :
    SixPost (CGoalL.next laz th) g g7 x sm sm2 ∧ o0 = g.bo ∧ o1 = g.bo + 1 ∧
      SixJoin g g4 g5 g6 (ofSure s01.1) (ofSure s01.2) nex0 nex1 sm sm1 sm2 := by
  obtain ⟨R1, F1, rfl, bo1, bl1, d1⟩ := rg_oo (T := fun t => GTg g (CGoalL.next laz th) t ∨ g.bo ≤ t) h e1
  obtain ⟨R2, F2, rfl, bo2, bl2, d2⟩ := rg_oo (T := fun t => GTg g (CGoalL.next laz th) t ∨ g.bo ≤ t) R1 e2
  rw [bo1] at e3 H1 e7
  have jth : JFit g th := hp.fit.1
  have ha : th.args = [] := hp.args laz th rfl
  have j0 : JFit g (jmp0 th.there) := by
    obtain ⟨a, b, c, d⟩ := jth
    exact ⟨a, b, fun b' hb' => by have := c b' hb'; rw [ha] at this; exact this, fun _ => rfl⟩
  have F12 := F1.trans F2
  have tl := jth.2.1
  have b1 := h.rk.1
  have P : FPre th.there g.bo (g.bo + 1) g2 :=
    { l0 := b1, b0 := by omega, n0 := by rw [bl2, bl1]; exact h.none (Nat.le_refl _),
      i0 := by rw [bl2, bl1]; exact jin_fresh h (Nat.le_refl _) _,
      l1 := by omega, b1 := by omega, n1 := by rw [bl2, bl1]; exact h.none (Nat.le_succ _),
      i1 := by rw [bl2, bl1]; exact jin_fresh h (Nat.le_succ _) _,
      ne := by omega, jo := j0.fr F12, ne0 := by omega, ne1 := by omega }
  obtain ⟨R3, F3, J3, bo3, d3, eq3⟩ := rg_forkSure R2 P e3
  have F03 : Fr (fun t => GTg g (CGoalL.next laz th) t ∨ g.bo ≤ t) g g3 :=
    F12.trans (F3.mono fun t ht => ht.elim (fun e => Or.inl (Or.inl e)) (fun e => Or.inr (by omega)))
  have K3 : Keep (GEnt (CGoalL.next laz th)) g g3 := fun y hy _ =>
    SameAt.of_eq (by rw [eq3 y (by omega) (by omega) (by omega), bl2, bl1])
  have P := rg_sixBranches h R3 F03 K3 J3 (by omega) (fun y hy => absurd hy (labs_ofSure _ y))
    (fun y hy => absurd hy (labs_ofSure _ y)) e4 hp.soft hp.sep H1 H0 e7
  exact ⟨P.1, rfl, bo1, P.2⟩

/-- **`%6`, the forking branch, up to `+sect`** (`sixNextFork`, `sixNextForkC`, `sixNextForkCS`):
`+re`, `+fork`, `+id`, the no and yes runs, `+sect`. -/
theorem rg_sixFork {laz : Lazy S} {th : Jmp} {rc rid : Nat} {rb : List Nat} {cB cW : Map (Nat × List Nat)}
    {g ga g3 g4 g5 g6 g7 : Comp.Gen Map} {p : NextL S × NextL S} {nex0 nex1 : NextL S}
    {x : Lazy S × Nat × Nat}
    {sm sm1 sm2 : Map SoftCall} (h : RG g) (hp : RunPre (CGoalL.next laz th) g sm)
    (e0 : (re : CM Map Nat) g = some (rc, ga))
    (e1 : (forkL ⟨laz, th⟩ rc : CM Map (NextL S × NextL S)) ga = some (p, g3))
    (e4 : (idM : CM Map Nat) g3 = some (rid, g4))
    (H1 : RG g4 → RunPre (CGoalL.next p.2.laz p.2.th) g4 sm →
      RunPost (CGoalL.next p.2.laz p.2.th) g4 g5 nex1 sm sm1)
    (H0 : RG g5 → RunPre (CGoalL.next p.1.laz p.1.th) g5 sm1 →
      RunPost (CGoalL.next p.1.laz p.1.th) g5 g6 nex0 sm1 sm2)
    (e7 : (sect nex0 nex1 p.1.th.there p.2.th.there rb cB cW : CM Map (Lazy S × Nat × Nat)) g6 = some (x, g7)) :
    SixPost (CGoalL.next laz th) g g7 x sm sm2 ∧ p.1.th = jmp0 g.bo ∧ p.2.th = jmp0 (g.bo + 1) ∧
      SixJoin g g4 g5 g6 p.1.laz p.2.laz nex0 nex1 sm sm1 sm2 := by
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨-, rfl⟩ := e0
  have h' : RG { g with re := g.re + 1 } := ⟨h.drop, h.rk, h.lab, h.ar, h.two⟩
  obtain ⟨R3, F3, p1, p2, -, ⟨gm, gmbo, -, barg, J⟩, K, ent⟩ :=
    rg_forkL ⟨laz, th⟩ rc h' hp.fit.1 (fun e he => (hp.ent e he).2) e1
  rw [p1] at H0 e7
  rw [p2] at H1 e7
  have b1 := h.rk.1
  have hb : g.bo + 2 ≤ barg := by have := J.lo; rw [gmbo] at this; exact this
  have P := rg_sixBranches (goal := CGoalL.next laz th) (g := { g with re := g.re + 1 }) h' R3 (F3.mono fun t ht => Or.inl ht) K J hb
    (fun y hy => by have := ent y (Or.inl hy); exact ⟨by omega, this.2, this.1⟩)
    (fun y hy => by have := ent y (Or.inr hy); exact ⟨by omega, this.2, this.1⟩) e4 (hp.soft.congr rfl rfl) hp.sep H1 H0 e7
  exact ⟨⟨P.1.rg, ⟨P.1.fr.bo, P.1.fr.drop, P.1.fr.par, P.1.fr.put, P.1.fr.pred⟩, P.1.keep, P.1.yes, P.1.nuh, P.1.yl,
    P.1.nl, P.1.ent, P.1.soft, P.1.grow, P.1.sep⟩, p1, p2,
    ⟨P.2.lt, P.2.hop, P.2.join, P.2.rg4, P.2.post1, P.2.post0, P.2.pre1, P.2.pre0, P.2.ent0⟩⟩

#check @SixJoin
#check @rg_sixSimple
#check @rg_sixFork
#check @post_copyL
#check @OSt.sub
#check @OSt.trip
#check @OSt.quiet
#check @OPost.post
#check @oGoal_self
#check @pl_put
#check @pl_del
#check @SoftI.del
#check @SoftI.put
#check @SoftI.ask

end Raw
end SkaModel
end Formalization
