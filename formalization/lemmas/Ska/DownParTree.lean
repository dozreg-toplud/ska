import lemmas.Ska.DownParVRunSoft
import lemmas.Ska.DownParVRunEnd

/-!
# The tree steps of the goal-stack run at `DI` (track C10)

`kuStepsGS_of`'s fields for the steps that change the top element's trees.  One frame for all:
a neutral step (`NC`, `di_neutral`) followed by a change of the top element at the state after it
(`DI.retree`), where every register of the new top's trees is one of the old top's at a label the
new label reaches, or fresh (from the old `re` on: no jump passes it, `ArgLt`, `DownParV.of_lt`).

* `argLt_nc`: after a neutral step every jump argument is below the old `re`.
* **`DI.retree`**: `DI` at a new top element from `DI` at the prefix of the stack it replaces, at one state.
* `fEs`, `elEs_nextF` (a `%next` element's trees: the goal's and its riders', all at the target),
  `tw_fEs`, `tw_treeEs`, `tw_fEs_move` (a forest rooted at `o` is the forest rooted at `t`, its roots
  moved to `o`).
* **`di_nextStep`**: the shared step lemma: a neutral step whose new top is a `%next` goal at a label
  `o` that reaches the old target, with trees within the old ones moved to `o`, or fresh.
* `hopTag_path`, `tw_wrap` (a bunt root over entries that are the old root's or old entries).
* **`di_lazyBound`** (`hlazyBound`), **`di_pastIf`** (`hpastIf`), **`di_past`** (`hpast`),
  **`di_pastFork`** (`hpastFork`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The frame -/

/-- After a neutral step every jump argument is below the old `re` (old blocks keep their ends, new
ones pass nothing). -/
theorem argLt_nc {α : Type} {m : CM Map α} (hm : NC m) {g g' : Comp.Gen Map} {x : α} (e : m g = some (x, g'))
    (hl : LabLt g) (hA : ArgLt g.blocks g.re) : ArgLt g'.blocks g.re := by
  obtain ⟨-, -, hs, hn⟩ := hm.fnj g x g' hl e
  intro k b j r hb hjm hr
  by_cases hk : k < g.bo
  · obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs k hk) hb
    rw [hf] at hjm
    exact hA k b0 j r hb0 hjm hr
  · rw [hn k b hb (Nat.not_lt.mp hk) j hjm] at hr; cases hr

/-- **A new top element at one state**, in place of a prefix `Es` of the stack (one element for most steps,
three for `join`): every register of its trees is one of a replaced element's at a label below (a path),
or from `R` on (no jump passes it: `ArgLt` at `R`) or at a label no jump reaches, below `re`, at a label
below `bo`; its `%next` goal fits. -/
theorem DI.retree {Γ : Type} {Es : List (GEl S Γ)} {el' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {R : Nat}
    (D : DI (Es ++ Gs) s) (hA : ArgLt s.g.blocks R)
    (hcl : ∀ z q, TW (elEs el') z q → (∃ z', RFrom s.g.blocks z z' ∧ ∃ e ∈ Es, TW (elEs e) z' q) ∨
      ((R ≤ q ∨ ¬ Reached s.g.blocks z) ∧ q < s.g.re ∧ z < s.g.bo))
    (hfit : ∀ laz th, el'.1 = CGoalL.next laz th → JFit s.g th) (hel : ElOK s.g el') : DI (el' :: Gs) s where
  dpv := by
    refine DownParV.of_lt hA (D.dpv.up fun z q hz hq => ?_)
    obtain ⟨hq, hlt⟩ := List.mem_filter.mp hq
    have hlt : q < R := of_decide_eq_true hlt
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨z, RFrom.refl _, List.mem_append_left _ hq⟩
    · obtain ⟨e, he, hw⟩ := mem_elsV.mp hq
      rcases List.mem_cons.mp he with rfl | he
      · rcases hcl z q hw with ⟨z', hz', e0, he0, hw'⟩ | ⟨h1 | h1, -⟩
        · exact ⟨z', hz', List.mem_append_right _ (mem_elsV.mpr ⟨e0, List.mem_append_left _ he0, hw'⟩)⟩
        · omega
        · exact absurd hz h1
      · exact ⟨z, RFrom.refl _, List.mem_append_right _ (mem_elsV.mpr ⟨e, List.mem_append_right _ he, hw⟩)⟩
  rg := D.rg
  ab := D.ab
  arg := D.arg
  vlt z q hq := by
    rcases hq with hq | hq
    · exact D.vlt z q (Or.inl hq)
    · obtain ⟨e, he, hw⟩ := mem_elsV.mp hq
      rcases List.mem_cons.mp he with rfl | he
      · rcases hcl z q hw with ⟨z', -, e0, he0, hw'⟩ | ⟨-, h2, -⟩
        · exact D.vlt z' q (Or.inr (mem_elsV.mpr ⟨e0, List.mem_append_left _ he0, hw'⟩))
        · exact h2
      · exact D.vlt z q (Or.inr (mem_elsV.mpr ⟨e, List.mem_append_right _ he, hw⟩))
  vbo z q hz := by
    refine ⟨(D.vbo z q hz).1, fun hq => ?_⟩
    obtain ⟨e, he, hw⟩ := mem_elsV.mp hq
    rcases List.mem_cons.mp he with rfl | he
    · rcases hcl z q hw with ⟨z', hz', e0, he0, hw'⟩ | ⟨-, -, h3⟩
      · cases hz' with
        | refl => exact (D.vbo z q hz).2 (mem_elsV.mpr ⟨e0, List.mem_append_left _ he0, hw'⟩)
        | step hb _ _ => exact absurd (D.rg.lab _ _ hb) (Nat.not_lt.mpr hz)
      · omega
    · exact (D.vbo z q hz).2 (mem_elsV.mpr ⟨e, List.mem_append_right _ he, hw⟩)
  fit e he laz th hg := by
    rcases List.mem_cons.mp he with rfl | he
    · exact hfit laz th hg
    · exact D.fit e (List.mem_append_right _ he) laz th hg
  key := D.key
  el e he := by
    rcases List.mem_cons.mp he with rfl | he
    · exact hel
    · exact D.el e (List.mem_append_right _ he)

/-! ## The trees of a `%next` element -/

/-- **A forest rooted at `t`**: the trees of the lazy needs `Ls`, each rooted at `t`. -/
def fEs (Ls : List (Lazy S)) (t : Nat) : List (Nat × Lazy S) := Ls.flatMap fun l => treeEs l t

/-- A `%next` element's trees: the goal's and its riders', all at the target. -/
theorem elEs_nextF {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) :
    elEs ((CGoalL.next laz th, R, γ) : GEl S Γ) = fEs (laz :: R) th.there := by
  rw [fEs, List.flatMap_cons]; rfl

theorem tw_fEs {Ls : List (Lazy S)} {t z q : Nat} : TW (fEs Ls t) z q ↔ ∃ l ∈ Ls, TW (treeEs l t) z q := by
  simp only [TW, fEs, List.mem_flatMap]
  constructor
  · rintro ⟨e, ⟨l, hl, he⟩, h⟩; exact ⟨l, hl, e, he, h⟩
  · rintro ⟨l, hl, e, he, h⟩; exact ⟨e, ⟨l, hl, he⟩, h⟩

theorem tw_treeEs {l : Lazy S} {t z q : Nat} :
    TW (treeEs l t) z q ↔ (z = t ∧ q ∈ flattenNeed l.sure.ned) ∨ TW (entries l) z q := by
  constructor
  · rintro ⟨e, he, h1, h2⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨h1.symm, h2⟩
    · exact Or.inr ⟨e, he, h1, h2⟩
  · rintro (⟨rfl, h⟩ | ⟨e, he, h1, h2⟩)
    · exact ⟨(z, l), List.mem_cons_self .., rfl, h⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩

/-- **The roots moved**: a register of the forest rooted at `o` is one of the forest rooted at `t` at
the same label, or (at `o`) one of its roots at `t`. -/
theorem tw_fEs_move {Ls : List (Lazy S)} {o t z q : Nat} (h : TW (fEs Ls o) z q) :
    TW (fEs Ls t) z q ∨ (z = o ∧ TW (fEs Ls t) t q) := by
  obtain ⟨l, hl, hw⟩ := tw_fEs.mp h
  rcases tw_treeEs.mp hw with ⟨rfl, hq⟩ | hw
  · exact Or.inr ⟨rfl, tw_fEs.mpr ⟨l, hl, tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩)⟩⟩
  · exact Or.inl (tw_fEs.mpr ⟨l, hl, tw_treeEs.mpr (Or.inr hw)⟩)

/-! ## The shared step -/

/-- **A neutral step to a new `%next` top at `o`** (the shared lemma of the tree steps): the step keeps
`RG`, `re` grows, `o` reaches the old target and its `jmp0` fits; every register of the new top's
forest (goal and riders) rooted at `o` is one of the old top's forest rooted at `o` at the same label,
or fresh (from the old `re`, below the new, at a label below the new `bo`). -/
theorem di_nextStep {Γ : Type} {laz laz' : Lazy S} {th : Jmp} {o : Nat} {R R' : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {α : Type} {m : CM Map α} (hm : NC m) {s : GenSf Map} {x : α} {g' : Comp.Gen Map}
    (e : m s.g = some (x, g')) (hre : s.g.re ≤ g'.re) (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) (hrg : RG g')
    (hes : ∀ z q, TW (fEs (laz' :: R') o) z q → TW (fEs (laz :: R) o) z q ∨ (s.g.re ≤ q ∧ q < g'.re ∧ z < g'.bo))
    (hpath : RFrom g'.blocks o th.there) (hfit : JFit g' (jmp0 o)) :
    DI ((CGoalL.next laz' (jmp0 o), R', γ) :: Gs) ⟨g', s.soft⟩ := by
  have D1 := di_neutral hm e hre D hrg
  refine DI.retree (Es := [_]) (R := s.g.re) D1 (argLt_nc hm e D.rg.lab D.arg) (fun z q hw => ?_) (fun laz0 th0 hg => ?_)
    (elOK_next _ _ _ _ _)
  · rw [elEs_nextF] at hw
    rcases hes z q hw with hw | hf
    · rcases tw_fEs_move (t := th.there) hw with hw1 | ⟨rfl, hw2⟩
      · exact Or.inl ⟨z, RFrom.refl _, _, List.mem_singleton_self _, by rw [elEs_nextF]; exact hw1⟩
      · exact Or.inl ⟨th.there, hpath, _, List.mem_singleton_self _, by rw [elEs_nextF]; exact hw2⟩
    · exact Or.inr ⟨Or.inl hf.1, hf.2⟩
  · injection hg with hg1 hg2
    subst hg2
    exact hfit

/-- **A law at a `%next` top** (the state kept, the target kept): the new forest at the target is within
the old one, per label.  `+leap` (`di_leap`) and `+from` (`di_fromL`) are instances. -/
theorem DI.nextLaw {Γ : Type} {laz laz' : Lazy S} {th : Jmp} {R R' : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hw : ∀ z q, TW (fEs (laz' :: R') th.there) z q → TW (fEs (laz :: R) th.there) z q) :
    DI ((CGoalL.next laz' th, R', γ) :: Gs) s := by
  refine D.subEl (fun e' he' z q hw' => ?_) (fun e' he' laz0 th0 hg => ?_) (elOK_top (elOK_next _ _ _ _ _))
  · rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [elEs_nextF] at hw' ⊢
      exact hw z q hw'
    · exact ⟨e', List.mem_cons_of_mem _ he', hw'⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · injection hg with hg1 hg2
      subst hg2
      exact ⟨_, List.mem_cons_self .., laz, rfl⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', laz0, hg⟩

/-- **A rider's registers are below `re`**, at any element of the stack: a rider of a goal with a target is
read there (`vlt`); a `%done` goal has none (`ElOK`). -/
theorem DI.riderLt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DI Gs s) {e : GEl S Γ} (he : e ∈ Gs)
    {r : Lazy S} (hr : r ∈ e.2.1) {q : Nat} (hq : q ∈ flattenNeed r.sure.ned) : q < s.g.re := by
  obtain ⟨G, R, γ⟩ := e
  have at_t : ∀ t ∈ gTgts G, q < s.g.re := fun t ht =>
    D.vlt t q (Or.inr (mem_elsV.mpr ⟨_, he, ⟨(t, r),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (List.mem_map_of_mem ht)⟩), rfl, hq⟩⟩))
  cases G with
  | done =>
    have h0 : R = [] := (D.el _ he).2 rfl
    subst h0; cases hr
  | next laz th => exact at_t th.there (by simp [gTgts])
  | pick y n => exact at_t y.there (by simp [gTgts])

/-- The entries of a rider are in its element's trees, at their labels, whatever the goal. -/
theorem tw_riderEntries {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {r : Lazy S} (hr : r ∈ R) {z q : Nat}
    (hw : TW (entries r) z q) : TW (elEs ((G, R, γ) : GEl S Γ)) z q := by
  obtain ⟨p, hp, h1, h2⟩ := hw
  exact ⟨p, by simp only [elEs, List.mem_append, List.mem_flatMap, riderEs]; exact Or.inr ⟨r, hr, Or.inr hp⟩, h1, h2⟩

/-- **Jumps below `B` stay below `B`** after an emit whose block jumps below `B`. -/
theorem jmpBelow_emitted {g : Comp.Gen Map} {b : Blob} {B : Nat}
    (hg : ∀ k c j, HoonMap.get g.blocks k = some c → j ∈ getJmps c.fin → j.there < B)
    (hj : ∀ j ∈ getJmps b.fin, j.there < B) :
    ∀ k c j, HoonMap.get (g.emitted b).blocks k = some c → j ∈ getJmps c.fin → j.there < B := by
  intro k c j hc hjc
  simp only [Comp.Gen.emitted] at hc
  split at hc
  · exact hg k c j hc hjc
  · rw [HoonMap.get_put] at hc
    split at hc
    · cases hc; exact hj j hjc
    · exact hg k c j hc hjc

/-- A label above every jump is reached by none. -/
theorem not_reached_below {bl : Map Blob} {z : Nat}
    (h : ∀ k c j, HoonMap.get bl k = some c → j ∈ getJmps c.fin → j.there < z) : ¬ Reached bl z :=
  not_reached_noInto fun k c j hc hj => Nat.ne_of_lt (h k c j hc hj)

/-- `RG`'s jumps are below `bo`. -/
theorem jmpBelow_rg {g : Comp.Gen Map} (hrg : RG g) :
    ∀ k c j, HoonMap.get g.blocks k = some c → j ∈ getJmps c.fin → j.there < g.bo :=
  fun k c j hc hjc => hrg.rk.2.2 k c hc j (by rw [← getJmps_eq]; exact hjc)

/-- **A fresh label is reached by no jump** when the fresh block's jumps are old: the old blocks jump below
the old `bo` (`RG`). -/
theorem not_reached_emitted {g : Comp.Gen Map} {b : Blob} (hrg : RG g) (hj : ∀ j ∈ getJmps b.fin, j.there < g.bo) :
    ¬ Reached (g.emitted b).blocks g.bo :=
  not_reached_below (jmpBelow_emitted (jmpBelow_rg hrg) hj)

/-- `+emit` of a hop, then `+set-tag`: the new label is `bo`, `re` is kept, the label hops to the
jump's target. -/
theorem hopTag_path {th : Jmp} {region : List Nat} {g g1 g2 : Comp.Gen Map} {o : Nat} {u : Unit} (hd : g.drop = false)
    (e1 : (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) g = some (o, g1))
    (e2 : (setTag o region : CM Map Unit) g1 = some (u, g2)) :
    o = g.bo ∧ g2.re = g.re ∧ RFrom g2.blocks o th.there := by
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨hb, -, hre, -⟩ := setTag_eq e2
  refine ⟨rfl, hre, ?_⟩
  rw [hb]
  exact RFrom.one (j := th) (emitted_get g _ hd) (by simp [getJmps])

/-- **A wrapped root**: when every entry of the new tree at `o` is the old root's sure need at `o`, an
old entry, or has no register, the new forest's registers are the old forest's (both rooted at `o`). -/
theorem tw_wrap {laz laz' : Lazy S} {R : List (Lazy S)} {o : Nat}
    (he : ∀ e ∈ treeEs laz' o, (e.1 = o ∧ e.2.sure = laz.sure) ∨ e ∈ entries laz ∨ flattenNeed e.2.sure.ned = [])
    {z q : Nat} (hw : TW (fEs (laz' :: R) o) z q) : TW (fEs (laz :: R) o) z q := by
  obtain ⟨l, hl, y, hy, h1, h2⟩ := tw_fEs.mp hw
  rcases List.mem_cons.mp hl with rfl | hl
  · rcases he y hy with ⟨h3, h4⟩ | h3 | h3
    · refine tw_fEs.mpr ⟨laz, List.mem_cons_self .., tw_treeEs.mpr (Or.inl ⟨h3.symm.trans h1 |>.symm, ?_⟩)⟩
      rw [← h4]; exact h2
    · exact tw_fEs.mpr ⟨laz, List.mem_cons_self .., tw_treeEs.mpr (Or.inr ⟨y, h3, h1, h2⟩)⟩
    · rw [h3] at h2; cases h2
  · exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, y, hy, h1, h2⟩

/-- **The entries of a wrapped root** (track W28l; the shape of `+lazy-bound`, `+past-if`, `+past`, shared
by `DI` and `MI`): under a bunt root at the fresh hop `o`, a bond at `o` with the old sure need beside old
forks and bonds; every entry of the new tree is at `o` (with the old sure need, or bunt) or an old entry. -/
theorem wrapEs {laz Y : Lazy S} {o : Nat} {F : List (ForkE S)} {B : List (Nat × Lazy S)} (hY : Y.sure = laz.sure)
    (hs : ∀ e ∈ entries Y ++ bondEntries B ++ forkEntries F, e ∈ entries laz) :
    ∀ e ∈ treeEs (mk Sure.bunt F ((o, Y) :: B)) o, (e.1 = o ∧ (e.2.sure = laz.sure ∨ e.2.sure = Sure.bunt)) ∨
      e ∈ entries laz := by
  intro e he
  rw [treeEs, List.mem_cons] at he
  rcases he with rfl | he
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  have hE : entries (mk (Sure.bunt : Sure S) F ((o, Y) :: B)) = ((o, Y) :: entries Y ++ bondEntries B) ++ forkEntries F := by
    rw [entries_parts]; simp [bondEntries]
  rw [hE] at he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with ((rfl | he) | he) | he
  · exact Or.inl ⟨rfl, Or.inl hY⟩
  · exact Or.inr (hs e (by simp [he]))
  · exact Or.inr (hs e (by simp [he]))
  · exact Or.inr (hs e (by simp [he]))

/-- `wrapEs` as `tw_wrap`'s premise: a bunt entry has no register. -/
theorem wrapEs_tw {laz laz' : Lazy S} {o : Nat}
    (h : ∀ e ∈ treeEs laz' o, (e.1 = o ∧ (e.2.sure = laz.sure ∨ e.2.sure = Sure.bunt)) ∨ e ∈ entries laz) :
    ∀ e ∈ treeEs laz' o, (e.1 = o ∧ e.2.sure = laz.sure) ∨ e ∈ entries laz ∨ flattenNeed e.2.sure.ned = [] :=
  fun e he => match h e he with
    | Or.inl ⟨h1, Or.inl h2⟩ => Or.inl ⟨h1, h2⟩
    | Or.inl ⟨_, Or.inr h2⟩ => Or.inr (Or.inr (by rw [h2]; rfl))
    | Or.inr h2 => Or.inr (Or.inl h2)

/-- `wrapEs` at `+past-if`'s tree: the sure need alone in the bond, the forks under the root, the bonds kept. -/
theorem pastIf_wrapEs (laz : Lazy S) (o : Nat) :
    ∀ e ∈ treeEs (mk Sure.bunt laz.fork ((o, mk laz.sure [] []) :: laz.bond)) o,
      (e.1 = o ∧ (e.2.sure = laz.sure ∨ e.2.sure = Sure.bunt)) ∨ e ∈ entries laz :=
  wrapEs rfl fun e he => by
    rw [entries_parts] at he ⊢
    simp only [List.mem_append] at he ⊢
    rcases he with ((h | h) | h) | h
    · simp [bondEntries] at h
    · simp [forkEntries] at h
    · exact Or.inl h
    · exact Or.inr h

/-- `wrapEs` at `+past`'s tree: the sure need and the forks in the bond, the bonds kept. -/
theorem past_wrapEs (laz : Lazy S) (o : Nat) :
    ∀ e ∈ treeEs (mk Sure.bunt [] ((o, mk laz.sure laz.fork []) :: laz.bond)) o,
      (e.1 = o ∧ (e.2.sure = laz.sure ∨ e.2.sure = Sure.bunt)) ∨ e ∈ entries laz :=
  wrapEs rfl fun e he => by
    rw [entries_parts] at he ⊢
    simp only [List.mem_append] at he ⊢
    rcases he with ((h | h) | h) | h
    · simp [bondEntries] at h
    · exact Or.inr h
    · exact Or.inl h
    · simp [forkEntries] at h

/-! ## `+lazy-bound`, `+past-if`, `+past` -/

/-- **`hlazyBound` of `kuStepsGS_of` at `DI`**: the goal's need becomes the bond of a bunt root at the
fresh hop `o` to the old target; the riders move to `o`. -/
theorem di_lazyBound {Γ : Type} (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (Comp.lazyBound nex region) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_lazyBound (T := fun _ => True) (A := fun _ => False) nex region).run s.g x g' D.rg ⟨hj0, trivial⟩ e'
  have e0 := e'
  unfold Comp.lazyBound at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨u, g2, e2, e0⟩ := bind_some e0
  obtain ⟨rfl, hre, hpath⟩ := hopTag_path D.rg.drop e1 e2
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact di_nextStep (laz := nex.laz) (th := nex.th) (R := R) (nc_lazyBound nex region hn) e' (Nat.le_of_eq hre.symm) D hrg
      (fun z q hw => Or.inl (tw_wrap (wrapEs_tw (wrapEs rfl fun y hy => by simpa [bondEntries, forkEntries] using hy)) hw))
      hpath hfit
  · rename_i hne; exact absurd hn hne

/-- **`hpastIf` of `kuStepsGS_of` at `DI`**: the goal kept, or its sure need moved to the bond entry at
the fresh hop `o` to the old target (its forks and bonds kept); the riders move to `o`. -/
theorem di_pastIf {Γ : Type} (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (pastIfL snd nex nom region) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_pastIfL (T := fun _ => True) (A := fun _ => False) snd nex nom region).run s.g x g' D.rg ⟨hj0, trivial⟩ e'
  have e0 := e'
  unfold pastIfL at e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact D
  · obtain ⟨o, g1, e1, e0⟩ := bind_some e0
    obtain ⟨u, g2, e2, e0⟩ := bind_some e0
    obtain ⟨rfl, hre, hpath⟩ := hopTag_path D.rg.drop e1 e2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact di_nextStep (laz := nex.laz) (th := nex.th) (R := R) (nc_pastIfL snd nex nom region hn) e'
      (Nat.le_of_eq hre.symm) D hrg (fun z q hw => Or.inl (tw_wrap (wrapEs_tw (pastIf_wrapEs nex.laz _)) hw)) hpath hfit

/-- **`hpast` of `kuStepsGS_of` at `DI`**: the goal kept, or its need (sure need and forks) moved to the
bond entry at the fresh hop `o` to the old target (its bonds kept); the riders move to `o`. -/
theorem di_past {Γ : Type} (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (pastL cod nex nom region) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_pastL (T := fun _ => True) (A := fun _ => False) cod nex nom region).run s.g x g' D.rg ⟨hj0, trivial⟩ e'
  have e0 := e'
  unfold pastL at e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact D
  · cases hh : hinted cod nom with
    | none => simp [hh] at e0
    | some b =>
    cases b with
    | false =>
      simp only [hh, pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact D
    | true =>
      simp only [hh] at e0
      obtain ⟨o, g1, e1, e0⟩ := bind_some e0
      obtain ⟨u, g2, e2, e0⟩ := bind_some e0
      obtain ⟨rfl, hre, hpath⟩ := hopTag_path D.rg.drop e1 e2
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact di_nextStep (laz := nex.laz) (th := nex.th) (R := R) (nc_pastL cod nex nom region hn) e'
        (Nat.le_of_eq hre.symm) D hrg (fun z q hw => Or.inl (tw_wrap (wrapEs_tw (past_wrapEs nex.laz _)) hw)) hpath hfit

/-! ## `+past-fork` (a law: the state is kept) -/

theorem tw_append {A B : List (Nat × Lazy S)} {z q : Nat} : TW (A ++ B) z q ↔ TW A z q ∨ TW B z q := by
  simp only [TW, List.mem_append, or_and_right, exists_or]

/-- **The forks of `+past-fork`'s rider, wrapped**: each entry is an old fork entry or a bunt wrapper (track
W28l: the bunt form, shared by `DI` and `MI`). -/
theorem forkEntries_wrap_bunt :
    ∀ (F : List (ForkE S)) (e : Nat × Lazy S), e ∈ forkEntries (F.map fun e =>
      ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)]))) →
      e ∈ forkEntries F ∨ e.2.sure = Sure.bunt
  | [], e, he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, e, he => by
    simp only [List.map_cons, forkEntries, bondEntries, entries, List.mem_append, List.mem_cons, List.append_nil,
      List.nil_append] at he ⊢
    rcases he with ((rfl | (rfl | he)) | (rfl | (rfl | he))) | he
    · exact Or.inr rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr he)))
    · exact Or.inr rfl
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr he)))
    · rcases forkEntries_wrap_bunt rest e he with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

theorem mem_forkEntries_wrap (F : List (ForkE S)) (e : Nat × Lazy S) (he : e ∈ forkEntries (F.map fun e =>
      ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)])))) :
      e ∈ forkEntries F ∨ flattenNeed e.2.sure.ned = [] :=
  (forkEntries_wrap_bunt F e he).imp_right fun h => by rw [h]; rfl

/-- **`+past-fork`'s rider** (track W28l, shared by `DI` and `MI`): the sure need kept, every entry old or bunt. -/
theorem pastFork_entries {cod : Bell → Option Bool} {laz y : Lazy S} {nom : Nomm} (hy : pastFork cod laz nom = some y) :
    y.sure = laz.sure ∧ ∀ e ∈ entries y, e ∈ entries laz ∨ e.2.sure = Sure.bunt := by
  unfold pastFork at hy
  cases hh : hinted cod nom with
  | none => simp [hh] at hy
  | some b =>
  cases b with
  | false =>
    simp only [hh, Option.some.injEq] at hy
    subst hy
    exact ⟨rfl, fun e he => Or.inl he⟩
  | true =>
    simp only [hh, Option.some.injEq] at hy
    subst hy
    refine ⟨rfl, fun e he => ?_⟩
    rw [entries_parts laz]
    rw [entries_parts] at he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl (List.mem_append_left _ he)
    · rcases forkEntries_wrap_bunt laz.fork e he with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h

/-- **`hpastFork` of `kuStepsGS_of` at `DI`** (the state is kept): the rider keeps its sure need and
bonds, each fork's need is wrapped by a bunt entry at its own label. -/
theorem di_pastFork {Γ : Type} (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map)
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s')) (D : DI ((G, laz :: R, γ) :: Gs) s) :
    DI ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold liftO at e'
  obtain ⟨y, hy, e2⟩ := Option.map_eq_some_iff.mp e'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have hs : y.sure = laz.sure ∧ ∀ e ∈ entries y, e ∈ entries laz ∨ flattenNeed e.2.sure.ned = [] :=
    have h := pastFork_entries hy
    ⟨h.1, fun e he => (h.2 e he).imp_right fun hb => by rw [hb]; rfl⟩
  refine D.subEl (fun e' he' z r hw => ?_) (fun e' he' laz' th' hg => ?_) (fun e' he' => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., fun h => ⟨h.1, fun hd => absurd (h.2 hd) (List.cons_ne_nil _ _)⟩⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', id⟩)
  · rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      simp only [elEs, List.flatMap_cons, tw_append] at hw ⊢
      rcases hw with hw | hw | hw
      · exact Or.inl hw
      · refine Or.inr (Or.inl ?_)
        obtain ⟨p, hp, h1, h2⟩ := hw
        simp only [riderEs, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨t, ht, rfl⟩ | hp
        · exact ⟨(t, laz), by simp only [riderEs, List.mem_append, List.mem_map]; exact Or.inl ⟨t, ht, rfl⟩, h1,
            by show r ∈ flattenNeed laz.sure.ned; rw [← hs.1]; exact h2⟩
        · rcases hs.2 p hp with hp | hp
          · exact ⟨p, by simp only [riderEs, List.mem_append]; exact Or.inr hp, h1, h2⟩
          · rw [hp] at h2; cases h2
      · exact Or.inr (Or.inr hw)
    · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., laz', hg⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩

#check @argLt_nc
#check @DI.retree
#check @fEs
#check @elEs_nextF
#check @tw_fEs
#check @tw_treeEs
#check @tw_fEs_move
#check @di_nextStep
#check @DI.nextLaw
#check @DI.riderLt
#check @tw_riderEntries
#check @jmpBelow_emitted
#check @not_reached_below
#check @jmpBelow_rg
#check @not_reached_emitted
#check @hopTag_path
#check @tw_wrap
#check @wrapEs
#check @wrapEs_tw
#check @pastIf_wrapEs
#check @past_wrapEs
#check @di_lazyBound
#check @di_pastIf
#check @di_past
#check @tw_append
#check @forkEntries_wrap_bunt
#check @mem_forkEntries_wrap
#check @pastFork_entries
#check @di_pastFork

end Raw
end SkaModel
end Formalization
